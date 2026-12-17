"""Certified query routing and exact squared-L2 / inner-product top-k reranking (VA3)."""

from __future__ import annotations

from typing import Any

from vistacert.ir import (
    QueryTopKCert,
    RPFIndexCert,
    RPFTreeCert,
    VerificationReport,
    dot_int,
    sha256_canonical_hex,
    sq_l2_int,
)
from vistacert.native_bridge import NativeCore, get_native_core


def route_query_in_tree(
    tree: RPFTreeCert,
    query: tuple[int, ...],
    *,
    n_probes: int = 1,
) -> list[int]:
    """Route a quantized query vector down an RPF tree (with optional multi-probe by margin)."""
    if len(query) != tree.dim:
        raise ValueError(f"Query dim {len(query)} != tree dim {tree.dim}")
    if n_probes <= 0:
        raise ValueError("n_probes must be >= 1")

    primary_bits: list[int] = []
    margins: list[tuple[int, int]] = []
    for lvl, hp in enumerate(tree.hyperplanes):
        d_val = dot_int(hp.normal, query)
        bit = 1 if d_val >= hp.tau else 0
        primary_bits.append(bit)
        margins.append((abs(d_val - hp.tau), lvl))

    def _bits_to_id(bits: list[int]) -> int:
        bid = 0
        for b in bits:
            bid = (bid << 1) | b
        return bid

    routed: list[int] = [_bits_to_id(primary_bits)]
    if n_probes > 1 and tree.depth > 0:
        # Probe buckets ordered by ascending hyperplane margin (1-bit flips, then remaining)
        margins.sort(key=lambda pair: (pair[0], pair[1]))
        for _, flip_lvl in margins:
            if len(routed) >= n_probes:
                break
            alt = list(primary_bits)
            alt[flip_lvl] ^= 1
            bid = _bits_to_id(alt)
            if bid not in routed:
                routed.append(bid)
        if len(routed) < n_probes:
            for bid in range(1 << tree.depth):
                if len(routed) >= n_probes:
                    break
                if bid not in routed:
                    routed.append(bid)
    return routed


def _distance(query: tuple[int, ...], vec: tuple[int, ...], metric: str) -> int:
    if metric == "l2":
        return sq_l2_int(query, vec)
    if metric == "neg_ip":
        return -dot_int(query, vec)
    raise ValueError(f"Unsupported metric {metric!r}; expected 'l2' or 'neg_ip'")


def query_certified_topk(
    index_cert: RPFIndexCert,
    query: list[int] | tuple[int, ...],
    *,
    k: int = 5,
    metric: str = "l2",
    n_probes: int = 1,
) -> QueryTopKCert:
    """Execute certified RPF routing + exact top-k reranking bound to index_cert."""
    q = tuple(int(v) for v in query)
    if len(q) != index_cert.dim:
        raise ValueError(f"Query dim {len(q)} != index dim {index_cert.dim}")
    if k < 0:
        raise ValueError("k must be >= 0")

    routed_pairs: list[tuple[int, int]] = []
    cand_ids_seen: set[int] = set()
    cand_ids: list[int] = []

    for tree in index_cert.trees:
        b_ids = route_query_in_tree(tree, q, n_probes=n_probes)
        for bid in b_ids:
            routed_pairs.append((tree.tree_id, bid))
            bucket = tree.buckets[bid]
            for slot in bucket.slots:
                if (
                    slot.active
                    and slot.record_id is not None
                    and slot.record_id not in cand_ids_seen
                ):
                    cand_ids_seen.add(slot.record_id)
                    cand_ids.append(slot.record_id)

    scored = [(_distance(q, index_cert.records_by_id[rid].vector, metric), rid) for rid in cand_ids]
    scored.sort(key=lambda pair: (pair[0], pair[1]))

    eff_k = min(k, len(scored))
    returned = scored[:eff_k]
    unselected = scored[eff_k:]

    placeholder = QueryTopKCert(
        query=q,
        k=eff_k,
        metric=metric,
        routed_buckets=tuple(routed_pairs),
        returned_ids=tuple(rid for _, rid in returned),
        returned_dists=tuple(d for d, _ in returned),
        unselected_ids=tuple(rid for _, rid in unselected),
        unselected_dists=tuple(d for d, _ in unselected),
        index_cert_sha256=index_cert.cert_sha256,
        cert_sha256="",
    )
    cert_sha = sha256_canonical_hex(placeholder.digest_payload())
    return QueryTopKCert(
        query=placeholder.query,
        k=placeholder.k,
        metric=placeholder.metric,
        routed_buckets=placeholder.routed_buckets,
        returned_ids=placeholder.returned_ids,
        returned_dists=placeholder.returned_dists,
        unselected_ids=placeholder.unselected_ids,
        unselected_dists=placeholder.unselected_dists,
        index_cert_sha256=placeholder.index_cert_sha256,
        cert_sha256=cert_sha,
    )


def verify_query_topk_cert(
    cert: QueryTopKCert,
    index_cert: RPFIndexCert,
    *,
    use_native: bool = True,
    native: NativeCore | None = None,
) -> VerificationReport:
    """Fail-closed verifier for VA3 query routing, bucket membership, & top-k dominance."""
    errors: list[str] = []
    checks: dict[str, bool] = {
        "cert_digest": True,
        "index_binding": True,
        "routing_valid": True,
        "candidate_completeness": True,
        "exact_distances": True,
        "va3_sorted_asc": True,
        "va3_topk_dominance": True,
        "native_avx512_parity": True,
    }

    if cert.cert_sha256 != sha256_canonical_hex(cert.digest_payload()):
        checks["cert_digest"] = False
        errors.append("QueryTopKCert cert_sha256 mismatch (ATK-12)")

    if cert.index_cert_sha256 != index_cert.cert_sha256:
        checks["index_binding"] = False
        errors.append("QueryTopKCert not bound to index_cert.cert_sha256")

    if len(cert.query) != index_cert.dim:
        checks["routing_valid"] = False
        errors.append(f"Query dim {len(cert.query)} != index dim {index_cert.dim}")

    if len(cert.returned_ids) != len(cert.returned_dists) or len(cert.unselected_ids) != len(
        cert.unselected_dists
    ):
        checks["exact_distances"] = False
        errors.append("IDs and distances length mismatch")

    # Collect ground-truth active record IDs from declared routed buckets
    trees_by_id = {t.tree_id: t for t in index_cert.trees}
    routed_member_ids: set[int] = set()
    primary_seen_trees: set[int] = set()
    for tid, bid in cert.routed_buckets:
        if tid not in trees_by_id:
            checks["routing_valid"] = False
            errors.append(f"Unknown tree_id {tid} in routed_buckets")
            continue
        tree = trees_by_id[tid]
        if bid < 0 or bid >= len(tree.buckets):
            checks["routing_valid"] = False
            errors.append(f"Out-of-range bucket_id {bid} in tree {tid}")
            continue
        if tid not in primary_seen_trees and len(cert.query) == tree.dim:
            primary_bid = route_query_in_tree(tree, cert.query, n_probes=1)[0]
            if bid == primary_bid:
                primary_seen_trees.add(tid)
        for slot in tree.buckets[bid].slots:
            if slot.active and slot.record_id is not None:
                routed_member_ids.add(slot.record_id)

    if len(cert.query) == index_cert.dim and len(primary_seen_trees) != len(index_cert.trees):
        checks["routing_valid"] = False
        errors.append("Primary routed bucket missing for one or more RPF trees")

    # Candidate completeness & no cross-bucket forgery (ATK-06, ATK-07)
    ret_set = set(cert.returned_ids)
    uns_set = set(cert.unselected_ids)
    if len(ret_set) != len(cert.returned_ids) or len(uns_set) != len(cert.unselected_ids):
        checks["candidate_completeness"] = False
        errors.append("Duplicate IDs in returned or unselected candidate list")
    if ret_set & uns_set:
        checks["candidate_completeness"] = False
        errors.append("Overlap between returned_ids and unselected_ids")
    union_ids = ret_set | uns_set
    if union_ids != routed_member_ids:
        checks["candidate_completeness"] = False
        missing = sorted(routed_member_ids - union_ids)
        extra = sorted(union_ids - routed_member_ids)
        errors.append(
            f"Candidate set mismatch vs routed buckets: missing={missing[:5]}, "
            f"extra={extra[:5]} (ATK-06/07)"
        )

    # Exact distances, sortedness, and boundary dominance (VA3)
    ret_vecs: list[tuple[int, ...]] = []
    uns_vecs: list[tuple[int, ...]] = []
    for rid, declared_d in zip(cert.returned_ids, cert.returned_dists, strict=False):
        if rid not in index_cert.records_by_id:
            checks["exact_distances"] = False
            errors.append(f"Unknown returned record_id {rid}")
            continue
        vec = index_cert.records_by_id[rid].vector
        ret_vecs.append(vec)
        if _distance(cert.query, vec, cert.metric) != declared_d:
            checks["exact_distances"] = False
            errors.append(f"Declared distance mismatch for returned record {rid}")

    for rid, declared_d in zip(cert.unselected_ids, cert.unselected_dists, strict=False):
        if rid not in index_cert.records_by_id:
            checks["exact_distances"] = False
            errors.append(f"Unknown unselected record_id {rid}")
            continue
        vec = index_cert.records_by_id[rid].vector
        uns_vecs.append(vec)
        if _distance(cert.query, vec, cert.metric) != declared_d:
            checks["exact_distances"] = False
            errors.append(f"Declared distance mismatch for unselected record {rid}")

    for i in range(len(cert.returned_dists) - 1):
        if cert.returned_dists[i] > cert.returned_dists[i + 1]:
            checks["va3_sorted_asc"] = False
            errors.append(
                f"Unsorted top-k distances at index {i}: "
                f"{cert.returned_dists[i]} > {cert.returned_dists[i + 1]} (ATK-07)"
            )

    if cert.returned_dists:
        thresh = cert.returned_dists[-1]
        for rid, ud in zip(cert.unselected_ids, cert.unselected_dists, strict=False):
            if thresh > ud:
                checks["va3_topk_dominance"] = False
                errors.append(
                    f"Dropped closer neighbor record {rid}: "
                    f"d_unselected={ud} < d_k={thresh} (BUG2/ATK-06)"
                )

    # Native AVX-512F L2 cross-verification
    if (
        use_native
        and cert.metric == "l2"
        and len(ret_vecs) == len(cert.returned_ids)
        and len(uns_vecs) == len(cert.unselected_ids)
    ):
        core = native if native is not None else get_native_core()
        ok_c, ret_d_c, uns_d_c = core.verify_topk_l2(cert.query, ret_vecs, uns_vecs)
        if ret_d_c != list(cert.returned_dists) or uns_d_c != list(cert.unselected_dists):
            checks["native_avx512_parity"] = False
            errors.append("Native AVX-512 squared-L2 distances differ from Python")
        if ok_c != (checks["va3_sorted_asc"] and checks["va3_topk_dominance"]):
            checks["native_avx512_parity"] = False
            errors.append("Native AVX-512 dominance verdict differs from Python")

    ok = all(checks.values()) and not errors
    details: dict[str, Any] = {
        "k": cert.k,
        "routed_bucket_count": len(cert.routed_buckets),
        "candidate_count": len(union_ids),
    }
    return VerificationReport(ok=ok, checks=checks, errors=tuple(errors), details=details)
