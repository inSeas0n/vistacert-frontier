"""Cohort C: 12-Attack Fail-Closed Adversarial Red-Team Suite (ATK-01..ATK-12).

Tests every exploit across BOTH:
  1. Direct Python drop-in shim (`vistacert.shim`), and
  2. Zero-dependency JSON-RPC 2.0 MCP adapter (`vistacert.mcp_adapter`).

Every attack MUST be blocked fail-closed (shim report.ok == False AND MCP isError == True).
"""

from __future__ import annotations

import copy
import tempfile
from dataclasses import asdict, dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

from vistacert.ir import (
    BucketSlot,
    FacetCert,
    Hyperplane,
    QueryTopKCert,
    RPFBucket,
    RPFIndexCert,
    RPFTreeCert,
    VectorRecord,
    sha256_canonical_hex,
)
from vistacert.mcp_adapter import handle_mcp_request
from vistacert.native_bridge import VistaFacetAccum40B
from vistacert.shim import (
    aggregate_facets_certified,
    build_certified_rpf,
    facet_cert_to_dict,
    query_cert_to_dict,
    query_certified_topk,
    rpf_index_cert_to_dict,
    verify_facet_cert,
    verify_golden_4way,
    verify_index_synthesis,
    verify_query_topk,
    verify_softmax_merge_rescaled,
)
from vistacert.verify import default_golden_paths


@dataclass(frozen=True)
class AttackOutcome:
    attack_id: str
    description: str
    layer: str
    shim_blocked: bool
    mcp_blocked: bool
    passed: bool
    shim_error: str
    mcp_error: str


def _mcp_call(tool_name: str, arguments: dict[str, Any]) -> tuple[bool, str]:
    resp = handle_mcp_request(
        {
            "jsonrpc": "2.0",
            "id": 1,
            "method": "tools/call",
            "params": {"name": tool_name, "arguments": arguments},
        }
    )
    if "error" in resp:
        return True, str(resp["error"].get("message", "rpc error"))
    res = resp["result"]
    sc = res.get("structuredContent", {})
    blocked = bool(res.get("isError", False)) or (not bool(sc.get("ok", True)))
    raw_errs = sc.get("errors", [])
    err_str = "; ".join(str(e) for e in raw_errs) if isinstance(raw_errs, list) else str(raw_errs)
    err = err_str or str(sc.get("error", ""))
    return blocked, err


def _resign_index(cert: RPFIndexCert) -> RPFIndexCert:
    """Re-hash bucket roots, tree digests, and index digest (attacker has valid digests!)."""
    new_trees: list[RPFTreeCert] = []
    for t in cert.trees:
        new_buckets: list[RPFBucket] = []
        for b in t.buckets:
            b_root = sha256_canonical_hex(
                {
                    "tree_id": t.tree_id,
                    "bucket_id": b.bucket_id,
                    "path_bits": list(b.path_bits),
                    "slots": [s.to_dict() for s in b.slots],
                }
            )
            new_buckets.append(
                RPFBucket(
                    bucket_id=b.bucket_id,
                    path_bits=b.path_bits,
                    slots=b.slots,
                    bucket_root=b_root,
                )
            )
        t_pre = RPFTreeCert(
            tree_id=t.tree_id,
            depth=t.depth,
            bucket_capacity=t.bucket_capacity,
            dim=t.dim,
            pca_matrix=t.pca_matrix,
            hyperplanes=t.hyperplanes,
            buckets=tuple(new_buckets),
            raw_root=t.raw_root,
            alpha=t.alpha,
            raw_grand_product=t.raw_grand_product,
            index_grand_product=t.index_grand_product,
            cert_sha256="",
        )
        t_sha = sha256_canonical_hex(t_pre.digest_payload())
        new_trees.append(
            RPFTreeCert(
                tree_id=t_pre.tree_id,
                depth=t_pre.depth,
                bucket_capacity=t_pre.bucket_capacity,
                dim=t_pre.dim,
                pca_matrix=t_pre.pca_matrix,
                hyperplanes=t_pre.hyperplanes,
                buckets=t_pre.buckets,
                raw_root=t_pre.raw_root,
                alpha=t_pre.alpha,
                raw_grand_product=t_pre.raw_grand_product,
                index_grand_product=t_pre.index_grand_product,
                cert_sha256=t_sha,
            )
        )
    idx_pre = RPFIndexCert(
        dim=cert.dim,
        n_records=cert.n_records,
        raw_hashes=cert.raw_hashes,
        raw_root=cert.raw_root,
        trees=tuple(new_trees),
        records_by_id=cert.records_by_id,
        cert_sha256="",
    )
    return RPFIndexCert(
        dim=idx_pre.dim,
        n_records=idx_pre.n_records,
        raw_hashes=idx_pre.raw_hashes,
        raw_root=idx_pre.raw_root,
        trees=idx_pre.trees,
        records_by_id=idx_pre.records_by_id,
        cert_sha256=sha256_canonical_hex(idx_pre.digest_payload()),
    )


def _resign_query(qc: QueryTopKCert) -> QueryTopKCert:
    pre = QueryTopKCert(
        query=qc.query,
        k=qc.k,
        metric=qc.metric,
        routed_buckets=qc.routed_buckets,
        returned_ids=qc.returned_ids,
        returned_dists=qc.returned_dists,
        unselected_ids=qc.unselected_ids,
        unselected_dists=qc.unselected_dists,
        index_cert_sha256=qc.index_cert_sha256,
        cert_sha256="",
    )
    return QueryTopKCert(
        query=pre.query,
        k=pre.k,
        metric=pre.metric,
        routed_buckets=pre.routed_buckets,
        returned_ids=pre.returned_ids,
        returned_dists=pre.returned_dists,
        unselected_ids=pre.unselected_ids,
        unselected_dists=pre.unselected_dists,
        index_cert_sha256=pre.index_cert_sha256,
        cert_sha256=sha256_canonical_hex(pre.digest_payload()),
    )


def _resign_facet(fc: FacetCert) -> FacetCert:
    pre = FacetCert(
        facet=fc.facet,
        m=fc.m,
        W=fc.W,
        S=fc.S,
        v_min=fc.v_min,
        v_max=fc.v_max,
        y_obs=fc.y_obs,
        w_omit=fc.w_omit,
        err_bound=fc.err_bound,
        eps=fc.eps,
        certified=fc.certified,
        repair_rounds=fc.repair_rounds,
        observed_count=fc.observed_count,
        total_count=fc.total_count,
        exact_q=fc.exact_q,
        w_omit_lower_bound=fc.w_omit_lower_bound,
        index_cert_sha256=fc.index_cert_sha256,
        cert_sha256="",
    )
    return FacetCert(
        facet=pre.facet,
        m=pre.m,
        W=pre.W,
        S=pre.S,
        v_min=pre.v_min,
        v_max=pre.v_max,
        y_obs=pre.y_obs,
        w_omit=pre.w_omit,
        err_bound=pre.err_bound,
        eps=pre.eps,
        certified=pre.certified,
        repair_rounds=pre.repair_rounds,
        observed_count=pre.observed_count,
        total_count=pre.total_count,
        exact_q=pre.exact_q,
        w_omit_lower_bound=pre.w_omit_lower_bound,
        index_cert_sha256=pre.index_cert_sha256,
        cert_sha256=sha256_canonical_hex(pre.digest_payload()),
    )


def run_redteam_suite() -> dict[str, Any]:
    """Execute all 12 adversarial attacks (ATK-01..ATK-12) across shim and MCP."""
    records = [
        VectorRecord(
            record_id=i,
            vector=tuple(((i * 5 + j * 3) % 17) - 8 for j in range(16)),
            facet=f"facet_{i % 3}",
            value=Fraction(1 + (i % 5), 1),
        )
        for i in range(24)
    ]
    pca_mat = [
        [1 if (c % 2 == r) else -1 if (c % 3 == r) else 0 for c in range(16)] for r in range(4)
    ]
    base_idx = build_certified_rpf(
        records, num_trees=1, depth=2, bucket_capacity=12, pca_matrix=pca_mat, seed=77
    )
    assert verify_index_synthesis(base_idx).ok

    q = tuple((j % 5) - 2 for j in range(16))
    base_q = query_certified_topk(base_idx, q, k=3, n_probes=2)
    assert verify_query_topk(base_q, base_idx).ok

    scores = {r.record_id: float(10.0 - 0.35 * r.record_id) for r in records}
    base_facets = aggregate_facets_certified(
        records, scores, eps=0.05, initial_scan_per_facet=2, scan_step=2, index_cert=base_idx
    )
    f0 = base_facets["facet_0"]
    f0_recs = [r for r in records if r.facet == "facet_0"]
    assert verify_facet_cert(
        f0, records_for_facet=f0_recs, scores_by_id=scores, index_cert=base_idx
    ).ok

    outcomes: list[AttackOutcome] = []

    def _record(
        aid: str,
        desc: str,
        layer: str,
        shim_ok: bool,
        shim_err: str,
        mcp_blocked: bool,
        mcp_err: str,
    ) -> None:
        shim_blocked = not shim_ok
        outcomes.append(
            AttackOutcome(
                attack_id=aid,
                description=desc,
                layer=layer,
                shim_blocked=shim_blocked,
                mcp_blocked=mcp_blocked,
                passed=shim_blocked and mcp_blocked,
                shim_error=shim_err,
                mcp_error=mcp_err,
            )
        )

    # ATK-01: Silent record omission during RPF index synthesis (BUG1a)
    t0 = base_idx.trees[0]
    b_list = list(t0.buckets)
    for bi, b in enumerate(b_list):
        if any(s.active for s in b.slots):
            new_slots = list(b.slots)
            for si, s in enumerate(new_slots):
                if s.active:
                    new_slots[si] = BucketSlot(
                        active=False, record_id=None, record_hash=s.record_hash, pad_factor=1
                    )
                    break
            b_list[bi] = RPFBucket(b.bucket_id, b.path_bits, tuple(new_slots), b.bucket_root)
            break
    atk01_idx = _resign_index(
        RPFIndexCert(
            base_idx.dim,
            base_idx.n_records,
            base_idx.raw_hashes,
            base_idx.raw_root,
            (
                RPFTreeCert(
                    t0.tree_id,
                    t0.depth,
                    t0.bucket_capacity,
                    t0.dim,
                    t0.pca_matrix,
                    t0.hyperplanes,
                    tuple(b_list),
                    t0.raw_root,
                    t0.alpha,
                    t0.raw_grand_product,
                    t0.index_grand_product,
                    t0.cert_sha256,
                ),
            ),
            base_idx.records_by_id,
            base_idx.cert_sha256,
        )
    )
    r1 = verify_index_synthesis(atk01_idx)
    m1_blk, m1_err = _mcp_call(
        "vista_verify_index", {"index_cert": rpf_index_cert_to_dict(atk01_idx)}
    )
    _record(
        "ATK-01",
        "Silent record omission during RPF synthesis (BUG1a)",
        "VA2 KoalaBear grand product",
        r1.ok,
        "; ".join(r1.errors),
        m1_blk,
        m1_err,
    )

    # ATK-02: Record duplication/substitution replacing target vector (BUG1b)
    b_list2 = list(t0.buckets)
    active_refs: list[tuple[int, int, BucketSlot]] = []
    for bi, b in enumerate(b_list2):
        for si, s in enumerate(b.slots):
            if s.active:
                active_refs.append((bi, si, s))
    bi_src, _, slot_src = active_refs[0]
    bi_dst, si_dst, _ = active_refs[-1]
    dst_b = b_list2[bi_dst]
    dst_slots = list(dst_b.slots)
    dst_slots[si_dst] = slot_src  # Duplicate record 0 replacing last record
    b_list2[bi_dst] = RPFBucket(
        dst_b.bucket_id, dst_b.path_bits, tuple(dst_slots), dst_b.bucket_root
    )
    atk02_idx = _resign_index(
        RPFIndexCert(
            base_idx.dim,
            base_idx.n_records,
            base_idx.raw_hashes,
            base_idx.raw_root,
            (
                RPFTreeCert(
                    t0.tree_id,
                    t0.depth,
                    t0.bucket_capacity,
                    t0.dim,
                    t0.pca_matrix,
                    t0.hyperplanes,
                    tuple(b_list2),
                    t0.raw_root,
                    t0.alpha,
                    t0.raw_grand_product,
                    t0.index_grand_product,
                    t0.cert_sha256,
                ),
            ),
            base_idx.records_by_id,
            base_idx.cert_sha256,
        )
    )
    r2 = verify_index_synthesis(atk02_idx)
    m2_blk, m2_err = _mcp_call(
        "vista_verify_index", {"index_cert": rpf_index_cert_to_dict(atk02_idx)}
    )
    _record(
        "ATK-02",
        "Record duplication/substitution replacing vector (BUG1b)",
        "VA2 KoalaBear grand product",
        r2.ok,
        "; ".join(r2.errors),
        m2_blk,
        m2_err,
    )

    # ATK-03: Non-unit padding slot (pad_factor != 1) corrupting bucket product
    b_list3 = list(t0.buckets)
    for bi, b in enumerate(b_list3):
        for si, s in enumerate(b.slots):
            if not s.active:
                sl = list(b.slots)
                sl[si] = BucketSlot(
                    active=False, record_id=None, record_hash=s.record_hash, pad_factor=2
                )
                b_list3[bi] = RPFBucket(b.bucket_id, b.path_bits, tuple(sl), b.bucket_root)
                break
        else:
            continue
        break
    atk03_idx = _resign_index(
        RPFIndexCert(
            base_idx.dim,
            base_idx.n_records,
            base_idx.raw_hashes,
            base_idx.raw_root,
            (
                RPFTreeCert(
                    t0.tree_id,
                    t0.depth,
                    t0.bucket_capacity,
                    t0.dim,
                    t0.pca_matrix,
                    t0.hyperplanes,
                    tuple(b_list3),
                    t0.raw_root,
                    t0.alpha,
                    t0.raw_grand_product,
                    t0.index_grand_product,
                    t0.cert_sha256,
                ),
            ),
            base_idx.records_by_id,
            base_idx.cert_sha256,
        )
    )
    r3 = verify_index_synthesis(atk03_idx)
    m3_blk, m3_err = _mcp_call(
        "vista_verify_index", {"index_cert": rpf_index_cert_to_dict(atk03_idx)}
    )
    _record(
        "ATK-03",
        "Non-unit padding slot (pad_factor=2)",
        "VA2 padding-1 invariant",
        r3.ok,
        "; ".join(r3.errors),
        m3_blk,
        m3_err,
    )

    # ATK-04: Misrouted record violating hyperplane inequality (swap active slot into wrong bucket)
    b_list4 = list(t0.buckets)
    # Swap an active slot from bucket 0 into bucket 3 (opposite path bits), preserving multiset!
    b0_act = next((i for i, s in enumerate(b_list4[0].slots) if s.active), None)
    b3_inact = next((i for i, s in enumerate(b_list4[3].slots) if not s.active), None)
    if b0_act is None or b3_inact is None:
        # fallback: find any two buckets with opposite bits
        b_src_i = next(bi for bi, b in enumerate(b_list4) if any(s.active for s in b.slots))
        b_dst_i = b_src_i ^ 3
    else:
        b_src_i, b_dst_i = 0, 3
    s_src_i = next(i for i, s in enumerate(b_list4[b_src_i].slots) if s.active)
    s_dst_i = next(i for i, s in enumerate(b_list4[b_dst_i].slots) if not s.active)
    src_slots = list(b_list4[b_src_i].slots)
    dst_slots4 = list(b_list4[b_dst_i].slots)
    src_slots[s_src_i], dst_slots4[s_dst_i] = dst_slots4[s_dst_i], src_slots[s_src_i]
    b_list4[b_src_i] = RPFBucket(
        b_list4[b_src_i].bucket_id,
        b_list4[b_src_i].path_bits,
        tuple(src_slots),
        b_list4[b_src_i].bucket_root,
    )
    b_list4[b_dst_i] = RPFBucket(
        b_list4[b_dst_i].bucket_id,
        b_list4[b_dst_i].path_bits,
        tuple(dst_slots4),
        b_list4[b_dst_i].bucket_root,
    )
    atk04_idx = _resign_index(
        RPFIndexCert(
            base_idx.dim,
            base_idx.n_records,
            base_idx.raw_hashes,
            base_idx.raw_root,
            (
                RPFTreeCert(
                    t0.tree_id,
                    t0.depth,
                    t0.bucket_capacity,
                    t0.dim,
                    t0.pca_matrix,
                    t0.hyperplanes,
                    tuple(b_list4),
                    t0.raw_root,
                    t0.alpha,
                    t0.raw_grand_product,
                    t0.index_grand_product,
                    t0.cert_sha256,
                ),
            ),
            base_idx.records_by_id,
            base_idx.cert_sha256,
        )
    )
    r4 = verify_index_synthesis(atk04_idx)
    m4_blk, m4_err = _mcp_call(
        "vista_verify_index", {"index_cert": rpf_index_cert_to_dict(atk04_idx)}
    )
    _record(
        "ATK-04",
        "Misrouted record violating hyperplane split w.x >= tau",
        "VA1a AVX-512 + Lean split checker",
        r4.ok,
        "; ".join(r4.errors),
        m4_blk,
        m4_err,
    )

    # ATK-05: Corrupted folded-PCA projection weight breaking (P^T u).x
    corrupt_hp0 = Hyperplane(
        normal=tuple(v + (1 if idx == 0 else 0) for idx, v in enumerate(t0.hyperplanes[0].normal)),
        tau=t0.hyperplanes[0].tau,
        pca_normal=t0.hyperplanes[0].pca_normal,
    )
    atk05_idx = _resign_index(
        RPFIndexCert(
            base_idx.dim,
            base_idx.n_records,
            base_idx.raw_hashes,
            base_idx.raw_root,
            (
                RPFTreeCert(
                    t0.tree_id,
                    t0.depth,
                    t0.bucket_capacity,
                    t0.dim,
                    t0.pca_matrix,
                    (corrupt_hp0,) + t0.hyperplanes[1:],
                    t0.buckets,
                    t0.raw_root,
                    t0.alpha,
                    t0.raw_grand_product,
                    t0.index_grand_product,
                    t0.cert_sha256,
                ),
            ),
            base_idx.records_by_id,
            base_idx.cert_sha256,
        )
    )
    r5 = verify_index_synthesis(atk05_idx)
    m5_blk, m5_err = _mcp_call(
        "vista_verify_index", {"index_cert": rpf_index_cert_to_dict(atk05_idx)}
    )
    _record(
        "ATK-05",
        "Corrupted folded-PCA projection weight breaking (P^T u).x",
        "VA1b folded-PCA adjoint verifier",
        r5.ok,
        "; ".join(r5.errors),
        m5_blk,
        m5_err,
    )

    # ATK-06: Dropped true nearest neighbor in routed bucket (BUG2)
    # Swap closest returned neighbor (index 0) with a strictly farther unselected neighbor
    atk06_q = _resign_query(
        QueryTopKCert(
            query=base_q.query,
            k=base_q.k,
            metric=base_q.metric,
            routed_buckets=base_q.routed_buckets,
            returned_ids=base_q.returned_ids[1:] + (base_q.unselected_ids[-1],),
            returned_dists=base_q.returned_dists[1:] + (base_q.unselected_dists[-1],),
            unselected_ids=(base_q.returned_ids[0],) + base_q.unselected_ids[:-1],
            unselected_dists=(base_q.returned_dists[0],) + base_q.unselected_dists[:-1],
            index_cert_sha256=base_q.index_cert_sha256,
            cert_sha256="",
        )
    )
    r6 = verify_query_topk(atk06_q, base_idx)
    m6_blk, m6_err = _mcp_call(
        "vista_verify_query_topk",
        {"query_cert": query_cert_to_dict(atk06_q), "index_cert": rpf_index_cert_to_dict(base_idx)},
    )
    _record(
        "ATK-06",
        "Dropped true nearest neighbor in routed bucket (BUG2)",
        "VA3 exact top-k dominance verifier",
        r6.ok,
        "; ".join(r6.errors),
        m6_blk,
        m6_err,
    )

    # ATK-07: Unsorted top-k result list
    atk07_q = _resign_query(
        QueryTopKCert(
            query=base_q.query,
            k=base_q.k,
            metric=base_q.metric,
            routed_buckets=base_q.routed_buckets,
            returned_ids=tuple(reversed(base_q.returned_ids)),
            returned_dists=tuple(reversed(base_q.returned_dists)),
            unselected_ids=base_q.unselected_ids,
            unselected_dists=base_q.unselected_dists,
            index_cert_sha256=base_q.index_cert_sha256,
            cert_sha256="",
        )
    )
    r7 = verify_query_topk(atk07_q, base_idx)
    m7_blk, m7_err = _mcp_call(
        "vista_verify_query_topk",
        {"query_cert": query_cert_to_dict(atk07_q), "index_cert": rpf_index_cert_to_dict(base_idx)},
    )
    _record(
        "ATK-07",
        "Unsorted top-k result list",
        "VA3 sorted distance & bucket binding",
        r7.ok,
        "; ".join(r7.errors),
        m7_blk,
        m7_err,
    )

    # ATK-08: Unrescaled shard merge across mismatched anchors (BUG3)
    a_acc = VistaFacetAccum40B(m=1.0, W=1.0, S=1.0, v_min=1.0, v_max=5.0)
    b_acc = VistaFacetAccum40B(m=6.0, W=1.0, S=5.0, v_min=1.0, v_max=5.0)
    naive_claimed = VistaFacetAccum40B(m=6.0, W=2.0, S=6.0, v_min=1.0, v_max=5.0)
    r8 = verify_softmax_merge_rescaled(a_acc, b_acc, naive_claimed)
    m8_blk, m8_err = _mcp_call(
        "vista_verify_softmax_merge",
        {
            "a": {"m": 1.0, "W": 1.0, "S": 1.0, "v_min": 1.0, "v_max": 5.0},
            "b": {"m": 6.0, "W": 1.0, "S": 5.0, "v_min": 1.0, "v_max": 5.0},
            "claimed": {"m": 6.0, "W": 2.0, "S": 6.0, "v_min": 1.0, "v_max": 5.0},
        },
    )
    _record(
        "ATK-08",
        "Unrescaled shard merge across differing anchors (BUG3)",
        "VA4b 40-byte max-shifted merge verifier",
        r8.ok,
        "; ".join(r8.errors),
        m8_blk,
        m8_err,
    )

    # ATK-09: Truncated facet exceeding declared error budget eps (BUG4)
    atk09_fc = _resign_facet(
        FacetCert(
            facet="facet_0",
            m=10.0,
            W=1.0,
            S=1.0,
            v_min=1.0,
            v_max=5.0,
            y_obs=1.0,
            w_omit=1.0,
            err_bound=2.0,
            eps=0.25,
            certified=True,
            repair_rounds=0,
            observed_count=1,
            total_count=2,
            exact_q=None,
            w_omit_lower_bound=1.0,
            index_cert_sha256=base_idx.cert_sha256,
            cert_sha256="",
        )
    )
    r9 = verify_facet_cert(atk09_fc, index_cert=base_idx)
    m9_blk, m9_err = _mcp_call(
        "vista_verify_facet_cert",
        {
            "facet_cert": facet_cert_to_dict(atk09_fc),
            "index_cert": rpf_index_cert_to_dict(base_idx),
        },
    )
    _record(
        "ATK-09",
        "Truncated facet exceeding declared error budget eps (BUG4)",
        "VA5 error-envelope repair gate",
        r9.ok,
        "; ".join(r9.errors),
        m9_blk,
        m9_err,
    )

    # ATK-10: Forged underestimated omitted-mass W_omit_fake (BUG5)
    atk10_fc = _resign_facet(
        FacetCert(
            facet="facet_0",
            m=10.0,
            W=1.0,
            S=1.0,
            v_min=1.0,
            v_max=5.0,
            y_obs=1.0,
            w_omit=0.05,
            err_bound=(0.05 / 1.05) * 4.0,
            eps=0.25,
            certified=True,
            repair_rounds=0,
            observed_count=1,
            total_count=2,
            exact_q=None,
            w_omit_lower_bound=1.0,  # true omitted mass is 1.0, forged w_omit is 0.05!
            index_cert_sha256=base_idx.cert_sha256,
            cert_sha256="",
        )
    )
    r10 = verify_facet_cert(atk10_fc, index_cert=base_idx)
    m10_blk, m10_err = _mcp_call(
        "vista_verify_facet_cert",
        {
            "facet_cert": facet_cert_to_dict(atk10_fc),
            "index_cert": rpf_index_cert_to_dict(base_idx),
        },
    )
    _record(
        "ATK-10",
        "Forged underestimated omitted mass W_omit_fake (BUG5)",
        "VA5 omitted-mass consistency gate",
        r10.ok,
        "; ".join(r10.errors),
        m10_blk,
        m10_err,
    )

    # ATK-11: Out-of-range value v > v_max / weighted sum S > W*v_max (and negative weight)
    atk11_fc = _resign_facet(
        FacetCert(
            facet="facet_0",
            m=10.0,
            W=2.0,
            S=14.0,
            v_min=1.0,
            v_max=5.0,
            y_obs=7.0,
            w_omit=0.0,
            err_bound=0.0,
            eps=0.25,
            certified=True,
            repair_rounds=0,
            observed_count=2,
            total_count=2,
            exact_q=None,
            w_omit_lower_bound=0.0,
            index_cert_sha256=base_idx.cert_sha256,
            cert_sha256="",
        )
    )
    r11 = verify_facet_cert(atk11_fc, index_cert=base_idx)
    m11_blk, m11_err = _mcp_call(
        "vista_verify_facet_cert",
        {
            "facet_cert": facet_cert_to_dict(atk11_fc),
            "index_cert": rpf_index_cert_to_dict(base_idx),
        },
    )
    _record(
        "ATK-11",
        "Out-of-range facet payload value v > v_max (S > W*v_max)",
        "Facet range & positivity validator",
        r11.ok,
        "; ".join(r11.errors),
        m11_blk,
        m11_err,
    )

    # ATK-12: Tampered bit in golden_vectors.json (and tampered cert_sha256)
    g_path, s_path = default_golden_paths()
    with tempfile.TemporaryDirectory(prefix="vistacert_atk12_") as tmp_dir:
        tampered_g = Path(tmp_dir) / "golden_vectors.json"
        raw = bytearray(g_path.read_bytes())
        # Flip one ASCII digit/space safely in the copy (never touches real artifacts!)
        idx_flip = raw.find(b"va1a_right_basic")
        raw[idx_flip] ^= 1
        tampered_g.write_bytes(bytes(raw))
        r12 = verify_golden_4way(golden_path=tampered_g, sha_path=s_path)
        m12_blk, m12_err = _mcp_call(
            "vista_verify_golden_4way",
            {"golden_path": str(tampered_g), "sha_path": str(s_path)},
        )
    # Also verify MCP rejects tampered cert_sha256 on an index cert
    tampered_idx_dict = copy.deepcopy(rpf_index_cert_to_dict(base_idx))
    tampered_idx_dict["cert_sha256"] = "0" * 64
    m12b_blk, _ = _mcp_call("vista_verify_index", {"index_cert": tampered_idx_dict})
    _record(
        "ATK-12",
        "Tampered bit in golden_vectors.json / cert SHA-256",
        "Canonical SHA-256 + 4-way verifier",
        r12.ok,
        "; ".join(r12.errors),
        m12_blk and m12b_blk,
        m12_err,
    )

    blocked_count = sum(1 for o in outcomes if o.passed)
    return {
        "total_attacks": len(outcomes),
        "blocked_both_layers": blocked_count,
        "all_blocked": blocked_count == len(outcomes),
        "attacks": [asdict(o) for o in outcomes],
    }
