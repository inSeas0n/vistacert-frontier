"""Fixed-capacity Random Projection Forest (RPF) + Folded-PCA Synthesizer & Multiset Prover."""

from __future__ import annotations

import random
from typing import Any

from vistacert.ir import (
    KOALABEAR_P,
    BucketSlot,
    Hyperplane,
    RPFBucket,
    RPFIndexCert,
    RPFTreeCert,
    VectorRecord,
    VerificationReport,
    derive_fiat_shamir_alpha,
    dot_int,
    koalabear_grand_product_py,
    mat_transpose_vec_mul_int,
    mat_vec_mul_int,
    sha256_canonical_hex,
)
from vistacert.native_bridge import NativeCore, get_native_core


def _deterministic_hyperplane(
    rng: random.Random,
    records: list[VectorRecord],
    dim: int,
    pca_matrix: tuple[tuple[int, ...], ...] | None,
) -> Hyperplane:
    if pca_matrix is not None:
        k_pca = len(pca_matrix)
        u = tuple(rng.choice([-3, -2, -1, 1, 2, 3]) for _ in range(k_pca))
        folded = mat_transpose_vec_mul_int(pca_matrix, u, dim)
        dots = sorted(dot_int(folded, r.vector) for r in records)
        tau = dots[len(dots) // 2] if dots else 0
        return Hyperplane(normal=folded, tau=tau, pca_normal=u)

    normal = tuple(rng.choice([-3, -2, -1, 0, 1, 2, 3]) for _ in range(dim))
    if all(v == 0 for v in normal) and dim > 0:
        normal = (1,) + normal[1:]
    dots = sorted(dot_int(normal, r.vector) for r in records)
    tau = dots[len(dots) // 2] if dots else 0
    return Hyperplane(normal=normal, tau=tau, pca_normal=None)


def build_rpf_index_cert(
    records: list[VectorRecord],
    *,
    num_trees: int = 2,
    depth: int = 3,
    bucket_capacity: int | None = None,
    pca_matrix: list[list[int]] | tuple[tuple[int, ...], ...] | None = None,
    seed: int = 20261216,
) -> RPFIndexCert:
    """Synthesize a fixed-capacity RPF index with KoalaBear multiset conservation proof."""
    if not records:
        raise ValueError("Cannot build RPF index on empty record list")
    if num_trees <= 0 or depth < 0:
        raise ValueError("num_trees must be >= 1 and depth >= 0")

    dim = len(records[0].vector)
    seen_ids: set[int] = set()
    for r in records:
        if len(r.vector) != dim:
            raise ValueError(f"Record {r.record_id} dimension {len(r.vector)} != {dim}")
        if r.record_id in seen_ids:
            raise ValueError(f"Duplicate record_id {r.record_id}")
        seen_ids.add(r.record_id)

    pca_tuple: tuple[tuple[int, ...], ...] | None = None
    if pca_matrix is not None:
        pca_tuple = tuple(tuple(int(v) for v in row) for row in pca_matrix)
        for row in pca_tuple:
            if len(row) != dim:
                raise ValueError(f"PCA row length {len(row)} != vector dim {dim}")

    raw_hashes = tuple(r.fp_hash() for r in records)
    raw_root = sha256_canonical_hex({"raw_hashes": list(raw_hashes), "n": len(records)})
    records_by_id = {r.record_id: r for r in records}
    n_buckets = 1 << depth

    trees: list[RPFTreeCert] = []
    rng = random.Random(seed)

    for t in range(num_trees):
        # Level-synchronous oblivious RPF hyperplanes (1 hyperplane per depth level)
        # so every bucket path_bits[l] cleanly binds to hyperplanes[l].
        hyperplanes: list[Hyperplane] = []
        for _ in range(depth):
            hyperplanes.append(_deterministic_hyperplane(rng, records, dim, pca_tuple))

        bucket_members: list[list[VectorRecord]] = [[] for _ in range(n_buckets)]
        for r in records:
            b_idx = 0
            for lvl in range(depth):
                hp = hyperplanes[lvl]
                bit = 1 if dot_int(hp.normal, r.vector) >= hp.tau else 0
                b_idx = (b_idx << 1) | bit
            bucket_members[b_idx].append(r)

        max_occ = max((len(m) for m in bucket_members), default=0)
        cap = max(max_occ, bucket_capacity if bucket_capacity is not None else max_occ)
        if bucket_capacity is not None and bucket_capacity < max_occ:
            raise ValueError(
                f"Specified bucket_capacity={bucket_capacity} < max bucket occupancy={max_occ}"
            )

        buckets: list[RPFBucket] = []
        for b_idx in range(n_buckets):
            bits = tuple(bool((b_idx >> (depth - 1 - lvl)) & 1) for lvl in range(depth))
            slots: list[BucketSlot] = []
            for r in bucket_members[b_idx]:
                slots.append(
                    BucketSlot(
                        active=True,
                        record_id=r.record_id,
                        record_hash=r.fp_hash(),
                        pad_factor=1,
                    )
                )
            for pad_i in range(cap - len(bucket_members[b_idx])):
                slots.append(
                    BucketSlot(
                        active=False,
                        record_id=None,
                        record_hash=(pad_i * 7919 + b_idx * 101) % KOALABEAR_P,
                        pad_factor=1,
                    )
                )
            b_root = sha256_canonical_hex(
                {
                    "tree_id": t,
                    "bucket_id": b_idx,
                    "path_bits": list(bits),
                    "slots": [s.to_dict() for s in slots],
                }
            )
            buckets.append(
                RPFBucket(
                    bucket_id=b_idx,
                    path_bits=bits,
                    slots=tuple(slots),
                    bucket_root=b_root,
                )
            )

        alpha = derive_fiat_shamir_alpha(raw_root, [b.bucket_root for b in buckets])
        raw_prod = koalabear_grand_product_py(alpha, raw_hashes)

        flat_h: list[int] = []
        flat_act: list[bool] = []
        for b in buckets:
            for s in b.slots:
                flat_h.append(s.record_hash)
                flat_act.append(s.active)
        idx_prod = koalabear_grand_product_py(alpha, flat_h, flat_act)

        tree_placeholder = RPFTreeCert(
            tree_id=t,
            depth=depth,
            bucket_capacity=cap,
            dim=dim,
            pca_matrix=pca_tuple,
            hyperplanes=tuple(hyperplanes),
            buckets=tuple(buckets),
            raw_root=raw_root,
            alpha=alpha,
            raw_grand_product=raw_prod,
            index_grand_product=idx_prod,
            cert_sha256="",
        )
        t_sha = sha256_canonical_hex(tree_placeholder.digest_payload())
        trees.append(
            RPFTreeCert(
                tree_id=t,
                depth=depth,
                bucket_capacity=cap,
                dim=dim,
                pca_matrix=pca_tuple,
                hyperplanes=tuple(hyperplanes),
                buckets=tuple(buckets),
                raw_root=raw_root,
                alpha=alpha,
                raw_grand_product=raw_prod,
                index_grand_product=idx_prod,
                cert_sha256=t_sha,
            )
        )

    idx_placeholder = RPFIndexCert(
        dim=dim,
        n_records=len(records),
        raw_hashes=raw_hashes,
        raw_root=raw_root,
        trees=tuple(trees),
        records_by_id=records_by_id,
        cert_sha256="",
    )
    idx_sha = sha256_canonical_hex(idx_placeholder.digest_payload())
    return RPFIndexCert(
        dim=dim,
        n_records=len(records),
        raw_hashes=raw_hashes,
        raw_root=raw_root,
        trees=tuple(trees),
        records_by_id=records_by_id,
        cert_sha256=idx_sha,
    )


def verify_rpf_index_cert(
    cert: RPFIndexCert,
    *,
    use_native: bool = True,
    native: NativeCore | None = None,
) -> VerificationReport:
    """Fail-closed verifier for VA1a splits, VA1b PCA, VA2 KoalaBear multiset, & SHA-256."""
    errors: list[str] = []
    checks: dict[str, bool] = {
        "index_digest": True,
        "raw_root": True,
        "tree_digests": True,
        "bucket_roots": True,
        "fixed_capacity_and_pad1": True,
        "va1a_hyperplane_splits": True,
        "va1b_folded_pca_adjoint": True,
        "va2_multiset_conservation": True,
        "native_avx512_parity": True,
    }

    core: NativeCore | None = None
    if use_native:
        core = native if native is not None else get_native_core()

    # 1. Verify raw_root and index cert digest
    expected_raw_root = sha256_canonical_hex(
        {"raw_hashes": list(cert.raw_hashes), "n": cert.n_records}
    )
    if cert.raw_root != expected_raw_root or len(cert.raw_hashes) != cert.n_records:
        checks["raw_root"] = False
        errors.append("raw_root or raw_hashes count mismatch")

    expected_idx_sha = sha256_canonical_hex(cert.digest_payload())
    if cert.cert_sha256 != expected_idx_sha:
        checks["index_digest"] = False
        errors.append("RPFIndexCert cert_sha256 mismatch (ATK-12)")

    total_split_checks = 0
    total_active_slots = 0

    for tree in cert.trees:
        if tree.raw_root != cert.raw_root:
            checks["raw_root"] = False
            errors.append(f"Tree {tree.tree_id}: raw_root mismatch")

        expected_tree_sha = sha256_canonical_hex(tree.digest_payload())
        if tree.cert_sha256 != expected_tree_sha:
            checks["tree_digests"] = False
            errors.append(f"Tree {tree.tree_id}: cert_sha256 mismatch (ATK-12)")

        if len(tree.hyperplanes) != tree.depth:
            checks["va1a_hyperplane_splits"] = False
            errors.append(f"Tree {tree.tree_id}: hyperplane count != depth")
            continue

        if len(tree.buckets) != (1 << tree.depth):
            checks["fixed_capacity_and_pad1"] = False
            errors.append(f"Tree {tree.tree_id}: bucket count != 2^depth")
            continue

        # Check folded-PCA normal construction (VA1b)
        if tree.pca_matrix is not None:
            for lvl, hp in enumerate(tree.hyperplanes):
                if hp.pca_normal is None:
                    checks["va1b_folded_pca_adjoint"] = False
                    errors.append(f"Tree {tree.tree_id} lvl {lvl}: missing pca_normal")
                    continue
                expected_folded = mat_transpose_vec_mul_int(
                    tree.pca_matrix, hp.pca_normal, tree.dim
                )
                if hp.normal != expected_folded:
                    checks["va1b_folded_pca_adjoint"] = False
                    errors.append(f"Tree {tree.tree_id} lvl {lvl}: folded normal != P^T u (ATK-05)")

        flat_hashes: list[int] = []
        flat_active: list[bool] = []
        flat_pad_factors: list[int] = []

        # Collect per-level split checks for vectorized AVX-512 verification
        level_vectors: list[list[tuple[int, ...]]] = [[] for _ in range(tree.depth)]
        level_expected: list[list[bool]] = [[] for _ in range(tree.depth)]

        for b in tree.buckets:
            exp_b_root = sha256_canonical_hex(
                {
                    "tree_id": tree.tree_id,
                    "bucket_id": b.bucket_id,
                    "path_bits": list(b.path_bits),
                    "slots": [s.to_dict() for s in b.slots],
                }
            )
            if b.bucket_root != exp_b_root:
                checks["bucket_roots"] = False
                errors.append(f"Tree {tree.tree_id} bucket {b.bucket_id}: bucket_root mismatch")

            if len(b.slots) != tree.bucket_capacity:
                checks["fixed_capacity_and_pad1"] = False
                errors.append(
                    f"Tree {tree.tree_id} bucket {b.bucket_id}: slot count != bucket_capacity"
                )
            if len(b.path_bits) != tree.depth:
                checks["va1a_hyperplane_splits"] = False
                errors.append(f"Tree {tree.tree_id} bucket {b.bucket_id}: path_bits len != depth")
                continue

            for s in b.slots:
                flat_hashes.append(s.record_hash)
                flat_active.append(s.active)
                flat_pad_factors.append(s.pad_factor)
                if not s.active:
                    if s.pad_factor != 1:
                        checks["fixed_capacity_and_pad1"] = False
                        errors.append(
                            f"Tree {tree.tree_id} bucket {b.bucket_id}: "
                            f"non-unit pad_factor={s.pad_factor} (ATK-03)"
                        )
                    continue

                total_active_slots += 1
                if s.record_id is None or s.record_id not in cert.records_by_id:
                    checks["va2_multiset_conservation"] = False
                    errors.append(
                        f"Tree {tree.tree_id} bucket {b.bucket_id}: unknown record_id {s.record_id}"
                    )
                    continue

                rec = cert.records_by_id[s.record_id]
                if rec.fp_hash() != s.record_hash:
                    checks["va2_multiset_conservation"] = False
                    errors.append(
                        f"Tree {tree.tree_id} bucket {b.bucket_id}: "
                        f"record {s.record_id} hash mismatch"
                    )

                for lvl in range(tree.depth):
                    hp = tree.hyperplanes[lvl]
                    dot_v = dot_int(hp.normal, rec.vector)
                    goes_right = dot_v >= hp.tau
                    if goes_right != b.path_bits[lvl]:
                        checks["va1a_hyperplane_splits"] = False
                        errors.append(
                            f"Tree {tree.tree_id} bucket {b.bucket_id} "
                            f"rec {s.record_id} lvl {lvl}: "
                            "hyperplane split violation (ATK-04)"
                        )
                    if tree.pca_matrix is not None and hp.pca_normal is not None:
                        proj_x = mat_vec_mul_int(tree.pca_matrix, rec.vector)
                        pca_dot = dot_int(hp.pca_normal, proj_x)
                        if pca_dot != dot_v:
                            checks["va1b_folded_pca_adjoint"] = False
                            errors.append(
                                f"Tree {tree.tree_id} rec {s.record_id} lvl {lvl}: "
                                f"PCA adjoint mismatch (ATK-05)"
                            )
                    level_vectors[lvl].append(rec.vector)
                    level_expected[lvl].append(b.path_bits[lvl])
                    total_split_checks += 1

        # Verify Fiat-Shamir alpha & KoalaBear grand-product conservation (VA2)
        exp_alpha = derive_fiat_shamir_alpha(tree.raw_root, [b.bucket_root for b in tree.buckets])
        if tree.alpha != exp_alpha:
            checks["va2_multiset_conservation"] = False
            errors.append(f"Tree {tree.tree_id}: Fiat-Shamir alpha mismatch")

        raw_prod_py = koalabear_grand_product_py(tree.alpha, cert.raw_hashes)
        idx_prod_py = koalabear_grand_product_py(
            tree.alpha, flat_hashes, flat_active, flat_pad_factors
        )
        if raw_prod_py != tree.raw_grand_product or idx_prod_py != tree.index_grand_product:
            checks["va2_multiset_conservation"] = False
            errors.append(f"Tree {tree.tree_id}: declared grand product mismatch")
        if raw_prod_py != idx_prod_py:
            checks["va2_multiset_conservation"] = False
            errors.append(
                f"Tree {tree.tree_id}: KoalaBear grand product mismatch "
                f"raw={raw_prod_py} != idx={idx_prod_py} (ATK-01/02/03)"
            )

        # Native AVX-512F cross-verification
        if core is not None:
            raw_prod_c = core.koalabear_grand_product(tree.alpha, cert.raw_hashes)
            idx_prod_c = core.koalabear_grand_product(tree.alpha, flat_hashes, flat_active)
            if raw_prod_c != raw_prod_py:
                checks["native_avx512_parity"] = False
                errors.append(f"Tree {tree.tree_id}: native raw product parity mismatch")
            if all(pf == 1 for pf in flat_pad_factors) and idx_prod_c != idx_prod_py:
                checks["native_avx512_parity"] = False
                errors.append(f"Tree {tree.tree_id}: native index product parity mismatch")

            for lvl in range(tree.depth):
                vecs = level_vectors[lvl]
                if not vecs:
                    continue
                hp = tree.hyperplanes[lvl]
                ok_c, _, fails_c = core.rpf_verify_buckets(
                    vecs,
                    [hp.normal] * len(vecs),
                    [hp.tau] * len(vecs),
                    level_expected[lvl],
                )
                if not ok_c or fails_c != 0:
                    checks["va1a_hyperplane_splits"] = False
                    errors.append(
                        f"Tree {tree.tree_id} lvl {lvl}: "
                        f"native AVX-512 split check failed ({fails_c})"
                    )

    ok = all(checks.values()) and not errors
    details: dict[str, Any] = {
        "num_trees": len(cert.trees),
        "n_records": cert.n_records,
        "total_split_checks": total_split_checks,
        "total_active_slots": total_active_slots,
        "native_verified": core is not None,
    }
    return VerificationReport(ok=ok, checks=checks, errors=tuple(errors), details=details)
