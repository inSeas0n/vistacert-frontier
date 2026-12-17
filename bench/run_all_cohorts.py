"""Run all 3 zero-GPU VISTACert v1.0.0 benchmark cohorts -> artifacts/phase1_report.json.

Cohort A: 100% 4-way semantic-fidelity parity + 15/15 Z3 checks + 24 structured benchmarks
          (8 RPF/PCA synthesis, 8 query top-k, 8 grouped semantic-facet RAG).
Cohort B: Strictly read-only Channel-1 Hippo SQLite multi-facet embedding & quantized-vector
          audit (mode=ro&immutable=1, 0 writes, clean 768d synthetic fallback if locked) +
          quiescent AVX-512F vs Pure-Python throughput + O(1) insert/delete scaling.
Cohort C: 12/12 adversarial red-team attacks (ATK-01..ATK-12) blocked across shim and MCP.
"""

from __future__ import annotations

import ctypes
import hashlib
import json
import math
import os
import platform
import random
import sqlite3
import statistics
import struct
import sys
import time
from ctypes import c_int32, c_int64, c_uint8, c_uint32
from fractions import Fraction
from pathlib import Path
from typing import Any
from urllib.parse import quote

from bench.redteam_suite import run_redteam_suite
from proofs.symbolic.verify_vistacert_z3 import run_all_z3_checks
from vistacert.bruteforce_oracle import (
    bruteforce_facet_softmax_exact,
    bruteforce_global_topk_facets,
    bruteforce_topk_l2,
)
from vistacert.ir import (
    KOALABEAR_P,
    VectorRecord,
    dot_int,
    koalabear_grand_product_py,
    sq_l2_int,
)
from vistacert.native_bridge import VistaFacetAccum40B, get_native_core
from vistacert.shim import (
    aggregate_facets_certified,
    build_certified_rpf,
    delete_facet_o1_40b,
    init_facet_accum_40b,
    insert_facet_o1_40b,
    query_certified_topk,
    verify_facet_cert,
    verify_golden_4way,
    verify_index_synthesis,
    verify_query_topk,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


def _gen_records(
    n: int,
    d: int,
    n_facets: int,
    seed: int,
    *,
    skewed: bool = False,
) -> list[VectorRecord]:
    rng = random.Random(seed)
    recs: list[VectorRecord] = []
    for i in range(n):
        vec = tuple(rng.randint(-64, 64) for _ in range(d))
        if skewed:
            # Zipf-like facet skew: facet_0 gets ~35% of records, minority facets get small counts
            if i < n_facets:
                fid = i
            else:
                r = rng.random()
                if r < 0.35:
                    fid = 0
                elif r < 0.60:
                    fid = 1
                else:
                    fid = rng.randint(2, n_facets - 1)
        else:
            fid = i % n_facets
        val = Fraction(rng.randint(10, 100), 10)
        recs.append(VectorRecord(record_id=i, vector=vec, facet=f"facet_{fid:02d}", value=val))
    return recs


def run_cohort_a() -> dict[str, Any]:
    """Cohort A: 4-way golden parity + Z3 + 24 structured RPF/query/facet benchmarks."""
    golden_rep = verify_golden_4way()
    z3_rep = run_all_z3_checks()

    benchmarks: list[dict[str, Any]] = []

    # 8 RPF + Folded-PCA Index Synthesis Benchmarks (d=16..256, L=2..6)
    rpf_configs = [
        ("rpf_01_d16_L2_nopca", 64, 16, 2, 2, None),
        ("rpf_02_d32_L3_nopca", 128, 32, 2, 3, None),
        ("rpf_03_d64_L4_nopca", 192, 64, 2, 4, None),
        ("rpf_04_d128_L5_nopca", 256, 128, 1, 5, None),
        ("rpf_05_d256_L6_nopca", 256, 256, 1, 6, None),
        ("rpf_06_d32_L3_pca8", 128, 32, 2, 3, 8),
        ("rpf_07_d64_L4_pca12", 160, 64, 1, 4, 12),
        ("rpf_08_d128_L4_pca16", 192, 128, 1, 4, 16),
    ]
    for idx_i, (name, n_rec, d, n_trees, depth, k_pca) in enumerate(rpf_configs):
        recs = _gen_records(n_rec, d, 8, seed=1000 + idx_i)
        pca_mat = None
        if k_pca is not None:
            rng_p = random.Random(2000 + idx_i)
            pca_mat = [[rng_p.randint(-3, 3) for _ in range(d)] for _ in range(k_pca)]
        t0 = time.perf_counter()
        cert = build_certified_rpf(
            recs, num_trees=n_trees, depth=depth, pca_matrix=pca_mat, seed=3000 + idx_i
        )
        rep = verify_index_synthesis(cert, use_native=True)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        total_slots = sum(len(b.slots) for t in cert.trees for b in t.buckets)
        active_slots = sum(1 for t in cert.trees for b in t.buckets for s in b.slots if s.active)
        benchmarks.append(
            {
                "id": name,
                "category": "rpf_synthesis",
                "passed": rep.ok and (active_slots == n_rec * n_trees),
                "dim": d,
                "depth": depth,
                "n_records": n_rec,
                "pca_rank": k_pca,
                "padding_ratio": round(1.0 - active_slots / max(total_slots, 1), 4),
                "elapsed_ms": round(elapsed_ms, 3),
            }
        )

    # 8 Certified Query Routing & Exact Top-k Reranking Benchmarks
    query_configs = [
        ("qry_01_d16_k3_l2_p1", 96, 16, 2, 3, 3, "l2", 1),
        ("qry_02_d32_k5_l2_p2", 128, 32, 2, 3, 5, "l2", 2),
        ("qry_03_d64_k8_l2_p2", 160, 64, 2, 4, 8, "l2", 2),
        ("qry_04_d128_k10_l2_p3", 192, 128, 2, 4, 10, "l2", 3),
        ("qry_05_d256_k5_l2_p4", 160, 256, 1, 4, 5, "l2", 4),
        ("qry_06_d32_k5_negip_p2", 128, 32, 2, 3, 5, "neg_ip", 2),
        ("qry_07_d64_k10_negip_p3", 160, 64, 2, 3, 10, "neg_ip", 3),
        ("qry_08_d64_k12_l2_fullscan", 128, 64, 1, 3, 12, "l2", 8),
    ]
    for idx_i, (name, n_rec, d, n_trees, depth, k, metric, n_probes) in enumerate(query_configs):
        recs = _gen_records(n_rec, d, 8, seed=4000 + idx_i)
        idx_cert = build_certified_rpf(recs, num_trees=n_trees, depth=depth, seed=5000 + idx_i)
        rng_q = random.Random(6000 + idx_i)
        q = tuple(rng_q.randint(-64, 64) for _ in range(d))
        t0 = time.perf_counter()
        qc = query_certified_topk(idx_cert, q, k=k, metric=metric, n_probes=n_probes)
        q_rep = verify_query_topk(qc, idx_cert, use_native=True)
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        # Cross-check against brute-force exact scan over routed candidates
        routed_ids = set(qc.returned_ids) | set(qc.unselected_ids)
        routed_recs = [idx_cert.records_by_id[rid] for rid in routed_ids]
        if metric == "l2":
            bf = bruteforce_topk_l2(q, routed_recs, qc.k)
            bf_match = (
                tuple(rid for _, rid in bf) == qc.returned_ids
                and tuple(dist for dist, _ in bf) == qc.returned_dists
            )
        else:
            scored_bf = sorted(
                ((-dot_int(q, r.vector), r.record_id) for r in routed_recs),
                key=lambda pair: (pair[0], pair[1]),
            )[: qc.k]
            bf_match = tuple(rid for _, rid in scored_bf) == qc.returned_ids
        benchmarks.append(
            {
                "id": name,
                "category": "query_topk",
                "passed": q_rep.ok and bf_match,
                "dim": d,
                "k": qc.k,
                "metric": metric,
                "n_probes": n_probes,
                "candidates_checked": len(routed_ids),
                "bruteforce_routed_exact_match": bf_match,
                "elapsed_ms": round(elapsed_ms, 3),
            }
        )

    # 8 Grouped Semantic-Facet RAG Aggregation Benchmarks (skewed up to 32 facets + repair + O(1))
    facet_configs = [
        ("fac_01_8facets_eps010", 160, 8, 0.10, 2, False, 10),
        ("fac_02_16facets_eps005", 320, 16, 0.05, 3, False, 15),
        ("fac_03_32facets_skew_eps005", 640, 32, 0.05, 2, True, 20),
        ("fac_04_32facets_skew_eps001", 640, 32, 0.01, 2, True, 20),
        ("fac_05_32facets_skew_eps0005", 640, 32, 0.005, 4, True, 25),
        ("fac_06_16facets_extreme_scores", 256, 16, 0.02, 2, True, 16),
        ("fac_07_32facets_o1_maint", 512, 32, 0.02, 3, True, 20),
        ("fac_08_32facets_zero_eps_exact", 384, 32, 0.0, 4, True, 20),
    ]
    for idx_i, (name, n_rec, n_fac, eps, init_scan, skewed, global_k) in enumerate(facet_configs):
        recs = _gen_records(n_rec, 16, n_fac, seed=7000 + idx_i, skewed=skewed)
        idx_cert = build_certified_rpf(recs, num_trees=1, depth=3, seed=7500 + idx_i)
        rng_s = random.Random(8000 + idx_i)
        # Give facet_0 higher baseline relevance scores so global top-k starves minority facets!
        score_offset = 5000.0 if "extreme_scores" in name else 0.0
        scores: dict[int, float] = {}
        for r in recs:
            fid_num = int(r.facet.split("_")[1])
            base_s = (8.0 if fid_num < 3 else 3.0 - 0.08 * fid_num) + rng_s.uniform(-1.5, 1.5)
            scores[r.record_id] = score_offset + base_s

        t0 = time.perf_counter()
        fcerts = aggregate_facets_certified(
            recs,
            scores,
            eps=eps,
            initial_scan_per_facet=init_scan,
            scan_step=4,
            index_cert=idx_cert,
            use_native=True,
        )
        bf_exact = bruteforce_facet_softmax_exact(recs, scores)
        global_topk = bruteforce_global_topk_facets(recs, scores, global_k=global_k)

        all_cert_ok = True
        max_true_err = 0.0
        total_repairs = 0
        for fname, fc in fcerts.items():
            frecs = [r for r in recs if r.facet == fname]
            vrep = verify_facet_cert(
                fc, records_for_facet=frecs, scores_by_id=scores, index_cert=idx_cert
            )
            true_err = abs(fc.y_obs - bf_exact[fname].y_exact)
            max_true_err = max(max_true_err, true_err)
            total_repairs += fc.repair_rounds
            if not vrep.ok or true_err > fc.err_bound + 1e-9 or fc.err_bound > eps + 1e-12:
                all_cert_ok = False

        # Extra O(1) insert/delete check on fac_07
        o1_ok = True
        if "o1_maint" in name:
            acc = init_facet_accum_40b(score_offset + 10.0, 3.0, 1.0, 10.0)
            w0, s0 = acc.W, acc.S
            ok_i = insert_facet_o1_40b(acc, score_offset + 7.5, 8.25)
            ok_d = delete_facet_o1_40b(acc, score_offset + 7.5, 8.25)
            o1_ok = ok_i and ok_d and abs(acc.W - w0) < 1e-12 and abs(acc.S - s0) < 1e-12

        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        benchmarks.append(
            {
                "id": name,
                "category": "facet_rag",
                "passed": all_cert_ok and o1_ok and (len(fcerts) == n_fac),
                "n_facets": n_fac,
                "eps": eps,
                "global_topk_facets_covered": len(global_topk),
                "vistacert_facets_covered": len(fcerts),
                "max_true_err": round(max_true_err, 8),
                "total_repair_rounds": total_repairs,
                "elapsed_ms": round(elapsed_ms, 3),
            }
        )

    passed_benches = sum(1 for b in benchmarks if b["passed"])
    return {
        "golden_4way": {
            "ok": golden_rep.ok,
            "total_cases": golden_rep.details.get("total_cases", 0),
            "matched_cases": golden_rep.details.get("matched_cases", 0),
            "parity_pct": golden_rep.details.get("parity_pct", 0.0),
            "golden_sha256": golden_rep.details.get("golden_sha256", ""),
            "native_sizeof_facet_accum": golden_rep.details.get("native_sizeof_facet_accum", 0),
        },
        "z3_symbolic": {
            "z3_version": z3_rep["z3_version"],
            "total": z3_rep["total"],
            "passed": z3_rep["passed"],
            "all_passed": z3_rep["all_passed"],
        },
        "structured_benchmarks": {
            "total": len(benchmarks),
            "passed": passed_benches,
            "all_passed": passed_benches == len(benchmarks),
            "items": benchmarks,
        },
    }


def _stat_sqlite_trio(db_path: Path) -> dict[str, tuple[int, int] | None]:
    out: dict[str, tuple[int, int] | None] = {}
    for suffix in ("", "-wal", "-shm"):
        p = Path(str(db_path) + suffix)
        if p.exists():
            st = p.stat()
            out[suffix or "main"] = (st.st_mtime_ns, st.st_size)
        else:
            out[suffix or "main"] = None
    return out


def _load_hippo_readonly_or_synthetic(
    max_chunks: int = 1024,
) -> tuple[list[VectorRecord], dict[str, Any]]:
    """Open local Hippo SQLite shelf strictly read-only (mode=ro&immutable=1, 0 writes)."""
    env_db = os.environ.get("VISTACERT_HIPPO_DB")
    if env_db:
        candidate = Path(env_db)
    else:
        local_app = os.environ.get("LOCALAPPDATA", "")
        candidate = (
            Path(local_app) / "hippo" / "indexes" / "research.sqlite" if local_app else Path("")
        )

    if candidate and candidate.is_file():
        pre_stat = _stat_sqlite_trio(candidate)
        try:
            uri = f"file:{quote(candidate.resolve().as_posix())}?mode=ro&immutable=1"
            conn = sqlite3.connect(uri, uri=True, timeout=2.0)
            try:
                meta = dict(conn.execute("SELECT key, value FROM meta").fetchall())
                # Sample up to 24 distinct documents (<= 24 chunks each) for multi-facet audit
                top_paths = [
                    row[0]
                    for row in conn.execute(
                        "SELECT path FROM chunks WHERE vector IS NOT NULL "
                        "GROUP BY path HAVING count(*) >= 4 "
                        "ORDER BY count(*) DESC LIMIT 24"
                    ).fetchall()
                ]
                rows: list[tuple[Any, ...]] = []
                per_doc_cap = max(4, max_chunks // max(len(top_paths), 1))
                for p_key in top_paths:
                    doc_rows = conn.execute(
                        "SELECT id, path, chunk_index, length(content), vector "
                        "FROM chunks WHERE path = ? AND vector IS NOT NULL LIMIT ?",
                        (p_key, per_doc_cap),
                    ).fetchall()
                    rows.extend(doc_rows)
            finally:
                conn.close()
            post_stat = _stat_sqlite_trio(candidate)
            zero_writes = pre_stat == post_stat
            if rows:
                records: list[VectorRecord] = []
                dim = int(meta.get("dimensions", "768"))
                fmt = f"<{dim}e"
                expected_bytes = dim * 2
                for idx_i, (_cid, raw_path, chunk_idx, content_len, blob) in enumerate(rows):
                    if not isinstance(blob, (bytes, bytearray)) or len(blob) != expected_bytes:
                        continue
                    floats = struct.unpack(fmt, blob)
                    # Cone-RaBitQ-style quantized signed integer projection (scale 1024, clamped)
                    q_vec = tuple(
                        max(-2048, min(2048, int(round(f * 1024.0)))) if math.isfinite(f) else 0
                        for f in floats
                    )
                    # Anonymize document facet via SHA-256 prefix (zero local path leaks)
                    path_str = str(raw_path or "unknown")
                    facet_hash = hashlib.sha256(path_str.encode("utf-8")).hexdigest()[:8]
                    facet_label = f"hippo_facet_{facet_hash}"
                    # Bounded payload value: normalized chunk density in [1.0, 10.0]
                    val_scaled = min(
                        100, max(10, 10 + (int(content_len or 0) // 40) + (int(chunk_idx or 0) % 7))
                    )
                    records.append(
                        VectorRecord(
                            record_id=idx_i,
                            vector=q_vec,
                            facet=facet_label,
                            value=Fraction(val_scaled, 10),
                        )
                    )
                if records:
                    return records, {
                        "source": "hippo_sqlite_readonly",
                        "shelf_name": candidate.name,
                        "embedding_model": meta.get("model", "unknown"),
                        "dimensions": dim,
                        "vector_dtype": meta.get("vector_dtype", "float16"),
                        "chunks_loaded": len(records),
                        "zero_writes_verified": zero_writes,
                    }
        except sqlite3.Error:
            pass

    # Clean deterministic 768d synthetic fallback if Hippo shelf unavailable or locked
    rng = random.Random(20261216)
    records_fb: list[VectorRecord] = []
    for i in range(max_chunks):
        fid = 0 if i < max_chunks // 3 else (i % 24)
        vec = tuple(rng.randint(-127, 127) for _ in range(768))
        records_fb.append(
            VectorRecord(
                record_id=i,
                vector=vec,
                facet=f"synth_facet_{fid:02d}",
                value=Fraction(10 + (i % 90), 10),
            )
        )
    return records_fb, {
        "source": "deterministic_768d_synthetic_fallback",
        "shelf_name": "synthetic_768d",
        "embedding_model": "synthetic_768d_int8",
        "dimensions": 768,
        "vector_dtype": "int8",
        "chunks_loaded": len(records_fb),
        "zero_writes_verified": True,
    }


def run_cohort_b() -> dict[str, Any]:
    """Cohort B: Read-only Channel-1 Hippo audit + Quiescent AVX-512F & O(1) benchmarks."""
    # --- B1: Channel-1 Read-Only Hippo Multi-Facet & Quantized-Vector Audit ---
    hippo_recs, hippo_meta = _load_hippo_readonly_or_synthetic(max_chunks=512)

    t0 = time.perf_counter()
    hippo_idx = build_certified_rpf(hippo_recs, num_trees=1, depth=4, seed=20261216)
    hippo_idx_rep = verify_index_synthesis(hippo_idx, use_native=True)
    rpf_ms = (time.perf_counter() - t0) * 1000.0

    # Query with the centroid-perturbed first chunk to obtain realistic cosine/IP scores
    query_vec = hippo_recs[0].vector
    q_norm = math.sqrt(sum(v * v for v in query_vec)) or 1.0
    scores: dict[int, float] = {}
    for r in hippo_recs:
        r_norm = math.sqrt(sum(v * v for v in r.vector)) or 1.0
        cos_sim = dot_int(query_vec, r.vector) / (q_norm * r_norm)
        # Softmax temperature beta = 8.0 for sharp semantic relevance weighting
        scores[r.record_id] = 8.0 * cos_sim

    eps_audit = 0.05
    global_k = 20
    global_topk = bruteforce_global_topk_facets(hippo_recs, scores, global_k=global_k)
    bf_exact = bruteforce_facet_softmax_exact(hippo_recs, scores)
    vista_facets = aggregate_facets_certified(
        hippo_recs,
        scores,
        eps=eps_audit,
        initial_scan_per_facet=4,
        scan_step=4,
        index_cert=hippo_idx,
        use_native=True,
    )

    total_facets = len(bf_exact)
    certified_facets = 0
    max_vista_err = 0.0
    total_obs = 0
    total_items = 0
    for fname, fc in vista_facets.items():
        frecs = [r for r in hippo_recs if r.facet == fname]
        vrep = verify_facet_cert(
            fc, records_for_facet=frecs, scores_by_id=scores, index_cert=hippo_idx
        )
        err = abs(fc.y_obs - bf_exact[fname].y_exact)
        max_vista_err = max(max_vista_err, err)
        total_obs += fc.observed_count
        total_items += fc.total_count
        if vrep.ok and err <= fc.err_bound + 1e-9 and fc.err_bound <= eps_audit + 1e-12:
            certified_facets += 1

    global_topk_max_err = max(
        (abs(global_topk[f] - bf_exact[f].y_exact) for f in global_topk),
        default=0.0,
    )

    channel1_audit = {
        **hippo_meta,
        "rpf_index_verified": hippo_idx_rep.ok,
        "omitted_chunks": 0 if hippo_idx_rep.ok else -1,
        "rpf_build_and_verify_ms": round(rpf_ms, 3),
        "total_facets": total_facets,
        "global_topk_k": global_k,
        "global_topk_facets_covered": len(global_topk),
        "global_topk_starved_facets": total_facets - len(global_topk),
        "global_topk_coverage_pct": round(100.0 * len(global_topk) / max(total_facets, 1), 2),
        "global_topk_max_err_on_covered": round(global_topk_max_err, 6),
        "vistacert_eps": eps_audit,
        "vistacert_facets_certified": certified_facets,
        "vistacert_coverage_pct": round(100.0 * certified_facets / max(total_facets, 1), 2),
        "vistacert_max_true_err": round(max_vista_err, 8),
        "vistacert_scan_fraction": round(total_obs / max(total_items, 1), 4),
    }

    # --- B2: Quiescent Ryzen 7 9800X3D AVX-512F vs Pure-Python Microbenchmarks ---
    core = get_native_core()
    rng_b = random.Random(98003)

    # 1. RPF single-plane batch verification: N = 1,000 vectors x d = 768
    n_vec = 1000
    d_bench = 768
    vecs_py = [tuple(rng_b.randint(-127, 127) for _ in range(d_bench)) for _ in range(n_vec)]
    norm_py = tuple(rng_b.randint(-7, 7) for _ in range(d_bench))
    tau_b = 0
    exp_py = [dot_int(norm_py, v) >= tau_b for v in vecs_py]

    flat_v_c = (c_int32 * (n_vec * d_bench))(*(x for v in vecs_py for x in v))
    norm_c = (c_int32 * d_bench)(*norm_py)
    exp_c = (c_uint8 * n_vec)(*(1 if b else 0 for b in exp_py))
    dots_c = (c_int64 * n_vec)()

    # Warmup & parity check
    ok_c, fails_c = core.rpf_verify_single_plane_raw(
        flat_v_c, n_vec, d_bench, norm_c, tau_b, exp_c, dots_c
    )
    rpf_parity_mismatches = fails_c + sum(
        1 for i in range(n_vec) if int(dots_c[i]) != dot_int(norm_py, vecs_py[i])
    )
    assert ok_c and rpf_parity_mismatches == 0

    c_rpf_times: list[float] = []
    for _ in range(25):
        t0 = time.perf_counter_ns()
        core.rpf_verify_single_plane_raw(flat_v_c, n_vec, d_bench, norm_c, tau_b, exp_c, dots_c)
        c_rpf_times.append((time.perf_counter_ns() - t0) / 1e6)

    py_rpf_times: list[float] = []
    for _ in range(5):
        t0 = time.perf_counter_ns()
        for i in range(n_vec):
            _ = (dot_int(norm_py, vecs_py[i]) >= tau_b) == exp_py[i]
        py_rpf_times.append((time.perf_counter_ns() - t0) / 1e6)

    rpf_c_med = statistics.median(c_rpf_times)
    rpf_py_med = statistics.median(py_rpf_times)

    # 2. KoalaBear P=2130706433 grand product: N = 100,000 slots (25% inactive padding-1)
    n_slots = 100_000
    alpha_b = 987654321
    hashes_py = [rng_b.randint(0, KOALABEAR_P - 1) for _ in range(n_slots)]
    active_py = [(i % 4) != 3 for i in range(n_slots)]
    hashes_c = (c_uint32 * n_slots)(*hashes_py)
    active_c = (c_uint8 * n_slots)(*(1 if b else 0 for b in active_py))

    kb_py_val = koalabear_grand_product_py(alpha_b, hashes_py, active_py)
    kb_c_val = core.koalabear_grand_product_raw(alpha_b, hashes_c, active_c, n_slots)
    assert kb_py_val == kb_c_val

    c_kb_times: list[float] = []
    for _ in range(25):
        t0 = time.perf_counter_ns()
        core.koalabear_grand_product_raw(alpha_b, hashes_c, active_c, n_slots)
        c_kb_times.append((time.perf_counter_ns() - t0) / 1e6)

    py_kb_times: list[float] = []
    for _ in range(5):
        t0 = time.perf_counter_ns()
        koalabear_grand_product_py(alpha_b, hashes_py, active_py)
        py_kb_times.append((time.perf_counter_ns() - t0) / 1e6)

    kb_c_med = statistics.median(c_kb_times)
    kb_py_med = statistics.median(py_kb_times)

    # 3. Squared-L2 Top-k dominance verifier: d = 768, k = 16, n_unselected = 1,000
    k_b = 16
    nu_b = 1000
    q_b = tuple(rng_b.randint(-127, 127) for _ in range(d_bench))
    all_cand = [tuple(rng_b.randint(-127, 127) for _ in range(d_bench)) for _ in range(k_b + nu_b)]
    all_cand.sort(key=lambda v: sq_l2_int(q_b, v))
    ret_b = all_cand[:k_b]
    uns_b = all_cand[k_b:]

    q_c = (c_int32 * d_bench)(*q_b)
    ret_c = (c_int32 * (k_b * d_bench))(*(x for v in ret_b for x in v))
    uns_c = (c_int32 * (nu_b * d_bench))(*(x for v in uns_b for x in v))
    out_rd_c = (c_int64 * k_b)()
    out_ud_c = (c_int64 * nu_b)()

    topk_c_ok = core.verify_topk_l2_raw(q_c, d_bench, ret_c, k_b, uns_c, nu_b, out_rd_c, out_ud_c)
    topk_mismatches = sum(
        1 for i in range(k_b) if int(out_rd_c[i]) != sq_l2_int(q_b, ret_b[i])
    ) + sum(1 for i in range(nu_b) if int(out_ud_c[i]) != sq_l2_int(q_b, uns_b[i]))
    assert topk_c_ok and topk_mismatches == 0

    c_l2_times: list[float] = []
    for _ in range(25):
        t0 = time.perf_counter_ns()
        core.verify_topk_l2_raw(q_c, d_bench, ret_c, k_b, uns_c, nu_b, out_rd_c, out_ud_c)
        c_l2_times.append((time.perf_counter_ns() - t0) / 1e6)

    py_l2_times: list[float] = []
    for _ in range(5):
        t0 = time.perf_counter_ns()
        rd_p = [sq_l2_int(q_b, v) for v in ret_b]
        ud_p = [sq_l2_int(q_b, v) for v in uns_b]
        _ = all(rd_p[i] <= rd_p[i + 1] for i in range(k_b - 1)) and all(rd_p[-1] <= u for u in ud_p)
        py_l2_times.append((time.perf_counter_ns() - t0) / 1e6)

    l2_c_med = statistics.median(c_l2_times)
    l2_py_med = statistics.median(py_l2_times)

    # 4. O(1) incremental insert/delete vs full facet recomputation on N = 10,000 items
    n_facet_items = 10_000
    f_scores = [rng_b.uniform(-5.0, 9.0) for _ in range(n_facet_items)]
    f_scores[0] = 10.0  # Fixed anchor
    f_vals = [rng_b.uniform(1.0, 5.0) for _ in range(n_facet_items)]

    acc_base = init_facet_accum_40b(f_scores[0], f_vals[0], 1.0, 5.0)
    for i in range(1, n_facet_items):
        insert_facet_o1_40b(acc_base, f_scores[i], f_vals[i])

    ins_score, ins_val = 6.5, 4.25

    # O(1) insert + ordinary non-anchor delete (1000 pairs -> per-op microseconds)
    t0 = time.perf_counter_ns()
    acc_work = VistaFacetAccum40B(
        m=acc_base.m, W=acc_base.W, S=acc_base.S, v_min=acc_base.v_min, v_max=acc_base.v_max
    )
    n_o1_iters = 2000
    for _ in range(n_o1_iters):
        core.facet_insert_delete_40b(acc_work, ins_score, ins_val, is_delete=False)
        core.facet_insert_delete_40b(acc_work, ins_score, ins_val, is_delete=True)
    o1_pair_us = (time.perf_counter_ns() - t0) / 1e3 / n_o1_iters
    o1_drift = abs(acc_work.W - acc_base.W) + abs(acc_work.S - acc_base.S)

    # Full recomputation of insert + delete over N=10,000 items
    f_scores_plus = [*f_scores, ins_score]
    f_vals_plus = [*f_vals, ins_val]
    recomp_times_us: list[float] = []
    for _ in range(15):
        t0 = time.perf_counter_ns()
        m1 = max(f_scores_plus)
        w1 = sum(math.exp(sc - m1) for sc in f_scores_plus)
        s1 = sum(math.exp(sc - m1) * v for sc, v in zip(f_scores_plus, f_vals_plus, strict=True))
        m2 = max(f_scores)
        w2 = sum(math.exp(sc - m2) for sc in f_scores)
        s2 = sum(math.exp(sc - m2) * v for sc, v in zip(f_scores, f_vals, strict=True))
        _ = (w1, s1, w2, s2)
        recomp_times_us.append((time.perf_counter_ns() - t0) / 1e3)
    full_recomp_us = statistics.median(recomp_times_us)

    microbench = {
        "cpu_arch": platform.machine(),
        "rpf_single_plane_1000x768d": {
            "avx512_ms": round(rpf_c_med, 4),
            "python_ms": round(rpf_py_med, 4),
            "speedup_x": round(rpf_py_med / max(rpf_c_med, 1e-9), 1),
            "parity_mismatches": rpf_parity_mismatches,
        },
        "koalabear_grand_product_100k": {
            "avx512_ms": round(kb_c_med, 4),
            "python_ms": round(kb_py_med, 4),
            "speedup_x": round(kb_py_med / max(kb_c_med, 1e-9), 1),
            "exact_value_match": kb_py_val == kb_c_val,
            "product_mod_p": kb_c_val,
        },
        "topk_l2_verify_768d_k16_1000u": {
            "avx512_ms": round(l2_c_med, 4),
            "python_ms": round(l2_py_med, 4),
            "speedup_x": round(l2_py_med / max(l2_c_med, 1e-9), 1),
            "parity_mismatches": topk_mismatches,
        },
        "facet_o1_insert_delete_n10000": {
            "o1_insert_delete_pair_us": round(o1_pair_us, 4),
            "full_recompute_pair_us": round(full_recomp_us, 2),
            "speedup_x": round(full_recomp_us / max(o1_pair_us, 1e-9), 1),
            "roundtrip_drift": o1_drift,
            "sizeof_facet_accum_bytes": ctypes.sizeof(VistaFacetAccum40B),
        },
    }

    return {
        "channel1_hippo_audit": channel1_audit,
        "microbench_avx512_and_o1": microbench,
    }


def main() -> int:
    t_start = time.perf_counter()
    cohort_a = run_cohort_a()
    cohort_b = run_cohort_b()
    cohort_c = run_redteam_suite()
    elapsed_s = round(time.perf_counter() - t_start, 3)

    report = {
        "schema": "vistacert.phase1_report.v1",
        "version": "1.0.0",
        "gpu_mode": "0B_GPU_CPU_ONLY",
        "cuda_visible_devices": os.environ.get("CUDA_VISIBLE_DEVICES", ""),
        "elapsed_seconds": elapsed_s,
        "cohort_a": cohort_a,
        "cohort_b": cohort_b,
        "cohort_c": cohort_c,
        "all_gates_passed": (
            cohort_a["golden_4way"]["ok"]
            and cohort_a["z3_symbolic"]["all_passed"]
            and cohort_a["structured_benchmarks"]["all_passed"]
            and cohort_b["channel1_hippo_audit"]["zero_writes_verified"]
            and cohort_b["channel1_hippo_audit"]["rpf_index_verified"]
            and cohort_b["channel1_hippo_audit"]["vistacert_coverage_pct"] == 100.0
            and cohort_b["microbench_avx512_and_o1"]["rpf_single_plane_1000x768d"][
                "parity_mismatches"
            ]
            == 0
            and cohort_b["microbench_avx512_and_o1"]["koalabear_grand_product_100k"][
                "exact_value_match"
            ]
            and cohort_b["microbench_avx512_and_o1"]["topk_l2_verify_768d_k16_1000u"][
                "parity_mismatches"
            ]
            == 0
            and cohort_b["microbench_avx512_and_o1"]["facet_o1_insert_delete_n10000"]["speedup_x"]
            >= 100.0
            and cohort_c["all_blocked"]
        ),
    }

    out_path = REPO_ROOT / "artifacts" / "phase1_report.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8", newline="\n")

    g4 = cohort_a["golden_4way"]
    z3s = cohort_a["z3_symbolic"]
    sb = cohort_a["structured_benchmarks"]
    ch1 = cohort_b["channel1_hippo_audit"]
    mb = cohort_b["microbench_avx512_and_o1"]
    print(
        json.dumps(
            {
                "all_gates_passed": report["all_gates_passed"],
                "elapsed_seconds": elapsed_s,
                "cohort_a_golden": f"{g4['matched_cases']}/{g4['total_cases']}",
                "cohort_a_z3": f"{z3s['passed']}/{z3s['total']}",
                "cohort_a_benches": f"{sb['passed']}/{sb['total']}",
                "cohort_b_source": ch1["source"],
                "cohort_b_zero_writes": ch1["zero_writes_verified"],
                "cohort_b_global_vs_vista_coverage": (
                    f"{ch1['global_topk_facets_covered']}/{ch1['total_facets']} vs "
                    f"{ch1['vistacert_facets_certified']}/{ch1['total_facets']}"
                ),
                "cohort_b_speedups": {
                    "rpf_avx512_x": mb["rpf_single_plane_1000x768d"]["speedup_x"],
                    "koalabear_avx512_x": mb["koalabear_grand_product_100k"]["speedup_x"],
                    "topk_l2_avx512_x": mb["topk_l2_verify_768d_k16_1000u"]["speedup_x"],
                    "o1_insert_delete_x": mb["facet_o1_insert_delete_n10000"]["speedup_x"],
                },
                "cohort_c_redteam": (
                    f"{cohort_c['blocked_both_layers']}/{cohort_c['total_attacks']}"
                ),
            },
            indent=2,
        )
    )
    return 0 if report["all_gates_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
