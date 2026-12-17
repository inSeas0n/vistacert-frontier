"""Core unit and integration tests for VISTACert v1.0.0."""

from __future__ import annotations

import ctypes
import math
import random
from fractions import Fraction

import pytest

from vistacert import (
    KOALABEAR_P,
    VectorRecord,
    VistaFacetAccum40B,
    aggregate_facets_certified,
    build_certified_rpf,
    delete_facet_o1_40b,
    get_native_core,
    init_facet_accum_40b,
    insert_facet_o1_40b,
    merge_facet_accum_40b,
    query_certified_topk,
    verify_facet_cert,
    verify_golden_4way,
    verify_index_synthesis,
    verify_query_topk,
    verify_softmax_merge_rescaled,
)
from vistacert.bruteforce_oracle import bruteforce_facet_softmax_exact, bruteforce_topk_l2
from vistacert.cli import main as cli_main
from vistacert.ir import dot_int, koalabear_grand_product_py, sq_l2_int
from vistacert.mcp_adapter import handle_mcp_request
from vistacert.shim import rpf_index_cert_to_dict


def test_native_abi_and_40b_struct_exact() -> None:
    core = get_native_core()
    assert core.abi_version() == 1
    assert core.koalabear_prime() == KOALABEAR_P == 2130706433
    assert core.sizeof_facet_accum() == 40
    assert ctypes.sizeof(VistaFacetAccum40B) == 40


@pytest.mark.parametrize("d", [1, 7, 15, 16, 17, 31, 32, 33, 64, 127, 768])
def test_avx512_dot_and_sq_l2_parity_across_dims(d: int) -> None:
    core = get_native_core()
    rng = random.Random(100 + d)
    w = [rng.randint(-5000, 5000) for _ in range(d)]
    x = [rng.randint(-5000, 5000) for _ in range(d)]
    assert core.dot_i32(w, x) == dot_int(w, x)
    assert core.sq_l2_i32(w, x) == sq_l2_int(w, x)


@pytest.mark.parametrize("n_slots", [0, 1, 7, 15, 16, 17, 31, 32, 33, 129, 1025])
def test_avx512_koalabear_grand_product_parity_near_prime(n_slots: int) -> None:
    core = get_native_core()
    rng = random.Random(500 + n_slots)
    alpha = KOALABEAR_P - 3
    hashes = [
        rng.choice([0, 1, 2, KOALABEAR_P - 2, KOALABEAR_P - 1, rng.randint(0, KOALABEAR_P - 1)])
        for _ in range(n_slots)
    ]
    active = [rng.choice([True, True, False]) for _ in range(n_slots)]
    py_val = koalabear_grand_product_py(alpha, hashes, active)
    c_val = core.koalabear_grand_product(alpha, hashes, active)
    assert c_val == py_val


def test_rpf_folded_pca_and_query_topk_end_to_end() -> None:
    rng = random.Random(42)
    recs = [
        VectorRecord(
            record_id=i,
            vector=tuple(rng.randint(-50, 50) for _ in range(32)),
            facet=f"f_{i % 4}",
            value=Fraction(10 + (i % 15), 2),
        )
        for i in range(80)
    ]
    pca = [[rng.randint(-2, 2) for _ in range(32)] for _ in range(6)]
    idx = build_certified_rpf(recs, num_trees=2, depth=3, pca_matrix=pca, seed=99)
    rep = verify_index_synthesis(idx, use_native=True)
    assert rep.ok, rep.errors

    q = tuple(rng.randint(-50, 50) for _ in range(32))
    qc = query_certified_topk(idx, q, k=6, metric="l2", n_probes=8)
    qrep = verify_query_topk(qc, idx, use_native=True)
    assert qrep.ok, qrep.errors

    # With n_probes=8 on depth=3 (all 8 buckets), routed top-k MUST equal global brute-force top-k!
    bf = bruteforce_topk_l2(q, recs, 6)
    assert tuple(rid for _, rid in bf) == qc.returned_ids
    assert tuple(dist for dist, _ in bf) == qc.returned_dists


def test_40b_softmax_monoid_overflow_free_assoc_comm_and_o1() -> None:
    # Extreme anchor scores (10000.0, 10002.0, 9998.0) where naive exp(score) overflows to inf!
    a = init_facet_accum_40b(10000.0, 2.0, 1.0, 5.0)
    b = init_facet_accum_40b(10002.0, 4.0, 1.0, 5.0)
    c = init_facet_accum_40b(9998.0, 5.0, 1.0, 5.0)

    ab = merge_facet_accum_40b(a, b)
    ba = merge_facet_accum_40b(b, a)
    assert math.isfinite(ab.W) and math.isfinite(ab.S)
    assert abs(ab.W - ba.W) < 1e-12
    assert abs(ab.S - ba.S) < 1e-12
    assert verify_softmax_merge_rescaled(a, b, ab).ok

    ab_c = merge_facet_accum_40b(ab, c)
    bc = merge_facet_accum_40b(b, c)
    a_bc = merge_facet_accum_40b(a, bc)
    assert abs((ab_c.S / ab_c.W) - (a_bc.S / a_bc.W)) < 1e-12

    # O(1) insert followed by ordinary non-anchor delete restores exact (W, S)
    w_before, s_before = ab_c.W, ab_c.S
    assert insert_facet_o1_40b(ab_c, 9999.5, 3.5)
    assert delete_facet_o1_40b(ab_c, 9999.5, 3.5)
    assert abs(ab_c.W - w_before) < 1e-12
    assert abs(ab_c.S - s_before) < 1e-12

    # Fail-closed on deleting above anchor or out-of-range value
    assert not delete_facet_o1_40b(ab_c, 10005.0, 3.5)
    assert not insert_facet_o1_40b(ab_c, 9999.0, 99.0)


def test_certified_facet_aggregation_verify_and_repair_matches_oracle() -> None:
    rng = random.Random(1234)
    recs = [
        VectorRecord(
            record_id=i,
            vector=tuple(rng.randint(-10, 10) for _ in range(16)),
            facet=f"facet_{i % 6}",
            value=Fraction(rng.randint(10, 50), 10),
        )
        for i in range(120)
    ]
    scores = {r.record_id: rng.uniform(-2.0, 6.0) for r in recs}
    eps = 0.02
    fcerts = aggregate_facets_certified(
        recs, scores, eps=eps, initial_scan_per_facet=2, scan_step=2
    )
    bf = bruteforce_facet_softmax_exact(recs, scores)
    assert set(fcerts.keys()) == set(bf.keys())
    for fname, fc in fcerts.items():
        frecs = [r for r in recs if r.facet == fname]
        rep = verify_facet_cert(fc, records_for_facet=frecs, scores_by_id=scores)
        assert rep.ok, rep.errors
        assert abs(fc.y_obs - bf[fname].y_exact) <= fc.err_bound + 1e-9
        assert fc.err_bound <= eps + 1e-12


def test_golden_4way_and_cli_and_mcp_protocol() -> None:
    rep = verify_golden_4way()
    assert rep.ok, rep.errors
    assert rep.details["matched_cases"] == rep.details["total_cases"] == 24
    assert rep.details["parity_pct"] == 100.0

    assert cli_main(["info"]) == 0
    assert cli_main(["verify-golden"]) == 0
    assert cli_main(["demo"]) == 0

    init_resp = handle_mcp_request({"jsonrpc": "2.0", "id": 1, "method": "initialize"})
    assert init_resp["result"]["serverInfo"]["name"] == "vistacert-mcp"

    list_resp = handle_mcp_request({"jsonrpc": "2.0", "id": 2, "method": "tools/list"})
    tool_names = {t["name"] for t in list_resp["result"]["tools"]}
    assert "vista_verify_golden_4way" in tool_names

    # Reject unknown extra key fail-closed
    bad_resp = handle_mcp_request(
        {
            "jsonrpc": "2.0",
            "id": 3,
            "method": "tools/call",
            "params": {
                "name": "vista_verify_golden_4way",
                "arguments": {"evil_param": 1},
            },
        }
    )
    assert bad_resp["result"]["isError"] is True

    # Valid roundtrip via MCP
    recs = [{"record_id": i, "vector": [i, -i, 2, 1], "facet": "f0", "value": 3} for i in range(8)]
    idx = build_certified_rpf(recs, num_trees=1, depth=2, seed=5)
    ok_resp = handle_mcp_request(
        {
            "jsonrpc": "2.0",
            "id": 4,
            "method": "tools/call",
            "params": {
                "name": "vista_verify_index",
                "arguments": {"index_cert": rpf_index_cert_to_dict(idx)},
            },
        }
    )
    assert ok_resp["result"]["isError"] is False
    assert ok_resp["result"]["structuredContent"]["ok"] is True
