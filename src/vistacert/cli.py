"""Command-line interface for VISTACert v1.0.0."""

from __future__ import annotations

import argparse
import ctypes
import json
import sys
from fractions import Fraction

from vistacert.ir import KOALABEAR_P, VectorRecord
from vistacert.mcp_adapter import serve_stdio
from vistacert.native_bridge import VistaFacetAccum40B, get_native_core
from vistacert.shim import (
    aggregate_facets_certified,
    build_certified_rpf,
    query_certified_topk,
    verify_facet_cert,
    verify_golden_4way,
    verify_index_synthesis,
    verify_query_topk,
)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="vistacert",
        description="VISTACert v1.0.0: Verifiable ANN Index Synthesis & Certified Facet RAG.",
    )
    sub = parser.add_subparsers(dest="cmd", required=True)

    sub.add_parser("info", help="Print VISTACert ABI, KoalaBear prime, and native DLL info.")

    p_gold = sub.add_parser("verify-golden", help="Run 4-way semantic-fidelity verification.")
    p_gold.add_argument("--golden", default=None, help="Path to golden_vectors.json")
    p_gold.add_argument("--sha", default=None, help="Path to golden_vectors.json.sha256")

    sub.add_parser("demo", help="Run an end-to-end certified RPF + top-k + facet-RAG demo.")
    sub.add_parser("mcp-serve", help="Run zero-dependency JSON-RPC 2.0 MCP server on stdio.")

    ns = parser.parse_args(argv)

    if ns.cmd == "info":
        core = get_native_core()
        out = {
            "version": "1.0.0",
            "abi_version": core.abi_version(),
            "koalabear_prime": KOALABEAR_P,
            "native_koalabear_prime": core.koalabear_prime(),
            "ctypes_sizeof_facet_accum": ctypes.sizeof(VistaFacetAccum40B),
            "native_sizeof_facet_accum": core.sizeof_facet_accum(),
        }
        print(json.dumps(out, indent=2))
        return 0

    if ns.cmd == "verify-golden":
        rep = verify_golden_4way(golden_path=ns.golden, sha_path=ns.sha)
        print(
            json.dumps(
                {
                    "ok": rep.ok,
                    "checks": rep.checks,
                    "errors": list(rep.errors),
                    "details": rep.details,
                },
                indent=2,
            )
        )
        return 0 if rep.ok else 1

    if ns.cmd == "demo":
        records = [
            VectorRecord(
                record_id=i,
                vector=tuple(((i * (j + 3) + 5) % 19) - 9 for j in range(16)),
                facet=f"facet_{i % 4}",
                value=Fraction(10 + (i % 7), 2),
            )
            for i in range(64)
        ]
        idx = build_certified_rpf(records, num_trees=2, depth=3, seed=42)
        idx_rep = verify_index_synthesis(idx)
        q = tuple(((j * 2 + 1) % 9) - 4 for j in range(16))
        qc = query_certified_topk(idx, q, k=5, n_probes=2)
        q_rep = verify_query_topk(qc, idx)
        scores = {
            r.record_id: -0.02 * sum((a - b) ** 2 for a, b in zip(q, r.vector, strict=True))
            for r in records
        }
        fcerts = aggregate_facets_certified(records, scores, eps=0.05, index_cert=idx)
        f_ok = all(
            verify_facet_cert(
                fc,
                records_for_facet=[r for r in records if r.facet == fname],
                scores_by_id=scores,
                index_cert=idx,
            ).ok
            for fname, fc in fcerts.items()
        )
        out = {
            "index_ok": idx_rep.ok,
            "query_ok": q_rep.ok,
            "facets_ok": f_ok,
            "facets_certified": len(fcerts),
            "top_ids": list(qc.returned_ids),
        }
        print(json.dumps(out, indent=2))
        return 0 if (idx_rep.ok and q_rep.ok and f_ok) else 1

    if ns.cmd == "mcp-serve":
        return serve_stdio()

    return 1


if __name__ == "__main__":
    sys.exit(main())
