"""Zero-dependency fail-closed JSON-RPC 2.0 MCP adapter for VISTACert v1.0.0."""

from __future__ import annotations

import json
import sys
from collections.abc import Mapping
from typing import Any

from vistacert.ir import VerificationReport
from vistacert.native_bridge import VistaFacetAccum40B
from vistacert.shim import (
    aggregate_facets_certified,
    build_certified_rpf,
    facet_cert_from_dict,
    facet_cert_to_dict,
    query_cert_from_dict,
    query_cert_to_dict,
    query_certified_topk,
    rpf_index_cert_from_dict,
    rpf_index_cert_to_dict,
    verify_facet_cert,
    verify_golden_4way,
    verify_index_synthesis,
    verify_query_topk,
    verify_softmax_merge_rescaled,
)

SERVER_INFO = {"name": "vistacert-mcp", "version": "1.0.0"}
PROTOCOL_VERSION = "2024-11-05"

TOOL_SPECS: list[dict[str, Any]] = [
    {
        "name": "vista_build_rpf",
        "description": "Synthesize a fixed-capacity RPF index with KoalaBear multiset proof.",
        "allowed_keys": {"records", "num_trees", "depth", "bucket_capacity", "pca_matrix", "seed"},
        "required_keys": {"records"},
    },
    {
        "name": "vista_verify_index",
        "description": "Verify VA1a splits, VA1b folded-PCA, VA2 KoalaBear multiset, and SHA-256.",
        "allowed_keys": {"index_cert", "use_native"},
        "required_keys": {"index_cert"},
    },
    {
        "name": "vista_query_topk",
        "description": "Execute certified RPF query routing and exact top-k reranking.",
        "allowed_keys": {"index_cert", "query", "k", "metric", "n_probes"},
        "required_keys": {"index_cert", "query"},
    },
    {
        "name": "vista_verify_query_topk",
        "description": "Verify VA3 query routing, candidate completeness, and top-k dominance.",
        "allowed_keys": {"query_cert", "index_cert", "use_native"},
        "required_keys": {"query_cert", "index_cert"},
    },
    {
        "name": "vista_verify_softmax_merge",
        "description": "Verify VA4b max-shifted 40-byte online softmax shard merge (blocks BUG3).",
        "allowed_keys": {"a", "b", "claimed", "tol", "use_native"},
        "required_keys": {"a", "b", "claimed"},
    },
    {
        "name": "vista_aggregate_facets",
        "description": "Run certified 40-byte online softmax semantic-facet RAG aggregation.",
        "allowed_keys": {
            "records",
            "scores_by_id",
            "eps",
            "initial_scan_per_facet",
            "scan_step",
            "use_native",
        },
        "required_keys": {"records", "scores_by_id"},
    },
    {
        "name": "vista_verify_facet_cert",
        "description": "Verify VA4/VA5 semantic-facet error-envelope certificate fail-closed.",
        "allowed_keys": {
            "facet_cert",
            "records_for_facet",
            "scores_by_id",
            "index_cert",
            "use_native",
        },
        "required_keys": {"facet_cert"},
    },
    {
        "name": "vista_verify_golden_4way",
        "description": "Run 4-way verification over artifacts/golden_vectors.json.",
        "allowed_keys": {"golden_path", "sha_path"},
        "required_keys": set(),
    },
]

_TOOL_BY_NAME: dict[str, dict[str, Any]] = {spec["name"]: spec for spec in TOOL_SPECS}


def _report_to_dict(rep: VerificationReport) -> dict[str, Any]:
    return {
        "ok": rep.ok,
        "checks": dict(rep.checks),
        "errors": list(rep.errors),
        "details": dict(rep.details),
    }


def _accum_from_dict(d: Mapping[str, Any]) -> VistaFacetAccum40B:
    required = {"m", "W", "S", "v_min", "v_max"}
    if set(d.keys()) != required:
        raise ValueError(f"Accum dict keys must be exactly {sorted(required)}")
    return VistaFacetAccum40B(
        m=float(d["m"]),
        W=float(d["W"]),
        S=float(d["S"]),
        v_min=float(d["v_min"]),
        v_max=float(d["v_max"]),
    )


def _validate_args(tool_name: str, args: Any) -> dict[str, Any]:
    spec = _TOOL_BY_NAME.get(tool_name)
    if spec is None:
        raise KeyError(f"Unknown tool: {tool_name}")
    if not isinstance(args, Mapping):
        raise ValueError("Tool arguments must be a JSON object")
    keys = set(args.keys())
    unknown = keys - spec["allowed_keys"]
    if unknown:
        raise ValueError(f"Unknown arguments rejected fail-closed: {sorted(unknown)}")
    missing = spec["required_keys"] - keys
    if missing:
        raise ValueError(f"Missing required arguments: {sorted(missing)}")
    return dict(args)


def _dispatch_tool(tool_name: str, args: dict[str, Any]) -> dict[str, Any]:
    if tool_name == "vista_build_rpf":
        cert = build_certified_rpf(
            args["records"],
            num_trees=int(args.get("num_trees", 2)),
            depth=int(args.get("depth", 3)),
            bucket_capacity=(
                int(args["bucket_capacity"]) if args.get("bucket_capacity") is not None else None
            ),
            pca_matrix=args.get("pca_matrix"),
            seed=int(args.get("seed", 20261216)),
        )
        return {"ok": True, "index_cert": rpf_index_cert_to_dict(cert)}

    if tool_name == "vista_verify_index":
        cert = rpf_index_cert_from_dict(args["index_cert"])
        rep = verify_index_synthesis(cert, use_native=bool(args.get("use_native", True)))
        return _report_to_dict(rep)

    if tool_name == "vista_query_topk":
        idx = rpf_index_cert_from_dict(args["index_cert"])
        qc = query_certified_topk(
            idx,
            args["query"],
            k=int(args.get("k", 5)),
            metric=str(args.get("metric", "l2")),
            n_probes=int(args.get("n_probes", 1)),
        )
        return {"ok": True, "query_cert": query_cert_to_dict(qc)}

    if tool_name == "vista_verify_query_topk":
        idx = rpf_index_cert_from_dict(args["index_cert"])
        qc = query_cert_from_dict(args["query_cert"])
        rep = verify_query_topk(qc, idx, use_native=bool(args.get("use_native", True)))
        return _report_to_dict(rep)

    if tool_name == "vista_verify_softmax_merge":
        a = _accum_from_dict(args["a"])
        b = _accum_from_dict(args["b"])
        claimed = _accum_from_dict(args["claimed"])
        rep = verify_softmax_merge_rescaled(
            a,
            b,
            claimed,
            tol=float(args.get("tol", 1e-9)),
            use_native=bool(args.get("use_native", True)),
        )
        return _report_to_dict(rep)

    if tool_name == "vista_aggregate_facets":
        certs = aggregate_facets_certified(
            args["records"],
            args["scores_by_id"],
            eps=float(args.get("eps", 0.05)),
            initial_scan_per_facet=int(args.get("initial_scan_per_facet", 4)),
            scan_step=int(args.get("scan_step", 4)),
            use_native=bool(args.get("use_native", True)),
        )
        return {
            "ok": all(c.certified for c in certs.values()),
            "facets": {k: facet_cert_to_dict(v) for k, v in certs.items()},
        }

    if tool_name == "vista_verify_facet_cert":
        fc = facet_cert_from_dict(args["facet_cert"])
        idx = (
            rpf_index_cert_from_dict(args["index_cert"])
            if args.get("index_cert") is not None
            else None
        )
        rep = verify_facet_cert(
            fc,
            records_for_facet=args.get("records_for_facet"),
            scores_by_id=args.get("scores_by_id"),
            index_cert=idx,
            use_native=bool(args.get("use_native", True)),
        )
        return _report_to_dict(rep)

    if tool_name == "vista_verify_golden_4way":
        rep = verify_golden_4way(
            golden_path=args.get("golden_path"),
            sha_path=args.get("sha_path"),
        )
        return _report_to_dict(rep)

    raise KeyError(f"Unknown tool: {tool_name}")


def handle_mcp_request(request: Mapping[str, Any]) -> dict[str, Any]:
    """Process a single JSON-RPC 2.0 MCP request fail-closed and return response dict."""
    req_id = request.get("id")
    if request.get("jsonrpc") != "2.0" or "method" not in request:
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {"code": -32600, "message": "Invalid JSON-RPC 2.0 request"},
        }

    method = str(request["method"])
    params = request.get("params") or {}

    if method == "initialize":
        return {
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "protocolVersion": PROTOCOL_VERSION,
                "serverInfo": SERVER_INFO,
                "capabilities": {"tools": {}},
            },
        }

    if method == "tools/list":
        tools_payload = [
            {
                "name": s["name"],
                "description": s["description"],
                "inputSchema": {
                    "type": "object",
                    "properties": {k: {} for k in sorted(s["allowed_keys"])},
                    "required": sorted(s["required_keys"]),
                    "additionalProperties": False,
                },
            }
            for s in TOOL_SPECS
        ]
        return {"jsonrpc": "2.0", "id": req_id, "result": {"tools": tools_payload}}

    if method == "tools/call":
        if not isinstance(params, Mapping) or "name" not in params:
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "error": {"code": -32602, "message": "Missing tool name"},
            }
        tool_name = str(params["name"])
        raw_args = params.get("arguments", {})
        try:
            validated = _validate_args(tool_name, raw_args)
            payload = _dispatch_tool(tool_name, validated)
            is_err = not bool(payload.get("ok", False))
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "isError": is_err,
                    "content": [{"type": "text", "text": json.dumps(payload, sort_keys=True)}],
                    "structuredContent": payload,
                },
            }
        except Exception as exc:
            err_payload = {"ok": False, "error": str(exc)}
            return {
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "isError": True,
                    "content": [{"type": "text", "text": json.dumps(err_payload, sort_keys=True)}],
                    "structuredContent": err_payload,
                },
            }

    return {
        "jsonrpc": "2.0",
        "id": req_id,
        "error": {"code": -32601, "message": f"Method not found: {method}"},
    }


def serve_stdio() -> int:
    """Run newline-delimited JSON-RPC 2.0 MCP server over stdin/stdout."""
    for line in sys.stdin:
        stripped = line.strip()
        if not stripped:
            continue
        try:
            req = json.loads(stripped)
            resp = handle_mcp_request(req)
        except json.JSONDecodeError as exc:
            resp = {
                "jsonrpc": "2.0",
                "id": None,
                "error": {"code": -32700, "message": f"Parse error: {exc}"},
            }
        sys.stdout.write(json.dumps(resp, separators=(",", ":")) + "\n")
        sys.stdout.flush()
    return 0


main = serve_stdio
