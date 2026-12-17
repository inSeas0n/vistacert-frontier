"""Day-0 drop-in Python shim for VISTACert v1.0.0."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from fractions import Fraction
from pathlib import Path
from typing import Any

from vistacert.facet_agg import (
    aggregate_facets_certified as _aggregate_facets_certified,
)
from vistacert.facet_agg import (
    delete_facet_o1_40b,
    init_facet_accum_40b,
    insert_facet_o1_40b,
    merge_facet_accum_40b,
    verify_softmax_merge_rescaled,
)
from vistacert.facet_agg import (
    verify_facet_cert as _verify_facet_cert,
)
from vistacert.ir import (
    BucketSlot,
    FacetCert,
    Hyperplane,
    QueryTopKCert,
    RPFBucket,
    RPFIndexCert,
    RPFTreeCert,
    VectorRecord,
    VerificationReport,
)
from vistacert.native_bridge import NativeCore, VistaFacetAccum40B, get_native_core
from vistacert.query_cert import (
    query_certified_topk as _query_certified_topk,
)
from vistacert.query_cert import (
    verify_query_topk_cert as _verify_query_topk_cert,
)
from vistacert.rpf_synth import build_rpf_index_cert, verify_rpf_index_cert
from vistacert.verify import verify_golden_vectors_4way


def _to_fraction(val: int | float | str | Fraction | Mapping[str, Any]) -> Fraction:
    if isinstance(val, Fraction):
        return val
    if isinstance(val, Mapping):
        return Fraction(int(val["num"]), int(val["den"]))
    if isinstance(val, int):
        return Fraction(val, 1)
    if isinstance(val, str):
        return Fraction(val)
    return Fraction(val).limit_denominator(10**9)


def normalize_records(
    records: Sequence[VectorRecord | Mapping[str, Any]],
) -> list[VectorRecord]:
    out: list[VectorRecord] = []
    for item in records:
        if isinstance(item, VectorRecord):
            out.append(item)
        else:
            if "value_num" in item and "value_den" in item:
                val = Fraction(int(item["value_num"]), int(item["value_den"]))
            else:
                val = _to_fraction(item["value"])
            out.append(
                VectorRecord(
                    record_id=int(item["record_id"]),
                    vector=tuple(int(x) for x in item["vector"]),
                    facet=str(item["facet"]),
                    value=val,
                )
            )
    return out


def build_certified_rpf(
    records: Sequence[VectorRecord | Mapping[str, Any]],
    *,
    num_trees: int = 2,
    depth: int = 3,
    bucket_capacity: int | None = None,
    pca_matrix: list[list[int]] | tuple[tuple[int, ...], ...] | None = None,
    seed: int = 20261216,
) -> RPFIndexCert:
    """Synthesize a fixed-capacity certified RPF index with KoalaBear multiset proof."""
    return build_rpf_index_cert(
        normalize_records(records),
        num_trees=num_trees,
        depth=depth,
        bucket_capacity=bucket_capacity,
        pca_matrix=pca_matrix,
        seed=seed,
    )


def verify_index_synthesis(
    index_cert: RPFIndexCert,
    *,
    use_native: bool = True,
    native: NativeCore | None = None,
) -> VerificationReport:
    """Verify VA1a splits, VA1b folded-PCA adjoints, VA2 KoalaBear conservation, & SHA-256."""
    return verify_rpf_index_cert(index_cert, use_native=use_native, native=native)


def query_certified_topk(
    index_cert: RPFIndexCert,
    query: Sequence[int],
    *,
    k: int = 5,
    metric: str = "l2",
    n_probes: int = 1,
) -> QueryTopKCert:
    """Execute certified RPF routing & exact top-k candidate reranking."""
    return _query_certified_topk(
        index_cert,
        tuple(int(x) for x in query),
        k=k,
        metric=metric,
        n_probes=n_probes,
    )


def verify_query_topk(
    query_cert: QueryTopKCert,
    index_cert: RPFIndexCert,
    *,
    use_native: bool = True,
    native: NativeCore | None = None,
) -> VerificationReport:
    """Verify VA3 query routing, candidate completeness, exact distances, & top-k dominance."""
    return _verify_query_topk_cert(query_cert, index_cert, use_native=use_native, native=native)


def aggregate_facets_certified(
    records: Sequence[VectorRecord | Mapping[str, Any]],
    scores_by_id: Mapping[int, float] | Mapping[str, float],
    *,
    eps: float = 0.05,
    initial_scan_per_facet: int = 4,
    scan_step: int = 4,
    index_cert: RPFIndexCert | None = None,
    use_native: bool = True,
    native: NativeCore | None = None,
) -> dict[str, FacetCert]:
    """Run certified 40-byte online max-shifted softmax facet aggregation with VA5 repair."""
    norm_recs = normalize_records(records)
    norm_scores = {int(k): float(v) for k, v in scores_by_id.items()}
    return _aggregate_facets_certified(
        norm_recs,
        norm_scores,
        eps=eps,
        initial_scan_per_facet=initial_scan_per_facet,
        scan_step=scan_step,
        index_cert=index_cert,
        use_native=use_native,
        native=native,
    )


def verify_facet_cert(
    cert: FacetCert,
    *,
    records_for_facet: Sequence[VectorRecord | Mapping[str, Any]] | None = None,
    scores_by_id: Mapping[int, float] | Mapping[str, float] | None = None,
    index_cert: RPFIndexCert | None = None,
    use_native: bool = True,
    native: NativeCore | None = None,
) -> VerificationReport:
    """Fail-closed verifier for VA4/VA5 facet certificates."""
    recs = normalize_records(records_for_facet) if records_for_facet is not None else None
    scores = (
        {int(k): float(v) for k, v in scores_by_id.items()} if scores_by_id is not None else None
    )
    return _verify_facet_cert(
        cert,
        records_for_facet=recs,
        scores_by_id=scores,
        index_cert=index_cert,
        use_native=use_native,
        native=native,
    )


def verify_golden_4way(
    golden_path: Path | str | None = None,
    sha_path: Path | str | None = None,
) -> VerificationReport:
    """Run 4-way semantic-fidelity check across Lean, C++20/AVX-512F, Python, and Brute-Force."""
    return verify_golden_vectors_4way(golden_path=golden_path, sha_path=sha_path)


# --- Lossless JSON Serialization Helpers for CLI / MCP / Audit Trails ---


def rpf_index_cert_to_dict(cert: RPFIndexCert) -> dict[str, Any]:
    return {
        "dim": cert.dim,
        "n_records": cert.n_records,
        "raw_hashes": list(cert.raw_hashes),
        "raw_root": cert.raw_root,
        "records": [r.to_dict() for r in cert.records_by_id.values()],
        "trees": [
            {
                "tree_id": t.tree_id,
                "depth": t.depth,
                "bucket_capacity": t.bucket_capacity,
                "dim": t.dim,
                "pca_matrix": [list(row) for row in t.pca_matrix]
                if t.pca_matrix is not None
                else None,
                "hyperplanes": [h.to_dict() for h in t.hyperplanes],
                "buckets": [b.to_dict() for b in t.buckets],
                "raw_root": t.raw_root,
                "alpha": t.alpha,
                "raw_grand_product": t.raw_grand_product,
                "index_grand_product": t.index_grand_product,
                "cert_sha256": t.cert_sha256,
            }
            for t in cert.trees
        ],
        "cert_sha256": cert.cert_sha256,
    }


def rpf_index_cert_from_dict(d: Mapping[str, Any]) -> RPFIndexCert:
    records = normalize_records(d["records"])
    records_by_id = {r.record_id: r for r in records}
    trees: list[RPFTreeCert] = []
    for td in d["trees"]:
        pca = (
            tuple(tuple(int(x) for x in row) for row in td["pca_matrix"])
            if td.get("pca_matrix") is not None
            else None
        )
        hps = tuple(
            Hyperplane(
                normal=tuple(int(x) for x in h["normal"]),
                tau=int(h["tau"]),
                pca_normal=(
                    tuple(int(x) for x in h["pca_normal"])
                    if h.get("pca_normal") is not None
                    else None
                ),
            )
            for h in td["hyperplanes"]
        )
        buckets = tuple(
            RPFBucket(
                bucket_id=int(b["bucket_id"]),
                path_bits=tuple(bool(x) for x in b["path_bits"]),
                slots=tuple(
                    BucketSlot(
                        active=bool(s["active"]),
                        record_id=int(s["record_id"]) if s["record_id"] is not None else None,
                        record_hash=int(s["record_hash"]),
                        pad_factor=int(s.get("pad_factor", 1)),
                    )
                    for s in b["slots"]
                ),
                bucket_root=str(b["bucket_root"]),
            )
            for b in td["buckets"]
        )
        trees.append(
            RPFTreeCert(
                tree_id=int(td["tree_id"]),
                depth=int(td["depth"]),
                bucket_capacity=int(td["bucket_capacity"]),
                dim=int(td["dim"]),
                pca_matrix=pca,
                hyperplanes=hps,
                buckets=buckets,
                raw_root=str(td["raw_root"]),
                alpha=int(td["alpha"]),
                raw_grand_product=int(td["raw_grand_product"]),
                index_grand_product=int(td["index_grand_product"]),
                cert_sha256=str(td["cert_sha256"]),
            )
        )
    return RPFIndexCert(
        dim=int(d["dim"]),
        n_records=int(d["n_records"]),
        raw_hashes=tuple(int(x) for x in d["raw_hashes"]),
        raw_root=str(d["raw_root"]),
        trees=tuple(trees),
        records_by_id=records_by_id,
        cert_sha256=str(d["cert_sha256"]),
    )


def query_cert_to_dict(cert: QueryTopKCert) -> dict[str, Any]:
    return {
        "query": list(cert.query),
        "k": cert.k,
        "metric": cert.metric,
        "routed_buckets": [list(p) for p in cert.routed_buckets],
        "returned_ids": list(cert.returned_ids),
        "returned_dists": list(cert.returned_dists),
        "unselected_ids": list(cert.unselected_ids),
        "unselected_dists": list(cert.unselected_dists),
        "index_cert_sha256": cert.index_cert_sha256,
        "cert_sha256": cert.cert_sha256,
    }


def query_cert_from_dict(d: Mapping[str, Any]) -> QueryTopKCert:
    return QueryTopKCert(
        query=tuple(int(x) for x in d["query"]),
        k=int(d["k"]),
        metric=str(d["metric"]),
        routed_buckets=tuple((int(p[0]), int(p[1])) for p in d["routed_buckets"]),
        returned_ids=tuple(int(x) for x in d["returned_ids"]),
        returned_dists=tuple(int(x) for x in d["returned_dists"]),
        unselected_ids=tuple(int(x) for x in d["unselected_ids"]),
        unselected_dists=tuple(int(x) for x in d["unselected_dists"]),
        index_cert_sha256=str(d["index_cert_sha256"]),
        cert_sha256=str(d["cert_sha256"]),
    )


def facet_cert_to_dict(cert: FacetCert) -> dict[str, Any]:
    return {
        "facet": cert.facet,
        "m": cert.m,
        "W": cert.W,
        "S": cert.S,
        "v_min": cert.v_min,
        "v_max": cert.v_max,
        "y_obs": cert.y_obs,
        "w_omit": cert.w_omit,
        "err_bound": cert.err_bound,
        "eps": cert.eps,
        "certified": cert.certified,
        "repair_rounds": cert.repair_rounds,
        "observed_count": cert.observed_count,
        "total_count": cert.total_count,
        "exact_q": {k: list(v) for k, v in cert.exact_q.items()} if cert.exact_q else None,
        "w_omit_lower_bound": cert.w_omit_lower_bound,
        "index_cert_sha256": cert.index_cert_sha256,
        "cert_sha256": cert.cert_sha256,
    }


def facet_cert_from_dict(d: Mapping[str, Any]) -> FacetCert:
    exact_q_raw = d.get("exact_q")
    exact_q = (
        {str(k): (int(v[0]), int(v[1])) for k, v in exact_q_raw.items()}
        if exact_q_raw is not None
        else None
    )
    w_lb = d.get("w_omit_lower_bound")
    return FacetCert(
        facet=str(d["facet"]),
        m=float(d["m"]),
        W=float(d["W"]),
        S=float(d["S"]),
        v_min=float(d["v_min"]),
        v_max=float(d["v_max"]),
        y_obs=float(d["y_obs"]),
        w_omit=float(d["w_omit"]),
        err_bound=float(d["err_bound"]),
        eps=float(d["eps"]),
        certified=bool(d["certified"]),
        repair_rounds=int(d["repair_rounds"]),
        observed_count=int(d["observed_count"]),
        total_count=int(d["total_count"]),
        exact_q=exact_q,
        w_omit_lower_bound=float(w_lb) if w_lb is not None else None,
        index_cert_sha256=str(d["index_cert_sha256"])
        if d.get("index_cert_sha256") is not None
        else None,
        cert_sha256=str(d["cert_sha256"]),
    )


__all__ = [
    "VistaFacetAccum40B",
    "aggregate_facets_certified",
    "build_certified_rpf",
    "delete_facet_o1_40b",
    "facet_cert_from_dict",
    "facet_cert_to_dict",
    "get_native_core",
    "init_facet_accum_40b",
    "insert_facet_o1_40b",
    "merge_facet_accum_40b",
    "normalize_records",
    "query_cert_from_dict",
    "query_cert_to_dict",
    "query_certified_topk",
    "rpf_index_cert_from_dict",
    "rpf_index_cert_to_dict",
    "verify_facet_cert",
    "verify_golden_4way",
    "verify_index_synthesis",
    "verify_query_topk",
    "verify_softmax_merge_rescaled",
]
