"""VISTACert v1.0.0: Proof-Carrying Verifiable ANN Index Synthesis & Certified Facet RAG."""

from __future__ import annotations

from vistacert.ir import (
    KOALABEAR_P,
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
from vistacert.shim import (
    aggregate_facets_certified,
    build_certified_rpf,
    delete_facet_o1_40b,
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

__version__ = "1.0.0"

__all__ = [
    "KOALABEAR_P",
    "BucketSlot",
    "FacetCert",
    "Hyperplane",
    "NativeCore",
    "QueryTopKCert",
    "RPFBucket",
    "RPFIndexCert",
    "RPFTreeCert",
    "VectorRecord",
    "VerificationReport",
    "VistaFacetAccum40B",
    "__version__",
    "aggregate_facets_certified",
    "build_certified_rpf",
    "delete_facet_o1_40b",
    "get_native_core",
    "init_facet_accum_40b",
    "insert_facet_o1_40b",
    "merge_facet_accum_40b",
    "query_certified_topk",
    "verify_facet_cert",
    "verify_golden_4way",
    "verify_index_synthesis",
    "verify_query_topk",
    "verify_softmax_merge_rescaled",
]
