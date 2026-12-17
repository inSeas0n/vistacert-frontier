"""Core intermediate representations and exact integer/Fp/Fraction primitives for VISTACert."""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass
from fractions import Fraction
from typing import Any

KOALABEAR_P: int = 2130706433  # 2^31 - 2^24 + 1
SCHEMA_VERSION: str = "vistacert.v1"
GOLDEN_SCHEMA: str = "vistacert.golden_vectors.v1"


def canonical_json_bytes(obj: Any) -> bytes:
    """Serialize an object to deterministic UTF-8 canonical JSON bytes."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def sha256_canonical_hex(obj: Any) -> str:
    """Return canonical lowercase SHA-256 hex digest of an object or raw bytes."""
    raw = obj if isinstance(obj, (bytes, bytearray)) else canonical_json_bytes(obj)
    return hashlib.sha256(raw).hexdigest()


def dot_int(w: tuple[int, ...] | list[int], x: tuple[int, ...] | list[int]) -> int:
    """Exact arbitrary-precision integer dot product (matches Lean dotInt)."""
    return sum(int(a) * int(b) for a, b in zip(w, x, strict=False))


def sq_l2_int(q: tuple[int, ...] | list[int], x: tuple[int, ...] | list[int]) -> int:
    """Exact arbitrary-precision squared-L2 distance (matches Lean sqL2Int)."""
    return sum((int(a) - int(b)) ** 2 for a, b in zip(q, x, strict=False))


def mat_vec_mul_int(
    matrix: tuple[tuple[int, ...], ...] | list[list[int]],
    x: tuple[int, ...] | list[int],
) -> tuple[int, ...]:
    """Exact integer matrix-vector multiplication P * x."""
    return tuple(dot_int(row, x) for row in matrix)


def mat_transpose_vec_mul_int(
    matrix: tuple[tuple[int, ...], ...] | list[list[int]],
    u: tuple[int, ...] | list[int],
    d: int,
) -> tuple[int, ...]:
    """Exact integer transposed matrix-vector multiplication P^T * u (length d)."""
    out = [0] * d
    for r, row in enumerate(matrix):
        if r >= len(u):
            break
        ur = int(u[r])
        for c in range(min(d, len(row))):
            out[c] += ur * int(row[c])
    return tuple(out)


def hash_record_fp(
    record_id: int,
    vector: tuple[int, ...] | list[int],
    facet: str,
    value: Fraction,
) -> int:
    """Deterministically hash a committed database record into KoalaBear Fp [0, P-1]."""
    payload = {
        "record_id": int(record_id),
        "vector": [int(v) for v in vector],
        "facet": str(facet),
        "value_num": int(value.numerator),
        "value_den": int(value.denominator),
    }
    digest = hashlib.sha256(canonical_json_bytes(payload)).digest()
    val = int.from_bytes(digest[:8], "big") % KOALABEAR_P
    return val


def derive_fiat_shamir_alpha(raw_root: str, bucket_roots: tuple[str, ...] | list[str]) -> int:
    """Derive deterministic non-zero Fiat-Shamir challenge alpha in [1, P-1]."""
    digest = hashlib.sha256(
        canonical_json_bytes(
            {"domain": "vistacert.va2.alpha.v1", "raw": raw_root, "b": list(bucket_roots)}
        )
    ).digest()
    alpha = int.from_bytes(digest[:8], "big") % (KOALABEAR_P - 1)
    return alpha + 1


def koalabear_grand_product_py(
    alpha: int,
    hashes: tuple[int, ...] | list[int],
    active: tuple[bool, ...] | list[bool] | None = None,
    pad_factors: tuple[int, ...] | list[int] | None = None,
) -> int:
    """Exact Python reference KoalaBear (P = 2130706433) grand-product accumulator."""
    a_mod = int(alpha) % KOALABEAR_P
    prod = 1
    for i, h in enumerate(hashes):
        is_act = True if active is None else bool(active[i])
        if is_act:
            factor = (a_mod + (int(h) % KOALABEAR_P)) % KOALABEAR_P
        else:
            pf = 1 if pad_factors is None else int(pad_factors[i])
            factor = pf % KOALABEAR_P
        prod = (prod * factor) % KOALABEAR_P
    return prod


@dataclass(frozen=True)
class VectorRecord:
    record_id: int
    vector: tuple[int, ...]
    facet: str
    value: Fraction

    def fp_hash(self) -> int:
        return hash_record_fp(self.record_id, self.vector, self.facet, self.value)

    def to_dict(self) -> dict[str, Any]:
        return {
            "record_id": self.record_id,
            "vector": list(self.vector),
            "facet": self.facet,
            "value_num": self.value.numerator,
            "value_den": self.value.denominator,
        }


@dataclass(frozen=True)
class Hyperplane:
    normal: tuple[int, ...]
    tau: int
    pca_normal: tuple[int, ...] | None = None

    def to_dict(self) -> dict[str, Any]:
        d: dict[str, Any] = {"normal": list(self.normal), "tau": self.tau}
        if self.pca_normal is not None:
            d["pca_normal"] = list(self.pca_normal)
        return d


@dataclass(frozen=True)
class BucketSlot:
    active: bool
    record_id: int | None
    record_hash: int
    pad_factor: int = 1

    def to_dict(self) -> dict[str, Any]:
        return {
            "active": self.active,
            "record_id": self.record_id,
            "record_hash": self.record_hash,
            "pad_factor": self.pad_factor,
        }


@dataclass(frozen=True)
class RPFBucket:
    bucket_id: int
    path_bits: tuple[bool, ...]
    slots: tuple[BucketSlot, ...]
    bucket_root: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "bucket_id": self.bucket_id,
            "path_bits": list(self.path_bits),
            "slots": [s.to_dict() for s in self.slots],
            "bucket_root": self.bucket_root,
        }


@dataclass(frozen=True)
class RPFTreeCert:
    tree_id: int
    depth: int
    bucket_capacity: int
    dim: int
    pca_matrix: tuple[tuple[int, ...], ...] | None
    hyperplanes: tuple[Hyperplane, ...]
    buckets: tuple[RPFBucket, ...]
    raw_root: str
    alpha: int
    raw_grand_product: int
    index_grand_product: int
    cert_sha256: str

    def digest_payload(self) -> dict[str, Any]:
        return {
            "schema": SCHEMA_VERSION,
            "kind": "rpf_tree_cert",
            "tree_id": self.tree_id,
            "depth": self.depth,
            "bucket_capacity": self.bucket_capacity,
            "dim": self.dim,
            "pca_matrix": [list(r) for r in self.pca_matrix]
            if self.pca_matrix is not None
            else None,
            "hyperplanes": [h.to_dict() for h in self.hyperplanes],
            "buckets": [b.to_dict() for b in self.buckets],
            "raw_root": self.raw_root,
            "alpha": self.alpha,
            "raw_grand_product": self.raw_grand_product,
            "index_grand_product": self.index_grand_product,
        }


@dataclass(frozen=True)
class RPFIndexCert:
    dim: int
    n_records: int
    raw_hashes: tuple[int, ...]
    raw_root: str
    trees: tuple[RPFTreeCert, ...]
    records_by_id: dict[int, VectorRecord]
    cert_sha256: str

    def digest_payload(self) -> dict[str, Any]:
        return {
            "schema": SCHEMA_VERSION,
            "kind": "rpf_index_cert",
            "dim": self.dim,
            "n_records": self.n_records,
            "raw_hashes": list(self.raw_hashes),
            "raw_root": self.raw_root,
            "tree_digests": [t.cert_sha256 for t in self.trees],
        }


@dataclass(frozen=True)
class QueryTopKCert:
    query: tuple[int, ...]
    k: int
    metric: str
    routed_buckets: tuple[tuple[int, int], ...]
    returned_ids: tuple[int, ...]
    returned_dists: tuple[int, ...]
    unselected_ids: tuple[int, ...]
    unselected_dists: tuple[int, ...]
    index_cert_sha256: str
    cert_sha256: str

    def digest_payload(self) -> dict[str, Any]:
        return {
            "schema": SCHEMA_VERSION,
            "kind": "query_topk_cert",
            "query": list(self.query),
            "k": self.k,
            "metric": self.metric,
            "routed_buckets": [list(pair) for pair in self.routed_buckets],
            "returned_ids": list(self.returned_ids),
            "returned_dists": list(self.returned_dists),
            "unselected_ids": list(self.unselected_ids),
            "unselected_dists": list(self.unselected_dists),
            "index_cert_sha256": self.index_cert_sha256,
        }


@dataclass(frozen=True)
class FacetCert:
    facet: str
    m: float
    W: float
    S: float
    v_min: float
    v_max: float
    y_obs: float
    w_omit: float
    err_bound: float
    eps: float
    certified: bool
    repair_rounds: int
    observed_count: int
    total_count: int
    # Exact rational audit trail (optional, populated for exact verification)
    exact_q: dict[str, tuple[int, int]] | None
    # True omitted mass anchor check (optional, populated when full facet audited)
    w_omit_lower_bound: float | None
    index_cert_sha256: str | None
    cert_sha256: str

    def digest_payload(self) -> dict[str, Any]:
        return {
            "schema": SCHEMA_VERSION,
            "kind": "facet_cert",
            "facet": self.facet,
            "m": repr(self.m),
            "W": repr(self.W),
            "S": repr(self.S),
            "v_min": repr(self.v_min),
            "v_max": repr(self.v_max),
            "y_obs": repr(self.y_obs),
            "w_omit": repr(self.w_omit),
            "err_bound": repr(self.err_bound),
            "eps": repr(self.eps),
            "certified": self.certified,
            "repair_rounds": self.repair_rounds,
            "observed_count": self.observed_count,
            "total_count": self.total_count,
            "exact_q": {k: list(v) for k, v in self.exact_q.items()} if self.exact_q else None,
            "w_omit_lower_bound": repr(self.w_omit_lower_bound)
            if self.w_omit_lower_bound is not None
            else None,
            "index_cert_sha256": self.index_cert_sha256,
        }


@dataclass(frozen=True)
class VerificationReport:
    ok: bool
    checks: dict[str, bool]
    errors: tuple[str, ...]
    details: dict[str, Any]
