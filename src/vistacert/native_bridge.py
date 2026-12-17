"""ctypes bridge to the compiled zero-dependency C++20/AVX-512F DLL (vistacert_core.dll)."""

from __future__ import annotations

import ctypes
import os
from collections.abc import Sequence
from ctypes import POINTER, c_char, c_double, c_int32, c_int64, c_size_t, c_uint8, c_uint32
from fractions import Fraction
from pathlib import Path


class VistaFacetAccum40B(ctypes.Structure):
    """Exact 40-byte C ABI mirror of struct VistaFacetAccum (5 x IEEE-754 float64)."""

    _fields_ = [
        ("m", c_double),
        ("W", c_double),
        ("S", c_double),
        ("v_min", c_double),
        ("v_max", c_double),
    ]


assert ctypes.sizeof(VistaFacetAccum40B) == 40, (
    f"VistaFacetAccum40B must be 40 bytes, got {ctypes.sizeof(VistaFacetAccum40B)}"
)


def default_dll_path() -> Path:
    env_path = os.environ.get("VISTACERT_DLL_PATH")
    if env_path:
        return Path(env_path)
    repo_root = Path(__file__).resolve().parents[2]
    return repo_root / "artifacts" / "build" / "vistacert_core.dll"


class NativeCore:
    """Typed ctypes wrapper around vistacert_core.dll with explicit argtypes/restypes."""

    def __init__(self, dll_path: Path | str | None = None) -> None:
        path = Path(dll_path) if dll_path is not None else default_dll_path()
        if not path.exists():
            raise FileNotFoundError(f"VISTACert native DLL not found at {path}")
        self.dll_path = path
        self._lib = ctypes.CDLL(str(path))
        self._bind_signatures()
        if self.sizeof_facet_accum() != 40:
            raise RuntimeError(
                f"Native sizeof(VistaFacetAccum) mismatch: {self.sizeof_facet_accum()} != 40"
            )

    def _bind_signatures(self) -> None:
        lib = self._lib

        lib.vista_abi_version.argtypes = []
        lib.vista_abi_version.restype = c_uint32

        lib.vista_sizeof_facet_accum.argtypes = []
        lib.vista_sizeof_facet_accum.restype = c_size_t

        lib.vista_koalabear_prime.argtypes = []
        lib.vista_koalabear_prime.restype = c_uint32

        lib.vista_dot_i32_avx512.argtypes = [POINTER(c_int32), POINTER(c_int32), c_int32]
        lib.vista_dot_i32_avx512.restype = c_int64

        lib.vista_rpf_verify_buckets_avx512.argtypes = [
            POINTER(c_int32),
            POINTER(c_int32),
            POINTER(c_int64),
            POINTER(c_uint8),
            c_int32,
            c_int32,
            POINTER(c_int64),
            POINTER(c_int32),
        ]
        lib.vista_rpf_verify_buckets_avx512.restype = c_int32

        lib.vista_rpf_verify_single_plane_avx512.argtypes = [
            POINTER(c_int32),
            c_int32,
            c_int32,
            POINTER(c_int32),
            c_int64,
            POINTER(c_uint8),
            POINTER(c_int64),
            POINTER(c_int32),
        ]
        lib.vista_rpf_verify_single_plane_avx512.restype = c_int32

        lib.vista_folded_pca_verify_avx512.argtypes = [
            POINTER(c_int32),
            c_int32,
            c_int32,
            POINTER(c_int32),
            POINTER(c_int32),
            c_int64,
            POINTER(c_int64),
            POINTER(c_int64),
            POINTER(c_int64),
            POINTER(c_int64),
            POINTER(c_uint8),
        ]
        lib.vista_folded_pca_verify_avx512.restype = c_int32

        lib.vista_koalabear_grand_product_avx512.argtypes = [
            c_uint32,
            POINTER(c_uint32),
            POINTER(c_uint8),
            c_int32,
        ]
        lib.vista_koalabear_grand_product_avx512.restype = c_uint32

        lib.vista_sq_l2_i32_avx512.argtypes = [POINTER(c_int32), POINTER(c_int32), c_int32]
        lib.vista_sq_l2_i32_avx512.restype = c_int64

        lib.vista_verify_topk_l2_avx512.argtypes = [
            POINTER(c_int32),
            c_int32,
            POINTER(c_int32),
            c_int32,
            POINTER(c_int32),
            c_int32,
            POINTER(c_int64),
            POINTER(c_int64),
        ]
        lib.vista_verify_topk_l2_avx512.restype = c_int32

        lib.vista_facet_init_40b.argtypes = [
            POINTER(VistaFacetAccum40B),
            c_double,
            c_double,
            c_double,
            c_double,
        ]
        lib.vista_facet_init_40b.restype = c_int32

        lib.vista_facet_merge_40b.argtypes = [
            POINTER(VistaFacetAccum40B),
            POINTER(VistaFacetAccum40B),
            POINTER(VistaFacetAccum40B),
        ]
        lib.vista_facet_merge_40b.restype = c_int32

        lib.vista_facet_insert_delete_40b.argtypes = [
            POINTER(VistaFacetAccum40B),
            c_double,
            c_double,
            c_int32,
        ]
        lib.vista_facet_insert_delete_40b.restype = c_int32

        lib.vista_facet_check_budget_40b.argtypes = [
            POINTER(VistaFacetAccum40B),
            c_double,
            c_double,
            POINTER(c_double),
        ]
        lib.vista_facet_check_budget_40b.restype = c_int32

        lib.vista_check_softmax_merge_exact_q.argtypes = [c_int64] * 16
        lib.vista_check_softmax_merge_exact_q.restype = c_int32

        lib.vista_check_facet_budget_exact_q.argtypes = [c_int64] * 14
        lib.vista_check_facet_budget_exact_q.restype = c_int32

        lib.vista_sha256_canonical.argtypes = [POINTER(c_uint8), c_size_t, POINTER(c_char)]
        lib.vista_sha256_canonical.restype = None

    def abi_version(self) -> int:
        return int(self._lib.vista_abi_version())

    def sizeof_facet_accum(self) -> int:
        return int(self._lib.vista_sizeof_facet_accum())

    def koalabear_prime(self) -> int:
        return int(self._lib.vista_koalabear_prime())

    def dot_i32(self, w: Sequence[int], x: Sequence[int]) -> int:
        d = len(w)
        if len(x) != d:
            raise ValueError(f"Dimension mismatch: {d} vs {len(x)}")
        if d == 0:
            return 0
        arr_w = (c_int32 * d)(*w)
        arr_x = (c_int32 * d)(*x)
        return int(self._lib.vista_dot_i32_avx512(arr_w, arr_x, d))

    def rpf_verify_buckets(
        self,
        vectors: Sequence[Sequence[int]],
        normals: Sequence[Sequence[int]],
        taus: Sequence[int],
        expected_right: Sequence[bool],
    ) -> tuple[bool, list[int], int]:
        n = len(vectors)
        if n == 0:
            return True, [], 0
        d = len(vectors[0])
        flat_v = (c_int32 * (n * d))(*(v for vec in vectors for v in vec))
        flat_n = (c_int32 * (n * d))(*(v for norm in normals for v in norm))
        arr_tau = (c_int64 * n)(*taus)
        arr_exp = (c_uint8 * n)(*(1 if b else 0 for b in expected_right))
        out_dots = (c_int64 * n)()
        fail_cnt = c_int32(0)
        rc = int(
            self._lib.vista_rpf_verify_buckets_avx512(
                flat_v, flat_n, arr_tau, arr_exp, n, d, out_dots, ctypes.byref(fail_cnt)
            )
        )
        return rc == 1, [int(out_dots[i]) for i in range(n)], int(fail_cnt.value)

    def rpf_verify_single_plane_raw(
        self,
        flat_vectors: ctypes.Array[c_int32],
        n_vectors: int,
        d: int,
        normal_arr: ctypes.Array[c_int32],
        tau: int,
        expected_arr: ctypes.Array[c_uint8],
        out_dots: ctypes.Array[c_int64] | None = None,
    ) -> tuple[bool, int]:
        fail_cnt = c_int32(0)
        rc = int(
            self._lib.vista_rpf_verify_single_plane_avx512(
                flat_vectors,
                n_vectors,
                d,
                normal_arr,
                tau,
                expected_arr,
                out_dots,
                ctypes.byref(fail_cnt),
            )
        )
        return rc == 1, int(fail_cnt.value)

    def folded_pca_verify(
        self,
        P: Sequence[Sequence[int]],
        u: Sequence[int],
        x: Sequence[int],
        tau: int,
    ) -> tuple[bool, list[int], list[int], int, int, bool]:
        k = len(P)
        d = len(x)
        flat_p = (c_int32 * (k * d))(*(v for row in P for v in row)) if (k * d) > 0 else None
        arr_u = (c_int32 * k)(*u) if k > 0 else None
        arr_x = (c_int32 * d)(*x) if d > 0 else None
        out_folded = (c_int64 * d)() if d > 0 else None
        out_proj = (c_int64 * k)() if k > 0 else None
        out_fdot = c_int64(0)
        out_pdot = c_int64(0)
        out_gr = c_uint8(0)
        rc = int(
            self._lib.vista_folded_pca_verify_avx512(
                flat_p,
                k,
                d,
                arr_u,
                arr_x,
                tau,
                out_folded,
                out_proj,
                ctypes.byref(out_fdot),
                ctypes.byref(out_pdot),
                ctypes.byref(out_gr),
            )
        )
        folded_list = [int(out_folded[i]) for i in range(d)] if out_folded is not None else []
        proj_list = [int(out_proj[i]) for i in range(k)] if out_proj is not None else []
        return (
            rc == 1,
            folded_list,
            proj_list,
            int(out_fdot.value),
            int(out_pdot.value),
            bool(out_gr.value),
        )

    def koalabear_grand_product(
        self,
        alpha: int,
        hashes: Sequence[int],
        active: Sequence[bool] | None = None,
    ) -> int:
        n = len(hashes)
        if n == 0:
            return 1
        arr_h = (c_uint32 * n)(*(int(h) & 0xFFFFFFFF for h in hashes))
        arr_a = (c_uint8 * n)(*(1 if b else 0 for b in active)) if active is not None else None
        return int(
            self._lib.vista_koalabear_grand_product_avx512(int(alpha) & 0xFFFFFFFF, arr_h, arr_a, n)
        )

    def koalabear_grand_product_raw(
        self,
        alpha: int,
        hashes_arr: ctypes.Array[c_uint32],
        active_arr: ctypes.Array[c_uint8] | None,
        n_slots: int,
    ) -> int:
        return int(
            self._lib.vista_koalabear_grand_product_avx512(
                int(alpha) & 0xFFFFFFFF, hashes_arr, active_arr, n_slots
            )
        )

    def sq_l2_i32(self, q: Sequence[int], x: Sequence[int]) -> int:
        d = len(q)
        if len(x) != d:
            raise ValueError(f"Dimension mismatch: {d} vs {len(x)}")
        if d == 0:
            return 0
        arr_q = (c_int32 * d)(*q)
        arr_x = (c_int32 * d)(*x)
        return int(self._lib.vista_sq_l2_i32_avx512(arr_q, arr_x, d))

    def verify_topk_l2(
        self,
        query: Sequence[int],
        returned_vecs: Sequence[Sequence[int]],
        unselected_vecs: Sequence[Sequence[int]],
    ) -> tuple[bool, list[int], list[int]]:
        d = len(query)
        k = len(returned_vecs)
        nu = len(unselected_vecs)
        arr_q = (c_int32 * d)(*query) if d > 0 else None
        arr_ret = (
            (c_int32 * (k * d))(*(v for vec in returned_vecs for v in vec)) if (k * d) > 0 else None
        )
        arr_uns = (
            (c_int32 * (nu * d))(*(v for vec in unselected_vecs for v in vec))
            if (nu * d) > 0
            else None
        )
        out_rd = (c_int64 * k)() if k > 0 else None
        out_ud = (c_int64 * nu)() if nu > 0 else None
        rc = int(
            self._lib.vista_verify_topk_l2_avx512(arr_q, d, arr_ret, k, arr_uns, nu, out_rd, out_ud)
        )
        ret_d = [int(out_rd[i]) for i in range(k)] if out_rd is not None else []
        uns_d = [int(out_ud[i]) for i in range(nu)] if out_ud is not None else []
        return rc == 1, ret_d, uns_d

    def verify_topk_l2_raw(
        self,
        query_arr: ctypes.Array[c_int32],
        d: int,
        ret_arr: ctypes.Array[c_int32],
        k: int,
        unsel_arr: ctypes.Array[c_int32],
        n_unselected: int,
        out_ret_dists: ctypes.Array[c_int64] | None = None,
        out_unsel_dists: ctypes.Array[c_int64] | None = None,
    ) -> bool:
        rc = int(
            self._lib.vista_verify_topk_l2_avx512(
                query_arr, d, ret_arr, k, unsel_arr, n_unselected, out_ret_dists, out_unsel_dists
            )
        )
        return rc == 1

    def facet_init_40b(
        self, score: float, value: float, v_min: float, v_max: float
    ) -> VistaFacetAccum40B:
        acc = VistaFacetAccum40B()
        rc = int(self._lib.vista_facet_init_40b(ctypes.byref(acc), score, value, v_min, v_max))
        if rc != 1:
            raise ValueError(
                f"Invalid facet init parameters: score={score}, value={value}, "
                f"range=[{v_min}, {v_max}]"
            )
        return acc

    def facet_merge_40b(self, a: VistaFacetAccum40B, b: VistaFacetAccum40B) -> VistaFacetAccum40B:
        out = VistaFacetAccum40B()
        rc = int(
            self._lib.vista_facet_merge_40b(ctypes.byref(a), ctypes.byref(b), ctypes.byref(out))
        )
        if rc != 1:
            raise ValueError("Invalid VistaFacetAccum40B inputs to facet_merge_40b")
        return out

    def facet_insert_delete_40b(
        self, acc: VistaFacetAccum40B, score: float, value: float, is_delete: bool
    ) -> bool:
        rc = int(
            self._lib.vista_facet_insert_delete_40b(
                ctypes.byref(acc), score, value, 1 if is_delete else 0
            )
        )
        return rc == 1

    def facet_check_budget_40b(
        self, obs: VistaFacetAccum40B, w_omit: float, eps: float
    ) -> tuple[bool, float]:
        err_bound = c_double(0.0)
        rc = int(
            self._lib.vista_facet_check_budget_40b(
                ctypes.byref(obs), w_omit, eps, ctypes.byref(err_bound)
            )
        )
        return rc == 1, float(err_bound.value)

    def check_softmax_merge_exact_q(
        self,
        w1: Fraction,
        s1: Fraction,
        w2: Fraction,
        s2: Fraction,
        sc1: Fraction,
        sc2: Fraction,
        w_exp: Fraction,
        s_exp: Fraction,
    ) -> bool:
        rc = int(
            self._lib.vista_check_softmax_merge_exact_q(
                w1.numerator,
                w1.denominator,
                s1.numerator,
                s1.denominator,
                w2.numerator,
                w2.denominator,
                s2.numerator,
                s2.denominator,
                sc1.numerator,
                sc1.denominator,
                sc2.numerator,
                sc2.denominator,
                w_exp.numerator,
                w_exp.denominator,
                s_exp.numerator,
                s_exp.denominator,
            )
        )
        return rc == 1

    def check_facet_budget_exact_q(
        self,
        w_obs: Fraction,
        s_obs: Fraction,
        w_omit: Fraction,
        s_omit: Fraction,
        v_min: Fraction,
        v_max: Fraction,
        eps: Fraction,
    ) -> bool:
        rc = int(
            self._lib.vista_check_facet_budget_exact_q(
                w_obs.numerator,
                w_obs.denominator,
                s_obs.numerator,
                s_obs.denominator,
                w_omit.numerator,
                w_omit.denominator,
                s_omit.numerator,
                s_omit.denominator,
                v_min.numerator,
                v_min.denominator,
                v_max.numerator,
                v_max.denominator,
                eps.numerator,
                eps.denominator,
            )
        )
        return rc == 1

    def sha256_canonical(self, data: bytes) -> str:
        n = len(data)
        buf = (c_uint8 * n).from_buffer_copy(data) if n > 0 else None
        out = (c_char * 65)()
        self._lib.vista_sha256_canonical(buf, n, out)
        return bytes(out[:64]).decode("ascii")


_CACHED_CORE: NativeCore | None = None


def get_native_core() -> NativeCore:
    """Return a cached NativeCore handle to vistacert_core.dll."""
    global _CACHED_CORE
    if _CACHED_CORE is None:
        _CACHED_CORE = NativeCore()
    return _CACHED_CORE
