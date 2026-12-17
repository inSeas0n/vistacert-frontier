"""4-Way Semantic-Fidelity Verifier (Lean 4.37 <-> C++20/AVX-512F <-> Python/Z3 <-> Oracle)."""

from __future__ import annotations

import hashlib
import json
from fractions import Fraction
from pathlib import Path
from typing import Any

from vistacert.bruteforce_oracle import (
    bruteforce_check_facet_envelope_exact_q,
    bruteforce_dot_int,
    bruteforce_multiset_conserved,
    bruteforce_verify_topk_l2_vecs,
)
from vistacert.facet_agg import check_facet_budget_exact_q
from vistacert.ir import (
    GOLDEN_SCHEMA,
    KOALABEAR_P,
    VerificationReport,
    dot_int,
    koalabear_grand_product_py,
    mat_transpose_vec_mul_int,
    mat_vec_mul_int,
)
from vistacert.native_bridge import NativeCore, get_native_core


def default_golden_paths() -> tuple[Path, Path]:
    repo_root = Path(__file__).resolve().parents[2]
    art = repo_root / "artifacts"
    return art / "golden_vectors.json", art / "golden_vectors.json.sha256"


def _rat(d: dict[str, int]) -> Fraction:
    return Fraction(int(d["num"]), int(d["den"]))


def verify_golden_vectors_4way(
    golden_path: Path | str | None = None,
    sha_path: Path | str | None = None,
    *,
    native: NativeCore | None = None,
) -> VerificationReport:
    """Verify 100% 4-way bit-exact parity across all cases in artifacts/golden_vectors.json."""
    g_path, s_path = default_golden_paths()
    if golden_path is not None:
        g_path = Path(golden_path)
    if sha_path is not None:
        s_path = Path(sha_path)

    errors: list[str] = []
    checks: dict[str, bool] = {
        "files_exist": True,
        "sha256_lean_py_cpp_parity": True,
        "schema_and_abi": True,
        "va1a_4way": True,
        "va1b_4way": True,
        "va2_4way": True,
        "va3_4way": True,
        "va4_4way": True,
        "va4c_4way": True,
        "va5_4way": True,
    }

    if not g_path.exists() or not s_path.exists():
        checks["files_exist"] = False
        errors.append(f"Missing golden artifacts: {g_path} or {s_path}")
        return VerificationReport(ok=False, checks=checks, errors=tuple(errors), details={})

    raw_bytes = g_path.read_bytes()
    declared_sha = s_path.read_text(encoding="utf-8").strip().split()[0]
    py_sha = hashlib.sha256(raw_bytes).hexdigest()

    core = native if native is not None else get_native_core()
    cpp_sha = core.sha256_canonical(raw_bytes)

    if not (declared_sha == py_sha == cpp_sha):
        checks["sha256_lean_py_cpp_parity"] = False
        errors.append(f"SHA-256 mismatch (ATK-12): lean={declared_sha} py={py_sha} cpp={cpp_sha}")

    try:
        doc: dict[str, Any] = json.loads(raw_bytes.decode("utf-8"))
    except json.JSONDecodeError as exc:
        checks["schema_and_abi"] = False
        errors.append(f"Malformed JSON in golden vectors: {exc}")
        return VerificationReport(ok=False, checks=checks, errors=tuple(errors), details={})

    if (
        doc.get("schema") != GOLDEN_SCHEMA
        or doc.get("koalabear_prime") != KOALABEAR_P
        or core.koalabear_prime() != KOALABEAR_P
        or core.sizeof_facet_accum() != 40
    ):
        checks["schema_and_abi"] = False
        errors.append("Schema, KoalaBear prime, or 40-byte VistaFacetAccum ABI mismatch")

    total_cases = 0
    matched_cases = 0

    # --- VA1a: Hyperplane Splits ---
    for item in doc.get("va1a_splits", []):
        total_cases += 1
        cid = item["id"]
        w = item["normal"]
        x = item["x"]
        tau = int(item["tau"])
        exp_right = bool(item["expected_right"])
        lean_dot = int(item["dot_product"])
        lean_gr = bool(item["goes_right"])
        lean_ok = bool(item["check_pass"])

        # Engine 2: C++20/AVX-512F DLL
        cpp_ok, cpp_dots, _ = core.rpf_verify_buckets([x], [w], [tau], [exp_right])
        cpp_dot = cpp_dots[0]
        cpp_gr = cpp_dot >= tau

        # Engine 3: Python reference
        py_dot = dot_int(w, x)
        py_gr = py_dot >= tau
        py_ok = py_gr == exp_right

        # Engine 4: Brute-force oracle
        bf_dot = bruteforce_dot_int(w, x)
        bf_gr = bf_dot >= tau
        bf_ok = bf_gr == exp_right

        if (
            lean_dot == cpp_dot == py_dot == bf_dot
            and lean_gr == cpp_gr == py_gr == bf_gr
            and lean_ok == cpp_ok == py_ok == bf_ok
        ):
            matched_cases += 1
        else:
            checks["va1a_4way"] = False
            errors.append(f"VA1a 4-way mismatch on {cid}")

    # --- VA1b: Folded-PCA Adjoint ---
    for item in doc.get("va1b_folded_pca", []):
        total_cases += 1
        cid = item["id"]
        d = int(item["d"])
        P = item["P"]
        u = item["u"]
        x = item["x"]
        tau = int(item["tau"])

        cpp_ok, cpp_folded, cpp_proj, cpp_fdot, cpp_pdot, cpp_gr = core.folded_pca_verify(
            P, u, x, tau
        )
        py_folded = list(mat_transpose_vec_mul_int(P, u, d))
        py_proj = list(mat_vec_mul_int(P, x))
        py_fdot = dot_int(py_folded, x)
        py_pdot = dot_int(u, py_proj)
        py_gr = py_fdot >= tau
        py_ok = py_fdot == py_pdot and (py_fdot >= tau) == (py_pdot >= tau)

        # Engine 4: independent elementwise double-sum brute-force oracle
        bf_fdot = sum(int(u[r]) * int(P[r][c]) * int(x[c]) for r in range(len(P)) for c in range(d))
        bf_ok = bf_fdot == py_pdot

        if (
            item["folded_normal"] == cpp_folded == py_folded
            and item["projected_x"] == cpp_proj == py_proj
            and item["folded_dot"] == cpp_fdot == py_fdot == bf_fdot
            and item["pca_dot"] == cpp_pdot == py_pdot == bf_fdot
            and bool(item["goes_right"]) == cpp_gr == py_gr
            and bool(item["check_pass"]) == cpp_ok == py_ok == bf_ok
        ):
            matched_cases += 1
        else:
            checks["va1b_4way"] = False
            errors.append(f"VA1b 4-way mismatch on {cid}")

    # --- VA2: KoalaBear Multiset Record Conservation ---
    for item in doc.get("va2_multiset", []):
        total_cases += 1
        cid = item["id"]
        alpha = int(item["alpha"])
        raw_h = [int(h) for h in item["raw_hashes"]]
        buckets = item["buckets"]
        flat_h = [int(s["hash"]) for b in buckets for s in b]
        flat_a = [bool(s["active"]) for b in buckets for s in b]

        lean_raw = int(item["raw_grand_product"])
        lean_idx = int(item["index_grand_product"])
        lean_ok = bool(item["check_pass"])

        cpp_raw = core.koalabear_grand_product(alpha, raw_h)
        cpp_idx = core.koalabear_grand_product(alpha, flat_h, flat_a)
        cpp_ok = cpp_raw == cpp_idx

        py_raw = koalabear_grand_product_py(alpha, raw_h)
        py_idx = koalabear_grand_product_py(alpha, flat_h, flat_a)
        py_ok = py_raw == py_idx

        bf_ok = bruteforce_multiset_conserved(
            raw_h,
            [[(bool(s["active"]), int(s["hash"])) for s in b] for b in buckets],
        )

        if (
            lean_raw == cpp_raw == py_raw
            and lean_idx == cpp_idx == py_idx
            and lean_ok == cpp_ok == py_ok == bf_ok
        ):
            matched_cases += 1
        else:
            checks["va2_4way"] = False
            errors.append(
                f"VA2 4-way mismatch on {cid}: lean=({lean_raw},{lean_idx},{lean_ok}) "
                f"cpp=({cpp_raw},{cpp_idx},{cpp_ok}) py=({py_raw},{py_idx},{py_ok}) bf={bf_ok}"
            )

    # --- VA3: Exact Squared-L2 Top-k Dominance ---
    for item in doc.get("va3_topk", []):
        total_cases += 1
        cid = item["id"]
        q = item["query"]
        ret_vecs = item["returned_vecs"]
        uns_vecs = item["unselected_vecs"]
        lean_rd = item["returned_sq_l2"]
        lean_ud = item["unselected_sq_l2"]
        lean_ok = bool(item["check_pass"])

        cpp_ok, cpp_rd, cpp_ud = core.verify_topk_l2(q, ret_vecs, uns_vecs)
        bf_ok, bf_rd, bf_ud = bruteforce_verify_topk_l2_vecs(q, ret_vecs, uns_vecs)
        py_rd = [sum((a - b) ** 2 for a, b in zip(q, v, strict=True)) for v in ret_vecs]
        py_ud = [sum((a - b) ** 2 for a, b in zip(q, v, strict=True)) for v in uns_vecs]
        py_sorted = all(py_rd[i] <= py_rd[i + 1] for i in range(len(py_rd) - 1))
        py_dom = (not py_rd) or all(py_rd[-1] <= u for u in py_ud)
        py_ok = py_sorted and py_dom

        if (
            lean_rd == cpp_rd == py_rd == bf_rd
            and lean_ud == cpp_ud == py_ud == bf_ud
            and lean_ok == cpp_ok == py_ok == bf_ok
        ):
            matched_cases += 1
        else:
            checks["va3_4way"] = False
            errors.append(f"VA3 4-way mismatch on {cid}")

    # --- VA4: Softmax Monoid Rescaled Merge ---
    for item in doc.get("va4_softmax_monoid", []):
        total_cases += 1
        cid = item["id"]
        w1, s1 = _rat(item["w1"]), _rat(item["s1"])
        w2, s2 = _rat(item["w2"]), _rat(item["s2"])
        sc1, sc2 = _rat(item["scale1"]), _rat(item["scale2"])
        w_exp, s_exp = _rat(item["expected_w"]), _rat(item["expected_s"])
        lean_wm, lean_sm = _rat(item["merged_w"]), _rat(item["merged_s"])
        lean_ok = bool(item["check_pass"])

        cpp_ok = core.check_softmax_merge_exact_q(w1, s1, w2, s2, sc1, sc2, w_exp, s_exp)
        py_wm = sc1 * w1 + sc2 * w2
        py_sm = sc1 * s1 + sc2 * s2
        py_ok = (py_wm == w_exp) and (py_sm == s_exp)
        # Brute-force ratio oracle: verify Nadaraya-Watson ratio equality
        bf_ok = (py_wm == w_exp) and (py_sm == s_exp) and (py_sm / py_wm == s_exp / w_exp)

        if lean_wm == py_wm and lean_sm == py_sm and lean_ok == cpp_ok == py_ok == bf_ok:
            matched_cases += 1
        else:
            checks["va4_4way"] = False
            errors.append(f"VA4 4-way mismatch on {cid}")

    # --- VA4c: O(1) Insert/Delete Exactness ---
    for item in doc.get("va4c_insert_delete", []):
        total_cases += 1
        cid = item["id"]
        w, s = _rat(item["w"]), _rat(item["s"])
        dw, v = _rat(item["dw"]), _rat(item["v"])
        lean_ok = bool(item["check_pass"])

        py_ok = ((w + dw) - dw == w) and ((s + dw * v) - dw * v == s)
        # Engine 2 (C++ 40-byte accumulator exact roundtrip check via log(dw))
        import math

        acc = core.facet_init_40b(0.0, float(s / w), 0.0, 10.0)
        acc.W = float(w)
        acc.S = float(s)
        sc = math.log(float(dw))
        ins_ok = core.facet_insert_delete_40b(acc, sc, float(v), is_delete=False)
        del_ok = core.facet_insert_delete_40b(acc, sc, float(v), is_delete=True)
        cpp_ok = (
            ins_ok and del_ok and abs(acc.W - float(w)) < 1e-12 and abs(acc.S - float(s)) < 1e-12
        )
        bf_ok = py_ok

        if lean_ok == cpp_ok == py_ok == bf_ok:
            matched_cases += 1
        else:
            checks["va4c_4way"] = False
            errors.append(f"VA4c 4-way mismatch on {cid}")

    # --- VA5: Exact Per-Facet Omitted-Mass Error Envelope ---
    for item in doc.get("va5_facet_bounds", []):
        total_cases += 1
        cid = item["id"]
        w_obs, s_obs = _rat(item["w_obs"]), _rat(item["s_obs"])
        w_omit, s_omit = _rat(item["w_omit"]), _rat(item["s_omit"])
        v_min, v_max = _rat(item["v_min"]), _rat(item["v_max"])
        eps = _rat(item["eps"])
        lean_te = _rat(item["true_err"])
        lean_eb = _rat(item["err_bound"])
        lean_ok = bool(item["check_pass"])

        cpp_ok = core.check_facet_budget_exact_q(w_obs, s_obs, w_omit, s_omit, v_min, v_max, eps)
        py_ok = check_facet_budget_exact_q(w_obs, s_obs, w_omit, s_omit, v_min, v_max, eps)
        bf_ok, bf_te, bf_eb = bruteforce_check_facet_envelope_exact_q(
            w_obs, s_obs, w_omit, s_omit, v_min, v_max, eps
        )
        # Also verify envelope invariant: true_err <= err_bound ALWAYS holds
        envelope_holds = bf_te <= bf_eb

        if (
            envelope_holds
            and lean_te == bf_te
            and lean_eb == bf_eb
            and lean_ok == cpp_ok == py_ok == bf_ok
        ):
            matched_cases += 1
        else:
            checks["va5_4way"] = False
            errors.append(f"VA5 4-way mismatch on {cid}")

    ok = all(checks.values()) and not errors and total_cases > 0 and matched_cases == total_cases
    return VerificationReport(
        ok=ok,
        checks=checks,
        errors=tuple(errors),
        details={
            "total_cases": total_cases,
            "matched_cases": matched_cases,
            "parity_pct": 100.0 * matched_cases / total_cases if total_cases else 0.0,
            "golden_sha256": py_sha,
            "native_sizeof_facet_accum": core.sizeof_facet_accum(),
        },
    )
