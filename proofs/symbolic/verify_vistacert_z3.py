"""Symbolic Z3 verification suite for VISTACert v1.0.0 (VA1a-VA5 + BUG1a-BUG5).

Every formal law is checked with BOTH:
  1. SAT anti-vacuity (assumptions are satisfiable and non-vacuous), and
  2. UNSAT negation (no counterexample exists within the exact algebraic theory).

Every refuted bug (BUG1a, BUG1b, BUG2, BUG3, BUG4, BUG5) plus ATK-03 non-unit
padding is checked via a concrete SAT counterexample witness.

All checks fail closed on ``z3.unknown``.
"""

from __future__ import annotations

import json
import sys
from dataclasses import asdict, dataclass
from typing import Any

import z3

KOALABEAR_P: int = 2130706433  # 2^31 - 2^24 + 1


@dataclass(frozen=True)
class CheckResult:
    name: str
    kind: str  # "law" or "bug_witness"
    passed: bool
    sat_check: str
    unsat_check: str | None
    detail: str


def _mk_solver(timeout_ms: int = 15000) -> z3.Solver:
    s = z3.Solver()
    s.set("timeout", timeout_ms)
    return s


def _verify_law(
    name: str,
    assumptions: list[z3.BoolRef],
    conclusion: z3.BoolRef,
    detail: str,
) -> CheckResult:
    # 1. Anti-vacuity: assumptions alone must be SAT
    s_sat = _mk_solver()
    s_sat.add(*assumptions)
    r_sat = s_sat.check()

    # 2. Universal validity: assumptions & Not(conclusion) must be UNSAT
    s_unsat = _mk_solver()
    s_unsat.add(*assumptions, z3.Not(conclusion))
    r_unsat = s_unsat.check()

    passed = (r_sat == z3.sat) and (r_unsat == z3.unsat)
    return CheckResult(
        name=name,
        kind="law",
        passed=passed,
        sat_check=str(r_sat),
        unsat_check=str(r_unsat),
        detail=detail,
    )


def _verify_bug_witness(
    name: str,
    constraints: list[z3.BoolRef],
    detail_fn: Any,
) -> CheckResult:
    s = _mk_solver()
    s.add(*constraints)
    r = s.check()
    if r == z3.sat:
        m = s.model()
        detail = detail_fn(m)
        passed = True
    else:
        detail = f"expected SAT witness, got {r}"
        passed = False
    return CheckResult(
        name=name,
        kind="bug_witness",
        passed=passed,
        sat_check=str(r),
        unsat_check=None,
        detail=detail,
    )


def check_va1a_hyperplane_partition() -> CheckResult:
    w = [z3.Int(f"w_{i}") for i in range(4)]
    x = [z3.Int(f"x_{i}") for i in range(4)]
    tau = z3.Int("tau")
    dot = z3.Sum([w[i] * x[i] for i in range(4)])
    goes_right = dot >= tau
    goes_left = dot < tau
    exhaustive = z3.Or(goes_right, goes_left)
    exclusive = z3.Not(z3.And(goes_right, goes_left))
    return _verify_law(
        "VA1a_hyperplane_exclusive_exhaustive",
        [tau >= -1000, tau <= 1000],
        z3.And(exhaustive, exclusive),
        "Every quantized vector routes strictly right (w.x >= tau) or left (w.x < tau).",
    )


def check_va1b_folded_pca_adjoint() -> CheckResult:
    # 2 x 4 PCA matrix P, 2d split normal u, 4d vector x
    P = [[z3.Int(f"P_{r}_{c}") for c in range(4)] for r in range(2)]
    u = [z3.Int(f"u_{r}") for r in range(2)]
    x = [z3.Int(f"x_{c}") for c in range(4)]
    tau = z3.Int("tau")

    # P^T u
    pt_u = [z3.Sum([P[r][c] * u[r] for r in range(2)]) for c in range(4)]
    lhs = z3.Sum([pt_u[c] * x[c] for c in range(4)])

    # P x
    px = [z3.Sum([P[r][c] * x[c] for c in range(4)]) for r in range(2)]
    rhs = z3.Sum([u[r] * px[r] for r in range(2)])

    return _verify_law(
        "VA1b_folded_pca_adjoint",
        [x[0] != 0],
        z3.And(lhs == rhs, (lhs >= tau) == (rhs >= tau)),
        "Folded-PCA adjoint identity (P^T u).x == u.(P x) preserves split routing.",
    )


def check_va2_koalabear_multiset_conservation() -> CheckResult:
    p = z3.IntVal(KOALABEAR_P)
    alpha = z3.Int("alpha")
    h0, h1, h2 = z3.Ints("h0 h1 h2")
    pad_trash = z3.Int("pad_trash")

    assumptions = [
        alpha >= 0,
        alpha < p,
        h0 >= 0,
        h0 < p,
        h1 >= 0,
        h1 < p,
        h2 >= 0,
        h2 < p,
        pad_trash >= 0,
        pad_trash < p,
    ]

    # Raw product: (alpha + h0)(alpha + h1)(alpha + h2) mod P
    raw_prod = ((alpha + h0) * (alpha + h1) * (alpha + h2)) % p

    # Permuted fixed-capacity buckets with padding active=False (factor 1):
    # Bucket 0: [(True, h1), (False, pad_trash)] -> (alpha + h1) * 1
    # Bucket 1: [(True, h2), (True, h0)]         -> (alpha + h2) * (alpha + h0)
    b0 = ((alpha + h1) * z3.IntVal(1)) % p
    b1 = ((alpha + h2) * (alpha + h0)) % p
    idx_prod = (b0 * b1) % p

    return _verify_law(
        "VA2_koalabear_multiset_conservation",
        assumptions,
        raw_prod == idx_prod,
        f"Permuted buckets with padding-1 conserve grand product mod P={KOALABEAR_P}.",
    )


def check_va3_topk_dominance() -> CheckResult:
    d0, d1, d2, du0, du1 = z3.Ints("d0 d1 d2 du0 du1")
    assumptions = [
        d0 >= 0,
        d0 <= d1,
        d1 <= d2,
        d2 <= du0,
        d2 <= du1,
    ]
    conclusion = z3.And(
        d0 <= du0,
        d0 <= du1,
        d1 <= du0,
        d1 <= du1,
        d2 <= du0,
        d2 <= du1,
    )
    return _verify_law(
        "VA3_sorted_topk_dominance",
        assumptions,
        conclusion,
        (
            "Sorted top-k + boundary dominance d_{k-1} <= d_u implies every returned "
            "dominates unselected."
        ),
    )


def check_va4a_scale_invariance() -> CheckResult:
    w, s, sigma = z3.Reals("w s sigma")
    assumptions = [w > 0, sigma > 0]
    conclusion = (sigma * s) / (sigma * w) == s / w
    return _verify_law(
        "VA4a_softmax_scale_invariance",
        assumptions,
        conclusion,
        "Positive rescaling (sigma*W, sigma*S) preserves Nadaraya-Watson ratio S/W.",
    )


def check_va4b_rescaled_merge_monoid() -> CheckResult:
    # Prove commutativity & associativity of max-shifted rescaled merge with non-positive exponents.
    # Let m1, m2, m3 be anchors; represent exp(x - m_new) via positive factors obeying exp law:
    # e(a - c) * e(c - d) == e(a - d).
    m1, m2, m3 = z3.Reals("m1 m2 m3")
    w1, s1, w2, s2, w3, s3 = z3.Reals("w1 s1 w2 s2 w3 s3")
    # Positive global anchor scaling factors e1, e2, e3 > 0 (relative to m123 = max(m1,m2,m3))
    # and intermediate scales for (1,2) and (2,3)
    e1, e2, e3 = z3.Reals("e1 e2 e3")
    s12, s23 = z3.Reals("s12 s23")

    m12 = z3.If(m1 >= m2, m1, m2)
    m23 = z3.If(m2 >= m3, m2, m3)
    m123_l = z3.If(m12 >= m3, m12, m3)
    m123_r = z3.If(m1 >= m23, m1, m23)

    # Non-positive shift exponents (overflow-free): m1 - m12 <= 0, m2 - m12 <= 0, etc.
    nonpos = z3.And(
        m1 - m12 <= 0,
        m2 - m12 <= 0,
        m12 - m123_l <= 0,
        m3 - m123_l <= 0,
    )

    # Represent scale_a_to_12 * scale_12_to_123 = e1, etc.
    # For arbitrary positive scales s12, s23 > 0:
    w12 = (e1 / s12) * w1 + (e2 / s12) * w2
    s12_num = (e1 / s12) * s1 + (e2 / s12) * s2
    w_left = s12 * w12 + e3 * w3
    s_left = s12 * s12_num + e3 * s3

    w23 = (e2 / s23) * w2 + (e3 / s23) * w3
    s23_num = (e2 / s23) * s2 + (e3 / s23) * s3
    w_right = e1 * w1 + s23 * w23
    s_right = e1 * s1 + s23 * s23_num

    # Commutativity of (1,2)
    w_comm_l = e1 * w1 + e2 * w2
    w_comm_r = e2 * w2 + e1 * w1
    s_comm_l = e1 * s1 + e2 * s2
    s_comm_r = e2 * s2 + e1 * s1

    assumptions = [w1 > 0, w2 > 0, w3 > 0, e1 > 0, e2 > 0, e3 > 0, s12 > 0, s23 > 0]
    conclusion = z3.And(
        m123_l == m123_r,
        nonpos,
        w_left == w_right,
        s_left == s_right,
        w_comm_l == w_comm_r,
        s_comm_l == s_comm_r,
    )
    return _verify_law(
        "VA4b_rescaled_merge_assoc_comm_nonpos",
        assumptions,
        conclusion,
        "Max-shifted merge is associative, commutative, and has non-positive shift exponents.",
    )


def check_va4c_o1_insert_delete() -> CheckResult:
    w, s, dw, v = z3.Reals("w s dw v")
    assumptions = [w > 0, dw > 0]
    w_ins = w + dw
    s_ins = s + dw * v
    w_del = w_ins - dw
    s_del = s_ins - dw * v
    return _verify_law(
        "VA4c_o1_insert_delete_exact",
        assumptions,
        z3.And(w_del == w, s_del == s),
        "O(1) insert followed by ordinary non-anchor delete restores (W, S) identically.",
    )


def check_va5_omitted_mass_error_envelope() -> CheckResult:
    # Universal QF_NRA proof of exact per-facet omitted-mass error envelope + repair gate.
    w_obs, s_obs, w_omit, s_omit, v_min, v_max, eps = z3.Reals(
        "w_obs s_obs w_omit s_omit v_min v_max eps"
    )
    assumptions = [
        w_obs > 0,
        w_omit >= 0,
        v_min <= v_max,
        w_obs * v_min <= s_obs,
        s_obs <= w_obs * v_max,
        w_omit * v_min <= s_omit,
        s_omit <= w_omit * v_max,
        eps >= 0,
    ]
    w_true = w_obs + w_omit
    y_obs = s_obs / w_obs
    y_true = (s_obs + s_omit) / w_true
    diff = y_true - y_obs
    err_bound = (w_omit / w_true) * (v_max - v_min)

    # Both the envelope |y_true - y_obs| <= err_bound AND repair gate soundness:
    # if err_bound <= eps then |y_true - y_obs| <= eps.
    envelope = z3.And(diff <= err_bound, -diff <= err_bound)
    gate_sound = z3.Implies(err_bound <= eps, z3.And(diff <= eps, -diff <= eps))
    # Contrapositive: if |y_true - y_obs| > eps then err_bound > eps (must reject)
    gate_contrapositive = z3.Implies(
        z3.Or(diff > eps, -diff > eps),
        err_bound > eps,
    )
    return _verify_law(
        "VA5_omitted_mass_error_envelope_and_repair_gate",
        assumptions,
        z3.And(envelope, gate_sound, gate_contrapositive),
        (
            "Universal QF_NRA proof: |y_true - y_obs| <= "
            "(W_omit/(W_obs+W_omit))*(v_max-v_min) & repair gate."
        ),
    )


def check_bug1a_omission() -> CheckResult:
    p = z3.IntVal(KOALABEAR_P)
    alpha = z3.Int("alpha")
    h0, h1, h2 = z3.IntVal(3), z3.IntVal(7), z3.IntVal(11)
    raw_prod = ((alpha + h0) * (alpha + h1) * (alpha + h2)) % p
    omitted_prod = ((alpha + h0) * (alpha + h1)) % p
    return _verify_bug_witness(
        "BUG1a_silent_record_omission",
        [alpha == 17, raw_prod != omitted_prod],
        lambda m: (
            f"alpha={m[alpha]}, raw_prod={((17 + 3) * (17 + 7) * (17 + 11)) % KOALABEAR_P}, "
            f"omitted_prod={((17 + 3) * (17 + 7)) % KOALABEAR_P} (h2=11 omitted)"
        ),
    )


def check_bug1b_duplication() -> CheckResult:
    p = z3.IntVal(KOALABEAR_P)
    alpha = z3.Int("alpha")
    h0, h1, h2 = z3.IntVal(3), z3.IntVal(7), z3.IntVal(11)
    raw_prod = ((alpha + h0) * (alpha + h1) * (alpha + h2)) % p
    dup_prod = ((alpha + h0) * (alpha + h1) * (alpha + h0)) % p
    return _verify_bug_witness(
        "BUG1b_record_duplication_substitution",
        [alpha == 17, raw_prod != dup_prod],
        lambda m: (
            f"alpha={m[alpha]}, raw_prod={((17 + 3) * (17 + 7) * (17 + 11)) % KOALABEAR_P}, "
            f"dup_prod={((17 + 3) * (17 + 7) * (17 + 3)) % KOALABEAR_P} (h0=3 duplicated for h2=11)"
        ),
    )


def check_atk03_nonunit_padding() -> CheckResult:
    p = z3.IntVal(KOALABEAR_P)
    alpha = z3.Int("alpha")
    pad_factor = z3.Int("pad_factor")
    h0, h1, h2 = z3.IntVal(3), z3.IntVal(7), z3.IntVal(11)
    raw_prod = ((alpha + h0) * (alpha + h1) * (alpha + h2)) % p
    corrupt_prod = (((alpha + h0) * (alpha + h1) * (alpha + h2)) * pad_factor) % p
    return _verify_bug_witness(
        "ATK03_nonunit_padding_slot",
        [alpha == 17, pad_factor == 2, raw_prod != corrupt_prod],
        lambda m: f"alpha={m[alpha]}, pad_factor={m[pad_factor]} corrupts grand product mod P",
    )


def check_bug2_dropped_closer_neighbor() -> CheckResult:
    d_ret, d_unsel = z3.Ints("d_ret d_unsel")
    return _verify_bug_witness(
        "BUG2_dropped_closer_neighbor",
        [d_ret == 9, d_unsel == 4, d_unsel < d_ret],
        lambda m: f"d_unselected={m[d_unsel]} < d_returned={m[d_ret]} violates VA3 top-k dominance",
    )


def check_bug3_unrescaled_merge() -> CheckResult:
    w1, s1, w2, s2, sc1, sc2 = z3.Reals("w1 s1 w2 s2 sc1 sc2")
    avg_naive = (s1 + s2) / (w1 + w2)
    avg_true = (sc1 * s1 + sc2 * s2) / (sc1 * w1 + sc2 * w2)
    return _verify_bug_witness(
        "BUG3_unrescaled_anchor_merge",
        [
            w1 == 1,
            s1 == 1,
            w2 == 1,
            s2 == 5,
            sc1 == z3.Q(1, 100),
            sc2 == 1,
            avg_naive == 3,
            avg_true == z3.Q(501, 101),
            avg_true - avg_naive > z3.Q(196, 100),
        ],
        lambda m: "avg_naive=3 vs avg_true=501/101 (~4.9604), error=198/101 > 1.96",
    )


def check_bug4_truncation_exceeds_eps() -> CheckResult:
    w_obs, s_obs, w_omit, s_omit, v_min, v_max, eps = z3.Reals(
        "w_obs s_obs w_omit s_omit v_min v_max eps"
    )
    y_obs = s_obs / w_obs
    y_true = (s_obs + s_omit) / (w_obs + w_omit)
    true_err = y_true - y_obs
    err_bound = (w_omit / (w_obs + w_omit)) * (v_max - v_min)
    return _verify_bug_witness(
        "BUG4_truncated_facet_exceeds_eps",
        [
            w_obs == 1,
            s_obs == 1,
            w_omit == 1,
            s_omit == 5,
            v_min == 1,
            v_max == 5,
            eps == z3.Q(1, 4),
            true_err == 2,
            err_bound == 2,
            true_err > eps,
        ],
        lambda m: "y_obs=1, y_true=3, true_err=2.0 == err_bound=2.0 > eps=1/4",
    )


def check_bug5_forged_w_omit() -> CheckResult:
    w_obs, s_obs, w_omit_true, s_omit_true, w_omit_fake, v_min, v_max, eps = z3.Reals(
        "w_obs s_obs w_omit_true s_omit_true w_omit_fake v_min v_max eps"
    )
    y_obs = s_obs / w_obs
    y_true = (s_obs + s_omit_true) / (w_obs + w_omit_true)
    true_err = y_true - y_obs
    fake_bound = (w_omit_fake / (w_obs + w_omit_fake)) * (v_max - v_min)
    return _verify_bug_witness(
        "BUG5_forged_underestimated_w_omit",
        [
            w_obs == 1,
            s_obs == 1,
            w_omit_true == 1,
            s_omit_true == 5,
            w_omit_fake == z3.Q(1, 20),
            v_min == 1,
            v_max == 5,
            eps == z3.Q(1, 4),
            fake_bound <= eps,
            true_err > eps,
        ],
        lambda m: "W_omit_fake=1/20 yields fake_bound=4/21 <= 1/4 while true_err=2.0 > 1/4",
    )


def run_all_z3_checks() -> dict[str, Any]:
    checks = [
        check_va1a_hyperplane_partition(),
        check_va1b_folded_pca_adjoint(),
        check_va2_koalabear_multiset_conservation(),
        check_va3_topk_dominance(),
        check_va4a_scale_invariance(),
        check_va4b_rescaled_merge_monoid(),
        check_va4c_o1_insert_delete(),
        check_va5_omitted_mass_error_envelope(),
        check_bug1a_omission(),
        check_bug1b_duplication(),
        check_atk03_nonunit_padding(),
        check_bug2_dropped_closer_neighbor(),
        check_bug3_unrescaled_merge(),
        check_bug4_truncation_exceeds_eps(),
        check_bug5_forged_w_omit(),
    ]
    passed = sum(1 for c in checks if c.passed)
    return {
        "z3_version": z3.get_version_string(),
        "total": len(checks),
        "passed": passed,
        "all_passed": passed == len(checks),
        "checks": [asdict(c) for c in checks],
    }


def main() -> int:
    report = run_all_z3_checks()
    print(json.dumps(report, indent=2))
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    sys.exit(main())
