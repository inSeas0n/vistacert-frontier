"""40-byte overflow-safe online max-shifted softmax facet engine & VA5 verify-repair loop."""

from __future__ import annotations

import math
from collections import defaultdict
from collections.abc import Mapping, Sequence
from fractions import Fraction

from vistacert.ir import (
    FacetCert,
    RPFIndexCert,
    VectorRecord,
    VerificationReport,
    sha256_canonical_hex,
)
from vistacert.native_bridge import NativeCore, VistaFacetAccum40B, get_native_core


def init_facet_accum_40b(
    score: float,
    value: float,
    v_min: float,
    v_max: float,
    *,
    use_native: bool = True,
    native: NativeCore | None = None,
) -> VistaFacetAccum40B:
    """Initialize a 40-byte VistaFacetAccum40B from a single (score, value) observation."""
    if not (
        math.isfinite(score)
        and math.isfinite(value)
        and math.isfinite(v_min)
        and math.isfinite(v_max)
    ):
        raise ValueError("Non-finite input to init_facet_accum_40b")
    if v_min > v_max or value < v_min or value > v_max:
        raise ValueError(f"Out-of-range value {value} not in [{v_min}, {v_max}] (ATK-11)")
    if use_native:
        core = native if native is not None else get_native_core()
        return core.facet_init_40b(score, value, v_min, v_max)
    return VistaFacetAccum40B(m=score, W=1.0, S=value, v_min=v_min, v_max=v_max)


def merge_facet_accum_40b(
    a: VistaFacetAccum40B,
    b: VistaFacetAccum40B,
    *,
    use_native: bool = True,
    native: NativeCore | None = None,
) -> VistaFacetAccum40B:
    """VA4b: Overflow-safe max-shifted merge of two 40-byte softmax accumulators."""
    if use_native:
        core = native if native is not None else get_native_core()
        return core.facet_merge_40b(a, b)
    for x in (a.m, a.W, a.S, a.v_min, a.v_max, b.m, b.W, b.S, b.v_min, b.v_max):
        if not math.isfinite(x):
            raise ValueError("Non-finite field in merge_facet_accum_40b")
    if not (a.W > 0.0 and b.W > 0.0) or a.v_min > a.v_max or b.v_min > b.v_max:
        raise ValueError("Invalid accumulator bounds in merge_facet_accum_40b")
    m_new = a.m if a.m >= b.m else b.m
    sa = math.exp(a.m - m_new)
    sb = math.exp(b.m - m_new)
    return VistaFacetAccum40B(
        m=m_new,
        W=sa * a.W + sb * b.W,
        S=sa * a.S + sb * b.S,
        v_min=min(a.v_min, b.v_min),
        v_max=max(a.v_max, b.v_max),
    )


def insert_facet_o1_40b(
    acc: VistaFacetAccum40B,
    score: float,
    value: float,
    *,
    use_native: bool = True,
    native: NativeCore | None = None,
) -> bool:
    """VA4c: O(1) incremental insert into a 40-byte VistaFacetAccum40B."""
    if use_native:
        core = native if native is not None else get_native_core()
        return core.facet_insert_delete_40b(acc, score, value, is_delete=False)
    if not (math.isfinite(score) and math.isfinite(value)) or not (acc.W > 0.0):
        return False
    if value < acc.v_min or value > acc.v_max:
        return False
    if score <= acc.m:
        dw = math.exp(score - acc.m)
        acc.W += dw
        acc.S += dw * value
    else:
        scale = math.exp(acc.m - score)
        acc.W = acc.W * scale + 1.0
        acc.S = acc.S * scale + value
        acc.m = score
    return math.isfinite(acc.W) and math.isfinite(acc.S) and acc.W > 0.0


def delete_facet_o1_40b(
    acc: VistaFacetAccum40B,
    score: float,
    value: float,
    *,
    use_native: bool = True,
    native: NativeCore | None = None,
) -> bool:
    """VA4c: O(1) ordinary non-anchor delete from a 40-byte VistaFacetAccum40B."""
    if use_native:
        core = native if native is not None else get_native_core()
        return core.facet_insert_delete_40b(acc, score, value, is_delete=True)
    if not (math.isfinite(score) and math.isfinite(value)) or not (acc.W > 0.0):
        return False
    if score > acc.m or value < acc.v_min or value > acc.v_max:
        return False
    dw = math.exp(score - acc.m)
    new_w = acc.W - dw
    new_s = acc.S - dw * value
    if not (math.isfinite(new_w) and math.isfinite(new_s) and new_w > 0.0):
        return False
    acc.W = new_w
    acc.S = new_s
    return True


def verify_softmax_merge_rescaled(
    a: VistaFacetAccum40B,
    b: VistaFacetAccum40B,
    claimed: VistaFacetAccum40B,
    *,
    tol: float = 1e-9,
    use_native: bool = True,
    native: NativeCore | None = None,
) -> VerificationReport:
    """Verify a claimed shard merge against exact max-shifted rescaling (blocks BUG3/ATK-08)."""
    errors: list[str] = []
    checks: dict[str, bool] = {
        "inputs_valid": True,
        "anchor_match": True,
        "rescaled_weight_match": True,
        "rescaled_sum_match": True,
        "range_match": True,
    }
    try:
        expected = merge_facet_accum_40b(a, b, use_native=use_native, native=native)
    except ValueError as exc:
        checks["inputs_valid"] = False
        errors.append(str(exc))
        return VerificationReport(ok=False, checks=checks, errors=tuple(errors), details={})

    for x in (claimed.m, claimed.W, claimed.S, claimed.v_min, claimed.v_max):
        if not math.isfinite(x):
            checks["inputs_valid"] = False
            errors.append("Non-finite claimed merge field")
            return VerificationReport(ok=False, checks=checks, errors=tuple(errors), details={})

    if abs(claimed.m - expected.m) > tol * (1.0 + abs(expected.m)):
        checks["anchor_match"] = False
        errors.append(f"Anchor mismatch: claimed={claimed.m} vs expected={expected.m} (ATK-08)")
    if abs(claimed.W - expected.W) > tol * (1.0 + abs(expected.W)):
        checks["rescaled_weight_match"] = False
        errors.append(
            f"Unrescaled/corrupted W: claimed={claimed.W} vs expected={expected.W} (BUG3/ATK-08)"
        )
    if abs(claimed.S - expected.S) > tol * (1.0 + abs(expected.S)):
        checks["rescaled_sum_match"] = False
        errors.append(
            f"Unrescaled/corrupted S: claimed={claimed.S} vs expected={expected.S} (BUG3/ATK-08)"
        )
    if abs(claimed.v_min - expected.v_min) > tol * (1.0 + abs(expected.v_min)) or abs(
        claimed.v_max - expected.v_max
    ) > tol * (1.0 + abs(expected.v_max)):
        checks["range_match"] = False
        errors.append("Facet [v_min, v_max] mismatch on merge")

    ok = all(checks.values()) and not errors
    return VerificationReport(
        ok=ok,
        checks=checks,
        errors=tuple(errors),
        details={
            "expected_ratio": expected.S / expected.W,
            "claimed_ratio": claimed.S / claimed.W if claimed.W > 0 else float("nan"),
        },
    )


def check_facet_budget_exact_q(
    w_obs: Fraction,
    s_obs: Fraction,
    w_omit: Fraction,
    s_omit: Fraction,
    v_min: Fraction,
    v_max: Fraction,
    eps: Fraction,
) -> bool:
    """Exact cross-multiplied VA5 verifier matching Lean checkFacetErrorBudget bit-for-bit."""
    if w_obs <= 0 or w_omit < 0 or eps < 0 or v_min > v_max:
        return False
    if s_obs < w_obs * v_min or s_obs > w_obs * v_max:
        return False
    if s_omit < w_omit * v_min or s_omit > w_omit * v_max:
        return False
    return w_omit * (v_max - v_min) <= eps * (w_obs + w_omit)


def _make_facet_cert(
    *,
    facet: str,
    acc: VistaFacetAccum40B,
    w_omit: float,
    eps: float,
    repair_rounds: int,
    observed_count: int,
    total_count: int,
    w_omit_lower_bound: float | None,
    exact_q: dict[str, tuple[int, int]] | None,
    index_cert_sha256: str | None,
    use_native: bool,
    native: NativeCore | None,
) -> FacetCert:
    if use_native:
        core = native if native is not None else get_native_core()
        certified, err_bound = core.facet_check_budget_40b(acc, w_omit, eps)
    else:
        w_total = acc.W + w_omit
        err_bound = (w_omit / w_total) * (acc.v_max - acc.v_min) if w_total > 0 else float("inf")
        certified = (
            acc.W > 0.0
            and w_omit >= 0.0
            and eps >= 0.0
            and acc.v_min <= acc.v_max
            and err_bound <= eps
        )
    y_obs = acc.S / acc.W
    placeholder = FacetCert(
        facet=facet,
        m=acc.m,
        W=acc.W,
        S=acc.S,
        v_min=acc.v_min,
        v_max=acc.v_max,
        y_obs=y_obs,
        w_omit=w_omit,
        err_bound=err_bound,
        eps=eps,
        certified=certified,
        repair_rounds=repair_rounds,
        observed_count=observed_count,
        total_count=total_count,
        exact_q=exact_q,
        w_omit_lower_bound=w_omit_lower_bound,
        index_cert_sha256=index_cert_sha256,
        cert_sha256="",
    )
    digest = sha256_canonical_hex(placeholder.digest_payload())
    return FacetCert(
        facet=placeholder.facet,
        m=placeholder.m,
        W=placeholder.W,
        S=placeholder.S,
        v_min=placeholder.v_min,
        v_max=placeholder.v_max,
        y_obs=placeholder.y_obs,
        w_omit=placeholder.w_omit,
        err_bound=placeholder.err_bound,
        eps=placeholder.eps,
        certified=placeholder.certified,
        repair_rounds=placeholder.repair_rounds,
        observed_count=placeholder.observed_count,
        total_count=placeholder.total_count,
        exact_q=placeholder.exact_q,
        w_omit_lower_bound=placeholder.w_omit_lower_bound,
        index_cert_sha256=placeholder.index_cert_sha256,
        cert_sha256=digest,
    )


def aggregate_facets_certified(
    records: Sequence[VectorRecord],
    scores_by_id: Mapping[int, float],
    *,
    eps: float = 0.05,
    initial_scan_per_facet: int = 4,
    scan_step: int = 4,
    index_cert: RPFIndexCert | None = None,
    use_native: bool = True,
    native: NativeCore | None = None,
) -> dict[str, FacetCert]:
    """Certified grouped semantic-facet online softmax aggregation with VA5 verify-repair loop."""
    if not math.isfinite(eps) or eps < 0.0:
        raise ValueError(f"eps must be finite and >= 0, got {eps}")
    if initial_scan_per_facet <= 0 or scan_step <= 0:
        raise ValueError("initial_scan_per_facet and scan_step must be >= 1")

    by_facet: dict[str, list[VectorRecord]] = defaultdict(list)
    for rec in records:
        if rec.record_id not in scores_by_id:
            raise ValueError(f"Missing relevance score for record_id {rec.record_id}")
        s_val = float(scores_by_id[rec.record_id])
        if not math.isfinite(s_val):
            raise ValueError(f"Non-finite score for record_id {rec.record_id}")
        by_facet[rec.facet].append(rec)

    idx_sha = index_cert.cert_sha256 if index_cert is not None else None
    results: dict[str, FacetCert] = {}

    for facet in sorted(by_facet.keys()):
        group = by_facet[facet]
        vals = [float(r.value) for r in group]
        v_min = min(vals)
        v_max = max(vals)

        # Sort descending by relevance score (deterministic tie-break by record_id)
        ordered = sorted(
            group,
            key=lambda r: (-float(scores_by_id[r.record_id]), r.record_id),
        )
        n_total = len(ordered)
        obs_n = min(initial_scan_per_facet, n_total)

        first = ordered[0]
        acc = init_facet_accum_40b(
            float(scores_by_id[first.record_id]),
            float(first.value),
            v_min,
            v_max,
            use_native=use_native,
            native=native,
        )
        for i in range(1, obs_n):
            rec = ordered[i]
            ok_ins = insert_facet_o1_40b(
                acc,
                float(scores_by_id[rec.record_id]),
                float(rec.value),
                use_native=use_native,
                native=native,
            )
            if not ok_ins:
                raise RuntimeError(f"Failed O(1) insert for record {rec.record_id}")

        repair_rounds = 0
        while True:
            rem = n_total - obs_n
            if rem == 0:
                w_omit_upper = 0.0
                w_omit_true = 0.0
            else:
                # Omitted items have score <= last observed item -> sound deterministic UB
                last_score = float(scores_by_id[ordered[obs_n - 1].record_id])
                w_omit_upper = float(rem) * math.exp(last_score - acc.m)
                w_omit_true = sum(
                    math.exp(float(scores_by_id[ordered[j].record_id]) - acc.m)
                    for j in range(obs_n, n_total)
                )
                # Ensure w_omit_upper >= w_omit_true even under FP rounding
                if w_omit_upper < w_omit_true:
                    w_omit_upper = w_omit_true

            if use_native:
                core = native if native is not None else get_native_core()
                is_cert, _ = core.facet_check_budget_40b(acc, w_omit_upper, eps)
            else:
                eb = (w_omit_upper / (acc.W + w_omit_upper)) * (acc.v_max - acc.v_min)
                is_cert = eb <= eps

            if is_cert or rem == 0:
                results[facet] = _make_facet_cert(
                    facet=facet,
                    acc=acc,
                    w_omit=w_omit_upper,
                    eps=eps,
                    repair_rounds=repair_rounds,
                    observed_count=obs_n,
                    total_count=n_total,
                    w_omit_lower_bound=w_omit_true,
                    exact_q=None,
                    index_cert_sha256=idx_sha,
                    use_native=use_native,
                    native=native,
                )
                break

            # Verify-and-repair: expand per-facet scan until VA5 error bound <= eps
            repair_rounds += 1
            next_obs = min(n_total, obs_n + scan_step * (1 << min(repair_rounds - 1, 6)))
            for i in range(obs_n, next_obs):
                rec = ordered[i]
                ok_ins = insert_facet_o1_40b(
                    acc,
                    float(scores_by_id[rec.record_id]),
                    float(rec.value),
                    use_native=use_native,
                    native=native,
                )
                if not ok_ins:
                    raise RuntimeError(f"Failed O(1) repair insert for record {rec.record_id}")
            obs_n = next_obs

    return results


def verify_facet_cert(
    cert: FacetCert,
    *,
    records_for_facet: Sequence[VectorRecord] | None = None,
    scores_by_id: Mapping[int, float] | None = None,
    index_cert: RPFIndexCert | None = None,
    use_native: bool = True,
    native: NativeCore | None = None,
) -> VerificationReport:
    """Fail-closed verifier for VA4/VA5 facet certs (blocks ATK-09..ATK-12)."""
    errors: list[str] = []
    checks: dict[str, bool] = {
        "cert_digest": True,
        "index_binding": True,
        "finite_and_positive": True,
        "value_range_bounds": True,
        "w_omit_consistency": True,
        "va5_error_envelope": True,
        "exact_q_parity": True,
    }

    if cert.cert_sha256 != sha256_canonical_hex(cert.digest_payload()):
        checks["cert_digest"] = False
        errors.append("FacetCert cert_sha256 mismatch (ATK-12)")

    if index_cert is not None and cert.index_cert_sha256 != index_cert.cert_sha256:
        checks["index_binding"] = False
        errors.append("FacetCert not bound to index_cert.cert_sha256")

    fields = (
        cert.m,
        cert.W,
        cert.S,
        cert.v_min,
        cert.v_max,
        cert.y_obs,
        cert.w_omit,
        cert.err_bound,
        cert.eps,
    )
    if any(not math.isfinite(x) for x in fields):
        checks["finite_and_positive"] = False
        errors.append("Non-finite field in FacetCert (ATK-11)")
        return VerificationReport(ok=False, checks=checks, errors=tuple(errors), details={})

    if not (cert.W > 0.0) or cert.w_omit < 0.0 or cert.eps < 0.0:
        checks["finite_and_positive"] = False
        errors.append(
            f"Invalid positivity: W={cert.W}, w_omit={cert.w_omit}, eps={cert.eps} (ATK-11)"
        )

    if cert.v_min > cert.v_max:
        checks["value_range_bounds"] = False
        errors.append(f"Inverted range v_min={cert.v_min} > v_max={cert.v_max} (ATK-11)")

    lo = cert.W * cert.v_min
    hi = cert.W * cert.v_max
    tol = 1e-11 * (1.0 + abs(lo) + abs(hi))
    if cert.W > 0.0 and (cert.S < lo - tol or cert.S > hi + tol):
        checks["value_range_bounds"] = False
        errors.append(f"Weighted sum S={cert.S} outside [W*v_min, W*v_max]=[{lo}, {hi}] (ATK-11)")

    if cert.W > 0.0:
        expected_y = cert.S / cert.W
        if abs(cert.y_obs - expected_y) > 1e-9 * (1.0 + abs(expected_y)):
            checks["value_range_bounds"] = False
            errors.append(f"Declared y_obs={cert.y_obs} != S/W={expected_y}")

    # Anti-forgery check on w_omit (blocks BUG5 / ATK-10)
    if cert.w_omit_lower_bound is not None:
        if not math.isfinite(cert.w_omit_lower_bound) or cert.w_omit_lower_bound < 0.0:
            checks["w_omit_consistency"] = False
            errors.append("Invalid w_omit_lower_bound")
        elif cert.w_omit + 1e-12 < cert.w_omit_lower_bound:
            checks["w_omit_consistency"] = False
            errors.append(
                f"Forged underestimated w_omit={cert.w_omit} < true lower bound "
                f"{cert.w_omit_lower_bound} (BUG5/ATK-10)"
            )

    if records_for_facet is not None and scores_by_id is not None:
        for r in records_for_facet:
            rv = float(r.value)
            if rv < cert.v_min - 1e-12 or rv > cert.v_max + 1e-12:
                checks["value_range_bounds"] = False
                errors.append(
                    f"Record {r.record_id} value={rv} outside "
                    f"[{cert.v_min}, {cert.v_max}] (ATK-11)"
                )
        # Verify true omitted mass against total full-corpus softmax weight at anchor cert.m
        if records_for_facet:
            w_full_at_m = sum(
                math.exp(float(scores_by_id[r.record_id]) - cert.m) for r in records_for_facet
            )
            true_omit_mass = max(0.0, w_full_at_m - cert.W)
            if cert.w_omit + 1e-9 * (1.0 + w_full_at_m) < true_omit_mass:
                checks["w_omit_consistency"] = False
                errors.append(
                    f"Forged underestimated w_omit={cert.w_omit} < true omitted mass "
                    f"{true_omit_mass} (BUG5/ATK-10)"
                )

    # VA5 error-envelope gate (blocks BUG4 / ATK-09)
    acc = VistaFacetAccum40B(m=cert.m, W=cert.W, S=cert.S, v_min=cert.v_min, v_max=cert.v_max)
    if use_native:
        core = native if native is not None else get_native_core()
        ok_budget, eb_c = core.facet_check_budget_40b(acc, cert.w_omit, cert.eps)
    else:
        w_tot = cert.W + cert.w_omit
        eb_c = (cert.w_omit / w_tot) * (cert.v_max - cert.v_min) if w_tot > 0 else float("inf")
        ok_budget = (
            cert.W > 0.0
            and cert.w_omit >= 0.0
            and cert.eps >= 0.0
            and cert.v_min <= cert.v_max
            and eb_c <= cert.eps
        )

    if not ok_budget or not cert.certified:
        checks["va5_error_envelope"] = False
        errors.append(
            f"VA5 error budget violated: err_bound={eb_c} > eps={cert.eps} "
            "or uncertified (BUG4/ATK-09)"
        )
    elif abs(cert.err_bound - eb_c) > 1e-9 * (1.0 + abs(eb_c)):
        checks["va5_error_envelope"] = False
        errors.append(f"Declared err_bound={cert.err_bound} != computed {eb_c}")

    # Optional exact rational cross-check (bit-exact with Lean RatQ & C++ I128)
    if cert.exact_q is not None:
        required_keys = ("w_obs", "s_obs", "w_omit", "s_omit", "v_min", "v_max", "eps")
        if not all(k in cert.exact_q for k in required_keys):
            checks["exact_q_parity"] = False
            errors.append("Incomplete exact_q dictionary")
        else:
            q = {k: Fraction(cert.exact_q[k][0], cert.exact_q[k][1]) for k in required_keys}
            py_ok = check_facet_budget_exact_q(
                q["w_obs"], q["s_obs"], q["w_omit"], q["s_omit"], q["v_min"], q["v_max"], q["eps"]
            )
            if not py_ok:
                checks["exact_q_parity"] = False
                errors.append("Exact rational VA5 budget failed (ATK-09/10/11)")
            if use_native:
                core = native if native is not None else get_native_core()
                c_ok = core.check_facet_budget_exact_q(
                    q["w_obs"],
                    q["s_obs"],
                    q["w_omit"],
                    q["s_omit"],
                    q["v_min"],
                    q["v_max"],
                    q["eps"],
                )
                if c_ok != py_ok:
                    checks["exact_q_parity"] = False
                    errors.append("Native exact rational VA5 check diverged from Python")

    ok = all(checks.values()) and not errors
    return VerificationReport(
        ok=ok,
        checks=checks,
        errors=tuple(errors),
        details={"facet": cert.facet, "err_bound": eb_c, "eps": cert.eps},
    )
