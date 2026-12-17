"""Independent Exact Brute-Force Linear Scan & Full-Corpus Facet Aggregation Oracle.

Zero reliance on RPF trees, AVX-512F SIMD, or truncated online scans. Serves as Engine 4
in VISTACert's 4-way semantic-fidelity guard (SCI = inf closure).
"""

from __future__ import annotations

import math
from collections import defaultdict
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from fractions import Fraction

from vistacert.ir import KOALABEAR_P, VectorRecord


@dataclass(frozen=True)
class BruteForceFacetResult:
    facet: str
    count: int
    m: float
    W: float
    S: float
    y_exact: float
    v_min: float
    v_max: float


def bruteforce_dot_int(w: Sequence[int], x: Sequence[int]) -> int:
    acc = 0
    for i in range(min(len(w), len(x))):
        acc += int(w[i]) * int(x[i])
    return acc


def bruteforce_sq_l2_int(q: Sequence[int], x: Sequence[int]) -> int:
    acc = 0
    for i in range(min(len(q), len(x))):
        d = int(q[i]) - int(x[i])
        acc += d * d
    return acc


def bruteforce_multiset_conserved(
    raw_hashes: Sequence[int],
    buckets: Sequence[Sequence[tuple[bool, int]]],
) -> bool:
    """Direct multiset-frequency equality oracle (independent of KoalaBear grand products!)."""
    raw_counts: dict[int, int] = defaultdict(int)
    for h in raw_hashes:
        raw_counts[int(h) % KOALABEAR_P] += 1

    active_counts: dict[int, int] = defaultdict(int)
    for b in buckets:
        for active, h in b:
            if active:
                active_counts[int(h) % KOALABEAR_P] += 1

    return dict(raw_counts) == dict(active_counts)


def bruteforce_topk_l2(
    query: Sequence[int],
    records: Sequence[VectorRecord],
    k: int,
) -> list[tuple[int, int]]:
    """Full linear-scan exact squared-L2 top-k: returns [(sq_l2, record_id), ...]."""
    scored = [(bruteforce_sq_l2_int(query, r.vector), r.record_id) for r in records]
    scored.sort(key=lambda pair: (pair[0], pair[1]))
    return scored[:k]


def bruteforce_verify_topk_l2_vecs(
    query: Sequence[int],
    returned_vecs: Sequence[Sequence[int]],
    unselected_vecs: Sequence[Sequence[int]],
) -> tuple[bool, list[int], list[int]]:
    """Independent brute-force top-k dominance verifier over raw candidate vectors."""
    ret_d = [bruteforce_sq_l2_int(query, v) for v in returned_vecs]
    uns_d = [bruteforce_sq_l2_int(query, v) for v in unselected_vecs]
    sorted_ok = all(ret_d[i] <= ret_d[i + 1] for i in range(len(ret_d) - 1))
    dom_ok = True
    if ret_d:
        for rd in ret_d:
            for ud in uns_d:
                if rd > ud:
                    dom_ok = False
    return (sorted_ok and dom_ok), ret_d, uns_d


def bruteforce_facet_softmax_exact(
    records: Sequence[VectorRecord],
    scores_by_id: Mapping[int, float],
) -> dict[str, BruteForceFacetResult]:
    """Full-corpus zero-truncation exact per-facet Nadaraya-Watson softmax oracle."""
    by_facet: dict[str, list[VectorRecord]] = defaultdict(list)
    for r in records:
        by_facet[r.facet].append(r)

    out: dict[str, BruteForceFacetResult] = {}
    for facet in sorted(by_facet.keys()):
        grp = by_facet[facet]
        scores = [float(scores_by_id[r.record_id]) for r in grp]
        vals = [float(r.value) for r in grp]
        m = max(scores)
        w_sum = 0.0
        s_sum = 0.0
        for sc, val in zip(scores, vals, strict=True):
            ew = math.exp(sc - m)
            w_sum += ew
            s_sum += ew * val
        out[facet] = BruteForceFacetResult(
            facet=facet,
            count=len(grp),
            m=m,
            W=w_sum,
            S=s_sum,
            y_exact=s_sum / w_sum,
            v_min=min(vals),
            v_max=max(vals),
        )
    return out


def bruteforce_global_topk_facets(
    records: Sequence[VectorRecord],
    scores_by_id: Mapping[int, float],
    global_k: int,
) -> dict[str, float]:
    """Uncertified global top-k baseline aggregator (demonstrates facet starvation!)."""
    ordered = sorted(
        records,
        key=lambda r: (-float(scores_by_id[r.record_id]), r.record_id),
    )
    topk = ordered[:global_k]
    by_facet: dict[str, list[VectorRecord]] = defaultdict(list)
    for r in topk:
        by_facet[r.facet].append(r)

    out: dict[str, float] = {}
    for facet, grp in by_facet.items():
        scores = [float(scores_by_id[r.record_id]) for r in grp]
        m = max(scores)
        w = sum(math.exp(float(scores_by_id[r.record_id]) - m) for r in grp)
        s = sum(math.exp(float(scores_by_id[r.record_id]) - m) * float(r.value) for r in grp)
        out[facet] = s / w
    return out


def bruteforce_check_facet_envelope_exact_q(
    w_obs: Fraction,
    s_obs: Fraction,
    w_omit: Fraction,
    s_omit: Fraction,
    v_min: Fraction,
    v_max: Fraction,
    eps: Fraction,
) -> tuple[bool, Fraction, Fraction]:
    """Direct exact-ratio oracle computing true_err = |y_true - y_obs| and err_bound."""
    w_true = w_obs + w_omit
    y_obs = s_obs / w_obs
    y_true = (s_obs + s_omit) / w_true
    true_err = abs(y_true - y_obs)
    err_bound = (w_omit / w_true) * (v_max - v_min)
    valid = (
        w_obs > 0
        and w_omit >= 0
        and eps >= 0
        and v_min <= v_max
        and w_obs * v_min <= s_obs <= w_obs * v_max
        and w_omit * v_min <= s_omit <= w_omit * v_max
        and err_bound <= eps
    )
    return valid, true_err, err_bound
