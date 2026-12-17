"""Per-certificate Pure-Init Lean 4.37.0 proof-carrying script emitter."""

from __future__ import annotations

import subprocess
import tempfile
from collections.abc import Sequence
from fractions import Fraction
from pathlib import Path

from vistacert.ir import QueryTopKCert, RPFIndexCert


def _lean_int(z: int) -> str:
    return f"({z} : Int)" if z < 0 else str(z)


def _lean_int_list(xs: Sequence[int]) -> str:
    return "[" + ", ".join(_lean_int(int(x)) for x in xs) + "]"


def _lean_nat_list(xs: Sequence[int]) -> str:
    return "[" + ", ".join(str(int(x)) for x in xs) + "]"


def _lean_rat(q: Fraction) -> str:
    return f"⟨{_lean_int(q.numerator)}, {q.denominator}, by decide⟩"


def emit_rpf_tree_lean_cert(index_cert: RPFIndexCert, tree_idx: int = 0) -> str:
    """Emit a self-contained Lean 4.37.0 proof-carrying certificate for an RPF tree."""
    tree = index_cert.trees[tree_idx]
    lines: list[str] = [
        "import VISTACert",
        "",
        "namespace VISTACertEmitted",
        "open VISTACert",
        "",
        f"def emittedAlpha : Nat := {tree.alpha}",
        f"def emittedRawHashes : List Nat := {_lean_nat_list(index_cert.raw_hashes)}",
    ]

    bucket_terms: list[str] = []
    for b in tree.buckets:
        slot_terms = [f"({'true' if s.active else 'false'}, {s.record_hash})" for s in b.slots]
        bucket_terms.append("[" + ", ".join(slot_terms) + "]")
    lines.append("def emittedBuckets : List (List (Bool × Nat)) := [")
    for idx, bt in enumerate(bucket_terms):
        comma = "," if idx + 1 < len(bucket_terms) else ""
        lines.append(f"  {bt}{comma}")
    lines.append("]")
    lines.append("")
    lines.append(
        "theorem emitted_va2_multiset_conserved : "
        "checkMultisetConservation emittedAlpha emittedRawHashes emittedBuckets = true := by decide"
    )

    # Emit concrete VA1a hyperplane split proofs for every active record in every bucket
    split_idx = 0
    for b in tree.buckets:
        for s in b.slots:
            if not s.active or s.record_id is None:
                continue
            vec = index_cert.records_by_id[s.record_id].vector
            for lvl, hp in enumerate(tree.hyperplanes):
                exp = "true" if b.path_bits[lvl] else "false"
                lines.append(
                    f"theorem emitted_va1a_split_{split_idx} : "
                    f"checkHyperplaneSplit {_lean_int_list(hp.normal)} {_lean_int_list(vec)} "
                    f"{_lean_int(hp.tau)} {exp} = true := by decide"
                )
                split_idx += 1

    lines.append("")
    lines.append("end VISTACertEmitted")
    lines.append("")
    return "\n".join(lines)


def emit_query_topk_lean_cert(
    cert: QueryTopKCert,
    index_cert: RPFIndexCert,
) -> str:
    """Emit a self-contained Lean 4.37.0 proof-carrying certificate for a VA3 L2 top-k query."""
    if cert.metric != "l2":
        raise ValueError("Lean VA3 emitter currently emits exact squared-L2 certificates")
    ret_vecs = [index_cert.records_by_id[rid].vector for rid in cert.returned_ids]
    uns_vecs = [index_cert.records_by_id[rid].vector for rid in cert.unselected_ids]
    ret_lit = "[" + ", ".join(_lean_int_list(v) for v in ret_vecs) + "]"
    uns_lit = "[" + ", ".join(_lean_int_list(v) for v in uns_vecs) + "]"
    return "\n".join(
        [
            "import VISTACert",
            "",
            "namespace VISTACertEmitted",
            "open VISTACert",
            "",
            f"def emittedQuery : List Int := {_lean_int_list(cert.query)}",
            f"def emittedReturned : List (List Int) := {ret_lit}",
            f"def emittedUnselected : List (List Int) := {uns_lit}",
            "",
            "theorem emitted_va3_topk_dominant : "
            "checkTopKL2Dominance emittedQuery emittedReturned emittedUnselected "
            "= true := by decide",
            "",
            "end VISTACertEmitted",
            "",
        ]
    )


def emit_facet_budget_lean_cert(
    w_obs: Fraction,
    s_obs: Fraction,
    w_omit: Fraction,
    s_omit: Fraction,
    v_min: Fraction,
    v_max: Fraction,
    eps: Fraction,
) -> str:
    """Emit a self-contained Lean 4.37.0 proof-carrying certificate for a VA5 facet budget."""
    return "\n".join(
        [
            "import VISTACert",
            "",
            "namespace VISTACertEmitted",
            "open VISTACert",
            "",
            f"def emittedWObs : RatQ := {_lean_rat(w_obs)}",
            f"def emittedSObs : RatQ := {_lean_rat(s_obs)}",
            f"def emittedWOmit : RatQ := {_lean_rat(w_omit)}",
            f"def emittedSOmit : RatQ := {_lean_rat(s_omit)}",
            f"def emittedVMin : RatQ := {_lean_rat(v_min)}",
            f"def emittedVMax : RatQ := {_lean_rat(v_max)}",
            f"def emittedEps : RatQ := {_lean_rat(eps)}",
            "",
            "theorem emitted_va5_facet_certified : "
            "checkFacetErrorBudget emittedWObs emittedSObs emittedWOmit emittedSOmit "
            "emittedVMin emittedVMax emittedEps = true := by decide",
            "",
            "end VISTACertEmitted",
            "",
        ]
    )


def elaborate_lean_cert_source(
    lean_source: str,
    *,
    lean_dir: Path | None = None,
    timeout_sec: int = 60,
) -> tuple[bool, str]:
    """Elaborate an emitted Lean 4.37.0 certificate script via lake env lean (fail-closed)."""
    root = lean_dir if lean_dir is not None else Path(__file__).resolve().parents[2] / "lean"
    with tempfile.TemporaryDirectory(prefix="vistacert_lean_") as tmp_dir:
        cert_file = Path(tmp_dir) / "EmittedCert.lean"
        cert_file.write_text(lean_source, encoding="utf-8", newline="\n")
        proc = subprocess.run(
            [
                "lake",
                "env",
                "lean",
                "-D",
                "warningAsError=true",
                "-D",
                "warn.sorry=true",
                str(cert_file),
            ],
            cwd=str(root),
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
        output = (proc.stdout + "\n" + proc.stderr).strip()
        return proc.returncode == 0, output
