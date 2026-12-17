"""Sequential Pure-Init Lean 4.37.0 kernel, negative-control, emitter & Z3 tests."""

from __future__ import annotations

import subprocess
from fractions import Fraction
from pathlib import Path

from proofs.symbolic.verify_vistacert_z3 import run_all_z3_checks
from vistacert.ir import VectorRecord
from vistacert.lean_emitter import (
    elaborate_lean_cert_source,
    emit_facet_budget_lean_cert,
    emit_query_topk_lean_cert,
    emit_rpf_tree_lean_cert,
)
from vistacert.shim import build_certified_rpf, query_certified_topk

REPO_ROOT = Path(__file__).resolve().parents[1]
LEAN_DIR = REPO_ROOT / "lean"


def test_z3_symbolic_suite_15_of_15() -> None:
    rep = run_all_z3_checks()
    assert rep["all_passed"] is True
    assert rep["passed"] == rep["total"] == 15


def test_lean_verify_axioms_zero_sorry_zero_classical_choice() -> None:
    proc = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "VerifyAxioms.lean",
        ],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
        timeout=120,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr
    out = proc.stdout + proc.stderr
    for forbidden in ("sorryAx", "Classical.choice", "Lean.ofReduceBool", "Lean.trustCompiler"):
        assert forbidden not in out, f"Forbidden axiom {forbidden} found in VerifyAxioms output"
    axiom_lines = [line for line in out.splitlines() if "VISTACert." in line]
    assert len(axiom_lines) >= 80


def test_lean_10_negative_controls_all_fail_kernel_elaboration() -> None:
    neg_files = sorted((LEAN_DIR / "neg").glob("neg_*.lean"))
    assert len(neg_files) == 10
    for nf in neg_files:
        proc = subprocess.run(
            [
                "lake",
                "env",
                "lean",
                "-D",
                "warningAsError=true",
                "-D",
                "warn.sorry=true",
                str(nf),
            ],
            cwd=str(LEAN_DIR),
            capture_output=True,
            text=True,
            timeout=60,
            check=False,
        )
        assert proc.returncode != 0, f"Negative control {nf.name} unexpectedly passed!"


def test_lean_certificate_emitter_elaborates_cleanly() -> None:
    recs = [
        VectorRecord(record_id=0, vector=(3, 1, 1, 0), facet="f0", value=Fraction(3, 1)),
        VectorRecord(record_id=1, vector=(0, 2, 1, 0), facet="f0", value=Fraction(4, 1)),
        VectorRecord(record_id=2, vector=(2, 0, 2, 1), facet="f1", value=Fraction(5, 1)),
        VectorRecord(record_id=3, vector=(-1, -2, 0, 1), facet="f1", value=Fraction(2, 1)),
    ]
    idx = build_certified_rpf(recs, num_trees=1, depth=2, seed=11)
    qc = query_certified_topk(idx, (2, 1, 1, 0), k=2, n_probes=4)

    rpf_src = emit_rpf_tree_lean_cert(idx, tree_idx=0)
    ok_rpf, out_rpf = elaborate_lean_cert_source(rpf_src, lean_dir=LEAN_DIR)
    assert ok_rpf, out_rpf

    q_src = emit_query_topk_lean_cert(qc, idx)
    ok_q, out_q = elaborate_lean_cert_source(q_src, lean_dir=LEAN_DIR)
    assert ok_q, out_q

    f_src = emit_facet_budget_lean_cert(
        Fraction(19, 1),
        Fraction(57, 1),
        Fraction(1, 1),
        Fraction(5, 1),
        Fraction(1, 1),
        Fraction(5, 1),
        Fraction(1, 4),
    )
    ok_f, out_f = elaborate_lean_cert_source(f_src, lean_dir=LEAN_DIR)
    assert ok_f, out_f
