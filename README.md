<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="vistacert-frontier — Verified Results Overview" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar II · Silicon & ML](https://jordanendres.com/systems) · `SIMD, CUDA & Search` · Related: [`Cone-RaBitQ`](https://github.com/inSeas0n/Cone-RaBitQ) · [`ez-lattice`](https://github.com/inSeas0n/ez-lattice) · [`lattice-simd`](https://github.com/inSeas0n/lattice-simd) · [Agent Index](llms.txt) · [Full Catalog](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

> **Preprint (7 pp, CC-BY-4.0):** [Monograph & BibTeX](https://jordanendres.com/papers/vistacert-frontier) · [Preprint PDF](https://jordanendres.com/papers/vistacert-frontier.pdf) · TeX in [`paper/`](paper/main.tex)

# VISTACert v1.0.0

**Proof-Carrying Verifiable ANN Index Synthesis, Multiset Record Conservation, and Certified Online Softmax Semantic-Facet RAG Aggregation**

[![CI](https://github.com/inSeas0n/vistacert-frontier/actions/workflows/ci.yml/badge.svg)](https://github.com/inSeas0n/vistacert-frontier/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25315662.svg)](https://doi.org/10.5281/zenodo.25315662)
[![License: MIT](https://img.shields.io/badge/Code-MIT-blue.svg)](LICENSE)
[![Data & Proofs: CC0-1.0](https://img.shields.io/badge/Proofs%20%26%20Vectors-CC0--1.0-lightgrey.svg)](LICENSE-DATA-CC0)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-success.svg)](lean/lean-toolchain)
[![Z3 5.5.0](https://img.shields.io/badge/Z3-15%2F15%20Verified-success.svg)](proofs/symbolic/verify_vistacert_z3.py)

**Author:** Jordan D. Endres (Independent Researcher · [ORCID 0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X) · [jordanendres.com](https://jordanendres.com))

---

## Overview

`VISTACert` unifies two complementary 2026 frontier problems in trustworthy vector search and retrieval-augmented generation (RAG) into a single end-to-end proof-carrying framework running strictly on CPU (`0 B` GPU):

1. **Verifiable ANN Index Synthesis & Multiset Conservation (`VA1`–`VA3`, inspired by VISTA, arXiv:2612.03847):** Query-only proofs over a committed ANN index cannot detect records silently dropped or duplicated during index construction (`BUG1a`/`BUG1b`). `VISTACert` synthesizes fixed-capacity Random Projection Forests (`RPF`) with optional public folded-PCA linear maps satisfying $(P^T u) \cdot x = u \cdot (P x)$, commits every tree via order-independent **KoalaBear prime-field ($P = 2^{31} - 2^{24} + 1 = 2130706433$) grand products** with padding-`1` invariance, and binds query routing plus exact squared-L2 / inner-product top-k dominance (`VA3`) back to the canonical index digest.
2. **Certified Online Softmax Semantic-Facet RAG Aggregation (`VA4`–`VA5`, inspired by arXiv:2612.00507):** Global top-k vector retrieval starves minority semantic facets and lacks accuracy bounds (`BUG4`), while naive softmax shard merges overflow or corrupt differing anchors (`BUG3`). `VISTACert` implements a **`40`-byte overflow-safe mergeable max-shifted online softmax accumulator** `(m, W, S, v_min, v_max)` (`static_assert(sizeof(VistaFacetAccum) == 40)`), $O(1)$ incremental insert and ordinary non-anchor deletion (`VA4c`), and an exact cross-multiplied per-facet omitted-mass error envelope:
   $$|\hat{y}_{\mathrm{true}} - \hat{y}_{\mathrm{obs}}| \le \frac{W_{\mathrm{omit}}}{W_{\mathrm{obs}} + W_{\mathrm{omit}}} \cdot (v_{\max} - v_{\min})$$
   paired with a deterministic verify-and-repair execution gate (`VA5`, blocking `BUG4`/`BUG5`).
3. **4-Way Semantic-Fidelity Closure ($\mathrm{SCI} = \infty$ Guard):** Every formal law is cross-verified bit-for-bit across **Pure-`Init` Lean `4.37.0`** (`EmitGoldenVectors.lean`), a **compiled zero-dependency C++20/AVX-512F DLL** (`csrc/vistacert_core.cpp`), a **Pure-Python `Fraction`/Z3 reference mirror**, and an **independent exact brute-force linear scan & full-corpus facet oracle**.

---

## Formal & Empirical Verification Receipts (`v1.0.0`)

All checks run strictly CPU-only (`CUDA_VISIBLE_DEVICES=-1`, `0 B` GPU):

| Verification Gate | Result | Artifact / Command |
| :--- | :--- | :--- |
| **Pure-`Init` Lean `4.37.0` Proof Tower** | **`86 / 86` theorems audited**: `0` `sorryAx`, `0` `Classical.choice`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` Mathlib | [`lean/VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Lean Negative Controls (`rc = 1`)** | **`10 / 10`** false claims rejected on kernel elaboration | [`lean/neg/`](lean/neg) |
| **Z3 `5.5.0` Symbolic Suite** | **`15 / 15`** (`8/8` laws `SAT` anti-vacuity + `UNSAT` negation; `7/7` concrete bug witnesses) | [`proofs/symbolic/verify_vistacert_z3.py`](proofs/symbolic/verify_vistacert_z3.py) |
| **4-Way Golden Vector Parity** | **`24 / 24` (`100.0%`)** bit-exact across Lean `4.37.0` ↔ C++20/AVX-512F ↔ Python/Z3 ↔ Brute-Force (`sizeof == 40`) | [`artifacts/golden_vectors.json`](artifacts/golden_vectors.json) |
| **Cohort A Structured Benchmarks** | **`24 / 24`** passed (`8` RPF/PCA synthesis, `8` query top-k, `8` skewed 32-facet RAG) | [`artifacts/phase1_report.json`](artifacts/phase1_report.json) |
| **Cohort B Read-Only Hippo Audit** | `504` real `768d` `float16` (`embeddinggemma-2`) chunks across `24` anonymized document facets (`0` writes, `0` omitted chunks): global top-k (`k=20`) covered **`9 / 24` (`37.5%`, max err `1.67131`)** vs. `VISTACert` **`24 / 24` (`100.0%`, max err `0.0 <= eps=0.05`)** | [`bench/run_all_cohorts.py`](bench/run_all_cohorts.py) |
| **Cohort B AVX-512F & $O(1)$ Speedups** | RPF `1000x768d`: **`1,628.0x`** (`0.0415 ms` vs `67.5607 ms`); KoalaBear `100k`: **`838.3x`** (`0.0307 ms` vs `25.7351 ms`); L2 top-k `768d`: **`2,144.5x`** (`0.0445 ms` vs `95.4306 ms`); $O(1)$ insert+delete (`N=10,000`): **`1,301.0x`** (`2.4617 us` vs `3,202.70 us`, `0.0` drift) | [`artifacts/phase1_report.json`](artifacts/phase1_report.json) |
| **Cohort C Red-Team Suite (`ATK-01..ATK-12`)** | **`12 / 12`** attacks blocked fail-closed across **both** drop-in Python shim and JSON-RPC 2.0 MCP adapter | [`bench/redteam_suite.py`](bench/redteam_suite.py) |
| **Unit, Integration, Lint & Type Checks** | **`32 / 32` `pytest`**, `0` `ruff check`, `0` `ty check` | [`tests/`](tests) |

---

## Repository Structure

```text
vistacert-frontier/
├── lean/
│   ├── VISTACert/
│   │   ├── ExactFieldRatCore.lean         # KoalaBear Fp (P=2130706433), constructive RatQ, integer dot/L2
│   │   ├── RPFIndexSynthesis.lean         # VA1a hyperplane split, VA1b folded-PCA adjoint, VA2 multiset, BUG1a/1b
│   │   ├── QueryRoutingTopK.lean          # VA3 sorted exact L2/IP top-k dominance, BUG2 refutation
│   │   ├── OnlineSoftmaxFacetBound.lean   # VA4a/4b/4c softmax monoid & O(1) maint, VA5 envelope, BUG3/4/5
│   │   └── InhabitationAndRefinement.lean # Non-vacuity inhabitation witnesses & executable cert checkers
│   ├── VerifyAxioms.lean                  # #print axioms audit across all 86 theorems
│   ├── EmitGoldenVectors.lean             # Executable Pure-Init golden oracle + SHA-256 emitter
│   └── neg/neg_01..neg_10.lean            # 10 kernel-failing negative controls (rc = 1)
├── proofs/symbolic/verify_vistacert_z3.py # Z3 5.5.0 SAT/UNSAT & concrete bug witness suite
├── csrc/vistacert_core.{h,cpp}            # Zero-dep C++20/AVX-512F DLL (40-byte VistaFacetAccum + SHA-256)
├── src/vistacert/                         # Drop-in Python shim, RPF, Query, Softmax, Oracle, Lean emitter, CLI, MCP
├── bench/                                 # Cohort A/B/C benchmark runner & 12-attack red-team suite
├── tests/                                 # Pytest unit, integration, Lean/Z3, and red-team suites
└── artifacts/                             # golden_vectors.json (+ .sha256) and phase1_report.json
```

---

## Quick Start & Reproduction

### 1. Build & Audit the Pure-`Init` Lean `4.37.0` Proof Tower (Sequential)

```powershell
Push-Location lean
lake build
lake env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
Pop-Location
```

### 2. Compile the Zero-Dependency C++20/AVX-512F Native DLL (Windows MSVC x64)

```powershell
New-Item -ItemType Directory -Force -Path artifacts\build | Out-Null
cmd /c '"C:\Program Files (x86)\Microsoft Visual Studio\2022\BuildTools\VC\Auxiliary\Build\vcvars64.bat" >nul && cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /LD /W3 /WX /EHsc /Icsrc csrc\vistacert_core.cpp /Fe:artifacts\build\vistacert_core.dll /Fo:artifacts\build\vistacert_core.obj /link /IMPLIB:artifacts\build\vistacert_core.lib /OUT:artifacts\build\vistacert_core.dll'
```

### 3. Run Z3, 4-Way Parity, All 3 Benchmark Cohorts, Tests & Linters

```powershell
$env:CUDA_VISIBLE_DEVICES='-1'; $env:PYTHONUTF8='1'
uv sync
uv run python proofs/symbolic/verify_vistacert_z3.py
uv run vistacert verify-golden
uv run python -m bench.run_all_cohorts
uv run python -m pytest -v
uv run ruff check .
uv run ty check
```

### 4. Drop-In Python API & MCP Server

```python
from fractions import Fraction
from vistacert import (
    VectorRecord,
    aggregate_facets_certified,
    build_certified_rpf,
    query_certified_topk,
    verify_facet_cert,
    verify_index_synthesis,
    verify_query_topk,
)

records = [
    VectorRecord(i, tuple(((i * (j + 3)) % 17) - 8 for j in range(16)), f"facet_{i % 4}", Fraction(10 + (i % 7), 2))
    for i in range(64)
]
idx_cert = build_certified_rpf(records, num_trees=2, depth=3, seed=42)
assert verify_index_synthesis(idx_cert).ok

q = tuple((j % 5) - 2 for j in range(16))
q_cert = query_certified_topk(idx_cert, q, k=5, n_probes=2)
assert verify_query_topk(q_cert, idx_cert).ok

scores = {r.record_id: -0.02 * sum((a - b) ** 2 for a, b in zip(q, r.vector)) for r in records}
facet_certs = aggregate_facets_certified(records, scores, eps=0.05, index_cert=idx_cert)
assert all(
    verify_facet_cert(fc, records_for_facet=[r for r in records if r.facet == name], scores_by_id=scores, index_cert=idx_cert).ok
    for name, fc in facet_certs.items()
)
```

Launch the zero-dependency JSON-RPC 2.0 MCP server via `uv run vistacert mcp-serve` (or `uv run vistacert-mcp`).

---

## Licensing, Attribution & Disclaimer

- **Software & Source Code (`src/`, `csrc/`, `bench/`, `tests/`):** Licensed under the [MIT License](LICENSE).
- **Formal Proofs, Symbolic Scripts & Golden Vectors (`lean/`, `proofs/`, `artifacts/`):** Dedicated to the public domain under [CC0-1.0](LICENSE-DATA-CC0).
- **AI Assistance Disclosure:** Developed by Jordan D. Endres with AI coding and formalization assistance from Gemini 4 Neon xHigh (Google Antigravity). All theorems are machine-checked by the Lean `4.37.0` kernel and Z3 `5.5.0`, and all numerical claims are verified deterministically by the repository's reproducible test and benchmark suite.
- **Independent Research Disclaimer:** This repository is independent research by Jordan D. Endres. It is not affiliated with, endorsed by, or sponsored by Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.
