# `collatz-lean4-draft-manuscripts`

Standalone draft manuscripts, machine-checked Lean 4 (`v4.36.0`) formalisation extracts, and exact Python/SymPy numerical verification suites distilled from the primary research repository (`collatz-lean4-verified`, see [`references.md`](references.md)). These manuscripts establish partial cycle-exclusion and renormalisation-barrier results (they do **not** claim a proof of the full Collatz conjecture), compiled with zero `sorry`, zero `admit`, and zero `native_decide` / `Lean.ofReduceBool`, depending only on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Manuscripts Index

| Folder | Title / Scope | Lean 4 Modules | Verification Suite |
| :--- | :--- | :--- | :--- |
| [`stern-brocot-delta2-cycles/`](stern-brocot-delta2-cycles/) | *Universal $\mathbb{Z}[a,b]$ Stern–Brocot Cocycles, Balanced Classifications, and the $\Delta(w) = 2$ Transition for Generalized Collatz Cycles: Spread Floors, Positive-Entropy Closure, and Baker–Rhin Tower Bounds* | `stern-brocot-delta2-cycles/lean4/` (`zero sorry`, `zero admit`, `zero ofReduceBool`, 118 `#print axioms` checks) | `stern-brocot-delta2-cycles/simulations/` (SymPy + 300 DPI figures + claim auditor) |

## Repository Conventions

Each paper folder `<paper-slug>/` is organised into three self-contained subdirectories:
1. `lean4/` — Machine-checked Lean 4 source files (`leanprover/lean4:v4.36.0`), [`MANIFEST.md`](stern-brocot-delta2-cycles/lean4/MANIFEST.md), [`CROSSREF.md`](stern-brocot-delta2-cycles/lean4/CROSSREF.md), `ManuscriptVerification.lean`, and `AXIOM_AUDIT_LOG.txt` mapping manuscript citations to exact declarations and kernel axiom footprints.
2. `manuscript/` — LaTeX manuscript (`main.tex`, `references.bib`, `Makefile`, `main.pdf`, and `figures/`).
3. `simulations/` — Exact integer and SymPy symbolic verification scripts, 300 DPI publication figure generators, and automated manuscript-to-Lean claim auditors.

See [`PRE_ADVERTISEMENT_CHECKLIST.md`](PRE_ADVERTISEMENT_CHECKLIST.md) for the pre-release verification gates required before publishing or advertising any draft manuscript.

## Citation

If you use these manuscripts, Lean 4 extracts, or verification suites, please cite [`CITATION.cff`](CITATION.cff) (Concept DOI `10.5281/zenodo.24750297`, `v1.0.0` Version DOI `10.5281/zenodo.24750298`, key `collatz-lean4-draft-manuscripts` in [`references.md`](references.md); derived from `collatz-lean4-verified`, DOI `10.5281/zenodo.24649155`).

## Licence & Attribution

Licensed under the **Apache License, Version 2.0** ([LICENSE](LICENSE)) (`SPDX-License-Identifier: Apache-2.0`). Any redistribution must retain the attribution notices in [`NOTICE`](NOTICE) and [`CITATION.cff`](CITATION.cff).

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-02 -->
