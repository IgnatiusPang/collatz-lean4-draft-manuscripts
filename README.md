# `collatz-lean4-draft-manuscripts`

Machine-checked Lean 4 (`v4.36.0`) formalisation extracts and exact Python/SymPy numerical verification suites distilled from `collatz-lean4-verified` (see [`references.md`](references.md)). These formalisations establish partial cycle-exclusion and renormalisation-barrier results (they do **not** claim a proof of the full Collatz conjecture), compiled with zero `sorry`, zero `admit`, and zero `native_decide` / `Lean.ofReduceBool`, depending only on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalisation & Verification Suites

| Folder | Scope | Lean 4 Modules | Verification Suite |
| :--- | :--- | :--- | :--- |
| [`stern-brocot-delta2-cycles/`](stern-brocot-delta2-cycles/) | *Universal $\mathbb{Z}[a,b]$ Stern–Brocot Cocycles, Balanced Classifications, and the $\Delta(w) = 2$ Transition for Generalised Collatz Cycles: Spread Floors, Positive-Entropy Closure, and Baker–Rhin Tower Bounds* | `stern-brocot-delta2-cycles/lean4/` (`zero sorry`, `zero admit`, `zero ofReduceBool`, 121 `#print axioms` checks) | `stern-brocot-delta2-cycles/simulations/` (SymPy + 300 DPI figures + kernel auditor) |

## Repository Conventions

Each module directory `<suite-slug>/` is organised into two self-contained subdirectories:
1. `lean4/` — Machine-checked Lean 4 source files (`leanprover/lean4:v4.36.0`), [`MANIFEST.md`](stern-brocot-delta2-cycles/lean4/MANIFEST.md), [`KernelVerification.lean`](stern-brocot-delta2-cycles/lean4/KernelVerification.lean), and [`AXIOM_AUDIT_LOG.txt`](stern-brocot-delta2-cycles/lean4/AXIOM_AUDIT_LOG.txt) recording exact kernel axiom footprints.
2. `simulations/` — Exact integer and SymPy symbolic verification scripts, 300 DPI diagnostic figure generators, and automated Lean 4 kernel axiom auditors.

## Citation

If you use these Lean 4 formalisations or verification suites, please cite [`CITATION.cff`](CITATION.cff) (Concept DOI `10.5281/zenodo.24750297`, `v1.0.0` Version DOI `10.5281/zenodo.24750298`, key `collatz-lean4-draft-manuscripts` in [`references.md`](references.md); derived from `collatz-lean4-verified`, DOI `10.5281/zenodo.24649155`).

## Licence & Attribution

Licensed under the **Apache License, Version 2.0** ([LICENSE](LICENSE)) (`SPDX-License-Identifier: Apache-2.0`). Any redistribution must retain the attribution notices in [`NOTICE`](NOTICE) and [`CITATION.cff`](CITATION.cff).

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-03 -->
