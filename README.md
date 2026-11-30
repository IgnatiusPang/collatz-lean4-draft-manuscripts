# `collatz-lean4-draft-manuscripts`

Standalone draft manuscripts, machine-checked Lean 4 (`v4.36.0`) formalization extracts, and exact Python/SymPy numerical verification suites distilled from the primary research repository (`collatz-lean4-verified`, see [`references.md`](references.md)).

## Manuscripts Index

| Folder | Title / Scope | Lean 4 Modules | Verification Suite |
| :--- | :--- | :--- | :--- |
| [`delta2-phase-transition/`](delta2-phase-transition/) | *The $\Delta(w) = 2$ Phase Transition for Collatz Cycles: Synchronous Positive-Entropy Closure, $\{2,3\}$-Smooth Stammer Determinants, and Asynchronous Renormalization Barriers* | `delta2-phase-transition/lean4/` (`zero sorryAx`, `zero ofReduceBool`) | `delta2-phase-transition/simulations/` (SymPy + 300 DPI figures + claim auditor) |

## Repository Conventions

Each paper folder `<paper-slug>/` is organized into three self-contained subdirectories:
1. `lean4/` — Machine-checked Lean 4 source files (`leanprover/lean4:v4.36.0`) and `MANIFEST.md` mapping every manuscript theorem to its exact Lean declaration and kernel axiom footprint.
2. `manuscript/` — LaTeX manuscript (`main.tex`, `references.bib`, `Makefile`, and `figures/`).
3. `simulations/` — Exact integer and SymPy symbolic verification scripts, 300 DPI publication figure generators, and automated manuscript-to-Lean claim auditors.

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-01 -->
