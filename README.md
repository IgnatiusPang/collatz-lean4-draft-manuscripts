# `collatz-lean4-draft-manuscripts`

Standalone draft manuscripts, machine-checked Lean 4 (`v4.36.0`) formalisation extracts, and exact Python/SymPy numerical verification suites distilled from the primary research repository (`collatz-lean4-verified`, see [`references.md`](references.md)). These manuscripts establish partial cycle-exclusion and renormalisation-barrier results (they do **not** claim a proof of the full Collatz conjecture), compiled with zero `sorry`, zero `admit`, and zero `native_decide` / `Lean.ofReduceBool`, depending only on standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Manuscripts Index

| Folder | Title / Scope | Lean 4 Modules | Verification Suite |
| :--- | :--- | :--- | :--- |
| [`delta2-phase-transition/`](delta2-phase-transition/) | *The $\Delta(w) = 2$ Phase Transition for Collatz Cycles: Synchronous Positive-Entropy Closure, $\{2,3\}$-Smooth Stammer Determinants, and Asynchronous Renormalization Barriers* | `delta2-phase-transition/lean4/` (`zero sorry`, `zero admit`, `zero ofReduceBool`) | `delta2-phase-transition/simulations/` (SymPy + 300 DPI figures + claim auditor) |

## Repository Conventions

Each paper folder `<paper-slug>/` is organised into three self-contained subdirectories:
1. `lean4/` — Machine-checked Lean 4 source files (`leanprover/lean4:v4.36.0`), [`MANIFEST.md`](delta2-phase-transition/lean4/MANIFEST.md), [`CROSSREF.md`](delta2-phase-transition/lean4/CROSSREF.md), `ManuscriptVerification.lean`, and `AXIOM_AUDIT_LOG.txt` mapping manuscript citations to exact declarations and kernel axiom footprints.
2. `manuscript/` — LaTeX manuscript (`main.tex`, `references.bib`, `Makefile`, `main.pdf`, and `figures/`).
3. `simulations/` — Exact integer and SymPy symbolic verification scripts, 300 DPI publication figure generators, and automated manuscript-to-Lean claim auditors.

See [`PRE_ADVERTISEMENT_CHECKLIST.md`](PRE_ADVERTISEMENT_CHECKLIST.md) for the pre-release verification gates required before publishing or advertising any draft manuscript.

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-02 -->
