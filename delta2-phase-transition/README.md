# The $\Delta(w) = 2$ Phase Transition for Collatz Cycles

This directory contains the draft manuscript, machine-checked Lean 4 formalization modules, and Python/SymPy verification and figure generation suite for the $\Delta(w) = 2$ Collatz cycle phase-transition paper.

## Directory Layout

- [`lean4/`](lean4/) — Verified Lean 4 (`v4.36.0`) modules extracted from `collatz-lean4-verified` (`CollatzAnalytic` positive theorems + `CollatzSynthesis` formal barriers `B-64`, `B-66`, `B-67`, `B-68`), accompanied by [`lean4/MANIFEST.md`](lean4/MANIFEST.md).
- [`manuscript/`](manuscript/) — Publication-grade LaTeX manuscript (`main.tex`, `references.bib`, `Makefile`, `main.pdf`, and `figures/`).
- [`simulations/`](simulations/) — Exact Python & SymPy symbolic verification (`delta2_sympy_verification.py`), loop-free phase-transition laboratory (`delta_two_phase_transition_lab.py`), 300 DPI figure generator (`generate_delta2_figures.py`), and bidirectional manuscript-to-Lean claim auditor (`verify_manuscript_claims.py`).

## Quick Reproduction

```bash
# 1. Run exact SymPy & integer verification + emit summary JSON
python3 simulations/delta2_sympy_verification.py
python3 simulations/delta_two_phase_transition_lab.py

# 2. Regenerate 300 DPI publication figures into manuscript/figures/
python3 simulations/generate_delta2_figures.py

# 3. Compile LaTeX manuscript and run bidirectional Lean/Python claim audit
make -C manuscript
python3 simulations/verify_manuscript_claims.py

# 4. Verify Lean 4 kernel compilation & #print axioms footprint across all 43 declarations
python3 simulations/verify_lean4_kernel.py           # fast audit of lean4/AXIOM_AUDIT_LOG.txt
python3 simulations/verify_lean4_kernel.py --rebuild # full fresh kernel recompilation (~117s)
```

<!-- APAF Bioinformatics | README.md | Approved | 2026-12-01 -->
