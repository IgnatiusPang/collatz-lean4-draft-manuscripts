# Collatz Wall Observatory & Clue Workbench

A self-contained, zero-CDN interactive web application for visualising the exact mathematical walls separating current machine-checked progress (`871 = 632 + 239` Lean `v4.36.0` declarations, including `#632` and the `18`-theorem pure-Mathlib `Challenge.lean` contract; `DE-0001` to `DE-0344` + `AF-0001` to `AF-0007`) from a full proof of the Collatz conjecture, paired with interactive structural clues and a 7-point adversarial Paper-Gate.

The persisted design and verification plan lives in `collatz_lean/notes/COLLATZ_WALL_OBSERVATORY_WEB_PLAN_20261224.md`.

## Quick Launch

```bash
# Option 1: Local HTTP server (default http://127.0.0.1:8765/)
python3 web/collatz-wall-observatory/serve.py --port 8765

# Option 2: Direct file open (works offline with zero CORS issues)
open web/collatz-wall-observatory/index.html
```

## Automated Playwright Debug & Verification

```bash
python3 web/collatz-wall-observatory/tests/playwright_debug.py
```

The Playwright suite validates both `http://127.0.0.1:<port>/` and direct `file://` loading, enforces zero console/page/network errors, checks zero `U+2014` em dashes (across source files, rendered DOM, and the plan note), verifies live mathematical invariants (`#615` odd-`r` `50/50` Parseval, `#614` imaginary pairing, `MO-Q1` Adams covariance & unwrapped reciprocity, `#620`/`#621` `Gamma*` signs, `#597` bi-radix MITM state-locks & `MO-Q2` `{2, 3}`-unit chains, `#623`/`#625`/`#626` rank-`1` nilpotency, dead cosets, and `A = 3` vs `A = 4` dichotomy, `DE-0344` KL LP column, and `Seam2B` exact `BigInt` rational cycles), tests responsive `900x800` layout and light mode, and captures full-page screenshots into the session scratch directory.

<!-- APAF Bioinformatics | Collatz Wall Observatory | Approved | 2026-12-24 -->
