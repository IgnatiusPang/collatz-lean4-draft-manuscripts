# Carry-Ballot-Reciprocity (`CBR`) Collatz Toolset

A zero-dependency Python 3.9+ library and command-line workbench that brings all four layers of our Collatz research together in one place:

1. **Layer 1 (`carry-scan` / `orbit`)**: Splits each shortcut Collatz step identically as
   $$T(x) = T_0(x) + C_{\mathrm{exact}}(x),$$
   where $T_0$ is the carry-free $\mathbb{F}_2[t]$ map and $C_{\mathrm{exact}}(x) \ge 0$ captures the binary carries, and scans intermediate $r$-bit carry-ripple maps $T_0, T_1, \dots, T_\infty$.
2. **Layer 2 (`orbit` + Lean `#550`, `#551`)**: Evaluates strict forward ballot-cone survival ($2^L < 3^{\mathrm{ones}(L)}$), which unconditionally funnels both cycles and divergent orbits into one condition in [UnifiedBallotConeCollatzReductionCore.lean](../lean4/CollatzAnalytic/UnifiedBallotConeCollatzReductionCore.lean).
3. **Layer 3 (`walsh`)**: Computes the exact signed Walsh-Hadamard spectrum, signed cancellation mass, negative coefficient fraction, and Parseval $L^1$ norm across Hamming weight bands.
4. **Layer 4 (`sturmian` / `witt`)**: Measures how adjacent-swap defects ($d = 0, 1$ vs $d \ge 2$) melt Sturmian rigidity modulo $D = 2^S - 3^m$, and tests whether squarefree prime hits $p \mid C(w)$ couple through Layer-2 Witt quotients modulo $p^2$.

---

## Quick Start

From the repository root (no `pip install` needed; pure Python standard library):

```bash
# Inspect the shortcut trajectory, exact bit carries, and ballot-cone survival of 27
python3 stern-brocot-delta2-cycles/tools/cbr.py orbit 27

# Scan odd B-bit integers across carry depths r = 0..6 and full T_inf
python3 stern-brocot-delta2-cycles/tools/cbr.py carry-scan --bits 12 --max-r 6

# Inspect signed Walsh weight bands and the Parseval L1 norm (comparing T_0 vs T_inf)
python3 stern-brocot-delta2-cycles/tools/cbr.py walsh --bits 10 --steps 10 --r 0
python3 stern-brocot-delta2-cycles/tools/cbr.py walsh --bits 10 --steps 10

# Inspect the Sturmian d = 0,1 vs d >= 2 phase transition mod (2^20 - 3^12)
python3 stern-brocot-delta2-cycles/tools/cbr.py sturmian --S 20 --m 12 --max-defect 5

# Inspect squarefree primes p || (2^20 - 3^12) and Layer-2 Witt quotient coupling
python3 stern-brocot-delta2-cycles/tools/cbr.py witt --S 20 --m 12

# Run all four layers together in one unified summary (add --json for scripts)
python3 stern-brocot-delta2-cycles/tools/cbr.py report --bits 10
```

## Using as a Python Library

```python
import sys
sys.path.insert(0, "stern-brocot-delta2-cycles/tools")

from collatz_cbr import (
    analyse_orbit,
    carry_free_step,
    exact_carry,
    run_unified_report,
    scan_carry_filtration,
    shortcut_step,
)

assert shortcut_step(27) == carry_free_step(27) + exact_carry(27)
summary = run_unified_report(bits=8, max_r=4)
```

## Running the Automated Tests

```bash
python3 stern-brocot-delta2-cycles/tools/test_collatz_cbr.py -v
```

## Link to Lean 4 Formalisations

- **Layer 1 Carry Split, Carry-Free Zero-Divergence, & `r = 1` Single-Bit Extinction (`#552`–`#554`)**: [`CarryRippleFiltrationCore.lean`](../lean4/CollatzAnalytic/CarryRippleFiltrationCore.lean)
- **Layer 2 Unconditional Unified Ballot-Cone Reduction (`#550`, `#551`)**: [`UnifiedBallotConeCollatzReductionCore.lean`](../lean4/CollatzAnalytic/UnifiedBallotConeCollatzReductionCore.lean) and [`MainTheorem.lean`](../lean4/MainTheorem.lean)

<!-- APAF Bioinformatics | tools/README.md | Approved | 2026-12-17 -->
