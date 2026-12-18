# Carry-Ballot-Reciprocity (`CBR`) 7-Layer Collatz Research Workbench

A Python 3.9+ library and CLI workbench merging our four legacy Carry-Ballot-Reciprocity (`CBR`) diagnostic layers with Layers 5 to 7 (`collatz_cbr/wall1_lab/`), an immutable object-oriented, strictly loop-free, SymPy-powered Wall 1 research engine.

## 7-Layer Architecture

1. **Layer 1 (`carry-scan` / `orbit`)**: Splits each shortcut Collatz step identically as
   $$T(x) = T_0(x) + C_{\mathrm{exact}}(x),$$
   where $T_0$ is the carry-free $\mathbb{F}_2[t]$ map and $C_{\mathrm{exact}}(x) \ge 0$ captures binary carries, scanning $r$-bit carry-ripple maps $T_0, T_1, \dots, T_\infty$.
2. **Layer 2 (`orbit` + Lean `#550`, `#551`)**: Evaluates strict forward ballot-cone survival ($2^L < 3^{\mathrm{ones}(L)}$) in [UnifiedBallotConeCollatzReductionCore.lean](../lean4/CollatzAnalytic/UnifiedBallotConeCollatzReductionCore.lean).
3. **Layer 3 (`walsh`)**: Computes the exact signed Walsh-Hadamard spectrum, signed cancellation mass, negative coefficient fraction, and Parseval $L^1$ norm across Hamming weight bands.
4. **Layer 4 (`sturmian` / `witt`)**: Measures adjacent-swap defect transitions modulo $D = 2^S - 3^m$ and Layer-2 Witt quotients modulo $p^2$.
5. **Layer 5 (`wall1_lab/models.py`, `symbolic.py`)**: Immutable `@dataclass(frozen=True)` OOP domain hierarchy (`AffineMap`, `ShortcutMap`, `ParityWord`, `Orbit`, `Shell`, `Ghost`, `Verdict`) and dual-mode (SymPy + numeric) $(x_0, c)$-homogeneity detector (`HomogeneityProbe`).
6. **Layer 6 (`wall1_lab/foil_gate.py`)**: Reusable 5-Foil Adversarial Gate (`Hypothesis`, `FoilCase`, `FoilGate`, `FoilReport`) separating primitive ($\gcd(x_0, c) = 1$) from scaled Foil 1b (`3x - k`, `3x + 5k`), Foil 1c (`3x + 5`), Foil 2 (`5x + 1`), and Foil 3 (`nonEmptyTranslatedShells B`).
7. **Layer 7 (`wall1_lab/probes.py`, `determinant.py`, `ghosts.py`, `multi_cut.py`, `quiet_slabs.py`, `bohr_l2_sieve.py`, `upward_chain.py`, `quotient_chain.py`, `base32_probe.py`, `ballot_swap_trapezoid.py`, `carry_unwrap.py`)**: Composable `Probe` hierarchy (`DeterminantRankProbe`, `TwoAdicDeterminantValuationProbe`, `GhostScanProbe`, `MultiCutTowerProbe`, `QuietSlabCofactorProbe`, `BohrL2SieveProbe`, `ThreeBlockHybridBohrProbe`, `UpwardChainProbe`, `QuotientChainProbe`, `Base32NumerationProbe`, `BallotSwapTrapezoidProbe`, `CarryQuotientUnwrapProbe`) targeting Heath-Brown determinant rank/valuations, multi-cut prefix towers, supercritical ghost scans, Bohr quiet-slab cofactors, 2-block/3-block `3`-adic Bohr zero-wrap sieves, upward-exit chaining, odd-quotient run-pair chains & linear-in-`B` zero-run evacuation, AFS base-`3/2` representations, unpinned even-step ballot swap-hypercube / discrete trapezoid / zero-`sqrt(B)` conditioned supermartingale bridges, and carry-quotient unwrapping / ballot monotonicity / iterated effective $3$-adic two-logarithm divergence, with anti-treadmill `DE-XXXX` skeleton export.

### OOP Hierarchy Summary

```text
AffineMap (ABC)
 └─ ShortcutMap(a, c)        3x+1, 3x-1, 3x-k, 3x+5k, 5x+1 polymorphic instances
ParityWord                   word_c, zero_word_c, from_runs(), is_strict_ballot()
Orbit                        #564 checkpoints (x0, y_L1, y_L2, 3^m1), ballot_depth
Shell                        [2^B, 2^(B+1)) & translated shells [k*2^B, (k+1)*2^B)
Ghost                        2-adic z mod 2^K, rational_value, target_box_gap
Hypothesis (ABC) -> FoilGate -> FoilReport (primitive_summary, scaled_summary)
Probe (ABC) -> ProbeResult (PASSED | KILLED | INCONCLUSIVE, to_dead_end_skeleton)
```

---

## Optional SymPy Virtual Environment

Legacy Layers 1 to 4 require only the Python 3.9+ standard library. Full symbolic algebra and SymPy `DomainMatrix` / Hermite Normal Form support are declared as an optional extra in [pyproject.toml](./pyproject.toml) and provisioned locally inside `.venv/` (gitignored):

```bash
python3 -m venv stern-brocot-delta2-cycles/tools/.venv
stern-brocot-delta2-cycles/tools/.venv/bin/pip install sympy numpy scipy
```

When SymPy is absent (system `python3`), `HAS_SYMPY` is `False` and `wall1_lab` falls back cleanly to exact `Fraction` rank arithmetic without breaking imports or non-SymPy tests.

---

## Quick Start

```bash
# Legacy Layers 1-4 diagnostics (zero dependencies)
python3 stern-brocot-delta2-cycles/tools/cbr.py orbit 27
python3 stern-brocot-delta2-cycles/tools/cbr.py report --bits 10

# Layer 5: Direction 1 dual-mode (x0, c) homogeneity & shifted-defect algebra
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab symbolic

# Layer 6: 5-Foil adversarial gate benchmark
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab foil-screen

# Layer 7: Determinant rank/valuations, multi-run ghost scans, multi-cut tower, & quiet-slab cofactors
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab det-rank --bits 6,8,10 --max-degree 5
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab det-val --bits 6,8,10,12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab ghost-scan --bits 2,3,4 --k-runs 1,2,3
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab multi-cut --bits 2,3,4,5,6 --k-max 6
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab quiet-slabs --bits 20,40,60,80,100
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab bohr-l2 --bits 20,40,60,80,100 --conv-bits 10,12,14 [--unbounded-xi]
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab bohr-3block --max-bits 27
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab ballot-trapezoid --max-p 50
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab carry-unwrap --max-bits 60
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab farey-loud --max-bits 60
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab vertical-base3 --max-bits 60 --c-thresh 16
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab three-regime --max-bits 72 --c-shell 24
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab twin-transducer --max-bits 72 --c-gap2 194
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab coset-diamond --max-bits 96 --max-diamond-bits 32
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab upward-chain --bits 6,8,10,12,14
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab quotient-chain --bits 2,3,4,5,6,7,8,9,10,11,12
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/cbr.py lab base32 --bits 8,10,12
```

---

## Functional Extension Recipes (`wall1_lab`)

All modules under `collatz_cbr/wall1_lab/` enforce an AST-tested **zero-loops standard**: zero `for` statements, zero `while` statements, zero loop-emulating recursion, and zero nested comprehensions (`functools.reduce`, `itertools.accumulate`, `takewhile`, `combinations`, `map`, `filter`).

To add a custom Wall 1 hypothesis and screen it against all 5 foils:

```python
from collatz_cbr import FoilGate, Hypothesis, Orbit

class MyWall1Hypothesis(Hypothesis):
    @property
    def name(self) -> str:
        return "MyWall1Hypothesis"

    def applies(self, orbit: Orbit) -> bool:
        cp = orbit.checkpoints
        return orbit.map.a == 3 and cp["x0"] < (1 << 10) and orbit.in_strict_ballot

report = FoilGate.default().screen(MyWall1Hypothesis())
print(report.verdict, report.primitive_summary, report.scaled_summary)
```

---

## Running the Automated Tests

```bash
# System Python 3.9+ (skips only SymPy-specific symbolic checks)
python3 stern-brocot-delta2-cycles/tools/test_collatz_cbr.py -v

# Full .venv suite including SymPy DomainMatrix, HNF, and AST zero-loop verification
stern-brocot-delta2-cycles/tools/.venv/bin/python stern-brocot-delta2-cycles/tools/test_collatz_cbr.py -v
```

## Link to Lean 4 Formalisations

- **Layer 1 Carry Split, Carry-Free Zero-Divergence, & `r = 1` Single-Bit Extinction (`#552`–`#554`)**: [`CarryRippleFiltrationCore.lean`](../lean4/CollatzAnalytic/CarryRippleFiltrationCore.lean)
- **Layer 2 Unconditional Unified Ballot-Cone Reduction (`#550`, `#551`)**: [`UnifiedBallotConeCollatzReductionCore.lean`](../lean4/CollatzAnalytic/UnifiedBallotConeCollatzReductionCore.lean) and [`MainTheorem.lean`](../lean4/MainTheorem.lean)
- **Layers 5–7 Companion Lean `#580` (`1`-Zero-Run Supercritical Evacuation & `3x + c` Shifted-Defect Algebra)**: [`SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore.lean`](../lean4/CollatzAnalytic/SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore.lean)
- **Layer 7 Companion Lean `#582` (Multi-Cut `2`-Adic/`3`-Adic Prefix Tower, `k = 2` Supercritical Evacuation, & Strict-Ballot `4`-Cut Horizon Ceiling)**: [`MultiCutTowerAndBoundedZeroRunGhostEvacuationCore.lean`](../lean4/CollatzAnalytic/MultiCutTowerAndBoundedZeroRunGhostEvacuationCore.lean)
- **Layer 7 Companion Lean `#583` (Odd-Quotient Run-Pair Recurrence, Universal Single-Shell Step Ceiling, Exponential-Horizon Upward Exit, & Two-Block `3`-Adic Bohr-Grid Injectivity)**: [`OddQuotientRunPairAndExponentialHorizonUpwardExitCore.lean`](../lean4/CollatzAnalytic/OddQuotientRunPairAndExponentialHorizonUpwardExitCore.lean)
- **Layer 7 Companion Lean `#584` (`3`-Block Zero-Wrap Bohr Buffer, Injective `(q, r)` Lifting, `2D`-Lattice Quiet-Slab Collinearity, & Universal Linear-in-`B` Zero-Run Evacuation)**: [`ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore.lean`](../lean4/CollatzAnalytic/ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore.lean)
- **Layer 7 Companion Lean `#585` (Even-Step Ballot Swap-Hypercube, Two-Window Trapezoid Transfer, Zero-`sqrt(B)` Conditioned Bridge Supermartingale, & Primitive-Ray Multiplicity)**: [`EvenStepBallotSwapTrapezoidSupermartingaleCore.lean`](../lean4/CollatzAnalytic/EvenStepBallotSwapTrapezoidSupermartingaleCore.lean) (paired with [`EvenStepBallotSwapAndTrapezoidTransferBase.lean`](../lean4/CollatzAnalytic/EvenStepBallotSwapAndTrapezoidTransferBase.lean))
- **Layer 7 Companion Lean `#586` (Carry-Quotient Unwrapping, Linear $\mathbb{Z}/2^k\mathbb{Z}$ Subset-Sum Collision Reduction, Ballot Survival Monotonicity, & Effective Iterated $3$-Adic Two-Logarithm)**: [`CarryQuotientUnwrapAndEffectiveTwoLogCore.lean`](../lean4/CollatzAnalytic/CarryQuotientUnwrapAndEffectiveTwoLogCore.lean) (paired with [`CarryQuotientUnwrapAndBallotMonotonicityBase.lean`](../lean4/CollatzAnalytic/CarryQuotientUnwrapAndBallotMonotonicityBase.lean))
- **Layer 7 Companion Lean `#587` (Universal Farey-Lifting All-Frequency Quiet-Slab Lock, Exact Ballot DP Log-Concavity, & Concrete Vertex-Loud Supermartingale)**: [`VertexLoudSupermartingaleAndAllFreqThinningCore.lean`](../lean4/CollatzAnalytic/VertexLoudSupermartingaleAndAllFreqThinningCore.lean) (paired with [`FareyLiftingQuietSlabBase.lean`](../lean4/CollatzAnalytic/FareyLiftingQuietSlabBase.lean) and [`FareyLiftingQuietSlabAndLogConcavityBase.lean`](../lean4/CollatzAnalytic/FareyLiftingQuietSlabAndLogConcavityBase.lean))
- **Layer 7 Companion Lean `#588` (2D Vertical Recurrence, Base-`3` Zero-Block Expansion, 2-Step Vertical Supermartingale, & Unconditional Left-of-Mode Log-Concave Corridor Closure)**: [`TwoStepVerticalSupermartingaleAndLeftModeCore.lean`](../lean4/CollatzAnalytic/TwoStepVerticalSupermartingaleAndLeftModeCore.lean) (paired with [`VerticalRecurrenceAndBaseThreeZeroBlockBase.lean`](../lean4/CollatzAnalytic/VerticalRecurrenceAndBaseThreeZeroBlockBase.lean) and [`LogConcavityKRootAndCorridorEscapeBase.lean`](../lean4/CollatzAnalytic/LogConcavityKRootAndCorridorEscapeBase.lean))
- **Layer 7 Companion Lean `#589` (`100%`-Frequency 3-Regime 2D Partition, Near-`1/2` Parity Collapse, Exact `4^L` Zero-Block Equality, Small-`γ` `K(s, j)` Conservation Law, `2 x 2` Lattice Collinearity, & Self-or-Child 2-Step Supermartingale)**: [`AllFrequencyThreeRegimeSupermartingaleCore.lean`](../lean4/CollatzAnalytic/AllFrequencyThreeRegimeSupermartingaleCore.lean) (paired with [`NearHalfParityAndExactFourPowZeroBlockBase.lean`](../lean4/CollatzAnalytic/NearHalfParityAndExactFourPowZeroBlockBase.lean) and [`SmallGammaKInvariantAndLatticeCollinearityBase.lean`](../lean4/CollatzAnalytic/SmallGammaKInvariantAndLatticeCollinearityBase.lean))
- **Layer 7 Companion Lean `#590` (Exact 2D Carry-Digit Transducer, `4`-State `Z_half` Even-Carry Propagation, `bad2_zv` `4`-Zero Collapse, Terminal `Z_V` Bezout Exclusion, Pythagorean Twin Pairing & Coupled Cross-Correlation Supermartingales, Unified Odd-Frequency Collinearity, Gap-`G` `K`-Persistence, & Jensen Diagonal Lower Bound)**: [`TwinGeometricMeanAndJensenDiagonalBarrierCore.lean`](../lean4/CollatzAnalytic/TwinGeometricMeanAndJensenDiagonalBarrierCore.lean) (paired with [`CarryDigitTransducerAndEndpointZVBase.lean`](../lean4/CollatzAnalytic/CarryDigitTransducerAndEndpointZVBase.lean) and [`PythagoreanTwinPairingAndGapKPersistenceBase.lean`](../lean4/CollatzAnalytic/PythagoreanTwinPairingAndGapKPersistenceBase.lean))
- **Layer 7 Companion Lean `#591` (Exact `v_2(a) <-> q_H` Mod-`4` Trichotomy, `Z_4 ⊂ Z_V` Collapse of `Z_half`, Backward `4^t` Zero-Carry Tower, `2^m`-Coset Cyclotomic Contraction & Supermartingales, `L`-Bit Fixed-Popcount `wordC mod 2^L` Injectivity & Cramér-Tilted Parseval Hierarchy, `2`-Step Complex Diamond Supermartingale, & Sharp Cosine Minorant `c_0 <= 1/2` / Unsigned `|cos|` Cauchy-Schwarz Barrier)**: [`CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore.lean`](../lean4/CollatzAnalytic/CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore.lean) (paired with [`DyadicValuationZeroCarryTowerAndCosetProductBase.lean`](../lean4/CollatzAnalytic/DyadicValuationZeroCarryTowerAndCosetProductBase.lean) and [`BlockWordCInjectivityAndComplexDiamondBase.lean`](../lean4/CollatzAnalytic/BlockWordCInjectivityAndComplexDiamondBase.lean))

<!-- APAF Bioinformatics | tools/README.md | Approved | 2026-12-19 -->
