# Lean 4 Formalization Manifest (`delta2-phase-transition/lean4/`)

- **Toolchain:** `leanprover/lean4:v4.36.0` ([`lean-toolchain`](lean-toolchain))
- **Upstream Verified Repository:** `collatz-lean4-verified` (`v1.0.0+`, see [`../../references.md`](../../references.md))
- **Kernel Trust Audit:** Every theorem below compiles with **zero** `sorryAx`, **zero** `Lean.ofReduceBool` / `native_decide`, and depends exclusively on the standard Lean 4 foundational axioms `[propext, Classical.choice, Quot.sound]`.

## 1. Primary $\Delta(w) = 2$ Paper Modules (8 Files)

| Module Path | Role in Manuscript | Principal Machine-Checked Declarations |
| :--- | :--- | :--- |
| [`CollatzAnalytic/SynchronousBlockSubshiftClosure.lean`](CollatzAnalytic/SynchronousBlockSubshiftClosure.lean) | §3 (Theorem A: Synchronous `{B₀, B₁}^N` positive-entropy closure) | `shortcutWordDrift_genBlocksWord_eq`, `selPoly_rotateWordLeft1_ne`, `selPoly_rotateWordLeft1_diff_lt_geomPQ`, `synchronous_subshift_all_selectors_no_integer_cycle`, `five_three_subshift_all_selectors_no_integer_cycle`, `five_three_coprime_subshift_all_selectors_no_integer_cycle` |
| [`CollatzAnalytic/QuasiSturmianDeltaTwoStammer.lean`](CollatzAnalytic/QuasiSturmianDeltaTwoStammer.lean) | §3 (Theorem A: Infinite coprime quasi-Sturmian stammers) | `straddling_stammerDet_pos`, `no_straddling_stammering_collatz_cycle`, `coprime_five_three_stammer_no_cycle`, `coprime_c27_c19_stammer_no_cycle` |
| [`CollatzAnalytic/AsyncSmoothDetFloor.lean`](CollatzAnalytic/AsyncSmoothDetFloor.lean) | §4 (Theorem B: Universal `{U, V}^*` determinant identity, commutator sorting, CF-tower floors) | `asyncBlocksWord_drift_det_identity`, `asyncBlocksWord_smooth_det_dvd`, `async_smooth_det_all_block_boundaries_floor`, `drift_UV_sub_drift_VU`, `asyncBlocksWord_drift_le_sorted`, `five_three_async_mod_48_and_floor`, `c27_c19_async_floor_6666924`, `c27_c19_485_306_all_selectors_no_integer_cycle`, `c485_c84_async_floor_gt_two_pow_71` |
| [`CollatzAnalytic/DeltaTwoPhaseTransition.lean`](CollatzAnalytic/DeltaTwoPhaseTransition.lean) | §4–§5 (Theorem B, C, D & 4-Phase Master Dichotomy) | `async_sorted_below_floor_all_selectors_no_integer_cycle`, `c27_c19_65_41_all_selectors_no_integer_cycle`, `c27_c19_149_94_all_selectors_no_integer_cycle`, `asyncBlocksWord_slope_lower_bound`, `no_cf_parsing_of_subcritical_slope`, `no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27`, `cf_tower_critical_floor_summary`, `delta_two_phase_transition_dichotomy` |
| [`CollatzSynthesis/AperiodicDeltaTwoSpreadBarrier.lean`](CollatzSynthesis/AperiodicDeltaTwoSpreadBarrier.lean) | §5 (Barrier `B-64`: 29-bit `{10, 110, 1110}` $\Delta = 2$ spread-$< 4$ ghost) | `wDelta2_29`, `aperiodic_delta_two_spread_lt_four_ghost_barrier` |
| [`CollatzSynthesis/PositiveEntropyDeltaTwoBarrier.lean`](CollatzSynthesis/PositiveEntropyDeltaTwoBarrier.lean) | §3 & §5 (Barrier `B-66`: `{block81Base, block81Slip}^N` closure, Golomb `∀ K_max` self-shift barrier, positive-entropy `{8, 5}^*` subshift) | `blocksWord_all_selectors_no_integer_cycle`, `blocksWord_golomb_all_shifts_gt`, `wLegendre58_no_integer_cycle_via_squeeze`, `asyncWord85_injective`, `positive_entropy_delta_two_self_shift_barrier` |
| [`CollatzSynthesis/AsyncSmoothDetEvaderBarrier.lean`](CollatzSynthesis/AsyncSmoothDetEvaderBarrier.lean) | §5 (Barrier `B-67`: Sub-modulus `{11010, 110}^*` evaders `wEvader37`, `wEvader65`) | `wEvader37`, `wEvader65`, `async_smooth_det_submodulus_evader_barrier` |
| [`CollatzSynthesis/CFTowerRenormBarrier.lean`](CollatzSynthesis/CFTowerRenormBarrier.lean) | §5 (Barrier `B-68`: Infinite `< 17/27` family `wSlopeFamily k` & same-`(S, A)` phase-split evaders `wHighQ65`, `wHighQ149`) | `wSlopeFamily_symbolic`, `wSlope78`, `wHighQ65`, `wHighQ149`, `cf_tower_renorm_and_high_multiplier_evader_barrier` |

## 2. Supporting Foundation Modules Included (14 Files)

- **Sturmian, Myhill Balance, Narrow-Spread, Swap & Stammering Foundations (`CollatzAnalytic/` & `CollatzSynthesis/`):**
  - [`CollatzAnalytic/NoChristoffelCycles.lean`](CollatzAnalytic/NoChristoffelCycles.lean) (`no_nontrivial_balanced_cycle`)
  - [`CollatzAnalytic/SturmianDiscrepancyCycles.lean`](CollatzAnalytic/SturmianDiscrepancyCycles.lean) (`cycleDen`, `rotC`, `periodic_collatz_rot_eq`)
  - [`CollatzAnalytic/TwoSwapCutRotation.lean`](CollatzAnalytic/TwoSwapCutRotation.lean) (`shortcutOnes`, `shortcutWordDrift`, `rotateWordLeft`)
  - [`CollatzAnalytic/MyhillPythagoreanSpread.lean`](CollatzAnalytic/MyhillPythagoreanSpread.lean) (`spanWeight`, `pythagorean_comma_myhill_spread_pump`)
  - [`CollatzAnalytic/PolynomialSpreadBroxMyhill.lean`](CollatzAnalytic/PolynomialSpreadBroxMyhill.lean) (`narrow_spread_four_forces_myhill_dissonance_le_two`)
  - [`CollatzAnalytic/MyhillDeltaTwoStructure.lean`](CollatzAnalytic/MyhillDeltaTwoStructure.lean) (`strict_spread_four_forbids_double_zero`, `spread_four_forbids_quadruple_one`)
  - [`CollatzAnalytic/LowSelfShiftSwapExclusion.lean`](CollatzAnalytic/LowSelfShiftSwapExclusion.lean) (`geomPQ`, bounded self-shift swap exclusion)
  - [`CollatzAnalytic/StammeringSubwordCycles.lean`](CollatzAnalytic/StammeringSubwordCycles.lean) (`stammerWord`, `stammerDet`)
  - [`CollatzSynthesis/NarrowSpreadSwapBarrier.lean`](CollatzSynthesis/NarrowSpreadSwapBarrier.lean) (`block81Base`, `block81Slip`, `hammingDist`)
  - [`CollatzSynthesis/NarrowSpreadSlipCycleExclusion.lean`](CollatzSynthesis/NarrowSpreadSlipCycleExclusion.lean)
- **Mathlib-Free Core Collatz Cycle Definitions (`CollatzLean/`):**
  - [`CollatzLean/Basic.lean`](CollatzLean/Basic.lean)
  - [`CollatzLean/Cycles.lean`](CollatzLean/Cycles.lean)
  - [`CollatzLean/ChristoffelCycles.lean`](CollatzLean/ChristoffelCycles.lean)
  - [`CollatzLean/TwoSwapCycles.lean`](CollatzLean/TwoSwapCycles.lean)

## 3. Standalone Lake Project & End-to-End Kernel Verification

This `lean4/` folder is configured as a self-contained Lean 4 (`v4.36.0`) Lake workspace ([`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json)) containing the complete 194-file transitive `.lean` closure (`CollatzLean/`, `CollatzAnalytic/`, `CollatzSynthesis/`) plus the root audit module [`ManuscriptVerification.lean`](ManuscriptVerification.lean) and its captured kernel output [`AXIOM_AUDIT_LOG.txt`](AXIOM_AUDIT_LOG.txt):

```bash
# Recompile all 18 manuscript modules + ManuscriptVerification.lean fresh from .lean source
# and assert all 43 cited declarations depend strictly on {propext, Classical.choice, Quot.sound}:
python3 ../simulations/verify_lean4_kernel.py --rebuild

# Or full standalone Lake build from a clean clone:
cd lean4 && lake exe cache get && lake build
```

<!-- APAF Bioinformatics | MANIFEST.md | Approved | 2026-12-01 -->
