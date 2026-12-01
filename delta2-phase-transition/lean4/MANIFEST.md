# Lean 4 Formalization Manifest (`delta2-phase-transition/lean4/`)

- **Toolchain:** `leanprover/lean4:v4.36.0` ([`lean-toolchain`](lean-toolchain))
- **Upstream Verified Repository:** `collatz-lean4-verified` (`v1.0.0+`, see [`../../references.md`](../../references.md))
- **Kernel Trust Audit:** Every theorem below compiles with **zero** `sorryAx`, **zero** `Lean.ofReduceBool` / `native_decide`, and depends exclusively on the standard Lean 4 foundational axioms `[propext, Classical.choice, Quot.sound]`.

## 1. Primary $\Delta(w) = 2$ Paper Modules (6 Files)

| Module Path | Role in Manuscript | Principal Machine-Checked Declarations |
| :--- | :--- | :--- |
| [`CollatzAnalytic/SynchronousBlockSubshiftClosure.lean`](CollatzAnalytic/SynchronousBlockSubshiftClosure.lean) | §3 (Theorem A: Synchronous & universal adjacent-swap `{B₀, B₁}^N` positive-entropy closure) | `shortcutWordDrift_genBlocksWord_eq`, `selPoly_rotateWordLeft1_ne`, `selPoly_rotateWordLeft1_diff_lt_geomPQ`, `synchronous_subshift_all_selectors_no_integer_cycle`, `adjacent_swap_synchronous_nonconst_no_integer_cycle`, `synchronous_subshift_drift_sandwich`, `five_three_subshift_all_selectors_no_integer_cycle`, `five_three_coprime_subshift_all_selectors_no_integer_cycle` |
| [`CollatzAnalytic/QuasiSturmianDeltaTwoStammer.lean`](CollatzAnalytic/QuasiSturmianDeltaTwoStammer.lean) | §3 (Theorem A: Infinite coprime quasi-Sturmian stammers) | `straddling_stammerDet_pos`, `no_stammering_collatz_cycle_of_den_gt_detAbs`, `coprime_five_three_stammer_no_cycle`, `coprime_c27_c19_stammer_no_cycle` |
| [`CollatzAnalytic/AsyncSmoothDetFloor.lean`](CollatzAnalytic/AsyncSmoothDetFloor.lean) | §4 (Theorem B: Universal `{U, V}^*` determinant identity, commutator sorting, Stern–Brocot `{2,3}`-smoothness, CF-tower floors) | `asyncBlocksWord_drift_det_identity`, `asyncBlocksWord_smooth_det_dvd`, `async_smooth_det_all_block_boundaries_floor`, `drift_UV_sub_drift_VU`, `asyncBlocksWord_drift_le_sorted`, `listStammerDet_sternBrocot_recurrences`, `lowerSternBrocotPair_stammerDet`, `upperSternBrocotPair_stammerDet`, `cf_tower_levels_sternBrocot_witnesses`, `five_three_async_mod_48_and_floor`, `c27_c19_async_floor_6666924`, `c27_c19_485_306_all_selectors_no_integer_cycle`, `c485_c84_async_floor_gt_two_pow_71` |
| [`CollatzAnalytic/DeltaTwoPhaseTransition.lean`](CollatzAnalytic/DeltaTwoPhaseTransition.lean) | §4–§5 (Theorem B, C, D, Infinite Exclusion Rays & Regime Overview) | `async_sorted_below_floor_all_selectors_no_integer_cycle`, `async_sorted_below_floor_infinite_ray_no_integer_cycle`, `c27_c19_65_41_all_selectors_no_integer_cycle`, `c27_c19_149_94_all_selectors_no_integer_cycle`, `cf_tower_infinite_rays_no_integer_cycle`, `asyncBlocksWord_slope_lower_bound`, `no_cf_parsing_of_subcritical_slope`, `no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27`, `cf_tower_critical_floor_summary`, `delta_two_phase_transition_dichotomy` |
| [`CollatzSynthesis/AsyncSmoothDetEvaderBarrier.lean`](CollatzSynthesis/AsyncSmoothDetEvaderBarrier.lean) | §5 (Barrier `B-67`: Sub-modulus `{11010, 110}^*` evaders `wEvader37`, `wEvader65`) | `wEvader37`, `wEvader65`, `async_smooth_det_submodulus_evader_barrier` |
| [`CollatzSynthesis/CFTowerRenormBarrier.lean`](CollatzSynthesis/CFTowerRenormBarrier.lean) | §5 (Barrier `B-68`: Infinite `< 17/27` family `wSlopeFamily k` & same-`(S, A)` phase-split evaders `wHighQ65`, `wHighQ149`) | `wSlopeFamily_symbolic`, `wSlope78`, `wHighQ65`, `wHighQ149`, `cf_tower_renorm_and_high_multiplier_evader_barrier` |

## 2. Supporting Foundation Modules Included (10 Files)

- **Sturmian, Myhill Balance, Narrow-Spread, Swap & Stammering Foundations (`CollatzAnalytic/`):**
  - [`CollatzAnalytic/NoChristoffelCycles.lean`](CollatzAnalytic/NoChristoffelCycles.lean) (`no_nontrivial_balanced_cycle`)
  - [`CollatzAnalytic/SturmianDiscrepancyCycles.lean`](CollatzAnalytic/SturmianDiscrepancyCycles.lean) (`cycleDen`, `rotC`, `c27`, `c27'`)
  - [`CollatzAnalytic/TwoSwapCutRotation.lean`](CollatzAnalytic/TwoSwapCutRotation.lean) (`onesTotal`, `wordC`, `collatz_block_eq_wordC`)
  - [`CollatzAnalytic/MyhillPythagoreanSpread.lean`](CollatzAnalytic/MyhillPythagoreanSpread.lean) (`spanWeight`, `pythagorean_comma_myhill_spread_pump`)
  - [`CollatzAnalytic/PolynomialSpreadBroxMyhill.lean`](CollatzAnalytic/PolynomialSpreadBroxMyhill.lean) (`narrow_spread_four_forces_myhill_dissonance_le_two`)
  - [`CollatzAnalytic/MyhillDeltaTwoStructure.lean`](CollatzAnalytic/MyhillDeltaTwoStructure.lean) (`strict_spread_four_forbids_double_zero`, `spread_four_forbids_quadruple_one`)
  - [`CollatzAnalytic/LowSelfShiftSwapExclusion.lean`](CollatzAnalytic/LowSelfShiftSwapExclusion.lean) (`shortcutWordDrift_adjacent_swap`, `geomPQ`, bounded self-shift swap exclusion)
  - [`CollatzAnalytic/StammeringSubwordCycles.lean`](CollatzAnalytic/StammeringSubwordCycles.lean) (`stammerWord`, `stammerDet`)
- **Mathlib-Free Core Collatz Cycle Definitions (`CollatzLean/`):**
  - [`CollatzLean/ChristoffelCycles.lean`](CollatzLean/ChristoffelCycles.lean)
  - [`CollatzLean/TwoSwapCycles.lean`](CollatzLean/TwoSwapCycles.lean)

## 3. Standalone Lake Project & End-to-End Kernel Verification

This `lean4/` folder is configured as a self-contained Lean 4 (`v4.36.0`) Lake workspace ([`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json)) containing the complete 17-file transitive `.lean` closure (`CollatzLean/`, `CollatzAnalytic/`, `CollatzSynthesis/`) plus the root audit module [`ManuscriptVerification.lean`](ManuscriptVerification.lean) and its captured kernel output [`AXIOM_AUDIT_LOG.txt`](AXIOM_AUDIT_LOG.txt):

```bash
# Recompile all 14 manuscript modules + ManuscriptVerification.lean fresh from .lean source
# and assert all 47 cited declarations depend strictly on {propext, Classical.choice, Quot.sound}:
python3 ../simulations/verify_lean4_kernel.py --rebuild

# Or full standalone Lake build from a clean clone:
cd lean4 && lake exe cache get && lake build
```

<!-- APAF Bioinformatics | MANIFEST.md | Approved | 2026-12-01 -->
