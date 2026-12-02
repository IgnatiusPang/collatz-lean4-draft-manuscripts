# Lean 4 Formalisation Manifest (`stern-brocot-delta2-cycles/lean4/`)

- **Toolchain:** `leanprover/lean4:v4.36.0` ([`lean-toolchain`](lean-toolchain))
- **Upstream Verified Repository:** `collatz-lean4-verified` (`v1.0.0+`, see [`../../references.md`](../../references.md))
- **Kernel Trust Audit:** Every theorem below compiles with **zero** `sorryAx`, **zero** `Lean.ofReduceBool` / `native_decide`, and depends exclusively on the standard Lean 4 foundational axioms `[propext, Classical.choice, Quot.sound]`.

## 1. Primary $\Delta(w) = 2$ & $\mathbb{Z}[a, b]$ Formalisation Modules (14 Files)

| Module Path | Mathematical Scope | Principal Machine-Checked Declarations |
| :--- | :--- | :--- |
| [`CollatzAnalytic/UniformSpreadCycleExclusion.lean`](CollatzAnalytic/UniformSpreadCycleExclusion.lean) | Unconditional `x_max > 3 * x_min` baseline & `3n - 1` foil | `nontrivial_cycle_spread_gt_three`, `no_nontrivial_isCollatzStep_cycle_of_spread_le_three`, `minus_foil` |
| [`CollatzAnalytic/CircularTwoBalancedStructure.lean`](CollatzAnalytic/CircularTwoBalancedStructure.lean) | Pure pigeonhole spread-4 clamp, `{10, 110, 1110}^*` parsing, `{110, 1110}^*` closure, `1110111` vs `0101010` | `primitive_cycle_odd_count_le`, `primitive_strict_spread_four_forces_global_delta_le_two`, `no_cycle_in_110_1110_subshift`, `strict_spread_four_parses_three_letter`, `delta_le_two_forbids_1110111_and_0101010` |
| [`CollatzAnalytic/SynchronousBlockSubshiftClosure.lean`](CollatzAnalytic/SynchronousBlockSubshiftClosure.lean) | Theorem A: Synchronous & universal adjacent-swap `{B₀, B₁}^N` positive-entropy closure | `shortcutWordDrift_genBlocksWord_eq`, `selPoly_rotateWordLeft1_ne`, `selPoly_rotateWordLeft1_diff_lt_geomPQ`, `synchronous_subshift_all_selectors_no_integer_cycle`, `adjacent_swap_synchronous_nonconst_no_integer_cycle`, `synchronous_subshift_drift_sandwich`, `five_three_subshift_all_selectors_no_integer_cycle`, `five_three_coprime_subshift_all_selectors_no_integer_cycle` |
| [`CollatzAnalytic/MultiBlockSynchronousClosure.lean`](CollatzAnalytic/MultiBlockSynchronousClosure.lean) | General `k`-ary `{B₀, ..., B_{k-1}}^N` synchronous closure, ternary `(5,3)` `3^N`, 13-ary `(7,4)` `13^N` (`h_top > 1/2`), and universal `(2, b, 1)` adjacent-swap synchronous closure | `kBlocksWord`, `weightedSelPoly`, `shortcutWordDrift_kBlocksWord_eq`, `weightedSelPoly_shift_identity`, `multi_block_synchronous_nonconst_no_integer_cycle`, `multi_block_synchronous_all_selectors_no_integer_cycle`, `ternary_five_three_subshift_no_integer_cycle`, `high_entropy_seven_four_subshift_no_integer_cycle`, `gen_two_b_adjacent_swap_synchronous_nonconst_no_cycle` |
| [`CollatzAnalytic/QuasiSturmianDeltaTwoStammer.lean`](CollatzAnalytic/QuasiSturmianDeltaTwoStammer.lean) | Infinite coprime Christoffel-conjugate stammers | `straddling_stammerDet_pos`, `no_stammering_collatz_cycle_of_den_gt_detAbs`, `coprime_five_three_stammer_no_cycle`, `coprime_c27_c19_stammer_no_cycle` |
| [`CollatzAnalytic/AsyncSmoothDetFloor.lean`](CollatzAnalytic/AsyncSmoothDetFloor.lean) | Theorem B: Universal `{U, V}^*` determinant identity, commutator sorting, Stern–Brocot `{2,3}`-smoothness, CF-tower floors | `asyncBlocksWord_drift_det_identity`, `asyncBlocksWord_smooth_det_dvd`, `async_smooth_det_all_block_boundaries_floor`, `drift_UV_sub_drift_VU`, `asyncBlocksWord_drift_le_sorted`, `listStammerDet_sternBrocot_recurrences`, `lowerSternBrocotPair_stammerDet`, `upperSternBrocotPair_stammerDet`, `cf_tower_levels_sternBrocot_witnesses`, `five_three_async_mod_48_and_floor`, `c27_c19_async_floor_6666924`, `c27_c19_485_306_all_selectors_no_integer_cycle`, `c485_c84_async_floor_gt_two_pow_71` |
| [`CollatzAnalytic/DiophantineCycleBounds.lean`](CollatzAnalytic/DiophantineCycleBounds.lean) | Baker–Rhin × lower & upper Stern–Brocot tower closures & unconditional sub-`17/27` trajectory exclusion | `periodic_collatz_exists_min_pow_bound`, `baker_rhin_cycle_min_poly_bound`, `mechList_suffixBounded6`, `baker_rhin_stern_brocot_tower_no_cycle`, `baker_rhin_upper_stern_brocot_tower_no_cycle`, `c485_c1054_sub_two_pow_57_no_cycle`, `no_nontrivial_cycle_of_slope_le_17_27` |
| [`CollatzAnalytic/ParameterizedDiophantineTower.lean`](CollatzAnalytic/ParameterizedDiophantineTower.lean) | Parameterised `(a, b, κ, C)` Diophantine tower & `(c485, c1054)` instantiations across `κ ∈ {14, 2, 1}` | `HasLogMeasure`, `pade_kappa14_hasLogMeasure`, `gen_log_measure_cycle_min_poly_bound`, `mechList_gen_suffixBounded`, `gen_measure_stern_brocot_tower_no_cycle`, `c485_c1054_unconditional_pade_no_cycle`, `c485_c1054_kappa2_no_cycle`, `c485_c1054_kappa1_no_cycle` |
| [`CollatzAnalytic/DeltaTwoPhaseTransition.lean`](CollatzAnalytic/DeltaTwoPhaseTransition.lean) | Infinite exclusion rays, `17/27` slope-cone obstruction & regime dichotomy | `async_sorted_below_floor_all_selectors_no_integer_cycle`, `async_sorted_below_floor_infinite_ray_no_integer_cycle`, `c27_c19_65_41_all_selectors_no_integer_cycle`, `c27_c19_149_94_all_selectors_no_integer_cycle`, `cf_tower_infinite_rays_no_integer_cycle`, `asyncBlocksWord_slope_lower_bound`, `no_cf_parsing_of_subcritical_slope`, `no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27`, `cf_tower_critical_floor_summary`, `delta_two_phase_transition_dichotomy` |
| [`CollatzAnalytic/SubshiftFreeSubwordVise.lean`](CollatzAnalytic/SubshiftFreeSubwordVise.lean) | Subshift-free Stern–Brocot junction floor & unrestricted periodic-subword run caps | `local_block_lagarias_shift_eq`, `local_block_lagarias_div_three`, `local_block_lagarias_div_two_pow`, `subshift_free_lower_sternBrocot_junction_floor`, `c27_c19_subshift_free_junction_floor`, `c485_c84_subshift_free_junction_floor`, `subshift_free_bounded_spread_sternBrocot_no_cycle`, `c485_c1054_subshift_free_spread_four_no_cycle`, `unrestricted_cycle_state_bound`, `unrestricted_cycle_zero_run_cap`, `unrestricted_supercritical_stammerDet_natAbs_lt`, `unrestricted_supercritical_stammer_no_cycle`, `unrestricted_subcritical_stammer_no_cycle`, `subshift_free_vise_nonvacuity_witnesses` |
| [`CollatzSynthesis/AsyncSmoothDetEvaderBarrier.lean`](CollatzSynthesis/AsyncSmoothDetEvaderBarrier.lean) | Sub-modulus `{11010, 110}^*` evaders `wEvader37`, `wEvader65` | `wEvader37`, `wEvader65`, `async_smooth_det_submodulus_evader_barrier` |
| [`CollatzSynthesis/CFTowerRenormBarrier.lean`](CollatzSynthesis/CFTowerRenormBarrier.lean) | Infinite `< 17/27` family `wSlopeFamily k` & same-`(S, A)` phase-split evaders `wHighQ65`, `wHighQ149` | `wSlopeFamily_symbolic`, `wSlope78`, `wHighQ65`, `wHighQ149`, `cf_tower_renorm_and_high_multiplier_evader_barrier` |
| [`CollatzAnalytic/AffineSternBrocotCocycle.lean`](CollatzAnalytic/AffineSternBrocotCocycle.lean) | Universal `ℤ[a, b]` affine cocycle, `{a, b}`-smooth Stern–Brocot determinant law, generalised `(a, b, c)` floor, Higher-Order Halbeisen–Hungerbühler envelope & Level-0 recovery | `genHornerDrift`, `genHornerDrift_append`, `genStammerDet`, `genAsyncBlocksWord_det_identity`, `genHornerDrift_commutator`, `genStammerDet_sternBrocot_recurrences`, `lowerSternBrocotPair_genStammerDet`, `upperSternBrocotPair_genStammerDet`, `genHornerDrift_adjacent_swap`, `gen_async_sternBrocot_divisibility_floor`, `gen_affine_sharpness_witnesses`, `isGenAffineStep_block_eq`, `periodic_genAffineStep_cycle_eq`, `genBlocksWord_drift_le_sorted`, `genBlocksWord_drift_ge_reverse_sorted`, `sternBrocot_halbeisen_hungerbuhler_envelope`, `halbeisen_hungerbuhler_level0_corollary` |
| [`CollatzAnalytic/AffineCycleSharpness.lean`](CollatzAnalytic/AffineCycleSharpness.lean) | Real periodic orbit sharpness `3x+5`/`5x+1`/`3x-1` & complete balanced `(2, b, 1)` coprimality/classification via elementary `2^S - b^A = 1` solver | `three_x_plus_five_synchronous_sharpness`, `five_x_plus_one_real_cycles`, `three_x_minus_one_spread_two_cycle`, `balanced_two_b_drift_coprime`, `two_pow_sub_odd_pow_eq_one_iff`, `balanced_two_b_cycle_classification`, `no_balanced_cycle_of_non_mersenne_odd`, `five_x_plus_one_no_balanced_cycle` |

## 2. Supporting Foundation Modules Included (20 Files)

- **Effective Two-Logarithm Padé Linear-Form Stack (`CollatzAnalytic/`, 10 Files):**
  - [`CollatzAnalytic/TwoLogMeasureSharp.lean`](CollatzAnalytic/TwoLogMeasureSharp.lean) (`linear_form_kappa14_tight_small`)
  - [`CollatzAnalytic/TwoLogMeasure.lean`](CollatzAnalytic/TwoLogMeasure.lean), [`CollatzAnalytic/TwoLogIntegral.lean`](CollatzAnalytic/TwoLogIntegral.lean), [`CollatzAnalytic/TwoLogBounds.lean`](CollatzAnalytic/TwoLogBounds.lean), [`CollatzAnalytic/PadeCriterion.lean`](CollatzAnalytic/PadeCriterion.lean), [`CollatzAnalytic/RhinBridge.lean`](CollatzAnalytic/RhinBridge.lean), [`CollatzAnalytic/LinearFormBridge.lean`](CollatzAnalytic/LinearFormBridge.lean), [`CollatzAnalytic/LcmBoundChebyshev.lean`](CollatzAnalytic/LcmBoundChebyshev.lean), [`CollatzAnalytic/LcmBound.lean`](CollatzAnalytic/LcmBound.lean), [`CollatzAnalytic/LcmBase291Cert.lean`](CollatzAnalytic/LcmBase291Cert.lean)
- **Sturmian, Myhill Balance, Narrow-Spread, Swap & Stammering Foundations (`CollatzAnalytic/`, 8 Files):**
  - [`CollatzAnalytic/NoChristoffelCycles.lean`](CollatzAnalytic/NoChristoffelCycles.lean) (`no_nontrivial_balanced_cycle`)
  - [`CollatzAnalytic/SturmianDiscrepancyCycles.lean`](CollatzAnalytic/SturmianDiscrepancyCycles.lean) (`cycleDen`, `rotC`, `c27`, `c27'`)
  - [`CollatzAnalytic/TwoSwapCutRotation.lean`](CollatzAnalytic/TwoSwapCutRotation.lean) (`onesTotal`, `wordC`, `collatz_block_eq_wordC`)
  - [`CollatzAnalytic/MyhillPythagoreanSpread.lean`](CollatzAnalytic/MyhillPythagoreanSpread.lean) (`spanWeight`, `pythagorean_comma_myhill_spread_pump`)
  - [`CollatzAnalytic/PolynomialSpreadBroxMyhill.lean`](CollatzAnalytic/PolynomialSpreadBroxMyhill.lean) (`narrow_spread_four_forces_myhill_dissonance_le_two`)
  - [`CollatzAnalytic/MyhillDeltaTwoStructure.lean`](CollatzAnalytic/MyhillDeltaTwoStructure.lean) (`strict_spread_four_forbids_double_zero`, `spread_four_forbids_quadruple_one`)
  - [`CollatzAnalytic/LowSelfShiftSwapExclusion.lean`](CollatzAnalytic/LowSelfShiftSwapExclusion.lean) (`shortcutWordDrift_adjacent_swap`, `geomPQ`, bounded self-shift swap exclusion)
  - [`CollatzAnalytic/StammeringSubwordCycles.lean`](CollatzAnalytic/StammeringSubwordCycles.lean) (`stammerWord`, `stammerDet`)
- **Mathlib-Free Core Collatz Cycle Definitions (`CollatzLean/`, 2 Files):**
  - [`CollatzLean/ChristoffelCycles.lean`](CollatzLean/ChristoffelCycles.lean)
  - [`CollatzLean/TwoSwapCycles.lean`](CollatzLean/TwoSwapCycles.lean)

## 3. Standalone Lake Project & End-to-End Kernel Verification

This `lean4/` folder is configured as a self-contained Lean 4 (`v4.36.0`) Lake workspace ([`lakefile.toml`](lakefile.toml), [`lake-manifest.json`](lake-manifest.json)) containing the complete 35-file `.lean` closure (`CollatzLean/`, `CollatzAnalytic/`, `CollatzSynthesis/`, plus [`KernelVerification.lean`](KernelVerification.lean)) and its captured kernel output [`AXIOM_AUDIT_LOG.txt`](AXIOM_AUDIT_LOG.txt):

```bash
# Recompile all 34 library modules + KernelVerification.lean fresh from .lean source
# and assert all 121 audited declarations depend strictly on {propext, Classical.choice, Quot.sound}:
python3 ../simulations/verify_lean4_kernel.py --rebuild

# Or full standalone Lake build from a clean clone:
cd lean4 && lake exe cache get && lake build
```

<!-- APAF Bioinformatics | MANIFEST.md | Approved | 2026-12-03 -->
