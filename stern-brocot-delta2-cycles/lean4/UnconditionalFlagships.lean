/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ChristoffelClosedFormModD
import CollatzAnalytic.LorenzBraidKnotRigidity
import CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
import CollatzAnalytic.AdjacentSwapEffectiveFiniteness
import CollatzAnalytic.RunTranspositionEffectiveFiniteness
import CollatzAnalytic.PadicTwoLogUnconditional
import CollatzAnalytic.TwoLogWuPadeKappa9
import CollatzAnalytic.Kappa9CycleAndValleyUpgrades
import CollatzAnalytic.LinearDefectPolyBoxExclusion
import CollatzAnalytic.LinearHorizonBallotDisjointnessCore
import CollatzAnalytic.PuncturedShellLagariasUnificationCore
import CollatzAnalytic.LinearHorizonSubShellExtinctionCore
import CollatzAnalytic.TranscendentalCarryActiveFloorCore
import CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore
import CollatzAnalytic.GarnerTerrasStoppingTimeCore
import CollatzAnalytic.RationalGhostShellAccumulationCore
import CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore
import CollatzAnalytic.RationalGhostTopologicalDensityCore
import CollatzAnalytic.DiophantineBallotExitDropAndPolylogTotalStoppingCore
import CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore
import CollatzAnalytic.GlidePeakExcursionPinchAndPolynomialOrbitCapCore
import CollatzAnalytic.BackwardPreimageHalfBitAndThreeAdicPhaseLockCore
import CollatzAnalytic.StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore
import CollatzAnalytic.BackwardPreimageHalfFibonacciFloorAndBipartiteBasinCore
import CollatzAnalytic.DivergenceUpwardExitFrequentShellCore
import CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore
import CollatzAnalytic.ShellShiftNearCriticalBandAndBohrPhaseRigidityCore
import CollatzSynthesis.UnconditionalNaturalDensityOne

/-!
# Standalone Unconditional Collatz & Diophantine Flagship Theorems (`UnconditionalFlagships`)

Compact reviewer entrypoint collecting headline unconditional theorems across a strictly bounded
transitive dependency cone (`171` files out of `553`, `30.9%` of the codebase, `89,915` lines, omitting all
conditional Tier 3A `W = 113` / Bohr scaffolding), grouped into four reviewer tiers:

## Group I. Foundational Diophantine, Sturmian, Braid, & Natural-Density-One Flagships
1. **Christoffel Congruence Mod `D` (`7`-file cone):** `christoffelC_closed_form_monomial_mod_cycleDen`.
2. **Birman-Williams Lorenz Braid Unknot Theorem (`8`-file cone):** `unknot_unique_torus_braid_collatz_cycle`.
3. **Sub-Unit Shortcut Orbit Power Summability (`7`-file cone):**
   `binaryEntropy_log3_two_lt_nineteen_twentieths`, `nonperiodic_shortcut_orbit_rpow_summable`, and
   `nonperiodic_shortcut_orbit_nineteen_twentieths_summable`.
4. **Perturbed Sturmian Effective Finiteness (`22`-file cone):**
   `adjacent_swap_christoffel_effective_finiteness` and
   `one_run_transposition_sturmian_effective_finiteness`.
5. **Unconditional `p`-Adic Prime Growth (`35`-file cone):**
   `unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop`.
6. **Wu `κ = 9` Two-Logarithm Form & Shortcut Cycle Cap (`82`-file cone):**
   `linear_form_two_log_kappa9_unconditional` and `shortcut_cycle_kappa9_polynomial_min_bound`.
7. **Linear Sturmian Defect Polynomial-Box Exclusion (`72`-file cone):**
   `parametric_linear_sturmian_defect_poly_box_finiteness`.
8. **Natural-Density-One Orbit Minimums (`65`-file cone):**
   `tao_remark_1_16_unconditional_natural_density_one`.

## Group II. Wall-1 Structural Reductions & Two-Prime / Mirror Reciprocity (Publishable Core)
9. **Linear-Horizon `21 * B` Ballot-Cone Modular Disjointness Reduction (`63`-file cone, `#562`):**
   `unconditional_linear_horizon_ballot_disjointness_reduction`.
10. **Zero-Wrap Two-Prime Reciprocity, Linear Carry Sandwich, & Dual `3`-Adic Reduction (`63`-file cone, `#564`):**
    `zero_wrap_two_prime_reciprocity_and_strict_ballot_carry_sandwich`.
11. **Infinite-Horizon `3x - 1` Ballot Cone & Punctured-Shell `[1, 32)` Unification (`65`-file cone, `#565`):**
    `foil_minus_infinite_ballot_cone_and_lagarias_punctured_shell_unification`.
12. **Mirror-Shell `2`-Adic Reciprocity, `3`-Adic Band Localisation, & Top-Shell Obstruction (`69`-file cone, `#568`):**
    `mirror_shell_reciprocity_three_adic_band_and_top_shell_obstruction`.
13. **Frequent-Shell Top-Sixth Upward-Exit Divergence Split (`69`-file cone, `#579`):**
    `divergence_upward_exit_top_sixth_and_frequent_shell_reduction`.

## Group III. Unconditional Power-Saving Density, Stopping-Time, & Carry-Active Bounds
14. **Linear-Horizon `21 * B` Sub-Shell Capacity Extinction & `O(N^(19/20))` Power Saving (`64`-file cone, `#566`):**
    `linear_horizon_twentyone_subshell_extinction_and_power_saving`.
15. **Sign-Asymmetric Transcendental Carry-Active Floor & Foil Cycle Separation (`69`-file cone, `#567`):**
    `sign_asymmetric_transcendental_carryActive_floor_and_foil_cycle_separation`.
16. **Garner-Terras-Lagarias Power-Saving Stopping Time & Sign Duality (`70`-file cone, `#569`):**
    `garner_terras_stopping_time_power_saving_and_sign_duality`.
17. **Korec Horizon Power-Saving Exponent Drop & Phase Transition (`69`-file cone, `#571`):**
    `korec_power_saving_exponent_drop_and_phase_transition`.

## Group IV. `2`-Adic Ghost Geography, Valuation/Fiber/Bohr Rigidity, & Wall-1 Upgrade Corollaries
18. **`2`-Adic Rational Ghost Interior Shell Accumulation & Target Evacuation (`70`-file cone, `#570`):**
    `rational_ghost_interior_shell_accumulation_and_target_evacuation`.
19. **`[0, 1]` Topological Density & Linear-Weight Ghost Evacuation (`72`-file cone, `#572`):**
    `rational_ghost_topological_density_and_linear_weight_evacuation`.
20. **Diophantine Ballot-Exit Pinch & Polylogarithmic Total Stopping Time (`74`-file cone, `#573`):**
    `diophantine_ballot_exit_pinch_and_polylog_total_stopping`.
21. **Shifted `+1` Even-Defect Valuation Lock & Sub-Critical Shell Gap (`73`-file cone, `#574`):**
    `shifted_even_defect_valuation_lock_and_subcritical_shell_gap`.
22. **Glide Peak-Excursion Pinch & Global Polynomial Orbit Cap (`75`-file cone, `#575`):**
    `glide_peak_excursion_pinch_and_polynomial_orbit_cap`.
23. **Backward-Preimage Half-Bit Cap & Three-Adic Phase Lock (`74`-file cone, `#576`):**
    `backward_preimage_half_bit_cap_and_three_adic_phase_lock`.
24. **Strict-Ballot `3`-Adic Fiber Collapse & Equal-Weight Collision Pinch (`76`-file cone, `#577`):**
    `strict_ballot_three_adic_fiber_collapse_and_collision_pinch`.
25. **Backward-Preimage Half-Fibonacci Floor, Bipartite `1`-Basin Duality, & Wall-1 Absorption (`77`-file cone, `#578`):**
    `backward_preimage_half_fibonacci_floor_and_bipartite_basin`.
26. **Sub-Horizon Supercritical Ghost Evacuation & Offset-Scale Dominance (`74`-file cone, `#580`):**
    `supercritical_subhorizon_ghost_evacuation_and_offset_dominance`.
27. **Translated-Shell Shift Identity, Near-Critical `16/25` Pruning, & Negative-Power Bohr Phase Rigidity (`70`-file cone, `#581`):**
    `shell_shift_near_critical_band_and_bohr_phase_rigidity`.
-/

namespace UnconditionalFlagships

open scoped BigOperators
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ChristoffelClosedFormModD
open CollatzAnalytic.LorenzBraidKnotRigidity
open CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
open CollatzAnalytic.AdjacentSwapEffectiveFiniteness
open CollatzAnalytic.RunTranspositionEffectiveFiniteness
open CollatzAnalytic.PadicTwoLogUnconditional
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.Kappa9CycleAndValleyUpgrades
open CollatzAnalytic.LinearDefectPolyBoxExclusion
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.PuncturedShellLagariasUnificationCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.TranscendentalCarryActiveFloorCore
open CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore
open CollatzAnalytic.GarnerTerrasStoppingTimeCore
open CollatzAnalytic.RationalGhostShellAccumulationCore
open CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore
open CollatzAnalytic.RationalGhostTopologicalDensityCore
open CollatzAnalytic.DiophantineBallotExitDropAndPolylogTotalStoppingCore
open CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore
open CollatzAnalytic.GlidePeakExcursionPinchAndPolynomialOrbitCapCore
open CollatzAnalytic.BackwardPreimageHalfBitAndThreeAdicPhaseLockCore
open CollatzAnalytic.StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore
open CollatzAnalytic.BackwardPreimageHalfFibonacciFloorAndBipartiteBasinCore
open CollatzAnalytic.DivergenceUpwardExitFrequentShellCore
open CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore
open CollatzAnalytic.ShellShiftNearCriticalBandAndBohrPhaseRigidityCore
open CollatzSynthesis

export CollatzAnalytic.ChristoffelClosedFormModD (christoffelC_closed_form_monomial_mod_cycleDen)
export CollatzAnalytic.LorenzBraidKnotRigidity (unknot_unique_torus_braid_collatz_cycle)
export CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
  (binaryEntropy_log3_two_lt_nineteen_twentieths nonperiodic_shortcut_orbit_rpow_summable)
export CollatzAnalytic.AdjacentSwapEffectiveFiniteness (adjacent_swap_christoffel_effective_finiteness)
export CollatzAnalytic.PadicTwoLogUnconditional (unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop)
export CollatzAnalytic.TwoLogWuPadeKappa9 (linear_form_two_log_kappa9_unconditional)
export CollatzAnalytic.LinearDefectPolyBoxExclusion (parametric_linear_sturmian_defect_poly_box_finiteness)
export CollatzAnalytic.LinearHorizonBallotDisjointnessCore
  (unconditional_linear_horizon_ballot_disjointness_reduction
    zero_wrap_two_prime_reciprocity_and_strict_ballot_carry_sandwich)
export CollatzAnalytic.PuncturedShellLagariasUnificationCore
  (foil_minus_infinite_ballot_cone_and_lagarias_punctured_shell_unification)
export CollatzAnalytic.LinearHorizonSubShellExtinctionCore
  (linear_horizon_twentyone_subshell_extinction_and_power_saving)
export CollatzAnalytic.TranscendentalCarryActiveFloorCore
  (sign_asymmetric_transcendental_carryActive_floor_and_foil_cycle_separation)
export CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore
  (mirror_shell_reciprocity_three_adic_band_and_top_shell_obstruction)
export CollatzAnalytic.GarnerTerrasStoppingTimeCore
  (garner_terras_stopping_time_power_saving_and_sign_duality)
export CollatzAnalytic.RationalGhostShellAccumulationCore
  (rational_ghost_interior_shell_accumulation_and_target_evacuation)
export CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore
  (korec_power_saving_exponent_drop_and_phase_transition)
export CollatzAnalytic.RationalGhostTopologicalDensityCore
  (rational_ghost_topological_density_and_linear_weight_evacuation)
export CollatzAnalytic.DiophantineBallotExitDropAndPolylogTotalStoppingCore
  (diophantine_ballot_exit_pinch_and_polylog_total_stopping)
export CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore
  (shifted_even_defect_valuation_lock_and_subcritical_shell_gap)
export CollatzAnalytic.GlidePeakExcursionPinchAndPolynomialOrbitCapCore
  (glide_peak_excursion_pinch_and_polynomial_orbit_cap)
export CollatzAnalytic.BackwardPreimageHalfBitAndThreeAdicPhaseLockCore
  (backward_preimage_half_bit_cap_and_three_adic_phase_lock)
export CollatzAnalytic.StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore
  (strict_ballot_three_adic_fiber_collapse_and_collision_pinch)
export CollatzAnalytic.BackwardPreimageHalfFibonacciFloorAndBipartiteBasinCore
  (backward_preimage_half_fibonacci_floor_and_bipartite_basin)
export CollatzAnalytic.DivergenceUpwardExitFrequentShellCore
  (divergence_upward_exit_top_sixth_and_frequent_shell_reduction)
export CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore
  (supercritical_subhorizon_ghost_evacuation_and_offset_dominance)
export CollatzAnalytic.ShellShiftNearCriticalBandAndBohrPhaseRigidityCore
  (shell_shift_near_critical_band_and_bohr_phase_rigidity)
export CollatzSynthesis (tao_remark_1_16_unconditional_natural_density_one)

/-- For every nonperiodic shortcut orbit starting at `x₀ ≥ 1`, the reciprocal power series
`∑ 1 / (iterShortcut n x₀) ^ (19 / 20)` converges with a uniform bound `C` independent of `x₀`. -/
theorem nonperiodic_shortcut_orbit_nineteen_twentieths_summable :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → Function.Injective (fun n : ℕ => iterShortcut n x₀) →
        Summable (fun n : ℕ => (1 : ℝ) / (iterShortcut n x₀ : ℝ) ^ (19 / 20 : ℝ)) ∧
        ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (iterShortcut n x₀ : ℝ) ^ (19 / 20 : ℝ) ≤ C :=
  nonperiodic_shortcut_orbit_rpow_summable binaryEntropy_log3_two_lt_nineteen_twentieths

/-- For every fixed `1`-run length `b ≥ 1`, there exists `S₀` such that for all `S ≥ S₀` and every
valid non-subconvergent primitive Christoffel triple `(A, S, c)` (`2^S < 2 * 3^A`), transposing a
leading `1^b 0` / `0 1^b` run yields `(2^S - 3^A) ∤ wordC S w_rot`. -/
theorem one_run_transposition_sturmian_effective_finiteness :
    ∀ b : ℕ, 1 ≤ b → ∃ S₀ : ℕ, ∀ (A S c : ℕ), S₀ ≤ S → 2 ≤ A → A < S → c ≤ S - 2 →
      Nat.Coprime A S → 3 ^ A < 2 ^ S → 2 ^ S < 2 * 3 ^ A →
      let wc : ℕ → Bool := fun k => decide (CollatzAnalytic.NoChristoffelCycles.isMechOne A S c (k % S))
      (((∀ i < b, wc i = true) ∧ wc b = false) →
        ¬ ((2 ^ S - 3 ^ A) ∣ CollatzAnalytic.TwoSwapCutRotation.wordC S
          (CollatzAnalytic.RunTranspositionChristoffelReduction.rotPrefixRight S b wc))) ∧
      ((wc 0 = false ∧ (∀ i : ℕ, 1 ≤ i → i ≤ b → wc i = true)) →
        ¬ ((2 ^ S - 3 ^ A) ∣ CollatzAnalytic.TwoSwapCutRotation.wordC S
          (CollatzAnalytic.RunTranspositionChristoffelReduction.rotPrefixLeft S b wc))) :=
  one_run_transposition_dual_pinch_and_effective_finiteness.2

/-- Every periodic `iterShortcut` orbit with period `S ≥ 1` and minimum `x_min ≥ 1` satisfies the
unconditional Wu `κ = 9` polynomial cap `x_min ≤ (C₉ / 3) * S ^ 10`. -/
theorem shortcut_cycle_kappa9_polynomial_min_bound :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ S x_min : ℕ, 1 ≤ S → 1 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        (x_min : ℝ) ≤ (C₉ / 3) * (S : ℝ) ^ (10 : ℝ) :=
  shortcut_cycle_kappa9_unconditional_min_cap.1

end UnconditionalFlagships

#print axioms UnconditionalFlagships.christoffelC_closed_form_monomial_mod_cycleDen
#print axioms UnconditionalFlagships.unknot_unique_torus_braid_collatz_cycle
#print axioms UnconditionalFlagships.nonperiodic_shortcut_orbit_nineteen_twentieths_summable
#print axioms UnconditionalFlagships.adjacent_swap_christoffel_effective_finiteness
#print axioms UnconditionalFlagships.one_run_transposition_sturmian_effective_finiteness
#print axioms UnconditionalFlagships.unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop
#print axioms UnconditionalFlagships.linear_form_two_log_kappa9_unconditional
#print axioms UnconditionalFlagships.shortcut_cycle_kappa9_polynomial_min_bound
#print axioms UnconditionalFlagships.parametric_linear_sturmian_defect_poly_box_finiteness
#print axioms UnconditionalFlagships.tao_remark_1_16_unconditional_natural_density_one
#print axioms UnconditionalFlagships.unconditional_linear_horizon_ballot_disjointness_reduction
#print axioms UnconditionalFlagships.zero_wrap_two_prime_reciprocity_and_strict_ballot_carry_sandwich
#print axioms UnconditionalFlagships.foil_minus_infinite_ballot_cone_and_lagarias_punctured_shell_unification
#print axioms UnconditionalFlagships.linear_horizon_twentyone_subshell_extinction_and_power_saving
#print axioms UnconditionalFlagships.sign_asymmetric_transcendental_carryActive_floor_and_foil_cycle_separation
#print axioms UnconditionalFlagships.mirror_shell_reciprocity_three_adic_band_and_top_shell_obstruction
#print axioms UnconditionalFlagships.garner_terras_stopping_time_power_saving_and_sign_duality
#print axioms UnconditionalFlagships.rational_ghost_interior_shell_accumulation_and_target_evacuation
#print axioms UnconditionalFlagships.korec_power_saving_exponent_drop_and_phase_transition
#print axioms UnconditionalFlagships.rational_ghost_topological_density_and_linear_weight_evacuation
#print axioms UnconditionalFlagships.diophantine_ballot_exit_pinch_and_polylog_total_stopping
#print axioms UnconditionalFlagships.shifted_even_defect_valuation_lock_and_subcritical_shell_gap
#print axioms UnconditionalFlagships.glide_peak_excursion_pinch_and_polynomial_orbit_cap
#print axioms UnconditionalFlagships.backward_preimage_half_bit_cap_and_three_adic_phase_lock
#print axioms UnconditionalFlagships.strict_ballot_three_adic_fiber_collapse_and_collision_pinch
#print axioms UnconditionalFlagships.backward_preimage_half_fibonacci_floor_and_bipartite_basin
#print axioms UnconditionalFlagships.divergence_upward_exit_top_sixth_and_frequent_shell_reduction
#print axioms UnconditionalFlagships.supercritical_subhorizon_ghost_evacuation_and_offset_dominance
#print axioms UnconditionalFlagships.shell_shift_near_critical_band_and_bohr_phase_rigidity

-- APAF Bioinformatics | UnconditionalFlagships.lean | Approved | 2026-12-18
