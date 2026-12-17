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
import CollatzSynthesis.UnconditionalNaturalDensityOne

/-!
# Standalone Unconditional Collatz & Diophantine Flagship Theorems (`UnconditionalFlagships`)

Compact reviewer entrypoint collecting headline unconditional theorems across a strictly bounded
transitive dependency cone (`149` files out of `530`, `28.1%` of the codebase, omitting all
conditional Tier 3A `W = 113` / Bohr scaffolding):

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
open CollatzSynthesis

export CollatzAnalytic.ChristoffelClosedFormModD (christoffelC_closed_form_monomial_mod_cycleDen)
export CollatzAnalytic.LorenzBraidKnotRigidity (unknot_unique_torus_braid_collatz_cycle)
export CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
  (binaryEntropy_log3_two_lt_nineteen_twentieths nonperiodic_shortcut_orbit_rpow_summable)
export CollatzAnalytic.AdjacentSwapEffectiveFiniteness (adjacent_swap_christoffel_effective_finiteness)
export CollatzAnalytic.PadicTwoLogUnconditional (unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop)
export CollatzAnalytic.TwoLogWuPadeKappa9 (linear_form_two_log_kappa9_unconditional)
export CollatzAnalytic.LinearDefectPolyBoxExclusion (parametric_linear_sturmian_defect_poly_box_finiteness)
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

-- APAF Bioinformatics | UnconditionalFlagships.lean | Approved | 2026-12-17
