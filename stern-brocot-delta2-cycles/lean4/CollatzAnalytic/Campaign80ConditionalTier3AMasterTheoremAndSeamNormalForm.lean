/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FrontierWitnessSharpCeilingBoxScaleAndDichotomyCore
import CollatzAnalytic.Tier3ATwoSeamIsolationAndExitFreeCollapseCore
import CollatzAnalytic.ConditionalTier3AMasterTheoremCore
import CollatzAnalytic.Campaign79R545ThreeBandBranch2ClosureDE0166AndTier3ABridge

/-!
# Campaign 80 Synthesis: Conditional Tier 3A Master Theorem & Two-Seam Normal Form (`#529`–`#532`)

Re-exports Tracks 80A–80C (`#529`–`#531`) and defines Principal Declaration `#532`
(`campaign80_conditional_tier3a_master_theorem_and_seam_normal_form`) unifying:
1. `Tier3A_NoNontrivialPositiveCycles` from OpenAI Families `382`–`383` and the two Campaign 80
   seams (`GlobalCycleDeepResidenceKLPinskerSeam`, `GlobalCycleNonDeepExcursionReturnSeam`);
2. Exit-free `[1, 35]` single-seam collapse (`#530`);
3. `FrontierCycleWitness` sharp `O(S^(201/100))`, `O(log₂ S)`, and `c_rad * (2^S)^(100/101)` bounds
   and counterexample normal form;
4. Campaign 79's `#528` Branch-3 `L₀ = Nat.log 2 X₀ + 1` unique-fibre dichotomy and `(1 / 3, 2)`
   intermediate carry-ratio lock.
-/

namespace CollatzAnalytic.Campaign80ConditionalTier3AMasterTheoremAndSeamNormalForm

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CompositeModulusSkewProductAndCRTBase
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore
open CollatzAnalytic.FrontierWitnessSharpCeilingBoxScaleAndDichotomyCore
open CollatzAnalytic.Tier3ATwoSeamIsolationAndExitFreeCollapseCore
open CollatzAnalytic.ConditionalTier3AMasterTheoremCore
open CollatzAnalytic.ConditionalTier3AThreeBandAndLongTypeReductionCore
open CollatzAnalytic.Campaign79R545ThreeBandBranch2ClosureDE0166AndTier3ABridge

export CollatzAnalytic.FrontierWitnessSharpCeilingBoxScaleAndDichotomyCore
  (frontier_witness_sharp_ceiling_radical_and_half_residence_dichotomy)
export CollatzAnalytic.Tier3ATwoSeamIsolationAndExitFreeCollapseCore
  (GlobalCycleDeepResidenceKLPinskerSeam
   GlobalCycleNonDeepExcursionReturnSeam
   tier3a_two_seam_exit_free_collapse_and_witness_exclusion)
export CollatzAnalytic.ConditionalTier3AMasterTheoremCore
  (conditional_tier3a_no_nontrivial_positive_cycles_master
   conditional_tier3a_counterexample_normal_form)

/-- **Principal Declaration `#532` (`Track 80D`: Campaign 80 Master Synthesis & Two-Seam Normal Form):**
Bundles `#531` (Conditional Tier 3A Master Theorem), `#530` (exit-free `[1, 35]` single-seam collapse),
`conditional_tier3a_counterexample_normal_form`, and Campaign 79's `#528` Branch-3 log-scale unique-fibre
dichotomy + `(1 / 3, 2)` carry-ratio lock into one end-to-end kernel-verified theorem. -/
theorem campaign80_conditional_tier3a_master_theorem_and_seam_normal_form
    (h_per : OpenAILogTwoDivLogThreeExponentTwo)
    (h_abc : OpenAIClassicalABCVariantLt) :
    (GlobalCycleDeepResidenceKLPinskerSeam →
      GlobalCycleNonDeepExcursionReturnSeam →
      Tier3A_NoNontrivialPositiveCycles) ∧
    (GlobalCycleDeepResidenceKLPinskerSeam →
      ∀ W : FrontierCycleWitness,
        ¬ ∀ t : ℕ, (iterShortcut t W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ)) ∧
    (¬ Tier3A_NoNontrivialPositiveCycles →
      ∃ C_x C_box C_band c_rad : ℝ,
        1 ≤ C_x ∧ 0 < C_box ∧ 0 < C_band ∧ 0 < c_rad ∧
        ∃ W : FrontierCycleWitness,
          let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
          let W_box := hoverBoxScale W.x_min 35 + 128
          2 ≤ W.S ∧
          (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (201 / 100 : ℝ) ∧
          (W_box : ℝ) ≤ C_box * (Real.log (W.S : ℝ) / Real.log 2) ∧
          c_rad * ((2 : ℝ) ^ W.S) ^ (100 / 101 : ℝ) ≤ (radNat (2 ^ W.S - 3 ^ m) : ℝ) ∧
          (¬ GlobalCycleDeepResidenceKLPinskerSeam ∨ ¬ GlobalCycleNonDeepExcursionReturnSeam)) ∧
    ((∀ {E_shell X₀ : ℕ}, 1 ≤ X₀ →
        ∀ (L K C x_start : Fin E_shell → ℕ),
        (∀ e, X₀ ≤ x_start e ∧ x_start e < 2 * X₀) →
        (∀ t : ℕ × ℕ × ℕ,
          let S_t := (Finset.univ : Finset (Fin E_shell)).filter (fun e => (L e, K e, C e) = t)
          Set.InjOn x_start (S_t : Set (Fin E_shell)) ∧
          ∃ f : ℕ → ℕ, (∀ e ∈ S_t, X₀ ≤ f (x_start e) ∧ f (x_start e) < 2 * X₀) ∧
            (∀ e ∈ S_t, 2 ^ t.1 * f (x_start e) = 3 ^ t.2.1 * x_start e + t.2.2)) →
        let L₀ := Nat.log 2 X₀ + 1
        let E_mid_short := (Finset.univ : Finset (Fin E_shell)).filter (fun e => L e < L₀)
        let E_very_long := (Finset.univ : Finset (Fin E_shell)).filter (fun e => L₀ ≤ L e)
        let T_very_long := E_very_long.image (fun e => (L e, K e, C e))
        E_shell ≤ 2 * E_mid_short.card ∨ E_shell ≤ 2 * T_very_long.card) ∧
      (∀ {X₀ L K C x x_next : ℕ}, 1 ≤ X₀ → L ≤ Nat.log 2 X₀ → K ≤ L →
        X₀ ≤ x → x < 2 * X₀ → X₀ ≤ x_next → x_next < 2 * X₀ →
        2 ^ L * x_next = 3 ^ K * x + C → C + 2 ^ L ≤ 2 ^ (L - K) * 3 ^ K →
        3 ^ K < 2 ^ (L + 1) ∧ 2 ^ L < 3 ^ (K + 1))) := by
  have hmu := openai_period_exponent_two_iff_two_three_log_exponent_two.mp h_per
  have habc := openai_classical_abc_iff_effective_abc.mp h_abc
  obtain ⟨_, hfib_dich, hratio_lock, _⟩ :=
    conditional_tier3a_r545_three_band_and_branch3_reduction_suite hmu habc
  exact ⟨fun hs1 hs2 => conditional_tier3a_no_nontrivial_positive_cycles_master h_per h_abc hs1 hs2,
    (tier3a_two_seam_exit_free_collapse_and_witness_exclusion h_per h_abc).1,
    fun hneg => conditional_tier3a_counterexample_normal_form h_per h_abc hneg,
    ⟨hfib_dich, hratio_lock⟩⟩

end CollatzAnalytic.Campaign80ConditionalTier3AMasterTheoremAndSeamNormalForm

-- APAF Bioinformatics | Campaign80ConditionalTier3AMasterTheoremAndSeamNormalForm.lean | Approved | 2026-12-17