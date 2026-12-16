/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FrontierWitnessSharpCeilingBoxScaleAndDichotomyCore

/-!
# Tier 3A Two-Seam Isolation & Exit-Free `[1, 35]` Single-Seam Collapse (`Track 80B`, `#530`)

Isolates the exact two remaining structural obstructions after Campaign 79 (`DE-0166`) as
clean, standalone `Prop` predicates at the Track 80A sharp scales (`#529`):
1. **`GlobalCycleDeepResidenceKLPinskerSeam`:** Rules out deep-residence (`|I_deep| ≥ S / 2`)
   `FrontierCycleWitness` orbits equipped with `M_cross` disjoint factor-`2` radial-jump blocks
   inside `[x_min, 35 * x_min]` and `(1 / 2) * S - 3 * C_band * S^(993/1000) ≤ 2 * W_box * M_cross + W_box`.
2. **`GlobalCycleNonDeepExcursionReturnSeam`:** Rules out non-deep-residence (`|I_deep| < S / 2`)
   `FrontierCycleWitness` orbits at the sharp `O(S^(201/100))`, `O(log₂ S)`, and
   `c_rad * (2^S)^(100/101)` scales.
3. **`exit_free_35_witness_forces_full_deep_residence` (`0` Premises):** Any `[x_min, 35 * x_min]`
   exit-free `FrontierCycleWitness` satisfies `I_deep = Finset.range W.S`, rendering
   `GlobalCycleNonDeepExcursionReturnSeam` vacuous.
4. **`tier3a_two_seam_exit_free_collapse_and_witness_exclusion` (`#530`):** Proves that under
   `OpenAILogTwoDivLogThreeExponentTwo` + `OpenAIClassicalABCVariantLt`,
   `GlobalCycleDeepResidenceKLPinskerSeam` alone excludes `[1, 35]` exit-free witnesses, and both
   seams together yield `IsEmpty FrontierCycleWitness`.
-/

namespace CollatzAnalytic.Tier3ATwoSeamIsolationAndExitFreeCollapseCore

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

/-! ## 1. Surviving Two Seams After Campaign 79 (`DE-0166`) -/

/-- **Branch-2 Surviving Seam (`GlobalCycleDeepResidenceKLPinskerSeam`):**
No `FrontierCycleWitness` at the Track 80A sharp scales can spend at least `S / 2` steps inside
`I_deep` (with `[x_min, 35 * x_min]` windows of width `W_box`) and exhibit `M_cross` disjoint
factor-`2` jump blocks satisfying `(1 / 2) * S - 3 * C_band * S^(993/1000) ≤ 2 * W_box * M_cross + W_box`. -/
def GlobalCycleDeepResidenceKLPinskerSeam : Prop :=
  ∀ C_x C_box C_band c_rad : ℝ, 1 ≤ C_x → 0 < C_box → 0 < C_band → 0 < c_rad →
    ¬ ∃ W : FrontierCycleWitness,
      let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
      let W_box := hoverBoxScale W.x_min 35 + 128
      let I_deep := (Finset.range W.S).filter (fun t =>
        ∀ j < W_box, (W.x_min : ℝ) ≤ (iterShortcut (t + j) W.x_min : ℝ) ∧
          (iterShortcut (t + j) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))
      2 ≤ W.S ∧
      (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (201 / 100 : ℝ) ∧
      (W_box : ℝ) ≤ C_box * (Real.log (W.S : ℝ) / Real.log 2) ∧
      c_rad * ((2 : ℝ) ^ W.S) ^ (100 / 101 : ℝ) ≤ (radNat (2 ^ W.S - 3 ^ m) : ℝ) ∧
      (1 / 2 : ℝ) * (W.S : ℝ) ≤ (I_deep.card : ℝ) ∧
      ∃ (M_cross : ℕ) (w : Fin M_cross → ℕ),
        (∀ i, w i ∈ I_deep ∧ w i + W_box ≤ W.S) ∧
        (∀ i j : Fin M_cross, i < j → w i + W_box ≤ w j) ∧
        (∀ i, ∃ u < W_box, ∃ v < W_box, u ≠ v ∧
          2 * iterShortcut (w i + v) W.x_min < iterShortcut (w i + u) W.x_min) ∧
        (1 / 2 : ℝ) * (W.S : ℝ) - 3 * C_band * (W.S : ℝ) ^ (993 / 1000 : ℝ) ≤
          2 * (W_box : ℝ) * (M_cross : ℝ) + (W_box : ℝ)

/-- **Branch-3 Surviving Seam (`GlobalCycleNonDeepExcursionReturnSeam`):**
No `FrontierCycleWitness` at the Track 80A sharp scales can spend strictly less than `S / 2` steps
in `I_deep` (exiting `[x_min, 35 * x_min]` across higher shells / intermediate-to-very-long returns). -/
def GlobalCycleNonDeepExcursionReturnSeam : Prop :=
  ∀ C_x C_box c_rad : ℝ, 1 ≤ C_x → 0 < C_box → 0 < c_rad →
    ¬ ∃ W : FrontierCycleWitness,
      let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
      let W_box := hoverBoxScale W.x_min 35 + 128
      let I_deep := (Finset.range W.S).filter (fun t =>
        ∀ j < W_box, (W.x_min : ℝ) ≤ (iterShortcut (t + j) W.x_min : ℝ) ∧
          (iterShortcut (t + j) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))
      2 ≤ W.S ∧
      (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (201 / 100 : ℝ) ∧
      (W_box : ℝ) ≤ C_box * (Real.log (W.S : ℝ) / Real.log 2) ∧
      c_rad * ((2 : ℝ) ^ W.S) ^ (100 / 101 : ℝ) ≤ (radNat (2 ^ W.S - 3 ^ m) : ℝ) ∧
      (I_deep.card : ℝ) < (1 / 2 : ℝ) * (W.S : ℝ)

/-! ## 2. Exit-Free `[1, 35]` Collapse & Principal Declaration `#530` -/

/-- Any `FrontierCycleWitness` whose orbit stays inside `[W.x_min, 35 * W.x_min]` has
`I_deep = Finset.range W.S`, forcing `(1 / 2) * W.S ≤ I_deep.card`. -/
theorem exit_free_35_witness_forces_full_deep_residence (W : FrontierCycleWitness)
    (h35 : ∀ t : ℕ, (iterShortcut t W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ)) :
    let W_box := hoverBoxScale W.x_min 35 + 128
    let I_deep := (Finset.range W.S).filter (fun t =>
      ∀ j < W_box, (W.x_min : ℝ) ≤ (iterShortcut (t + j) W.x_min : ℝ) ∧
        (iterShortcut (t + j) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))
    I_deep = Finset.range W.S ∧
    (1 / 2 : ℝ) * (W.S : ℝ) ≤ (I_deep.card : ℝ) := by
  intro W_box I_deep
  have hI_eq : I_deep = Finset.range W.S := by
    ext t
    simp only [I_deep, Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]
    intro _ j _
    exact ⟨by exact_mod_cast W.hmin (t + j), h35 (t + j)⟩
  refine ⟨hI_eq, ?_⟩
  rw [hI_eq, Finset.card_range]
  have hS_nn : (0 : ℝ) ≤ (W.S : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Principal Declaration `#530` (`Track 80B`: Two-Seam Isolation & Exit-Free Collapse):**
Under `OpenAILogTwoDivLogThreeExponentTwo` and `OpenAIClassicalABCVariantLt`:
1. `GlobalCycleDeepResidenceKLPinskerSeam` ALONE excludes every `[1, 35]` exit-free
   `FrontierCycleWitness`.
2. Both `GlobalCycleDeepResidenceKLPinskerSeam` and `GlobalCycleNonDeepExcursionReturnSeam`
   together establish `IsEmpty FrontierCycleWitness`. -/
theorem tier3a_two_seam_exit_free_collapse_and_witness_exclusion
    (h_per : OpenAILogTwoDivLogThreeExponentTwo)
    (h_abc : OpenAIClassicalABCVariantLt) :
    (GlobalCycleDeepResidenceKLPinskerSeam →
      ∀ W : FrontierCycleWitness,
        ¬ ∀ t : ℕ, (iterShortcut t W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ)) ∧
    (GlobalCycleDeepResidenceKLPinskerSeam →
      GlobalCycleNonDeepExcursionReturnSeam →
      IsEmpty FrontierCycleWitness) := by
  have hmu := openai_period_exponent_two_iff_two_three_log_exponent_two.mp h_per
  have habc := openai_classical_abc_iff_effective_abc.mp h_abc
  obtain ⟨C_x, C_box, C_band, c_rad, hCx1, hCbox_pos, hCband_pos, hcrad_pos, h529⟩ :=
    frontier_witness_sharp_ceiling_radical_and_half_residence_dichotomy hmu habc
  refine ⟨fun h_seam1 W h35 => ?_, fun h_seam1 h_seam2 => ⟨fun W => ?_⟩⟩
  · obtain ⟨hS2, hxmin, hbox, hradW, hdich⟩ := h529 W
    obtain ⟨_, hhalf_ge⟩ := exit_free_35_witness_forces_full_deep_residence W h35
    rcases hdich with hlt | hdeep
    · exact absurd hlt (not_lt.mpr hhalf_ge)
    · exact h_seam1 C_x C_box C_band c_rad hCx1 hCbox_pos hCband_pos hcrad_pos
        ⟨W, hS2, hxmin, hbox, hradW, hdeep⟩
  · obtain ⟨hS2, hxmin, hbox, hradW, hdich⟩ := h529 W
    rcases hdich with hlt | hdeep
    · exact h_seam2 C_x C_box c_rad hCx1 hCbox_pos hcrad_pos
        ⟨W, hS2, hxmin, hbox, hradW, hlt⟩
    · exact h_seam1 C_x C_box C_band c_rad hCx1 hCbox_pos hCband_pos hcrad_pos
        ⟨W, hS2, hxmin, hbox, hradW, hdeep⟩

end CollatzAnalytic.Tier3ATwoSeamIsolationAndExitFreeCollapseCore

-- APAF Bioinformatics | Tier3ATwoSeamIsolationAndExitFreeCollapseCore.lean | Approved | 2026-12-17