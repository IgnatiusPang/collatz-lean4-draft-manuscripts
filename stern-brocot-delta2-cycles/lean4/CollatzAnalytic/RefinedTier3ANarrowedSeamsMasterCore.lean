/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ConditionalTier3AMasterTheoremCore
import CollatzAnalytic.Seam1SubPowerEightSeventhsDischargeAndRadicalSurplusCore
import CollatzAnalytic.Seam2BoundaryCrossingShortExcursionAndHighAltitudeSplitCore

/-!
# Refined Tier 3A Master Theorem with Narrowed Seams (`Track 82C`, `#535`)

Stitches Track 82A (`#533`) and Track 82B (`#534`) into `#531`:
1. **`refined_tier3a_narrowed_seams_master` (`#535`):**
   Derives `Tier3A_NoNontrivialPositiveCycles` from `OpenAILogTwoDivLogThreeExponentTwo`,
   `OpenAIClassicalABCVariantLt`, `NarrowedSeam1_SuperEightSeventhsDeepResidence`,
   `Seam2A_ShortPolynomialPeakExcursions`, and `Seam2B_MacroscopicHighAltitudeResidence`.
2. **`refined_tier3a_narrowed_seams_counterexample_normal_form`:**
   Under `OpenAILogTwoDivLogThreeExponentTwo` and `OpenAIClassicalABCVariantLt`, any failure
   of `Tier3A_NoNontrivialPositiveCycles` constructively produces a `FrontierCycleWitness` at
   Track 80A sharp scales AND falsifies at least one of `NarrowedSeam1_SuperEightSeventhsDeepResidence`,
   `Seam2A_ShortPolynomialPeakExcursions`, or `Seam2B_MacroscopicHighAltitudeResidence`.
-/

namespace CollatzAnalytic.RefinedTier3ANarrowedSeamsMasterCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore
open CollatzAnalytic.ConditionalTier3AMasterTheoremCore
open CollatzAnalytic.Seam1SubPowerEightSeventhsDischargeAndRadicalSurplusCore
open CollatzAnalytic.Seam2BoundaryCrossingShortExcursionAndHighAltitudeSplitCore

/-- **Principal Declaration `#535` (`Track 82C`: Refined Tier 3A Master Theorem):**
Every periodic shortcut Collatz orbit `iterShortcut S x₀ = x₀` (`1 ≤ S`, `1 ≤ x₀`) is trivial
(`x₀ = 1 ∨ x₀ = 2`), conditionally on OpenAI Families `382`–`383` and the sharpened Campaign 82
seams (`NarrowedSeam1_SuperEightSeventhsDeepResidence`, `Seam2A_ShortPolynomialPeakExcursions`,
and `Seam2B_MacroscopicHighAltitudeResidence`). -/
theorem refined_tier3a_narrowed_seams_master
    (h_per : OpenAILogTwoDivLogThreeExponentTwo)
    (h_abc : OpenAIClassicalABCVariantLt)
    (h_seam1 : NarrowedSeam1_SuperEightSeventhsDeepResidence)
    (h_seam2a : Seam2A_ShortPolynomialPeakExcursions)
    (h_seam2b : Seam2B_MacroscopicHighAltitudeResidence) :
    Tier3A_NoNontrivialPositiveCycles :=
  conditional_tier3a_no_nontrivial_positive_cycles_master h_per h_abc
    (narrowed_seam1_implies_global_cycle_deep_residence_kl_pinsker_seam h_seam1)
    (seam2_boundary_crossing_short_excursion_and_high_altitude_split h_seam2a h_seam2b)

/-- **Refined Counterexample Normal Form (`Track 82C`):**
Under `OpenAILogTwoDivLogThreeExponentTwo` and `OpenAIClassicalABCVariantLt`, any failure of
`Tier3A_NoNontrivialPositiveCycles` yields a `FrontierCycleWitness` at Track 80A sharp scales
and falsifies at least one of `NarrowedSeam1_SuperEightSeventhsDeepResidence`,
`Seam2A_ShortPolynomialPeakExcursions`, or `Seam2B_MacroscopicHighAltitudeResidence`. -/
theorem refined_tier3a_narrowed_seams_counterexample_normal_form
    (h_per : OpenAILogTwoDivLogThreeExponentTwo)
    (h_abc : OpenAIClassicalABCVariantLt)
    (h_neg : ¬ Tier3A_NoNontrivialPositiveCycles) :
    ∃ C_x C_box C_band c_rad : ℝ,
      1 ≤ C_x ∧ 0 < C_box ∧ 0 < C_band ∧ 0 < c_rad ∧
      ∃ W : FrontierCycleWitness,
        let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
        let W_box := hoverBoxScale W.x_min 35 + 128
        2 ≤ W.S ∧
        (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (201 / 100 : ℝ) ∧
        (W_box : ℝ) ≤ C_box * (Real.log (W.S : ℝ) / Real.log 2) ∧
        c_rad * ((2 : ℝ) ^ W.S) ^ (100 / 101 : ℝ) ≤ (radNat (2 ^ W.S - 3 ^ m) : ℝ) ∧
        (¬ NarrowedSeam1_SuperEightSeventhsDeepResidence ∨
         ¬ Seam2A_ShortPolynomialPeakExcursions ∨
         ¬ Seam2B_MacroscopicHighAltitudeResidence) := by
  obtain ⟨C_x, C_box, C_band, c_rad, hCx1, hCbox_pos, hCband_pos, hcrad_pos,
    W, hS2, hxmin, hbox, hradW, hnot⟩ :=
    conditional_tier3a_counterexample_normal_form h_per h_abc h_neg
  refine ⟨C_x, C_box, C_band, c_rad, hCx1, hCbox_pos, hCband_pos, hcrad_pos,
    W, hS2, hxmin, hbox, hradW, ?_⟩
  rcases hnot with hnot1 | hnot2
  · exact Or.inl fun h_nar =>
      hnot1 (narrowed_seam1_implies_global_cycle_deep_residence_kl_pinsker_seam h_nar)
  · by_cases h2a : Seam2A_ShortPolynomialPeakExcursions
    · exact Or.inr (Or.inr fun h2b =>
        hnot2 (seam2_boundary_crossing_short_excursion_and_high_altitude_split h2a h2b))
    · exact Or.inr (Or.inl h2a)

end CollatzAnalytic.RefinedTier3ANarrowedSeamsMasterCore

-- APAF Bioinformatics | RefinedTier3ANarrowedSeamsMasterCore.lean | Approved | 2026-12-17
