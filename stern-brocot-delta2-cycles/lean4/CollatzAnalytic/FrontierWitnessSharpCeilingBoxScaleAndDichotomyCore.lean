/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.Tier3AFrontierProblem
import CollatzAnalytic.MultiShellLogFreePinskerPinchAndGlobalSteinerLogScaleCore
import CollatzAnalytic.ConditionalTier3AThreeBandAndLongTypeReductionCore
import CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore

/-!
# `FrontierCycleWitness` Sharp Ceiling, `O(log S)` Box Scale, `EffectiveABC` Radical Floor, & `1/2`-Residence Dichotomy (`Track 80A`, `#529`)

Assembles the quantitative Track 80A ingredients for any `W : FrontierCycleWitness` under
`TwoThreeLogIrrationalityExponentTwo` and `EffectiveABCHypothesis`:
1. **`frontier_witness_period_ge_two` (`0` Premises):** Every `FrontierCycleWitness` has `2 ≤ W.S`.
2. **`frontier_witness_sharp_xmin_ceiling_from_irrationality_exp`:** Extracts
   `(W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (2 + ε)` from `W.hsharp_gap.2` and
   `TwoThreeLogIrrationalityExponentTwo`.
3. **`frontier_witness_box_scale_le_log_period`:** Couples `ε = 1 / 100` (`201 / 100`) with `#499`'s
   `hoverBoxScale_le_log_of_poly_xmin` to give `W_box ≤ C_box * (Real.log W.S / Real.log 2)`.
4. **`frontier_witness_effective_abc_radical_floor`:** Converts `EffectiveABCHypothesis` (`#426`)
   into `c_rad * (2 ^ W.S : ℝ) ^ (1 / (1 + ε)) ≤ (radNat (2 ^ W.S - 3 ^ m) : ℝ)`.
5. **`frontier_witness_sharp_ceiling_radical_and_half_residence_dichotomy` (`#529`):** Uniformly
   combines the sharp bounds above with `#525`'s `R = 5.45` three-band Branch-2 discharge on the
   `1 / 2`-residence threshold `I_deep`.
-/

namespace CollatzAnalytic.FrontierWitnessSharpCeilingBoxScaleAndDichotomyCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CompositeModulusSkewProductAndCRTBase
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.MultiShellLogFreePinskerPinchAndGlobalSteinerLogScaleCore
open CollatzAnalytic.R545ThreeBandSublinearResidenceAndBranch2UnconditionalCore
open CollatzAnalytic.EffectiveABCCompositeParsevalAndTier3ASynthesisCore

/-! ## 1. Basic Period & Odd-Step Bounds on `FrontierCycleWitness` (`0` Premises) -/

/-- Every `FrontierCycleWitness` has period `2 ≤ W.S`, since `S = 1` violates `3 ^ m < 2 ^ S`. -/
theorem frontier_witness_period_ge_two (W : FrontierCycleWitness) : 2 ≤ W.S := by
  have hm := W.hm_pos
  have h3m := W.h3m_lt_2S
  by_contra hlt
  have hS1 : W.S = 1 := by have := W.hS; omega
  have h3_ge : 3 ≤ 3 ^ onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1)) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 3) hm
  have h2_le : 2 ^ W.S ≤ 2 := by rw [hS1, pow_one]
  omega

/-- Every `FrontierCycleWitness` satisfies `m ≤ W.S`. -/
lemma frontier_witness_ones_le_period (W : FrontierCycleWitness) :
    onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1)) ≤ W.S := by
  unfold onesTotal
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range W.S)

/-! ## 2. Sharp `O(S^(2 + ε))` Ceiling & `O(log S)` Box-Scale Bound -/

/-- Under `TwoThreeLogIrrationalityExponentTwo`, every `ε > 0` gives `C_x ≥ 1` with
`(W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (2 + ε)` across all `FrontierCycleWitness`. -/
theorem frontier_witness_sharp_xmin_ceiling_from_irrationality_exp
    (hmu : TwoThreeLogIrrationalityExponentTwo) {ε : ℝ} (hε : 0 < ε) :
    ∃ C_x : ℝ, 1 ≤ C_x ∧ ∀ W : FrontierCycleWitness,
      (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (2 + ε) := by
  obtain ⟨C, hC_pos, hbd⟩ := hmu ε hε
  let C_x : ℝ := max 1 (Real.log 3 * C / 5)
  refine ⟨C_x, le_max_left _ _, fun W => ?_⟩
  let m : ℕ := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
  have hm_le : m ≤ W.S := frontier_witness_ones_le_period W
  have hdioph := hbd W.S m W.hS hm_le
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hS_pos : (0 : ℝ) < (W.S : ℝ) := Nat.cast_pos.mpr W.hS
  have hx_pos : (0 : ℝ) < (W.x_min : ℝ) := by
    exact_mod_cast (by have := W.hx_ge3; omega : 0 < W.x_min)
  let diff : ℝ := (W.S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
  have hdiff_eq : diff = ((W.S : ℝ) * Real.log 3) *
      (Real.log 2 / Real.log 3 - (m : ℝ) / (W.S : ℝ)) := by
    dsimp [diff]
    field_simp [hl3_pos.ne', hS_pos.ne']
  have hSL3_pos : 0 < (W.S : ℝ) * Real.log 3 := mul_pos hS_pos hl3_pos
  have hdiff_pos : 0 < diff := by
    rw [hdiff_eq]
    exact mul_pos hSL3_pos W.hsharp_gap.1
  have hdiff_lt : diff < ((W.S : ℝ) * Real.log 3) * (1 / (5 * (W.x_min : ℝ))) := by
    rw [hdiff_eq]
    exact mul_lt_mul_of_pos_left W.hsharp_gap.2 hSL3_pos
  have hCS_pos : 0 < C * (W.S : ℝ) ^ (1 + ε) := by positivity
  have hdioph_pos : 1 ≤ diff * (C * (W.S : ℝ) ^ (1 + ε)) := by
    have habs : |(W.S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3| = diff := abs_of_pos hdiff_pos
    simpa only [habs] using hdioph
  have hupper : diff * (C * (W.S : ℝ) ^ (1 + ε)) ≤
      (Real.log 3 * C / 5) * (W.S : ℝ) ^ (2 + ε) / (W.x_min : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hdiff_lt.le hCS_pos.le
    have hrew : ((W.S : ℝ) * Real.log 3) * (1 / (5 * (W.x_min : ℝ))) * (C * (W.S : ℝ) ^ (1 + ε)) =
        (Real.log 3 * C / 5) * ((W.S : ℝ) * (W.S : ℝ) ^ (1 + ε)) / (W.x_min : ℝ) := by
      ring
    have hpow : (W.S : ℝ) * (W.S : ℝ) ^ (1 + ε) = (W.S : ℝ) ^ (2 + ε) := by
      calc (W.S : ℝ) * (W.S : ℝ) ^ (1 + ε)
          = (W.S : ℝ) ^ (1 : ℝ) * (W.S : ℝ) ^ (1 + ε) := by rw [Real.rpow_one]
        _ = (W.S : ℝ) ^ (1 + (1 + ε)) := (Real.rpow_add hS_pos 1 (1 + ε)).symm
        _ = (W.S : ℝ) ^ (2 + ε) := by congr 1; ring
    rw [hrew, hpow] at hmul
    exact hmul
  have hx_le_coeff : (W.x_min : ℝ) ≤ (Real.log 3 * C / 5) * (W.S : ℝ) ^ (2 + ε) := by
    exact (one_le_div hx_pos).mp (hdioph_pos.trans hupper)
  have hSpow_nn : 0 ≤ (W.S : ℝ) ^ (2 + ε) := (Real.rpow_pos_of_pos hS_pos _).le
  exact hx_le_coeff.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hSpow_nn)

/-- Instantiates `#499` at `ε = 1 / 100` (`κ = 101 / 100`) to obtain `W_box ≤ C_box * log₂ W.S`. -/
theorem frontier_witness_box_scale_le_log_period
    (hmu : TwoThreeLogIrrationalityExponentTwo) :
    ∃ C_x C_box : ℝ, 1 ≤ C_x ∧ 0 < C_box ∧ ∀ W : FrontierCycleWitness,
      (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (201 / 100 : ℝ) ∧
      ((hoverBoxScale W.x_min 35 + 128 : ℕ) : ℝ) ≤
        C_box * (Real.log (W.S : ℝ) / Real.log 2) := by
  obtain ⟨C_x, hCx1, hxmin_bd⟩ :=
    frontier_witness_sharp_xmin_ceiling_from_irrationality_exp hmu (by norm_num : (0 : ℝ) < 1 / 100)
  let C_box : ℝ := (Real.log (36 * C_x) / Real.log 2 + 130) + (1 + (101 / 100 : ℝ))
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog36_pos : 0 < Real.log (36 * C_x) := Real.log_pos (by linarith)
  have hCbox_pos : 0 < C_box := by
    dsimp [C_box]
    have : 0 < Real.log (36 * C_x) / Real.log 2 := div_pos hlog36_pos hl2
    linarith
  refine ⟨C_x, C_box, hCx1, hCbox_pos, fun W => ?_⟩
  have hx_bd : (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (1 + (101 / 100 : ℝ)) := by
    have h1 := hxmin_bd W
    rwa [show (2 : ℝ) + 1 / 100 = 1 + (101 / 100 : ℝ) by norm_num] at h1
  have hx_bd' : (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (201 / 100 : ℝ) := by
    rwa [show (1 : ℝ) + 101 / 100 = 201 / 100 by norm_num] at hx_bd
  have hx1 : 1 ≤ W.x_min := by have := W.hx_ge3; omega
  have hS2 : 2 ≤ W.S := frontier_witness_period_ge_two W
  have hbox := hoverBoxScale_le_log_of_poly_xmin hx1 hS2 hCx1 (by norm_num) hx_bd
  exact ⟨hx_bd', hbox⟩

/-! ## 3. `EffectiveABC` Composite Radical Floor on `FrontierCycleWitness` -/

/-- Under `EffectiveABCHypothesis`, `radNat (2 ^ W.S - 3 ^ m)` grows at least as
`c_rad * (2 ^ W.S) ^ (1 / (1 + ε))` for every `FrontierCycleWitness`. -/
theorem frontier_witness_effective_abc_radical_floor
    (habc : EffectiveABCHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∃ c_rad : ℝ, 0 < c_rad ∧ ∀ W : FrontierCycleWitness,
      let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
      c_rad * ((2 : ℝ) ^ W.S) ^ (1 / (1 + ε)) ≤ (radNat (2 ^ W.S - 3 ^ m) : ℝ) := by
  obtain ⟨c_rad, hc_pos, hrad⟩ := effective_abc_composite_radical_pow_two_lower_bound habc hε
  refine ⟨c_rad, hc_pos, fun W => ?_⟩
  intro m
  have hdiff : absTwoThreeDiff W.S m = 2 ^ W.S - 3 ^ m := by
    unfold absTwoThreeDiff
    have hle : 3 ^ m ≤ 2 ^ W.S := Nat.le_of_lt W.h3m_lt_2S
    rw [max_eq_left hle, min_eq_right hle]
  have hsub := hrad W.S m W.hS W.hm_pos
  rwa [hdiff] at hsub

/-! ## 4. Principal Declaration `#529`: Sharp Ceiling, Radical Floor, & `1/2`-Residence Dichotomy -/

/-- **Principal Declaration `#529` (`Track 80A`):**
Given `TwoThreeLogIrrationalityExponentTwo` and `EffectiveABCHypothesis`, produces uniform constants
`C_x ≥ 1`, `C_box > 0`, `C_band > 0`, `c_rad > 0` such that EVERY `W : FrontierCycleWitness`
satisfies `2 ≤ W.S`, `W.x_min ≤ C_x * S^(201/100)`, `W_box ≤ C_box * log₂ S`,
`c_rad * (2^S)^(100/101) ≤ radNat (2^S - 3^m)`, and the `1/2`-residence dichotomy:
either `|I_deep| < (1 / 2) * S` or `I_deep` splits into `M_cross` disjoint `W_box`-blocks each
containing a factor-`2` radial jump with `(1 / 2) * S - 3 * C_band * S^(993/1000) ≤ 2 * W_box * M_cross + W_box`. -/
theorem frontier_witness_sharp_ceiling_radical_and_half_residence_dichotomy
    (hmu : TwoThreeLogIrrationalityExponentTwo) (habc : EffectiveABCHypothesis) :
    ∃ C_x C_box C_band c_rad : ℝ,
      1 ≤ C_x ∧ 0 < C_box ∧ 0 < C_band ∧ 0 < c_rad ∧
      ∀ W : FrontierCycleWitness,
        let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
        let W_box := hoverBoxScale W.x_min 35 + 128
        let I_deep := (Finset.range W.S).filter (fun t =>
          ∀ j < W_box, (W.x_min : ℝ) ≤ (iterShortcut (t + j) W.x_min : ℝ) ∧
            (iterShortcut (t + j) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))
        2 ≤ W.S ∧
        (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (201 / 100 : ℝ) ∧
        (W_box : ℝ) ≤ C_box * (Real.log (W.S : ℝ) / Real.log 2) ∧
        c_rad * ((2 : ℝ) ^ W.S) ^ (100 / 101 : ℝ) ≤ (radNat (2 ^ W.S - 3 ^ m) : ℝ) ∧
        ((I_deep.card : ℝ) < (1 / 2 : ℝ) * (W.S : ℝ) ∨
          ((1 / 2 : ℝ) * (W.S : ℝ) ≤ (I_deep.card : ℝ) ∧
            ∃ (M_cross : ℕ) (w : Fin M_cross → ℕ),
              (∀ i, w i ∈ I_deep ∧ w i + W_box ≤ W.S) ∧
              (∀ i j : Fin M_cross, i < j → w i + W_box ≤ w j) ∧
              (∀ i, ∃ u < W_box, ∃ v < W_box, u ≠ v ∧
                2 * iterShortcut (w i + v) W.x_min < iterShortcut (w i + u) W.x_min) ∧
              (1 / 2 : ℝ) * (W.S : ℝ) - 3 * C_band * (W.S : ℝ) ^ (993 / 1000 : ℝ) ≤
                2 * (W_box : ℝ) * (M_cross : ℝ) + (W_box : ℝ))) := by
  obtain ⟨C_x, C_box, hCx1, hCbox_pos, hbox_all⟩ := frontier_witness_box_scale_le_log_period hmu
  obtain ⟨c_rad, hcrad_pos, hrad_all⟩ :=
    frontier_witness_effective_abc_radical_floor habc (by norm_num : (0 : ℝ) < 1 / 100)
  obtain ⟨C_band, hCband_pos, h525⟩ :=
    r545_three_band_unconditionally_discharges_branch2_sublinear_residence hmu
  refine ⟨C_x, C_box, C_band, c_rad, hCx1, hCbox_pos, hCband_pos, hcrad_pos, fun W => ?_⟩
  intro m W_box I_deep
  have hS2 : 2 ≤ W.S := frontier_witness_period_ge_two W
  obtain ⟨hxmin, hbox⟩ := hbox_all W
  have hradW := hrad_all W
  dsimp only at hradW
  rw [show (1 : ℝ) / (1 + 1 / 100) = 100 / 101 by norm_num] at hradW
  refine ⟨hS2, hxmin, hbox, hradW, ?_⟩
  by_cases hhalf : (I_deep.card : ℝ) < (1 / 2 : ℝ) * (W.S : ℝ)
  · exact Or.inl hhalf
  · right
    have hge : (1 / 2 : ℝ) * (W.S : ℝ) ≤ (I_deep.card : ℝ) := le_of_not_gt hhalf
    obtain ⟨_, _, _, hcross⟩ := h525 W.hS W.hx_ge3 W.hcyc W.hprim W.hmin
    obtain ⟨M_cross, w, hw_mem, hw_disj, hjumps, hineq⟩ :=
      hcross (by norm_num : (0 : ℝ) < 1 / 2) hge
    exact ⟨hge, M_cross, w, fun i => ⟨(Finset.mem_sdiff.mp (hw_mem i).1).1, (hw_mem i).2⟩,
      hw_disj, hjumps, hineq⟩

end CollatzAnalytic.FrontierWitnessSharpCeilingBoxScaleAndDichotomyCore

-- APAF Bioinformatics | FrontierWitnessSharpCeilingBoxScaleAndDichotomyCore.lean | Approved | 2026-12-17