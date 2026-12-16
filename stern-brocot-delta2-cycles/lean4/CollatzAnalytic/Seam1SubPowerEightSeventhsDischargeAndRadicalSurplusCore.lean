/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
import CollatzAnalytic.Tier3ATwoSeamIsolationAndExitFreeCollapseCore

/-!
# Seam-1 Sub-$S^{8/7}$ Unconditional Discharge & Exit-Free `[1, 35]` Radical Surplus (`Track 82A`, `#533`)

Uses the `19/12` `W = 64, r = 32` global tube certificate (`tube_19_12_w64_r32_cert`, `#431`) directly
on `I_deep` (zero new hypotheses):
1. **`deep_residence_card_le_xmin_pow_seven_eighths` (`0` Premises):**
   Every `W : FrontierCycleWitness` obeys `|I_deep| ≤ seam1DeepCardConst * x_min^(7/8)`.
2. **`seam1_forces_super_eight_sevenths_xmin_and_diophantine_gap` (`0` Premises):**
   Any deep-residence witness (`(1/2) * S ≤ |I_deep|`) satisfies
   `seam1SubEightSeventhsThreshold * S^(8/7) ≤ x_min` and forces the sharpened Diophantine gap
   `log 2 / log 3 - m / S < (1 / (5 * seam1SubEightSeventhsThreshold)) * S^(-8/7)`, discharging
   `GlobalCycleDeepResidenceKLPinskerSeam` completely for all `x_min < seam1SubEightSeventhsThreshold * S^(8/7)`.
3. **`exit_free_35_exponential_abc_radical_surplus` (`0` Extra Hypotheses):**
   Pairs the length-`S` `[1, 35]` strip cardinality bound `≤ C_w * (2^S)^(7/8)` with Track 80A's
   `c_rad * (2^S)^(100/101) ≤ radNat (2^S - 3^m)` floor to yield the `2^((93/808) * S)` surplus.
4. **`NarrowedSeam1_SuperEightSeventhsDeepResidence` & Principal Declaration `#533`:**
   Reduces `GlobalCycleDeepResidenceKLPinskerSeam` strictly to the narrowed
   `[seam1SubEightSeventhsThreshold * S^(8/7), C_x * S^(201/100)]` window.
-/

namespace CollatzAnalytic.Seam1SubPowerEightSeventhsDischargeAndRadicalSurplusCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.CompositeModulusSkewProductAndCRTBase
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.OneBlockDispersionStripBase
open CollatzAnalytic.OneBlockDispersionHoverExpulsionAndGlobal35TubeCore
open CollatzAnalytic.Tier3AFrontierProblem
open CollatzAnalytic.Tier3ATwoSeamIsolationAndExitFreeCollapseCore

/-! ## 1. Canonical Sub-$S^{8/7}$ Tube Constant & Unconditional `I_deep` Cap (`0` Premises) -/

/-- Canonical positive constant `C_deep` extracted from `tube_19_12_deep_subset_card_le_seven_eighths`. -/
noncomputable def seam1DeepCardConst : ℝ :=
  tube_19_12_deep_subset_card_le_seven_eighths.choose

lemma seam1DeepCardConst_pos : 0 < seam1DeepCardConst :=
  tube_19_12_deep_subset_card_le_seven_eighths.choose_spec.1

/-- Canonical positive threshold `c₁ = (1 / (2 * C_deep))^(8/7)` eliminating Seam 1 below `c₁ * S^(8/7)`. -/
noncomputable def seam1SubEightSeventhsThreshold : ℝ :=
  (1 / (2 * seam1DeepCardConst)) ^ (8 / 7 : ℝ)

lemma seam1SubEightSeventhsThreshold_pos : 0 < seam1SubEightSeventhsThreshold := by
  unfold seam1SubEightSeventhsThreshold
  exact Real.rpow_pos_of_pos (div_pos one_pos (mul_pos two_pos seam1DeepCardConst_pos)) _

/-- **Unconditional `I_deep` Cardinality Bound (`0` Premises):**
For every `W : FrontierCycleWitness`, `|I_deep| ≤ seam1DeepCardConst * x_min^(7/8)`. -/
theorem deep_residence_card_le_xmin_pow_seven_eighths (W : FrontierCycleWitness) :
    let W_box := hoverBoxScale W.x_min 35 + 128
    let I_deep := (Finset.range W.S).filter (fun t =>
      ∀ j < W_box, (W.x_min : ℝ) ≤ (iterShortcut (t + j) W.x_min : ℝ) ∧
        (iterShortcut (t + j) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))
    (I_deep.card : ℝ) ≤ seam1DeepCardConst * (W.x_min : ℝ) ^ (7 / 8 : ℝ) := by
  intro W_box I_deep
  have hspec := tube_19_12_deep_subset_card_le_seven_eighths.choose_spec.2
  refine hspec W.S W.x_min W.hS W.hx_ge3 W.hcyc W.hprim I_deep (Finset.filter_subset _ _) ?_
  intro t ht j hj
  have hmem := (Finset.mem_filter.mp ht).2
  exact hmem j (by dsimp [W_box]; omega)

/-! ## 2. Sub-$S^{8/7}$ Seam-1 Elimination & Sharpened Diophantine Gap (`0` Premises) -/

/-- Any `FrontierCycleWitness` satisfying `(1/2) * S ≤ |I_deep|` obeys
`seam1SubEightSeventhsThreshold * S^(8/7) ≤ x_min` and
`Real.log 2 / Real.log 3 - m / S < (1 / (5 * seam1SubEightSeventhsThreshold)) * S^(-8/7)`. -/
theorem seam1_forces_super_eight_sevenths_xmin_and_diophantine_gap (W : FrontierCycleWitness)
    (hdeep : (1 / 2 : ℝ) * (W.S : ℝ) ≤
      (((Finset.range W.S).filter (fun t =>
        ∀ j < hoverBoxScale W.x_min 35 + 128,
          (W.x_min : ℝ) ≤ (iterShortcut (t + j) W.x_min : ℝ) ∧
          (iterShortcut (t + j) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))).card : ℝ)) :
    let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
    seam1SubEightSeventhsThreshold * (W.S : ℝ) ^ (8 / 7 : ℝ) ≤ (W.x_min : ℝ) ∧
    Real.log 2 / Real.log 3 - (m : ℝ) / (W.S : ℝ) <
      (1 / (5 * seam1SubEightSeventhsThreshold)) * (W.S : ℝ) ^ (-(8 / 7 : ℝ)) := by
  intro m
  have hcard := deep_residence_card_le_xmin_pow_seven_eighths W
  have hC_pos : 0 < seam1DeepCardConst := seam1DeepCardConst_pos
  have hc1_pos : 0 < seam1SubEightSeventhsThreshold := seam1SubEightSeventhsThreshold_pos
  have hS_pos : (0 : ℝ) < (W.S : ℝ) := Nat.cast_pos.mpr W.hS
  have hx_pos : (0 : ℝ) < (W.x_min : ℝ) := by exact_mod_cast (by have := W.hx_ge3; omega : 0 < W.x_min)
  have hS_div_le : (1 / (2 * seam1DeepCardConst)) * (W.S : ℝ) ≤ (W.x_min : ℝ) ^ (7 / 8 : ℝ) := by
    have hmul : (1 / 2 : ℝ) * (W.S : ℝ) ≤ seam1DeepCardConst * (W.x_min : ℝ) ^ (7 / 8 : ℝ) :=
      hdeep.trans hcard
    have hinv := mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hC_pos).le
    rw [← mul_assoc seam1DeepCardConst⁻¹ seam1DeepCardConst, inv_mul_cancel₀ hC_pos.ne', one_mul] at hinv
    calc (1 / (2 * seam1DeepCardConst)) * (W.S : ℝ)
        = seam1DeepCardConst⁻¹ * ((1 / 2 : ℝ) * (W.S : ℝ)) := by ring
      _ ≤ (W.x_min : ℝ) ^ (7 / 8 : ℝ) := hinv
  have hpow : seam1SubEightSeventhsThreshold * (W.S : ℝ) ^ (8 / 7 : ℝ) ≤ (W.x_min : ℝ) := by
    have hr := Real.rpow_le_rpow (by positivity) hS_div_le (by norm_num : (0 : ℝ) ≤ 8 / 7)
    have hmul_eq : ((1 / (2 * seam1DeepCardConst)) * (W.S : ℝ)) ^ (8 / 7 : ℝ) =
        seam1SubEightSeventhsThreshold * (W.S : ℝ) ^ (8 / 7 : ℝ) := by
      unfold seam1SubEightSeventhsThreshold
      exact Real.mul_rpow (by positivity) hS_pos.le
    have hx_eq : ((W.x_min : ℝ) ^ (7 / 8 : ℝ)) ^ (8 / 7 : ℝ) = (W.x_min : ℝ) := by
      rw [← Real.rpow_mul hx_pos.le]
      norm_num
    rw [hmul_eq, hx_eq] at hr
    exact hr
  refine ⟨hpow, ?_⟩
  have hgap2 : Real.log 2 / Real.log 3 - (m : ℝ) / (W.S : ℝ) < 1 / (5 * (W.x_min : ℝ)) := W.hsharp_gap.2
  have hSpow_pos : 0 < (W.S : ℝ) ^ (8 / 7 : ℝ) := Real.rpow_pos_of_pos hS_pos _
  have h5c_pos : 0 < 5 * seam1SubEightSeventhsThreshold * (W.S : ℝ) ^ (8 / 7 : ℝ) := by positivity
  have hrecip : 1 / (5 * (W.x_min : ℝ)) ≤ 1 / (5 * seam1SubEightSeventhsThreshold * (W.S : ℝ) ^ (8 / 7 : ℝ)) := by
    rw [mul_assoc (5 : ℝ) seam1SubEightSeventhsThreshold]
    exact one_div_le_one_div_of_le (by rwa [← mul_assoc])
      (mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 5))
  have hrpow_neg :
      1 / (5 * seam1SubEightSeventhsThreshold * (W.S : ℝ) ^ (8 / 7 : ℝ)) =
      (1 / (5 * seam1SubEightSeventhsThreshold)) * (W.S : ℝ) ^ (-(8 / 7 : ℝ)) := by
    rw [Real.rpow_neg hS_pos.le]
    ring
  exact hgap2.trans_le (hrecip.trans_eq hrpow_neg)

/-! ## 3. Exit-Free `[1, 35]` Exponential `EffectiveABC` Radical Surplus (`2^{(93/808) S}`) -/

/-- Whenever `c_rad * (2^S)^(100/101) ≤ radNat (2^S - 3^m)` and an admissible `[1, 35]` word family has
cardinality `N_words ≤ C_w * (2^S)^(7/8)`, the `EffectiveABC` radical exceeds `N_words` by an explicit
exponential factor `(c_rad / C_w) * (2^S)^(93/808)`. -/
theorem abc_radical_surplus_over_seven_eighths_word_count
    {S m N_words : ℕ} {c_rad C_w : ℝ} (hc : 0 < c_rad) (hCw : 0 < C_w)
    (hrad : c_rad * ((2 : ℝ) ^ S) ^ (100 / 101 : ℝ) ≤ (radNat (2 ^ S - 3 ^ m) : ℝ))
    (hN : (N_words : ℝ) ≤ C_w * ((2 : ℝ) ^ S) ^ (7 / 8 : ℝ)) :
    (c_rad / C_w) * ((2 : ℝ) ^ S) ^ (93 / 808 : ℝ) * (N_words : ℝ) ≤
      (radNat (2 ^ S - 3 ^ m) : ℝ) := by
  have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ S := by positivity
  have hsurp_nn : 0 ≤ (c_rad / C_w) * ((2 : ℝ) ^ S) ^ (93 / 808 : ℝ) := by positivity
  calc (c_rad / C_w) * ((2 : ℝ) ^ S) ^ (93 / 808 : ℝ) * (N_words : ℝ)
      ≤ (c_rad / C_w) * ((2 : ℝ) ^ S) ^ (93 / 808 : ℝ) * (C_w * ((2 : ℝ) ^ S) ^ (7 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hN hsurp_nn
    _ = c_rad * (((2 : ℝ) ^ S) ^ (93 / 808 : ℝ) * ((2 : ℝ) ^ S) ^ (7 / 8 : ℝ)) := by
        field_simp [hCw.ne']
    _ = c_rad * ((2 : ℝ) ^ S) ^ (100 / 101 : ℝ) := by
        rw [← Real.rpow_add h2S_pos]
        norm_num
    _ ≤ (radNat (2 ^ S - 3 ^ m) : ℝ) := hrad

/-- **Concrete Exit-Free `[1, 35]` Strip Word Bound & `2^{(93/808) S}` Radical Surplus:**
Bounds the `19/12` `W = 64` `[1, 35]` strip union `U_strip` at length `W.S` by `C_w * (2^W.S)^(7/8)`
and extracts the explicit `(c_rad / C_w) * (2^W.S)^(93/808)` radical surplus for any witness obeying
Track 80A's `EffectiveABC` radical floor. -/
theorem exit_free_35_exponential_abc_radical_surplus :
    ∃ (ε_s W_strip : ℝ) (N_buck : ℕ) (C_w : ℝ),
      0 < C_w ∧
      ∀ (W : FrontierCycleWitness) {c_rad : ℝ}, 0 < c_rad →
        let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
        let U_strip : Finset (Fin W.S → Bool) := (Finset.range N_buck).biUnion fun j =>
          Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) (-((j : ℝ) + 1) * ε_s) W_strip W.S)
        c_rad * ((2 : ℝ) ^ W.S) ^ (100 / 101 : ℝ) ≤ (radNat (2 ^ W.S - 3 ^ m) : ℝ) →
        (U_strip.card : ℝ) ≤ C_w * ((2 : ℝ) ^ W.S) ^ (7 / 8 : ℝ) ∧
        (c_rad / C_w) * ((2 : ℝ) ^ W.S) ^ (93 / 808 : ℝ) * (U_strip.card : ℝ) ≤
          (radNat (2 ^ W.S - 3 ^ m) : ℝ) := by
  obtain ⟨ε_s, _, W_strip, N_buck, _, _, _, hW_nn, hfit, _⟩ := tube_19_12_strip_params
  let F : ℕ := 185738832
  have hF_cert : (iterTubeTree 64 7 12 32 (initTubeTree 64)).foldMax ≤ F := le_of_eq tube_19_12_w64_r32_cert.1
  let C_w : ℝ := (N_buck : ℝ) * (2 : ℝ) ^ (32 : ℕ) * (F : ℝ) + 1
  have hCw_pos : 0 < C_w := by dsimp [C_w]; positivity
  refine ⟨ε_s, W_strip, N_buck, C_w, hCw_pos, fun W {c_rad} hc_rad => ?_⟩
  intro m U_strip hrad
  have hrow : ∀ j ∈ Finset.range N_buck,
      (Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) (-((j : ℝ) + 1) * ε_s) W_strip W.S)).card ≤
        2 ^ 32 * F ^ (W.S / 32) := fun _ _ =>
    (fixedStrip_tube_card_bound (W := 64) (up := 7) (dn := 12) (r := 32)
      (by decide) (by decide) _ W_strip hW_nn hfit (k := W.S)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF_cert _))
  have hcard_N : U_strip.card ≤ N_buck * (2 ^ 32 * F ^ (W.S / 32)) :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum hrow).trans (by simp))
  have hFr : (F : ℝ) ^ (1 / 32 : ℝ) ≤ (2 : ℝ) ^ (7 / 8 : ℝ) := by
    have hF28 : (F : ℝ) < (2 : ℝ) ^ (28 : ℕ) := by exact_mod_cast tube_19_12_w64_r32_cert.2
    have hp := Real.rpow_le_rpow (by positivity) hF28.le (by norm_num : (0 : ℝ) ≤ 1 / 32)
    rw [← Real.rpow_natCast (2 : ℝ) 28, ← Real.rpow_mul (by norm_num)] at hp
    exact hp.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
  have hF1 : (1 : ℝ) ≤ (F : ℝ) := by norm_num [F]
  have hFk_bd : (F : ℝ) ^ (W.S / 32) ≤ (F : ℝ) * ((2 : ℝ) ^ W.S) ^ (7 / 8 : ℝ) := by
    have hdiv : ((W.S / 32 : ℕ) : ℝ) ≤ (W.S : ℝ) / 32 :=
      (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast Nat.div_mul_le_self W.S 32)
    rw [← Real.rpow_natCast (F : ℝ) (W.S / 32)]
    calc (F : ℝ) ^ ((W.S / 32 : ℕ) : ℝ)
        ≤ (F : ℝ) ^ ((W.S : ℝ) / 32) := Real.rpow_le_rpow_of_exponent_le hF1 hdiv
      _ = ((F : ℝ) ^ (1 / 32 : ℝ)) ^ (W.S : ℝ) := by rw [← Real.rpow_mul (by positivity)]; congr 1; ring
      _ ≤ ((2 : ℝ) ^ (7 / 8 : ℝ)) ^ (W.S : ℝ) := Real.rpow_le_rpow (by positivity) hFr (Nat.cast_nonneg _)
      _ = ((2 : ℝ) ^ (W.S : ℝ)) ^ (7 / 8 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm (7 / 8 : ℝ)]
      _ = ((2 : ℝ) ^ W.S) ^ (7 / 8 : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ (F : ℝ) * ((2 : ℝ) ^ W.S) ^ (7 / 8 : ℝ) := le_mul_of_one_le_left (by positivity) hF1
  have hU_R : (U_strip.card : ℝ) ≤ (N_buck : ℝ) * (2 : ℝ) ^ (32 : ℕ) * (F : ℝ) ^ (W.S / 32) := by
    exact_mod_cast (by simpa [mul_assoc] using hcard_N : U_strip.card ≤ N_buck * 2 ^ 32 * F ^ (W.S / 32))
  have hU_bd : (U_strip.card : ℝ) ≤ C_w * ((2 : ℝ) ^ W.S) ^ (7 / 8 : ℝ) := calc
    (U_strip.card : ℝ)
        ≤ (N_buck : ℝ) * (2 : ℝ) ^ (32 : ℕ) * ((F : ℝ) * ((2 : ℝ) ^ W.S) ^ (7 / 8 : ℝ)) :=
          hU_R.trans (mul_le_mul_of_nonneg_left hFk_bd (by positivity))
    _ = ((N_buck : ℝ) * (2 : ℝ) ^ (32 : ℕ) * (F : ℝ)) * ((2 : ℝ) ^ W.S) ^ (7 / 8 : ℝ) := by ring
    _ ≤ C_w * ((2 : ℝ) ^ W.S) ^ (7 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_right (by dsimp [C_w]; linarith) (by positivity)
  exact ⟨hU_bd, abc_radical_surplus_over_seven_eighths_word_count hc_rad hCw_pos hrad hU_bd⟩

/-! ## 4. `NarrowedSeam1_SuperEightSeventhsDeepResidence` & Principal Declaration `#533` -/

/-- **Narrowed Branch-2 Surviving Seam (`NarrowedSeam1_SuperEightSeventhsDeepResidence`):**
Identical to `GlobalCycleDeepResidenceKLPinskerSeam`, except the sub-`S^(8/7)` regime
`x_min < seam1SubEightSeventhsThreshold * S^(8/7)` is completely eliminated and the Diophantine
log-gap is sharpened to `< (1 / (5 * seam1SubEightSeventhsThreshold)) * S^(-8/7)`. -/
def NarrowedSeam1_SuperEightSeventhsDeepResidence : Prop :=
  ∀ C_x C_box C_band c_rad : ℝ, 1 ≤ C_x → 0 < C_box → 0 < C_band → 0 < c_rad →
    ¬ ∃ W : FrontierCycleWitness,
      let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
      let W_box := hoverBoxScale W.x_min 35 + 128
      let I_deep := (Finset.range W.S).filter (fun t =>
        ∀ j < W_box, (W.x_min : ℝ) ≤ (iterShortcut (t + j) W.x_min : ℝ) ∧
          (iterShortcut (t + j) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))
      2 ≤ W.S ∧
      seam1SubEightSeventhsThreshold * (W.S : ℝ) ^ (8 / 7 : ℝ) ≤ (W.x_min : ℝ) ∧
      (W.x_min : ℝ) ≤ C_x * (W.S : ℝ) ^ (201 / 100 : ℝ) ∧
      Real.log 2 / Real.log 3 - (m : ℝ) / (W.S : ℝ) <
        (1 / (5 * seam1SubEightSeventhsThreshold)) * (W.S : ℝ) ^ (-(8 / 7 : ℝ)) ∧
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

/-- Discharging `NarrowedSeam1_SuperEightSeventhsDeepResidence` unconditionally implies
`GlobalCycleDeepResidenceKLPinskerSeam`. -/
theorem narrowed_seam1_implies_global_cycle_deep_residence_kl_pinsker_seam
    (h_nar : NarrowedSeam1_SuperEightSeventhsDeepResidence) :
    GlobalCycleDeepResidenceKLPinskerSeam := by
  intro C_x C_box C_band c_rad hCx1 hCbox_pos hCband_pos hcrad_pos
  rintro ⟨W, hS2, hxmin, hbox, hradW, hdeep, hcross⟩
  obtain ⟨hx_lo, hgap_lo⟩ := seam1_forces_super_eight_sevenths_xmin_and_diophantine_gap W hdeep
  exact h_nar C_x C_box C_band c_rad hCx1 hCbox_pos hCband_pos hcrad_pos
    ⟨W, hS2, hx_lo, hxmin, hgap_lo, hbox, hradW, hdeep, hcross⟩

/-- **Principal Declaration `#533` (`Track 82A`: Sub-$S^{8/7}$ Seam-1 Discharge & Radical Surplus):**
Bundles:
1. Unconditional `|I_deep| ≤ seam1DeepCardConst * x_min^(7/8)` across all `FrontierCycleWitness`.
2. Unconditional Seam-1 discharge for `x_min < seam1SubEightSeventhsThreshold * S^(8/7)` and
   reduction `NarrowedSeam1_SuperEightSeventhsDeepResidence → GlobalCycleDeepResidenceKLPinskerSeam`.
3. Explicit `2^((93/808) * S)` `EffectiveABC` radical surplus over the `[1, 35]` strip word count. -/
theorem seam1_sub_eight_sevenths_discharge_and_radical_surplus :
    (∀ W : FrontierCycleWitness,
      (((Finset.range W.S).filter (fun t =>
        ∀ j < hoverBoxScale W.x_min 35 + 128,
          (W.x_min : ℝ) ≤ (iterShortcut (t + j) W.x_min : ℝ) ∧
          (iterShortcut (t + j) W.x_min : ℝ) ≤ 35 * (W.x_min : ℝ))).card : ℝ) ≤
        seam1DeepCardConst * (W.x_min : ℝ) ^ (7 / 8 : ℝ)) ∧
    (NarrowedSeam1_SuperEightSeventhsDeepResidence → GlobalCycleDeepResidenceKLPinskerSeam) ∧
    (∃ (ε_s W_strip : ℝ) (N_buck : ℕ) (C_w : ℝ),
      0 < C_w ∧
      ∀ (W : FrontierCycleWitness) {c_rad : ℝ}, 0 < c_rad →
        let m := onesTotal W.S (fun k => (iterShortcut k W.x_min % 2 == 1))
        let U_strip : Finset (Fin W.S → Bool) := (Finset.range N_buck).biUnion fun j =>
          Finset.univ.filter (inFixedStrip (Real.log 2 / Real.log 3) (-((j : ℝ) + 1) * ε_s) W_strip W.S)
        c_rad * ((2 : ℝ) ^ W.S) ^ (100 / 101 : ℝ) ≤ (radNat (2 ^ W.S - 3 ^ m) : ℝ) →
        (U_strip.card : ℝ) ≤ C_w * ((2 : ℝ) ^ W.S) ^ (7 / 8 : ℝ) ∧
        (c_rad / C_w) * ((2 : ℝ) ^ W.S) ^ (93 / 808 : ℝ) * (U_strip.card : ℝ) ≤
          (radNat (2 ^ W.S - 3 ^ m) : ℝ)) :=
  ⟨deep_residence_card_le_xmin_pow_seven_eighths,
   narrowed_seam1_implies_global_cycle_deep_residence_kl_pinsker_seam,
   exit_free_35_exponential_abc_radical_surplus⟩

end CollatzAnalytic.Seam1SubPowerEightSeventhsDischargeAndRadicalSurplusCore

-- APAF Bioinformatics | Seam1SubPowerEightSeventhsDischargeAndRadicalSurplusCore.lean | Approved | 2026-12-17
