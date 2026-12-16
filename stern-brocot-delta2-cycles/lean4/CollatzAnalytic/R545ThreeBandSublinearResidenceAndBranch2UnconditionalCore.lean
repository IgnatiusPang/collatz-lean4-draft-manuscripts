/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TubeTransferR545Cert
import CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
import CollatzAnalytic.LowShellBranch2ThreeBandCoveringAndDownCrossingPinskerCore
import CollatzAnalytic.ConstantBandSliceExtinctionCore

/-!
# Unconditional `R = 5.45` Three-Band `[1, 35]` Sub-Linear Residence & Branch-2 Closure (`Track 79A`, `#525`)

Closes Seam 1 (`#523`'s three overlapping `[1, 35]` deep-residence sets) **without** `EffectiveABCHypothesis`
and **without** `W = 113` Bohr-ball conjectures (`#521`–`#522`) by tightening the third sub-band to `[7.0, 35.0]`:

1. **Tighter Three-Band `R < 5.45` Covering (`0` Premises):**
   `B₁ = [1, 5.30]`, `B₂ = [2.65, 14.0]`, and `B₃' = [7.0, 35.0]` satisfy
   `5.30 / 1 < 5.45`, `14 / 2.65 < 5.45`, `35 / 7 < 5.45`, while preserving exact factor-`2` overlaps
   (`5.30 / 2.65 = 2`, `14 / 7 = 2`).
2. **Unconditional `W = 101` Sub-Linear Deep-Band Residence (`#383` + `TwoThreeLogIrrationalityExponentTwo`):**
   Using `tube_65_41_w101_r64_cert` (`h_cert < 2971 / 6016`), proves `(I_deep_band.card : ℝ) ≤ C_band * S^(993/1000)`
   for every sub-band `[B₁ * x_min, B₂ * x_min]` with `1 ≤ B₁ ≤ B₂ ≤ 35` and `B₂ / B₁ ≤ 109 / 20`.
3. **Unconditional Three-Band Branch-2 Collapse (`#525`):**
   Discharges `I_B1`, `I_B2`, `I_B3'` unconditionally under `TwoThreeLogIrrationalityExponentTwo` and forces
   `c_deep * S - 3 * C_band * S^(993/1000) ≤ 2 * W * M_cross + W` disjoint factor-`2` crossing windows.
-/

namespace CollatzAnalytic.R545ThreeBandSublinearResidenceAndBranch2UnconditionalCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TubeTransferR545Cert
open CollatzAnalytic.ElevatedHoverBandResidenceAndTubeExponentBase
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.LowShellBranch2ThreeBandCoveringAndDownCrossingPinskerCore

/-! ## 1. Exact `R < 5.45` Three-Band Covering & Macroscopic Factor-`2` Jump (`0` Premises) -/

/-- The three overlapping sub-bands `[1, 5.30]`, `[2.65, 14.0]`, and `[7.0, 35.0]` all have
aspect ratio strictly below `5.45 = 109 / 20`. -/
theorem r545_three_band_ratios_lt_545 :
    (53 / 10 : ℝ) / 1 < 109 / 20 ∧
    (14 : ℝ) / (53 / 20) < 109 / 20 ∧
    (35 : ℝ) / 7 < 109 / 20 := by
  norm_num

/-- **Three-Band `R < 5.45` Escape Forces Factor-`2` Radial Jump (`0` Premises, `#525`):**
Any window `[t, t + W)` trapped in `[x_min, 35 * x_min]` that fails to remain inside `[1, 5.30] x_min`,
`[2.65, 14.0] x_min`, or `[7.0, 35.0] x_min` executes a macroscopic factor-`2` jump `2 * x(t + v) < x(t + u)`. -/
theorem r545_three_band_escape_forces_factor_two_jump {x_min W t : ℕ} (hx : 1 ≤ x_min)
    (_hdeep : ∀ j < W, (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
      (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ))
    (hnot1 : ¬ ∀ j < W, (iterShortcut (t + j) x_min : ℝ) ≤ (53 / 10 : ℝ) * (x_min : ℝ))
    (hnot2 : ¬ ∀ j < W, (53 / 20 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
      (iterShortcut (t + j) x_min : ℝ) ≤ 14 * (x_min : ℝ))
    (hnot3 : ¬ ∀ j < W, 7 * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ)) :
    ∃ u < W, ∃ v < W, u ≠ v ∧ 2 * iterShortcut (t + v) x_min < iterShortcut (t + u) x_min := by
  push Not at hnot1 hnot2 hnot3
  rcases hnot1 with ⟨a, ha, h_a⟩
  rcases hnot3 with ⟨b, hb, h_b⟩
  rcases hnot2 with ⟨c, hc, h_c⟩
  by_cases hc_lo : (iterShortcut (t + c) x_min : ℝ) < (53 / 20 : ℝ) * (x_min : ℝ)
  · have h2ca : 2 * (iterShortcut (t + c) x_min : ℝ) < (iterShortcut (t + a) x_min : ℝ) := by linarith
    have h2caN : 2 * iterShortcut (t + c) x_min < iterShortcut (t + a) x_min := by exact_mod_cast h2ca
    have hne : a ≠ c := by intro heq; subst heq; omega
    exact ⟨a, ha, c, hc, hne, h2caN⟩
  · have hc_ge : (53 / 20 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + c) x_min : ℝ) := by linarith
    have hc_hi : 14 * (x_min : ℝ) < (iterShortcut (t + c) x_min : ℝ) := h_c hc_ge
    have h2bc : 2 * (iterShortcut (t + b) x_min : ℝ) < (iterShortcut (t + c) x_min : ℝ) := by linarith
    have h2bcN : 2 * iterShortcut (t + b) x_min < iterShortcut (t + c) x_min := by exact_mod_cast h2bc
    have hne : c ≠ b := by intro heq; subst heq; linarith
    exact ⟨c, hc, b, hb, hne, h2bcN⟩

/-! ## 2. Unconditional `W = 101` Sub-Linear Deep-Band Residence (`#383`) -/

private lemma r545_h65_err_lt :
    |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < 11 / 1000 := by
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2_lo : (693147180 / 1000000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (693147181 / 1000000000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl3_lo : (1098612288 / 1000000000 : ℝ) < Real.log 3 := by linarith [Real.log_three_gt_d9]
  have hl3_hi : Real.log 3 < (1098612289 / 1000000000 : ℝ) := by linarith [Real.log_three_lt_d9]
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, mul_div_assoc', lt_div_iff₀ hl3_pos]; push_cast; nlinarith
  · rw [sub_lt_iff_lt_add, mul_div_assoc', div_lt_iff₀ hl3_pos]; push_cast; nlinarith

/-- **General `R ≤ 5.45` Deep-Residence Sub-Linearity (`Track 79A`, `#525`):**
Under `TwoThreeLogIrrationalityExponentTwo` alone, any sub-band `[B₁ * x_min, B₂ * x_min]` with
`1 ≤ B₁ ≤ B₂ ≤ 35` and `B₂ / B₁ ≤ 109 / 20` spends `≤ C_band * S ^ (993 / 1000)` deep `[t, t + W)`
windows inside `[B₁ * x_min, B₂ * x_min]`, where `W = hoverBoxScale x_min 35 + 128`. -/
theorem r545_general_band_deep_residence_sublinear
    (hmu : TwoThreeLogIrrationalityExponentTwo)
    {B₁ B₂ : ℝ} (hB1 : 1 ≤ B₁) (hB12 : B₁ ≤ B₂) (hRatio : B₂ / B₁ ≤ 109 / 20) (hB2_35 : B₂ ≤ 35) :
    ∃ C_band : ℝ, 0 < C_band ∧
      ∀ (S x_min : ℕ), 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        let W := hoverBoxScale x_min 35 + 128
        let I_deep_band := (Finset.range S).filter (fun t =>
          ∀ j < W, B₁ * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
            (iterShortcut (t + j) x_min : ℝ) ≤ B₂ * (x_min : ℝ))
        (I_deep_band.card : ℝ) ≤ C_band * (S : ℝ) ^ (993 / 1000 : ℝ) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ratio : Real.log (B₂ / B₁) / Real.log 3 < 31 / 20 := by
    have hpow : (109 : ℝ) ^ 20 < (3 : ℝ) ^ 31 * (20 : ℝ) ^ 20 := by norm_num
    have hlt := Real.log_lt_log (by positivity) (by norm_num : (109 / 20 : ℝ) ^ 20 < (3 : ℝ) ^ 31)
    rw [Real.log_pow, Real.log_pow] at hlt
    have hle : Real.log (B₂ / B₁) ≤ Real.log (109 / 20 : ℝ) :=
      Real.log_le_log (div_pos (by linarith) (by linarith)) hRatio
    exact (div_lt_div_iff₀ hl3 (by norm_num)).mpr (by push_cast at hlt; linarith)
  have hfit0 : (65 : ℝ) * (Real.log (B₂ / B₁) / Real.log 3) +
      (64 : ℝ) * |((24 + 41 : ℕ) : ℝ) * (Real.log 2 / Real.log 3) - (41 : ℝ)| < (101 + 1 : ℝ) := by
    nlinarith [r545_h65_err_lt]
  obtain ⟨C_tube, hCt_pos, hdeep_bound⟩ := elevated_hover_band_deep_subset_card_bound
    (W := 101) (F := 3265173504) (by decide) (by decide)
    (le_of_eq tube_65_41_w101_r64_cert.1) hB1 hB12 hfit0
  obtain ⟨C_κ, hCκ_pos, hmeas⟩ :=
    irrationality_exponent_two_implies_hasTwoLogMeasure_one_add_eps hmu (1 / 100) (by norm_num)
  have hcap := CollatzAnalytic.shortcut_cycle_kappa13_and_parametric_min_cap.1 (1 + 1 / 100) C_κ hmeas
  let h_r : ℝ := Real.log (3265173504 : ℝ) / ((64 : ℝ) * Real.log 2)
  obtain ⟨hh_pos, hh_lt, _, _, _⟩ := tube_65_41_w101_entropy_rate_bound
  have hB2_pos : 0 < B₂ := by linarith
  let B_c : ℝ := B₂ * (C_κ / 3)
  have hBc_pos : 0 < B_c := mul_pos hB2_pos (div_pos hmeas.2.1 (by norm_num))
  let C_band : ℝ := C_tube * B_c ^ h_r + 1
  refine ⟨C_band, by dsimp [C_band]; positivity, fun S x_min hS hx3 hcyc hprim hmin => ?_⟩
  intro W I_deep_band
  have hsub : I_deep_band ⊆ hoverBandSet S x_min B₁ B₂ := fun t ht => by
    have hm := Finset.mem_filter.mp ht
    have hW_pos : 0 < W := by dsimp [W, hoverBoxScale]; omega
    have h0 := hm.2 0 hW_pos
    rw [add_zero] at h0
    exact Finset.mem_filter.mpr ⟨hm.1, h0⟩
  have hbox_le : hoverBoxScale x_min B₂ < W := by
    dsimp [W, hoverBoxScale]
    have hceil_le : Nat.ceil B₂ ≤ 35 := Nat.ceil_le.mpr (by exact_mod_cast hB2_35)
    have hlog_le : Nat.log 2 ((Nat.ceil B₂ + 1) * x_min) ≤ Nat.log 2 ((Nat.ceil (35 : ℝ) + 1) * x_min) := by
      have h35_ge : 35 ≤ Nat.ceil (35 : ℝ) := by exact_mod_cast (Nat.le_ceil (35 : ℝ))
      exact Nat.log_mono_right (Nat.mul_le_mul_right _ (by omega))
    omega
  have hstay : ∀ t ∈ I_deep_band, ∀ j ≤ hoverBoxScale x_min B₂,
      B₁ * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
      (iterShortcut (t + j) x_min : ℝ) ≤ B₂ * (x_min : ℝ) := fun t ht j hj =>
    (Finset.mem_filter.mp ht).2 j (hj.trans_lt hbox_le)
  have htube := hdeep_bound S x_min hS hx3 hcyc hprim I_deep_band hsub hstay
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hcap_S : (x_min : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (201 / 100 : ℝ) := by
    rw [show (201 / 100 : ℝ) = 1 + 1 / 100 + 1 by norm_num]
    exact hcap S x_min hS (by omega) hcyc hmin
  have hBx_ub : B₂ * (x_min : ℝ) ≤ B_c * (S : ℝ) ^ (201 / 100 : ℝ) := by
    calc B₂ * (x_min : ℝ) ≤ B₂ * ((C_κ / 3) * (S : ℝ) ^ (201 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_left hcap_S hB2_pos.le
      _ = B_c * (S : ℝ) ^ (201 / 100 : ℝ) := by dsimp [B_c]; ring
  have hrp : (B₂ * (x_min : ℝ)) ^ h_r ≤ B_c ^ h_r * (S : ℝ) ^ ((201 / 100 : ℝ) * h_r) := by
    calc (B₂ * (x_min : ℝ)) ^ h_r
        ≤ (B_c * (S : ℝ) ^ (201 / 100 : ℝ)) ^ h_r :=
          Real.rpow_le_rpow (mul_nonneg hB2_pos.le (Nat.cast_nonneg _)) hBx_ub hh_pos.le
      _ = B_c ^ h_r * ((S : ℝ) ^ (201 / 100 : ℝ)) ^ h_r :=
          Real.mul_rpow hBc_pos.le (Real.rpow_pos_of_pos hS_pos _).le
      _ = B_c ^ h_r * (S : ℝ) ^ ((201 / 100 : ℝ) * h_r) := by rw [← Real.rpow_mul hS_pos.le]
  have hexp_le : (201 / 100 : ℝ) * h_r ≤ 993 / 1000 := by
    have hmul : (201 / 100 : ℝ) * h_r < (201 / 100 : ℝ) * (2971 / 6016 : ℝ) :=
      mul_lt_mul_of_pos_left hh_lt (by norm_num)
    linarith
  have hSr_le : (S : ℝ) ^ ((201 / 100 : ℝ) * h_r) ≤ (S : ℝ) ^ (993 / 1000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hS_ge1 hexp_le
  have hterm : C_tube * (B₂ * (x_min : ℝ)) ^ h_r ≤ C_band * (S : ℝ) ^ (993 / 1000 : ℝ) := calc
    C_tube * (B₂ * (x_min : ℝ)) ^ h_r
        ≤ C_tube * (B_c ^ h_r * (S : ℝ) ^ ((201 / 100 : ℝ) * h_r)) :=
          mul_le_mul_of_nonneg_left hrp hCt_pos.le
    _ ≤ C_tube * (B_c ^ h_r * (S : ℝ) ^ (993 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSr_le (Real.rpow_pos_of_pos hBc_pos h_r).le) hCt_pos.le
    _ = (C_tube * B_c ^ h_r) * (S : ℝ) ^ (993 / 1000 : ℝ) := by ring
    _ ≤ C_band * (S : ℝ) ^ (993 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_band]; linarith) (by positivity)
  exact htube.trans hterm

/-! ## 3. Principal Declaration `#525`: Unconditional Three-Band Branch-2 Closure -/

/-- **Principal Declaration `#525` (`Track 79A`: Unconditional `R = 5.45` Three-Band `[1, 35]` Closure):**
From `TwoThreeLogIrrationalityExponentTwo` alone (zero `EffectiveABCHypothesis` and zero `W = 113` Bohr
conjectures), all three overlapping bands `B₁ = [1, 5.30]`, `B₂ = [2.65, 14.0]`, and `B₃' = [7.0, 35.0]`
have deep residence `≤ C_band * S^(993/1000)` (`< o(S)`), unconditionally forcing `M_cross` disjoint
factor-`2` crossing windows inside `D' = I_deep_orbit \ (I_B1 ∪ I_B2 ∪ I_B3')`. -/
theorem r545_three_band_unconditionally_discharges_branch2_sublinear_residence
    (hmu : TwoThreeLogIrrationalityExponentTwo) :
    ∃ C_band : ℝ, 0 < C_band ∧
      ∀ {S x_min : ℕ}, 1 ≤ S → 3 ≤ x_min → iterShortcut S x_min = x_min →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x_min ≠ x_min) →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        let W := hoverBoxScale x_min 35 + 128
        let I_deep_orbit := (Finset.range S).filter (fun t =>
          ∀ j < W, (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
            (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ))
        let I_B1 := I_deep_orbit.filter (fun t =>
          ∀ j < W, (iterShortcut (t + j) x_min : ℝ) ≤ (53 / 10 : ℝ) * (x_min : ℝ))
        let I_B2 := I_deep_orbit.filter (fun t =>
          ∀ j < W, (53 / 20 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
            (iterShortcut (t + j) x_min : ℝ) ≤ 14 * (x_min : ℝ))
        let I_B3 := I_deep_orbit.filter (fun t =>
          ∀ j < W, 7 * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ))
        let D := I_deep_orbit \ (I_B1 ∪ I_B2 ∪ I_B3)
        (I_B1.card : ℝ) ≤ C_band * (S : ℝ) ^ (993 / 1000 : ℝ) ∧
        (I_B2.card : ℝ) ≤ C_band * (S : ℝ) ^ (993 / 1000 : ℝ) ∧
        (I_B3.card : ℝ) ≤ C_band * (S : ℝ) ^ (993 / 1000 : ℝ) ∧
        (∀ {c_deep : ℝ}, 0 < c_deep → c_deep * (S : ℝ) ≤ (I_deep_orbit.card : ℝ) →
          ∃ (M_cross : ℕ) (w : Fin M_cross → ℕ),
            (∀ i, w i ∈ D ∧ w i + W ≤ S) ∧
            (∀ i j : Fin M_cross, i < j → w i + W ≤ w j) ∧
            (∀ i, ∃ u < W, ∃ v < W, u ≠ v ∧
              2 * iterShortcut (w i + v) x_min < iterShortcut (w i + u) x_min) ∧
            c_deep * (S : ℝ) - 3 * C_band * (S : ℝ) ^ (993 / 1000 : ℝ) ≤
              2 * (W : ℝ) * (M_cross : ℝ) + (W : ℝ)) := by
  obtain ⟨C1, hC1_pos, hB1⟩ := r545_general_band_deep_residence_sublinear hmu (B₁ := 1) (B₂ := 53 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C2, hC2_pos, hB2⟩ := r545_general_band_deep_residence_sublinear hmu (B₁ := 53 / 20) (B₂ := 14)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨C3, hC3_pos, hB3⟩ := r545_general_band_deep_residence_sublinear hmu (B₁ := 7) (B₂ := 35)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let C_band : ℝ := max C1 (max C2 C3)
  refine ⟨C_band, by dsimp [C_band]; positivity,
    fun {S x_min} hS hx3 hcyc hprim hmin => ?_⟩
  intro W I_deep_orbit I_B1 I_B2 I_B3 D
  have hS_nn : 0 ≤ (S : ℝ) ^ (993 / 1000 : ℝ) := by positivity
  have h1_sub : I_B1 ⊆ (Finset.range S).filter (fun t =>
      ∀ j < W, 1 * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
        (iterShortcut (t + j) x_min : ℝ) ≤ (53 / 10 : ℝ) * (x_min : ℝ)) := fun t ht => by
    have hm := Finset.mem_filter.mp ht
    have hd := Finset.mem_filter.mp hm.1
    exact Finset.mem_filter.mpr ⟨hd.1, fun j hj => ⟨by linarith [(hd.2 j hj).1], hm.2 j hj⟩⟩
  have h2_sub : I_B2 ⊆ (Finset.range S).filter (fun t =>
      ∀ j < W, (53 / 20 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
        (iterShortcut (t + j) x_min : ℝ) ≤ 14 * (x_min : ℝ)) := fun t ht => by
    have hm := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm.1).1, hm.2⟩
  have h3_sub : I_B3 ⊆ (Finset.range S).filter (fun t =>
      ∀ j < W, 7 * (x_min : ℝ) ≤ (iterShortcut (t + j) x_min : ℝ) ∧
        (iterShortcut (t + j) x_min : ℝ) ≤ 35 * (x_min : ℝ)) := fun t ht => by
    have hm := Finset.mem_filter.mp ht
    have hd := Finset.mem_filter.mp hm.1
    exact Finset.mem_filter.mpr ⟨hd.1, fun j hj => ⟨hm.2 j hj, (hd.2 j hj).2⟩⟩
  have hc1 : (I_B1.card : ℝ) ≤ C_band * (S : ℝ) ^ (993 / 1000 : ℝ) :=
    ((by exact_mod_cast Finset.card_le_card h1_sub : (I_B1.card : ℝ) ≤ _).trans
      (hB1 S x_min hS hx3 hcyc hprim hmin)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn)
  have hc2 : (I_B2.card : ℝ) ≤ C_band * (S : ℝ) ^ (993 / 1000 : ℝ) :=
    ((by exact_mod_cast Finset.card_le_card h2_sub : (I_B2.card : ℝ) ≤ _).trans
      (hB2 S x_min hS hx3 hcyc hprim hmin)).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hS_nn)
  have hc3 : (I_B3.card : ℝ) ≤ C_band * (S : ℝ) ^ (993 / 1000 : ℝ) :=
    ((by exact_mod_cast Finset.card_le_card h3_sub : (I_B3.card : ℝ) ≤ _).trans
      (hB3 S x_min hS hx3 hcyc hprim hmin)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hS_nn)
  refine ⟨hc1, hc2, hc3, fun {c_deep} hc_pos hc_lb => ?_⟩
  have hW1 : 1 ≤ W := by dsimp [W, hoverBoxScale]; omega
  obtain ⟨M_cross, w, hw_bd, hw_disj, hD_cap⟩ :=
    even_odd_block_disjoint_down_crossing_extraction hW1 D
      ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))
  have hjumps : ∀ i : Fin M_cross, ∃ u < W, ∃ v < W, u ≠ v ∧
      2 * iterShortcut (w i + v) x_min < iterShortcut (w i + u) x_min := fun i => by
    have hwiD : w i ∈ D := (hw_bd i).1
    rw [Finset.mem_sdiff] at hwiD
    have hdeep := (Finset.mem_filter.mp hwiD.1).2
    have hnot1 : ¬ ∀ j < W, (iterShortcut (w i + j) x_min : ℝ) ≤ (53 / 10 : ℝ) * (x_min : ℝ) :=
      fun h => hwiD.2 (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_filter.mpr ⟨hwiD.1, h⟩)))))
    have hnot2 : ¬ ∀ j < W, (53 / 20 : ℝ) * (x_min : ℝ) ≤ (iterShortcut (w i + j) x_min : ℝ) ∧
        (iterShortcut (w i + j) x_min : ℝ) ≤ 14 * (x_min : ℝ) :=
      fun h => hwiD.2 (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
        (Finset.mem_filter.mpr ⟨hwiD.1, h⟩)))))
    have hnot3 : ¬ ∀ j < W, 7 * (x_min : ℝ) ≤ (iterShortcut (w i + j) x_min : ℝ) :=
      fun h => hwiD.2 (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hwiD.1, h⟩)))
    exact r545_three_band_escape_forces_factor_two_jump (by omega) hdeep hnot1 hnot2 hnot3
  have hsub_u : (I_B1 ∪ I_B2 ∪ I_B3) ⊆ I_deep_orbit :=
    Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)
  have hI_eq : D.card + (I_B1 ∪ I_B2 ∪ I_B3).card = I_deep_orbit.card :=
    Finset.card_sdiff_add_card_eq_card hsub_u
  have hu_le : ((I_B1 ∪ I_B2 ∪ I_B3).card : ℝ) ≤ 3 * C_band * (S : ℝ) ^ (993 / 1000 : ℝ) := by
    have hc_nat : (I_B1 ∪ I_B2 ∪ I_B3).card ≤ I_B1.card + I_B2.card + I_B3.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hc_r : ((I_B1 ∪ I_B2 ∪ I_B3).card : ℝ) ≤ (I_B1.card : ℝ) + (I_B2.card : ℝ) + (I_B3.card : ℝ) := by
      exact_mod_cast hc_nat
    linarith
  have hD_lb : c_deep * (S : ℝ) - 3 * C_band * (S : ℝ) ^ (993 / 1000 : ℝ) ≤ (D.card : ℝ) := by
    have hI_eqR : (D.card : ℝ) + ((I_B1 ∪ I_B2 ∪ I_B3).card : ℝ) = (I_deep_orbit.card : ℝ) := by
      exact_mod_cast hI_eq
    linarith [hc_lb, hu_le, hI_eqR]
  have hD_capR : (D.card : ℝ) ≤ 2 * (W : ℝ) * (M_cross : ℝ) + (W : ℝ) := by
    exact_mod_cast hD_cap
  exact ⟨M_cross, w, hw_bd, hw_disj, hjumps, hD_lb.trans hD_capR⟩

end CollatzAnalytic.R545ThreeBandSublinearResidenceAndBranch2UnconditionalCore

-- APAF Bioinformatics | R545ThreeBandSublinearResidenceAndBranch2UnconditionalCore.lean | Approved | 2026-12-17
