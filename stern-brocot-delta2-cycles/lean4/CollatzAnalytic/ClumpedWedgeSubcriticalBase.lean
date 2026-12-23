/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.No000SubcriticalDecayBase

/-!
# Clumped 2D Wedge Subcritical Exponential Decay Past `#620` (`#621` Base 3b)

Proves Theorem 2 of `#621` (`0` axioms): `k00k000_clumped_wedge_subcritical_exp_decay` for every
`(r₂, r₃)` with `gammaStar2D r₂ r₃ > 0` and `r₂^2 / (1 - α₀) ≤ r₃ < r₂ < (1 - α₀)^2`.

Honest scope: clumped 2D wedge subcritical half of `#621`; does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.ClumpedWedgeSubcriticalBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase
open CollatzAnalytic.BoundedAndLinearZeroZeroDecayCore
open CollatzAnalytic.K00CyclicShiftAndBinomLowerBase
open CollatzAnalytic.SharpK00PhaseTransitionBase
open CollatzAnalytic.SharpK00SubcriticalDecayBase
open CollatzAnalytic.K00K000StarsAndBarsBase
open CollatzAnalytic.K00K000RaneyAndGfBase
open CollatzAnalytic.Sharp2DK00K000PhaseTransitionBase
open CollatzAnalytic.No000SubcriticalDecayBase

/-! ## 3. Theorem 2: 2D Clumped-Wedge Subcritical Exponential Decay (Past `#620`) -/

private lemma exists_interior_m_2d {r₂ r₃ : ℝ} (_hr₃ : 0 < r₃) (hd : 0 < r₂ - r₃)
    (ha : 0 < 1 - alphaBallot - 2 * r₂ + r₃) (hb : 0 < 2 * alphaBallot - 1 + r₂)
    (hg : 0 < gammaStar2D r₂ r₃) :
    ∃ m₁ : ℝ, alphaBallot < m₁ ∧ m₁ < 1 - 2 * r₂ + r₃ ∧
      sliceRate2D alphaBallot r₂ r₃ < sliceRate2D m₁ r₂ r₃ := by
  set a₀ := alphaBallot
  have ha₀_0 : 0 < a₀ := alphaBallot_pos
  set x₁ := (1 - a₀ - r₂) / (2 * a₀ - 1 + r₂)
  set x₂ := (r₂ - r₃) / (1 - a₀ - 2 * r₂ + r₃)
  have hdm_gt1 : 1 < x₁ * (1 + x₁) / (1 + x₂) := by
    rw [saddle2D_dm_factor_eq hd ha hb, one_lt_div (by positivity)]
    unfold gammaStar2D at hg; linarith
  have h1 := Real.hasDerivAt_mul_log ha₀_0.ne'
  have h2 := hasDerivAt_mul_log_lin 2 (r₂ - 1) a₀ (by linarith)
  have h3 := hasDerivAt_mul_log_lin (-1) (1 - 2 * r₂ + r₃) a₀ (by linarith)
  let hconst : ℝ := r₂ * Real.log r₂ - 2 * (r₂ - r₃) * Real.log (r₂ - r₃) - r₃ * Real.log r₃
  have hsum := ((h1.sub h2).sub h3).add (hasDerivAt_const a₀ hconst)
  have hval : (Real.log a₀ + 1) - 2 * (Real.log (2 * a₀ + (r₂ - 1)) + 1) -
      -1 * (Real.log (-1 * a₀ + (1 - 2 * r₂ + r₃)) + 1) + 0 = Real.log (x₁ * (1 + x₁) / (1 + x₂)) := by
    rw [saddle2D_dm_factor_eq hd ha hb, Real.log_div (by positivity) (by positivity),
      Real.log_mul ha₀_0.ne' (by positivity), Real.log_pow,
      show 2 * a₀ + (r₂ - 1) = 2 * a₀ - 1 + r₂ by ring,
      show -1 * a₀ + (1 - 2 * r₂ + r₃) = 1 - a₀ - 2 * r₂ + r₃ by ring]
    push_cast; ring
  have hfun : (fun m : ℝ => sliceRate2D m r₂ r₃) =
      fun m => m * Real.log m - (2 * m + (r₂ - 1)) * Real.log (2 * m + (r₂ - 1)) -
        (-1 * m + (1 - 2 * r₂ + r₃)) * Real.log (-1 * m + (1 - 2 * r₂ + r₃)) + hconst := by
    ext m; unfold sliceRate2D; dsimp only [hconst]; ring_nf
  have hderiv : HasDerivAt (fun m : ℝ => sliceRate2D m r₂ r₃) (Real.log (x₁ * (1 + x₁) / (1 + x₂))) a₀ := by
    rw [hfun]; exact hsum.congr_deriv hval
  exact exists_interior_m_gt_a0_gen (Real.log_pos hdm_gt1) hderiv (by linarith)

private lemma clumped_wedge_hdr2_ge1 {a₀ r₂ r₃ : ℝ}
    (ha₀_gt_half : 1 / 2 < a₀) (ha₀_1 : a₀ < 1) (hr₂ : 0 < r₂)
    (hd : 0 < r₂ - r₃) (hr₂_lt_sq : r₂ < (1 - a₀) ^ 2)
    (ha : 0 < 1 - a₀ - 2 * r₂ + r₃) (hb : 0 < 2 * a₀ - 1 + r₂)
    (hge_1d : r₂ ^ 2 / (1 - a₀) ≤ r₃) :
    1 ≤ ((1 - a₀ - r₂) / (2 * a₀ - 1 + r₂)) * (1 + r₃ / (r₂ - r₃)) /
        (((r₂ - r₃) / (1 - a₀ - 2 * r₂ + r₃)) * (1 + (r₂ - r₃) / (1 - a₀ - 2 * r₂ + r₃))) := by
  have h1a : 0 < 1 - a₀ := by linarith
  have h1a_r2 : 0 < 1 - a₀ - r₂ := by nlinarith only [ha₀_gt_half, ha₀_1, hr₂_lt_sq, h1a]
  have hsq_pos : 0 < (1 - a₀) ^ 2 - r₂ := by linarith
  have h2a1 : 0 < 2 * a₀ - 1 := by linarith
  rw [saddle2D_dr2_factor_eq hd ha hb, one_le_div (by positivity)]
  set r₃lo := r₂ ^ 2 / (1 - a₀)
  have hlo_le : r₃lo ≤ r₃ := hge_1d
  have hhi_le : r₃ ≤ r₂ := by linarith
  have hspan : 0 < r₂ - r₃lo := by
    have : r₃lo < r₂ := by rw [div_lt_iff₀ h1a]; nlinarith only [hr₂, h1a_r2]
    linarith
  have hconc : (r₂ - r₃lo) * (r₂ * (1 - a₀ - 2 * r₂ + r₃) ^ 2 - (r₂ - r₃) ^ 2 * (2 * a₀ - 1 + r₂)) =
      (r₂ - r₃) * (r₂ * (1 - a₀ - 2 * r₂ + r₃lo) ^ 2 - (r₂ - r₃lo) ^ 2 * (2 * a₀ - 1 + r₂)) +
      (r₃ - r₃lo) * (r₂ * (1 - a₀ - r₂) ^ 2) +
      (r₂ - r₃lo) * (2 * a₀ - 1) * (r₃ - r₃lo) * (r₂ - r₃) := by ring
  have hf_lo : r₂ * (1 - a₀ - 2 * r₂ + r₃lo) ^ 2 - (r₂ - r₃lo) ^ 2 * (2 * a₀ - 1 + r₂) =
      r₂ * (1 - a₀ - r₂) ^ 2 * ((1 - a₀) ^ 2 - r₂) / (1 - a₀) ^ 2 := by
    dsimp only [r₃lo]; field_simp [h1a.ne']; ring
  have hf_lo_nn : 0 ≤ r₂ * (1 - a₀ - 2 * r₂ + r₃lo) ^ 2 - (r₂ - r₃lo) ^ 2 * (2 * a₀ - 1 + r₂) := by
    rw [hf_lo]; positivity
  have hRHS_nn : 0 ≤ (r₂ - r₃) * (r₂ * (1 - a₀ - 2 * r₂ + r₃lo) ^ 2 - (r₂ - r₃lo) ^ 2 * (2 * a₀ - 1 + r₂)) +
      (r₃ - r₃lo) * (r₂ * (1 - a₀ - r₂) ^ 2) +
      (r₂ - r₃lo) * (2 * a₀ - 1) * (r₃ - r₃lo) * (r₂ - r₃) := by positivity
  nlinarith only [hconc, hRHS_nn, hspan]

private lemma clumped_wedge_hlo_b {r₂ r₃ m₁ δ Lip : ℝ} {L : ℕ}
    (hL_ge : 2 ≤ L) (hr₂ : 0 < r₂) (hr₃ : 0 < r₃) (hd : 0 < r₂ - r₃)
    (hm₁_gt : alphaBallot < m₁) (hm₁_lt : m₁ < 1 - 2 * r₂ + r₃)
    (hδ_pos : 0 < δ) (hδ_le1 : δ ≤ 1)
    (hδ_r3 : δ ≤ r₃ / 2) (hδ_d : δ ≤ (r₂ - r₃) / 2)
    (hδ_a : δ ≤ (1 - m₁ - 2 * r₂ + r₃) / 2) (hδ_b : δ ≤ (2 * m₁ - 1 + r₂) / 2)
    (h6d_L : 6 / (L : ℝ) ≤ δ) (h1_4_d : 4 ≤ (r₂ - r₃) * (L : ℝ))
    (h1_4_a : 4 ≤ (1 - m₁ - 2 * r₂ + r₃) * (L : ℝ))
    (hLip_def : Lip = 20 * (|Real.log δ| + 1))
    (hmL_gt : 2 ^ L < 3 ^ ⌊m₁ * (L : ℝ)⌋₊) :
    0 < (k00k000WedgeBallotFinset L ⌊r₂ * (L : ℝ)⌋₊ ⌈r₃ * (L : ℝ)⌉₊).card ∧
    Real.exp (-Lip * 3) * Real.exp ((L : ℝ) * sliceRate2D m₁ r₂ r₃) / ((L + 1 : ℝ) ^ 5) ≤
      ((k00k000WedgeBallotFinset L ⌊r₂ * (L : ℝ)⌋₊ ⌈r₃ * (L : ℝ)⌉₊).card : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set K₂ := ⌊r₂ * (L : ℝ)⌋₊
  set K₃ := ⌈r₃ * (L : ℝ)⌉₊
  set mL := ⌊m₁ * (L : ℝ)⌋₊
  have hK3_ge1 : 1 ≤ K₃ := Nat.ceil_pos.mpr (by positivity)
  have hK2_lo : r₂ * (L : ℝ) - 1 < (K₂ : ℝ) := by linarith [Nat.lt_floor_add_one (r₂ * (L : ℝ))]
  have hK2_hi : (K₂ : ℝ) ≤ r₂ * (L : ℝ) := Nat.floor_le (by positivity)
  have hK3_lo : r₃ * (L : ℝ) ≤ (K₃ : ℝ) := Nat.le_ceil _
  have hK3_hi : (K₃ : ℝ) < r₃ * (L : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hmL_lo : m₁ * (L : ℝ) - 1 < (mL : ℝ) := by linarith [Nat.lt_floor_add_one (m₁ * (L : ℝ))]
  have hmL_hi : (mL : ℝ) ≤ m₁ * (L : ℝ) := Nat.floor_le (by nlinarith only [alphaBallot_pos, hm₁_gt, hL_pos])
  have h6 : 6 ≤ δ * (L : ℝ) := (div_le_iff₀ hL_pos).mp h6d_L
  have hm_lt : mL < L := by
    have hm1_lt1 : m₁ < 1 := by linarith only [hm₁_lt, hd, hr₂]
    exact_mod_cast (by nlinarith only [hmL_hi, hm1_lt1, hL_pos] : (mL : ℝ) < (L : ℝ))
  have hd_n : 1 ≤ K₂ - K₃ := by
    have hK3_le : K₃ ≤ K₂ := by exact_mod_cast (by nlinarith only [hK3_hi, hK2_lo, h1_4_d] : (K₃ : ℝ) ≤ (K₂ : ℝ))
    exact_mod_cast (by rw [Nat.cast_sub hK3_le]; nlinarith only [hK3_hi, hK2_lo, h1_4_d] : (1 : ℝ) ≤ ((K₂ - K₃ : ℕ) : ℝ))
  have ha_n : 2 * K₂ < L - mL + K₃ := by
    exact_mod_cast (by rw [Nat.cast_add, Nat.cast_sub hm_lt.le]; push_cast; nlinarith only [hK2_hi, hmL_hi, hK3_lo, h1_4_a] :
      (2 * K₂ : ℝ) < ((L - mL + K₃ : ℕ) : ℝ))
  have hb_n : 1 ≤ 2 * mL + K₂ - L := by
    have hleL : L ≤ 2 * mL + K₂ := by exact_mod_cast (by nlinarith only [hmL_lo, hK2_lo, h6, hδ_b] : (L : ℝ) ≤ 2 * (mL : ℝ) + (K₂ : ℝ))
    exact_mod_cast (by rw [Nat.cast_sub hleL]; push_cast; nlinarith only [hmL_lo, hK2_lo, h6, hδ_b] : (1 : ℝ) ≤ ((2 * mL + K₂ - L : ℕ) : ℝ))
  have hlo_card_slice := k00k000_slice_end1_card_ge_exp_sliceRate2D (by omega : 1 ≤ L) hm_lt hK3_ge1 hd_n ha_n hb_n
  have hwedge_pos : 0 < (k00k000WedgeBallotFinset L K₂ K₃).card := by
    have hpos_r : (0 : ℝ) < ((slice2DEnd1 L mL K₂ K₃).card : ℝ) := lt_of_lt_of_le (by positivity) hlo_card_slice
    have hpos_n : 0 < (slice2DEnd1 L mL K₂ K₃).card := by exact_mod_cast hpos_r
    have hran := raney_k00k000WedgeBallotFinset_lower_bound (by omega : 1 ≤ L) hmL_gt (le_refl K₂) (le_refl K₃)
    by_contra h0; push Not at h0
    have : (k00k000WedgeBallotFinset L K₂ K₃).card = 0 := by omega
    rw [this, mul_zero] at hran; omega
  have hm_d := abs_floor_div_sub_le (L := L) m₁ (by linarith only [alphaBallot_pos, hm₁_gt]) (by omega)
  have h2_d := abs_floor_div_sub_le (L := L) r₂ hr₂.le (by omega)
  have h3_d : |(K₃ : ℝ) / (L : ℝ) - r₃| ≤ 1 / (L : ℝ) := by
    rw [abs_le]; constructor
    · have : r₃ ≤ (K₃ : ℝ) / (L : ℝ) := (le_div_iff₀ hL_pos).mpr hK3_lo
      linarith [show 0 ≤ 1 / (L : ℝ) by positivity]
    · rw [sub_le_iff_le_add, div_le_iff₀ hL_pos, add_mul, one_div_mul_cancel hL_pos.ne']; linarith
  have h1d : 1 / (L : ℝ) ≤ δ / 6 := by
    have := div_le_div_of_nonneg_right h6d_L (by norm_num : (0 : ℝ) ≤ 6)
    linarith [show 6 / (L : ℝ) / 6 = 1 / (L : ℝ) by ring]
  have hmr := abs_le.mp hm_d; have h2r := abs_le.mp h2_d; have h3r := abs_le.mp h3_d
  have hlip := sliceRate2D_lipschitz_box
    (m₁ := (mL : ℝ) / (L : ℝ)) (r₂₁ := (K₂ : ℝ) / (L : ℝ)) (r₃₁ := (K₃ : ℝ) / (L : ℝ))
    (m₂ := m₁) (r₂₂ := r₂) (r₃₂ := r₃)
    hδ_pos hδ_le1
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith) (by linarith) (by linarith)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    (by linarith) (by linarith) (by linarith)
  rw [← hLip_def] at hlip
  have hsum3 : |(mL : ℝ) / (L : ℝ) - m₁| + |(K₂ : ℝ) / (L : ℝ) - r₂| + |(K₃ : ℝ) / (L : ℝ) - r₃| ≤ 3 / (L : ℝ) := by
    linarith [hm_d, h2_d, h3_d, show 1 / (L : ℝ) + 1 / (L : ℝ) + 1 / (L : ℝ) = 3 / (L : ℝ) by ring]
  have hLip_nn : 0 ≤ Lip := by rw [hLip_def]; positivity
  have hle_e := mul_le_mul_of_nonneg_left (abs_le.mp (hlip.trans (mul_le_mul_of_nonneg_left hsum3 hLip_nn))).1 hL_pos.le
  have hrw : (L : ℝ) * -(Lip * (3 / (L : ℝ))) = -Lip * 3 := by
    have h3 : (L : ℝ) * (3 / (L : ℝ)) = 3 := mul_div_cancel₀ 3 hL_pos.ne'
    calc (L : ℝ) * -(Lip * (3 / (L : ℝ))) = -Lip * ((L : ℝ) * (3 / (L : ℝ))) := by ring
      _ = -Lip * 3 := by rw [h3]
  have hlip_e : -Lip * 3 + (L : ℝ) * sliceRate2D m₁ r₂ r₃ ≤
      (L : ℝ) * sliceRate2D ((mL : ℝ) / (L : ℝ)) ((K₂ : ℝ) / (L : ℝ)) ((K₃ : ℝ) / (L : ℝ)) := by linarith
  have hran := raney_k00k000WedgeBallotFinset_lower_bound (by omega : 1 ≤ L) hmL_gt (le_refl K₂) (le_refl K₃)
  have hran_r : ((slice2DEnd1 L mL K₂ K₃).card : ℝ) / (L + 1 : ℝ) ≤
      ((k00k000WedgeBallotFinset L K₂ K₃).card : ℝ) := by
    rw [div_le_iff₀' (by positivity)]
    exact_mod_cast hran.trans (Nat.mul_le_mul_right _ (by omega : L ≤ L + 1))
  refine ⟨hwedge_pos, ?_⟩
  calc Real.exp (-Lip * 3) * Real.exp ((L : ℝ) * sliceRate2D m₁ r₂ r₃) / ((L + 1 : ℝ) ^ 5)
      = Real.exp (-Lip * 3 + (L : ℝ) * sliceRate2D m₁ r₂ r₃) / ((L + 1 : ℝ) ^ 4) / (L + 1 : ℝ) := by
        rw [Real.exp_add, div_div, show (L + 1 : ℝ) ^ 4 * (L + 1 : ℝ) = (L + 1 : ℝ) ^ 5 by ring]
    _ ≤ ((slice2DEnd1 L mL K₂ K₃).card : ℝ) / (L + 1 : ℝ) :=
        div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hlip_e) (by positivity)).trans hlo_card_slice) (by positivity)
    _ ≤ _ := hran_r

private lemma clumped_wedge_hup_b {r₂ r₃ ε gap C_up : ℝ} {L : ℕ}
    (hL_ge : 2 ≤ L) (hr₃ : 0 < r₃) (hd : 0 < r₂ - r₃)
    (hr₂_lt_sq : r₂ < (1 - alphaBallot) ^ 2)
    (ha : 0 < 1 - alphaBallot - 2 * r₂ + r₃)
    (hb : 0 < 2 * alphaBallot - 1 + r₂)
    (hε_pos : 0 < ε) (hε_le_a : ε ≤ (1 - alphaBallot - 2 * r₂ + r₃) / 2)
    (hdm_log : 0 < Real.log (((1 - alphaBallot - r₂) / (2 * alphaBallot - 1 + r₂)) *
        (1 + (1 - alphaBallot - r₂) / (2 * alphaBallot - 1 + r₂)) /
        (1 + (r₂ - r₃) / (1 - alphaBallot - 2 * r₂ + r₃))))
    (hdr2_log : 0 ≤ Real.log (((1 - alphaBallot - r₂) / (2 * alphaBallot - 1 + r₂)) *
        (1 + r₃ / (r₂ - r₃)) /
        (((r₂ - r₃) / (1 - alphaBallot - 2 * r₂ + r₃)) *
          (1 + (r₂ - r₃) / (1 - alphaBallot - 2 * r₂ + r₃)))))
    (hdr3_log : Real.log (((r₂ - r₃) / (1 - alphaBallot - 2 * r₂ + r₃)) / (r₃ / (r₂ - r₃))) ≤ 0)
    (hε_le_gap : ε * Real.log (((1 - alphaBallot - r₂) / (2 * alphaBallot - 1 + r₂)) *
        (1 + (1 - alphaBallot - r₂) / (2 * alphaBallot - 1 + r₂)) /
        (1 + (r₂ - r₃) / (1 - alphaBallot - 2 * r₂ + r₃))) ≤ gap / 4)
    (hC_up_ge : ((1 + (1 - alphaBallot - r₂) / (2 * alphaBallot - 1 + r₂)) *
        (((1 - alphaBallot - r₂) / (2 * alphaBallot - 1 + r₂)) *
          (1 + (1 - alphaBallot - r₂) / (2 * alphaBallot - 1 + r₂)) /
          (1 + (r₂ - r₃) / (1 - alphaBallot - 2 * r₂ + r₃)))) ≤ C_up)
    (hC_up_nn : 0 ≤ C_up)
    (ha_L : 4 ≤ (1 - alphaBallot - 2 * r₂ + r₃) * (L : ℝ))
    (h2L_r3 : 2 ≤ r₃ * (L : ℝ)) :
    (((k00k000WedgeBallotFinset L ⌊r₂ * (L : ℝ)⌋₊ ⌈r₃ * (L : ℝ)⌉₊).filter
        (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) ≤
      ((L + 1 : ℝ) ^ 3) * C_up * Real.exp ((L : ℝ) * (sliceRate2D alphaBallot r₂ r₃ + gap / 4)) := by
  set a₀ := alphaBallot
  have ha₀_0 : 0 < a₀ := alphaBallot_pos
  have ha₀_1 : a₀ < 1 := alphaBallot_lt_one
  have hr₂ : 0 < r₂ := by linarith
  set x₁ := (1 - a₀ - r₂) / (2 * a₀ - 1 + r₂)
  set x₂ := (r₂ - r₃) / (1 - a₀ - 2 * r₂ + r₃)
  set v := r₃ / (r₂ - r₃)
  have hx₁ : 0 < x₁ := div_pos (by linarith) hb
  have hx₂ : 0 < x₂ := div_pos hd ha
  have hv : 0 < v := div_pos hr₃ hd
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set K₂ := ⌊r₂ * (L : ℝ)⌋₊
  set K₃ := ⌈r₃ * (L : ℝ)⌉₊
  set M := ballotMinM L + ⌊ε * (L : ℝ)⌋₊
  set band := (k00k000WedgeBallotFinset L K₂ K₃).filter (fun w => finOnes L w ≤ M)
  have hK2_hi : (K₂ : ℝ) ≤ r₂ * (L : ℝ) := Nat.floor_le (by positivity)
  have hK3_lo : r₃ * (L : ℝ) ≤ (K₃ : ℝ) := Nat.le_ceil _
  have hsub : band ⊆ (Finset.range (M + 1)).biUnion (fun m =>
      (Finset.range (K₂ + 1)).biUnion (fun k₂ =>
        (Finset.Icc K₃ k₂).biUnion (fun k₃ => k00k000Slice L m k₂ k₃))) := by
    intro w hw; rcases Finset.mem_filter.mp hw with ⟨hwb, hwm⟩
    rcases Finset.mem_filter.mp hwb with ⟨_, h2, h3⟩
    have h32 : countZeroZeroZero L w ≤ countZeroZero L w := by
      unfold countZeroZeroZero countZeroZero
      refine Finset.card_le_card fun i hi => ?_
      have hir : i < L - 2 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hc := (Finset.mem_filter.mp hi).2
      simp only [show i + 2 < L by omega, ↓reduceDIte] at hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      simp only [show i + 1 < L by omega, ↓reduceDIte]; exact ⟨hc.1, hc.2.1⟩
    exact Finset.mem_biUnion.mpr ⟨finOnes L w, Finset.mem_range.mpr (by omega),
      Finset.mem_biUnion.mpr ⟨countZeroZero L w, Finset.mem_range.mpr (by omega),
        Finset.mem_biUnion.mpr ⟨countZeroZeroZero L w, Finset.mem_Icc.mpr ⟨h3, h32⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, rfl⟩⟩⟩⟩
  have hM_plus_K2 : M + K₂ ≤ L := by
    have hbm : (ballotMinM L : ℝ) ≤ a₀ * (L : ℝ) + 1 := (ballotMinM_real_approx (by omega : 1 ≤ L)).2
    have hfl := Nat.floor_le (mul_nonneg hε_pos.le hL_pos.le)
    have hMR : (M : ℝ) = (ballotMinM L : ℝ) + (⌊ε * (L : ℝ)⌋₊ : ℝ) := by exact_mod_cast rfl
    have h1 := mul_le_mul_of_nonneg_right hε_le_a hL_pos.le
    have hMK : ((M + K₂ : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast; linarith [hbm, hfl, hMR, h1, hK2_hi, ha_L, mul_pos hr₃ hL_pos, mul_pos hd hL_pos]
    exact_mod_cast hMK
  have hM_lt : M < L := by
    have hK2_pos : 1 ≤ K₂ := Nat.le_floor (by norm_num; linarith [mul_pos hd hL_pos])
    omega
  have hK2_le_L : K₂ ≤ L := by omega
  have hcard_le : (band.card : ℝ) ≤
      ∑ m ∈ Finset.range (M + 1), ∑ k₂ ∈ Finset.range (K₂ + 1),
        ∑ k₃ ∈ Finset.Icc K₃ k₂, ((k00k000Slice L m k₂ k₃).card : ℝ) := by
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := Finset.range (M + 1))
      (t := fun m => (Finset.range (K₂ + 1)).biUnion (fun k₂ =>
        (Finset.Icc K₃ k₂).biUnion (fun k₃ => k00k000Slice L m k₂ k₃)))
    have h3 : ∀ m ∈ Finset.range (M + 1),
        ((Finset.range (K₂ + 1)).biUnion (fun k₂ =>
          (Finset.Icc K₃ k₂).biUnion (fun k₃ => k00k000Slice L m k₂ k₃))).card ≤
        ∑ k₂ ∈ Finset.range (K₂ + 1), ∑ k₃ ∈ Finset.Icc K₃ k₂, (k00k000Slice L m k₂ k₃).card :=
      fun _ _ => (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    exact_mod_cast h1.trans (h2.trans (Finset.sum_le_sum h3))
  have hterm : ∀ m ∈ Finset.range (M + 1), ∀ k₂ ∈ Finset.range (K₂ + 1), ∀ k₃ ∈ Finset.Icc K₃ k₂,
      ((k00k000Slice L m k₂ k₃).card : ℝ) ≤ C_up * Real.exp ((L : ℝ) * (sliceRate2D a₀ r₂ r₃ + gap / 4)) := by
    intro m hm k₂ hk₂ k₃ hk₃
    have hm' : m ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hk2' : k₂ ≤ K₂ := Nat.le_of_lt_succ (Finset.mem_range.mp hk₂)
    have hk3_lo : K₃ ≤ k₃ := (Finset.mem_Icc.mp hk₃).1
    have hk3_hi : k₃ ≤ k₂ := (Finset.mem_Icc.mp hk₃).2
    refine (k00k000_slice_card_le_exp_gfVal2D (by omega) (by omega) (by omega) hk3_hi hx₁ hx₂ hv).trans ?_
    rw [gfVal2D_affine_diff _ _ _ a₀ r₂ r₃ x₁ x₂ v hx₁ hx₂ hv,
      sliceRate2D_eq_saddle_gf ha₀_0 hr₃ hd ha hb]
    have hm_ub : (m : ℝ) / (L : ℝ) - a₀ ≤ ε + 1 / (L : ℝ) := by
      have hbm : (ballotMinM L : ℝ) ≤ a₀ * (L : ℝ) + 1 := (ballotMinM_real_approx (by omega : 1 ≤ L)).2
      have hfl := Nat.floor_le (mul_nonneg hε_pos.le hL_pos.le)
      have hmR : (m : ℝ) ≤ (ballotMinM L : ℝ) + (⌊ε * (L : ℝ)⌋₊ : ℝ) := by exact_mod_cast hm'
      rw [sub_le_iff_le_add, div_le_iff₀ hL_pos, add_mul, add_mul, one_div_mul_cancel hL_pos.ne']
      linarith
    have hr2_ub : (k₂ : ℝ) / (L : ℝ) - r₂ ≤ 0 := by
      linarith [(div_le_iff₀ hL_pos).mpr ((Nat.cast_le.mpr hk2').trans hK2_hi)]
    have hr3_lb : 0 ≤ (k₃ : ℝ) / (L : ℝ) - r₃ := by
      linarith [(le_div_iff₀ hL_pos).mpr (hK3_lo.trans (Nat.cast_le.mpr hk3_lo))]
    have hmul_ub : (L : ℝ) * (sliceRate2D a₀ r₂ r₃ +
          ((m : ℝ) / (L : ℝ) - a₀) * Real.log (x₁ * (1 + x₁) / (1 + x₂)) +
          ((k₂ : ℝ) / (L : ℝ) - r₂) * Real.log (x₁ * (1 + v) / (x₂ * (1 + x₂))) +
          ((k₃ : ℝ) / (L : ℝ) - r₃) * Real.log (x₂ / v)) ≤
        Real.log (x₁ * (1 + x₁) / (1 + x₂)) + (L : ℝ) * (sliceRate2D a₀ r₂ r₃ + gap / 4) := by
      have h1' := mul_le_mul_of_nonneg_right hm_ub hdm_log.le
      have h2' := mul_nonpos_of_nonpos_of_nonneg hr2_ub hdr2_log
      have h3' := mul_nonpos_of_nonneg_of_nonpos hr3_lb hdr3_log
      have h4' : (L : ℝ) * ((ε + 1 / (L : ℝ)) * Real.log (x₁ * (1 + x₁) / (1 + x₂))) =
          Real.log (x₁ * (1 + x₁) / (1 + x₂)) + (L : ℝ) * (ε * Real.log (x₁ * (1 + x₁) / (1 + x₂))) := by
        field_simp [hL_pos.ne']; ring
      nlinarith only [h1', h2', h3', h4', hε_le_gap, hL_pos]
    calc (1 + x₁) * Real.exp _ ≤ (1 + x₁) * Real.exp (Real.log (x₁ * (1 + x₁) / (1 + x₂)) +
            (L : ℝ) * (sliceRate2D a₀ r₂ r₃ + gap / 4)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_ub) (by positivity)
      _ = ((1 + x₁) * (x₁ * (1 + x₁) / (1 + x₂))) * Real.exp ((L : ℝ) * (sliceRate2D a₀ r₂ r₃ + gap / 4)) := by
          rw [Real.exp_add, Real.exp_log (by positivity)]; ring
      _ ≤ C_up * Real.exp ((L : ℝ) * (sliceRate2D a₀ r₂ r₃ + gap / 4)) :=
          mul_le_mul_of_nonneg_right hC_up_ge (by positivity)
  have hcard_icc : ∀ k₂ ≤ K₂, ((Finset.Icc K₃ k₂).card : ℝ) ≤ (L + 1 : ℝ) := fun k₂ hk2 => by
    have : (Finset.Icc K₃ k₂).card ≤ L + 1 := by simp [Nat.card_Icc]; omega
    exact_mod_cast this
  have h1 : (band.card : ℝ) ≤ ∑ _m ∈ Finset.range (M + 1), ∑ _k₂ ∈ Finset.range (K₂ + 1),
      (L + 1 : ℝ) * (C_up * Real.exp ((L : ℝ) * (sliceRate2D a₀ r₂ r₃ + gap / 4))) :=
    hcard_le.trans (Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun k₂ hk₂ =>
      (Finset.sum_le_sum fun k₃ hk₃ => hterm m hm k₂ hk₂ k₃ hk₃).trans
        (by rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard_icc k₂ (Nat.le_of_lt_succ (Finset.mem_range.mp hk₂)))
              (by positivity)))
  have hM1 : (M + 1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ L + 1)
  have hK21 : (K₂ + 1 : ℝ) ≤ (L + 1 : ℝ) := by exact_mod_cast (by omega : K₂ + 1 ≤ L + 1)
  have hsum_eq : ∑ _m ∈ Finset.range (M + 1), ∑ _k₂ ∈ Finset.range (K₂ + 1),
      (L + 1 : ℝ) * (C_up * Real.exp ((L : ℝ) * (sliceRate2D a₀ r₂ r₃ + gap / 4))) =
      (M + 1 : ℝ) * (K₂ + 1 : ℝ) * (L + 1 : ℝ) *
        (C_up * Real.exp ((L : ℝ) * (sliceRate2D a₀ r₂ r₃ + gap / 4))) := by simp; ring
  rw [hsum_eq] at h1
  have hprod_le : (M + 1 : ℝ) * (K₂ + 1 : ℝ) * (L + 1 : ℝ) ≤ (L + 1 : ℝ) ^ 3 := by
    have h12 := mul_le_mul hM1 hK21 (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right h12 (by positivity)).trans_eq (by ring)
  exact h1.trans ((mul_le_mul_of_nonneg_right hprod_le
    (mul_nonneg hC_up_nn (Real.exp_pos _).le)).trans_eq (by ring))

/-- **Theorem 2 of `#621` (`0` Axioms, `Side A`):** Subcritical exponential decay across any
clumped 2D wedge `(r₂, r₃)` with `gammaStar2D r₂ r₃ > 0` and `r₂^2 / (1 - α₀) ≤ r₃ < r₂ < (1 - α₀)^2`. -/
theorem k00k000_clumped_wedge_subcritical_exp_decay {r₂ r₃ : ℝ}
    (hr₃ : 0 < r₃) (hd : 0 < r₂ - r₃)
    (hr₂_lt_sq : r₂ < (1 - alphaBallot) ^ 2)
    (ha : 0 < 1 - alphaBallot - 2 * r₂ + r₃)
    (hge_1d : r₂ ^ 2 / (1 - alphaBallot) ≤ r₃)
    (hg : 0 < gammaStar2D r₂ r₃) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 2 ≤ L₀ ∧
      ∀ L : ℕ, L₀ ≤ L →
        0 < (k00k000WedgeBallotFinset L ⌊r₂ * (L : ℝ)⌋₊ ⌈r₃ * (L : ℝ)⌉₊).card ∧
        ((((k00k000WedgeBallotFinset L ⌊r₂ * (L : ℝ)⌋₊ ⌈r₃ * (L : ℝ)⌉₊).filter
            (fun w => finOnes L w ≤ ballotMinM L + ⌊ε * (L : ℝ)⌋₊)).card : ℝ) /
          ((k00k000WedgeBallotFinset L ⌊r₂ * (L : ℝ)⌋₊ ⌈r₃ * (L : ℝ)⌉₊).card : ℝ) ≤ C * (1 - η) ^ L) ∧
        (∀ r : ZMod (2 ^ L),
          ‖(∑ w ∈ k00k000WedgeBoundaryFinset L ⌊r₂ * (L : ℝ)⌋₊ ⌈r₃ * (L : ℝ)⌉₊,
              addCharB L (r * zPreimage L w)) /
            ((k00k000WedgeBallotFinset L ⌊r₂ * (L : ℝ)⌋₊ ⌈r₃ * (L : ℝ)⌉₊).card : ℂ)‖ ≤ C * (1 - η) ^ L) := by
  set a₀ := alphaBallot
  have ha₀_0 : 0 < a₀ := alphaBallot_pos
  have ha₀_1 : a₀ < 1 := alphaBallot_lt_one
  have hr₂ : 0 < r₂ := by linarith
  have h1a : 0 < 1 - a₀ := by linarith
  have hb : 0 < 2 * a₀ - 1 + r₂ := by linarith [alphaBallot_gt_half]
  set x₁ := (1 - a₀ - r₂) / (2 * a₀ - 1 + r₂)
  set x₂ := (r₂ - r₃) / (1 - a₀ - 2 * r₂ + r₃)
  set v := r₃ / (r₂ - r₃)
  have hx₁ : 0 < x₁ := div_pos (by linarith) hb
  have hx₂ : 0 < x₂ := div_pos hd ha
  have hv : 0 < v := div_pos hr₃ hd
  have hdm_gt1 : 1 < x₁ * (1 + x₁) / (1 + x₂) := by
    rw [saddle2D_dm_factor_eq hd ha hb, one_lt_div (by positivity)]
    unfold gammaStar2D at hg; linarith
  have hdm_log : 0 < Real.log (x₁ * (1 + x₁) / (1 + x₂)) := Real.log_pos hdm_gt1
  have hdr3_le1 : x₂ / v ≤ 1 := by
    rw [saddle2D_dr3_factor_eq hr₃ hd ha, div_le_one (by positivity)]
    have hr3_1d : r₂ ^ 2 ≤ r₃ * (1 - a₀) := (div_le_iff₀ h1a).mp hge_1d
    nlinarith
  have hdr3_log : Real.log (x₂ / v) ≤ 0 := Real.log_nonpos (by positivity) hdr3_le1
  have hdr2_ge1 : 1 ≤ x₁ * (1 + v) / (x₂ * (1 + x₂)) :=
    clumped_wedge_hdr2_ge1 alphaBallot_gt_half ha₀_1 hr₂ hd hr₂_lt_sq ha hb hge_1d
  have hdr2_log : 0 ≤ Real.log (x₁ * (1 + v) / (x₂ * (1 + x₂))) := Real.log_nonneg hdr2_ge1
  obtain ⟨m₁, hm₁_gt, hm₁_lt, hgap_pos⟩ := exists_interior_m_2d hr₃ hd ha hb hg
  set gap := sliceRate2D m₁ r₂ r₃ - sliceRate2D a₀ r₂ r₃
  have hgap : 0 < gap := sub_pos.mpr hgap_pos
  set ε : ℝ := min (gap / (4 * Real.log (x₁ * (1 + x₁) / (1 + x₂)))) ((1 - a₀ - 2 * r₂ + r₃) / 2)
  have hε_pos : 0 < ε := lt_min (by positivity) (by linarith)
  have hε_le_gap : ε * Real.log (x₁ * (1 + x₁) / (1 + x₂)) ≤ gap / 4 := by
    have hmin : ε ≤ gap / (4 * Real.log (x₁ * (1 + x₁) / (1 + x₂))) := min_le_left _ _
    have hmul := mul_le_mul_of_nonneg_right hmin hdm_log.le
    field_simp [hdm_log.ne'] at hmul; linarith
  set γ : ℝ := gap / 4
  have hγ_pos : 0 < γ := by positivity
  set η : ℝ := 1 - Real.exp (-γ)
  have hη_pos : 0 < η := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -γ < 0)]
  have hη_lt1 : η < 1 := by linarith [Real.exp_pos (-γ)]
  set δ : ℝ := min (min r₃ (r₂ - r₃)) (min (1 - m₁ - 2 * r₂ + r₃) (2 * m₁ - 1 + r₂)) / 2
  have hδ_pos : 0 < δ := by
    have : 0 < 1 - m₁ - 2 * r₂ + r₃ := by linarith
    have : 0 < 2 * m₁ - 1 + r₂ := by linarith [alphaBallot_gt_half]
    positivity
  have hδ_le1 : δ ≤ 1 := by
    have : δ ≤ r₃ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
    linarith [alphaBallot_gt_half]
  set Lip := 20 * (|Real.log δ| + 1)
  set C_up : ℝ := max ((1 + x₁) * (x₁ * (1 + x₁) / (1 + x₂))) 1
  set C_asym : ℝ := C_up * Real.exp (Lip * 3)
  obtain ⟨Cp, hCp_pos, hpoly⟩ := poly_mul_pow_le_const_pow 8
    (r := Real.exp (-3 * γ)) (s := Real.exp (-γ)) (Real.exp_pos _) (Real.exp_lt_exp.mpr (by linarith))
  set L₀ : ℕ := max 8 (Nat.ceil (6 / δ) + Nat.ceil (2 / r₃) + Nat.ceil (2 / (m₁ - a₀)) +
    Nat.ceil (4 / (r₂ - r₃)) + Nat.ceil (4 / (1 - m₁ - 2 * r₂ + r₃)) + 4)
  set C_big : ℝ := max (C_asym * Cp) 1
  refine ⟨ε, hε_pos, η, hη_pos, hη_lt1, C_big, by positivity, L₀, by omega, fun L hL => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  set K₂ := ⌊r₂ * (L : ℝ)⌋₊
  set K₃ := ⌈r₃ * (L : ℝ)⌉₊
  set mL := ⌊m₁ * (L : ℝ)⌋₊
  have hmL_gt : 2 ^ L < 3 ^ mL := two_pow_lt_three_pow_floor_m
    ((Nat.le_ceil (2 / (m₁ - a₀))).trans (by exact_mod_cast (by omega : Nat.ceil (2 / (m₁ - a₀)) ≤ L))) hm₁_gt
  have h6d_L : 6 / (L : ℝ) ≤ δ := (div_le_iff₀ hL_pos).mpr ((div_le_iff₀' hδ_pos).mp
    ((Nat.le_ceil (6 / δ)).trans (by exact_mod_cast (by omega : Nat.ceil (6 / δ) ≤ L))))
  have h1_4_d : 4 ≤ (r₂ - r₃) * (L : ℝ) := (div_le_iff₀' hd).mp
    ((Nat.le_ceil (4 / (r₂ - r₃))).trans (by exact_mod_cast (by omega : Nat.ceil (4 / (r₂ - r₃)) ≤ L)))
  have h1_4_a : 4 ≤ (1 - m₁ - 2 * r₂ + r₃) * (L : ℝ) := (div_le_iff₀' (by linarith : 0 < 1 - m₁ - 2 * r₂ + r₃)).mp
    ((Nat.le_ceil (4 / (1 - m₁ - 2 * r₂ + r₃))).trans (by exact_mod_cast (by omega : Nat.ceil (4 / (1 - m₁ - 2 * r₂ + r₃)) ≤ L)))
  have hδ_r3 : δ ≤ r₃ / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
  have hδ_d : δ ≤ (r₂ - r₃) / 2 := div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num)
  have hδ_a : δ ≤ (1 - m₁ - 2 * r₂ + r₃) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hδ_b : δ ≤ (2 * m₁ - 1 + r₂) / 2 := div_le_div_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have ha_L : 4 ≤ (1 - a₀ - 2 * r₂ + r₃) * (L : ℝ) := by
    have := mul_le_mul_of_nonneg_right (show 1 - m₁ - 2 * r₂ + r₃ ≤ 1 - a₀ - 2 * r₂ + r₃ by linarith) hL_pos.le
    linarith [h1_4_a]
  have h2L_r3 : 2 ≤ r₃ * (L : ℝ) := (div_le_iff₀' hr₃).mp
    ((Nat.le_ceil (2 / r₃)).trans (by exact_mod_cast (by omega : Nat.ceil (2 / r₃) ≤ L)))
  obtain ⟨hwedge_pos, hlo_b⟩ := clumped_wedge_hlo_b (by omega : 2 ≤ L) hr₂ hr₃ hd hm₁_gt hm₁_lt
    hδ_pos hδ_le1 hδ_r3 hδ_d hδ_a hδ_b h6d_L h1_4_d h1_4_a rfl hmL_gt
  set M := ballotMinM L + ⌊ε * (L : ℝ)⌋₊
  set band := (k00k000WedgeBallotFinset L K₂ K₃).filter (fun w => finOnes L w ≤ M)
  have hup_b : (band.card : ℝ) ≤
      ((L + 1 : ℝ) ^ 3) * C_up * Real.exp ((L : ℝ) * (sliceRate2D a₀ r₂ r₃ + gap / 4)) :=
    clumped_wedge_hup_b (by omega : 2 ≤ L) hr₃ hd hr₂_lt_sq ha hb hε_pos (min_le_right _ _)
      hdm_log hdr2_log hdr3_log hε_le_gap (le_max_left _ _) (by positivity) ha_L h2L_r3
  have hexp_ratio : Real.exp ((L : ℝ) * (sliceRate2D a₀ r₂ r₃ + gap / 4)) /
      (Real.exp (-Lip * 3) * Real.exp ((L : ℝ) * sliceRate2D m₁ r₂ r₃)) =
      Real.exp (Lip * 3) * (Real.exp (-3 * γ)) ^ L := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; dsimp only [γ, gap]; ring
  have hmain_L : (band.card : ℝ) / ((k00k000WedgeBallotFinset L K₂ K₃).card : ℝ) ≤ C_big * (1 - η) ^ L := by
    calc (band.card : ℝ) / ((k00k000WedgeBallotFinset L K₂ K₃).card : ℝ)
        ≤ ((L + 1 : ℝ) ^ 3 * C_up * Real.exp ((L : ℝ) * (sliceRate2D a₀ r₂ r₃ + gap / 4))) /
            (Real.exp (-Lip * 3) * Real.exp ((L : ℝ) * sliceRate2D m₁ r₂ r₃) / ((L + 1 : ℝ) ^ 5)) :=
          div_le_div₀ (by positivity) hup_b (by positivity) hlo_b
      _ = C_asym * ((L + 1 : ℝ) ^ 8 * (Real.exp (-3 * γ)) ^ L) := by
          rw [div_div_eq_mul_div,
            show ((L + 1 : ℝ) ^ 3 * C_up * Real.exp ((L : ℝ) * (sliceRate2D a₀ r₂ r₃ + gap / 4)) * (L + 1 : ℝ) ^ 5) /
                (Real.exp (-Lip * 3) * Real.exp ((L : ℝ) * sliceRate2D m₁ r₂ r₃)) =
              C_up * (L + 1 : ℝ) ^ 8 *
                (Real.exp ((L : ℝ) * (sliceRate2D a₀ r₂ r₃ + gap / 4)) /
                  (Real.exp (-Lip * 3) * Real.exp ((L : ℝ) * sliceRate2D m₁ r₂ r₃))) by ring,
            hexp_ratio]; dsimp only [C_asym]; ring
      _ ≤ C_asym * (Cp * (Real.exp (-γ)) ^ L) := mul_le_mul_of_nonneg_left (hpoly L) (by positivity)
      _ = (C_asym * Cp) * (1 - η) ^ L := by rw [show 1 - η = Real.exp (-γ) by ring]; ring
      _ ≤ C_big * (1 - η) ^ L := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  exact ⟨hwedge_pos, hmain_L, fun r => fourier_from_band_subset hmain_L r⟩

end

end CollatzAnalytic.ClumpedWedgeSubcriticalBase

/- APAF Bioinformatics | ClumpedWedgeSubcriticalBase.lean | Approved | 2026-12-23 -/
