/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
import CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
import CollatzAnalytic.UnconditionalMinLoudAndSubexpBase

/-!
# Unconditional Ratio-Dependent `minLoud` Lower Bound on `C_L` (`#606` Base B1, `0` Axioms)

Telescopes Theorem 1 (`C_BL = 345,600`) bottom-to-top across `#604`'s disjoint `h = 7` quiet
streaks directly on the actual unweighted Collatz strict-ballot tree `C_L`, removing `#603`'s
`VariableRSchlickeweiProp` assumption completely for all sublinear bandwidths and small linear `δ`:
- **Theorem 2:** `unconditional_minLoud_ratio_bound`
- **Theorem 3A:** `unconditional_all_sublinear_ballot_fourier_decay` (`K(L) = o(L)`)
- **Theorem 3B:** `unconditional_linear_delta_ballot_spectral_gap` (`0 < δ ≤ deltaBL`)
- **Theorem 3C:** `unconditional_linear_delta_shifted_ballot_spectral_gap` (fixed odd `c ≠ 0`)
-/

namespace CollatzAnalytic.UnconditionalMinLoudRatioBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase
open CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
open CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase

/-! ## 1. Explicit Constants & Calculus-Free Ratio Monotonicity -/

/-- Explicit unconditional linear-bandwidth threshold `δ₀ = exp(-exp 18)`. -/
noncomputable def deltaBL : ℝ := Real.exp (-Real.exp 18)

/-- Explicit positive decay constant in `exp(-cRatioBL * log(1/δ) / log(log(1/δ)))`. -/
noncomputable def cRatioBL : ℝ := Real.log (1 / lamBal) / 8

lemma deltaBL_pos : 0 < deltaBL := Real.exp_pos _

lemma cRatioBL_pos : 0 < cRatioBL := by
  unfold cRatioBL
  exact div_pos (Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)) (by norm_num)

lemma log_six_C_BL_lt_fifteen : Real.log (6 * (C_BL : ℝ)) < 15 := by
  have h1 : (6 * (C_BL : ℝ)) ≤ (2 : ℝ) ^ (21 : ℕ) := by unfold C_BL; norm_num
  have hlog := Real.log_le_log (by unfold C_BL; norm_num) h1
  rw [Real.log_pow] at hlog; push_cast at hlog
  linarith [Real.log_two_lt_d9]

lemma log_six_C_BL_gt_two : (2 : ℝ) < Real.log (6 * (C_BL : ℝ)) := by
  have h1 : (4 : ℝ) ^ (2 : ℕ) ≤ 6 * (C_BL : ℝ) := by unfold C_BL; norm_num
  have hlog := Real.log_le_log (by norm_num) h1
  rw [Real.log_pow] at hlog; push_cast at hlog
  linarith [log_four_gt_one_real]

lemma minLoud_ratio_fn_mono {x y : ℝ} (hx : 4 ≤ x) (hxy : x ≤ y) :
    Real.log x / (Real.log (6 * (C_BL : ℝ)) + 2 * Real.log (Real.log (16 * x))) ≤
      Real.log y / (Real.log (6 * (C_BL : ℝ)) + 2 * Real.log (Real.log (16 * y))) := by
  set c : ℝ := Real.log (6 * (C_BL : ℝ))
  set u : ℝ := Real.log x
  set v : ℝ := Real.log y
  set a : ℝ := Real.log 16
  have hc2 : (2 : ℝ) < c := log_six_C_BL_gt_two
  have hx_pos : 0 < x := by linarith
  have hy_pos : 0 < y := by linarith
  have huv : u ≤ v := Real.log_le_log hx_pos hxy
  have hu_pos : 0 < u := Real.log_pos (by linarith)
  have ha_ge1 : (1 : ℝ) < a := by
    have : (4 : ℝ) ≤ (16 : ℝ) := by norm_num
    exact lt_of_lt_of_le log_four_gt_one_real (Real.log_le_log (by norm_num) this)
  have h16x : Real.log (16 * x) = u + a := by rw [Real.log_mul (by norm_num) hx_pos.ne']; ring
  have h16y : Real.log (16 * y) = v + a := by rw [Real.log_mul (by norm_num) hy_pos.ne']; ring
  rw [h16x, h16y]
  have hlog_ua_nn : 0 ≤ Real.log (u + a) := Real.log_nonneg (by linarith)
  have hden_u : 0 < c + 2 * Real.log (u + a) := by linarith
  have hlog_va_nn : 0 ≤ Real.log (v + a) := Real.log_nonneg (by linarith)
  have hden_v : 0 < c + 2 * Real.log (v + a) := by linarith
  rw [div_le_div_iff₀ hden_u hden_v]
  have hdiff : Real.log (v + a) - Real.log (u + a) ≤ (v - u) / (u + a) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < v + a) (by linarith : 0 < u + a))
    rw [Real.log_div (by linarith) (by linarith)] at h1
    have h2 : (v + a) / (u + a) - 1 = (v - u) / (u + a) := by
      field_simp [(by linarith : u + a ≠ 0)]; ring
    linarith
  have hu_div_le : u * ((v - u) / (u + a)) ≤ v - u := by
    have h1 : u / (u + a) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    calc u * ((v - u) / (u + a)) = (u / (u + a)) * (v - u) := by ring
      _ ≤ 1 * (v - u) := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = v - u := one_mul _
  have hcross : u * (2 * (Real.log (v + a) - Real.log (u + a))) ≤
      (v - u) * (c + 2 * Real.log (u + a)) := by
    calc u * (2 * (Real.log (v + a) - Real.log (u + a)))
        = 2 * (u * (Real.log (v + a) - Real.log (u + a))) := by ring
      _ ≤ 2 * (u * ((v - u) / (u + a))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff hu_pos.le) (by norm_num)
      _ ≤ 2 * (v - u) := mul_le_mul_of_nonneg_left hu_div_le (by norm_num)
      _ ≤ (v - u) * (c + 2 * Real.log (u + a)) := by nlinarith
  linarith

/-! ## 2. Theorem 2: Ratio-Dependent `minLoud` Lower Bound (`0` Axioms) -/

private def topOfBL : List QuietStreakRec → ℕ
  | [] => 0
  | s :: _ => s.b_top

private def gapBelowBL (l : List QuietStreakRec) : ℕ :=
  topOfBL l - spanSum l

private lemma spanSum_le_topOfBL {L_eff C_lo K_eff r : ℕ} {l : List QuietStreakRec}
    (hval : IsValidDisjointStreaks L_eff C_lo K_eff r l) :
    spanSum l ≤ topOfBL l := by
  rcases hval with ⟨hmem, hpw⟩
  induction l with
  | nil => simp [spanSum, topOfBL]
  | cons s rest ih =>
      have hs := hmem s (List.mem_cons_self ..)
      have hpw' := List.pairwise_cons.mp hpw
      have hih := ih (fun x hx => hmem x (List.mem_cons_of_mem s hx)) hpw'.2
      have htop_le : topOfBL rest ≤ s.a_bot := by
        cases rest with
        | nil => simp [topOfBL]
        | cons s' rs => exact hpw'.1 s' (List.mem_cons_self ..)
      simp only [spanSum, List.map_cons, List.sum_cons, topOfBL]
      change (s.b_top - s.a_bot) + spanSum rest ≤ s.b_top
      omega

private lemma gapBelowBL_tail_le {L_eff C_lo K_eff r : ℕ} {s : QuietStreakRec}
    {rest : List QuietStreakRec}
    (hval : IsValidDisjointStreaks L_eff C_lo K_eff r (s :: rest)) :
    gapBelowBL rest ≤ gapBelowBL (s :: rest) := by
  have hmem := hval.1 s (List.mem_cons_self ..)
  have hpw := (List.pairwise_cons.mp hval.2).1
  have htop_le : topOfBL rest ≤ s.a_bot := by
    cases rest with
    | nil => simp [topOfBL]
    | cons s' rs => exact hpw s' (List.mem_cons_self ..)
  have hsp_le : spanSum rest ≤ topOfBL rest :=
    spanSum_le_topOfBL ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx),
      (List.pairwise_cons.mp hval.2).2⟩
  dsimp only [gapBelowBL, topOfBL]
  simp only [spanSum, List.map_cons, List.sum_cons]
  change topOfBL rest - spanSum rest ≤ s.b_top - ((s.b_top - s.a_bot) + spanSum rest)
  omega

private lemma a_bot_le_gap_add_top_BL {L_eff C_lo K_eff r : ℕ} {s : QuietStreakRec}
    {rest : List QuietStreakRec}
    (hval : IsValidDisjointStreaks L_eff C_lo K_eff r (s :: rest)) :
    s.a_bot ≤ gapBelowBL (s :: rest) + topOfBL rest := by
  have hmem := hval.1 s (List.mem_cons_self ..)
  have hpw := (List.pairwise_cons.mp hval.2).1
  have htop_le : topOfBL rest ≤ s.a_bot := by
    cases rest with
    | nil => simp [topOfBL]
    | cons s' rs => exact hpw s' (List.mem_cons_self ..)
  have hsp_le : spanSum rest ≤ topOfBL rest :=
    spanSum_le_topOfBL ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx),
      (List.pairwise_cons.mp hval.2).2⟩
  dsimp only [gapBelowBL, topOfBL]
  simp only [spanSum, List.map_cons, List.sum_cons]
  change s.a_bot ≤ (s.b_top - ((s.b_top - s.a_bot) + spanSum rest)) + topOfBL rest
  omega

private lemma streak_b_top_le_F_ratio {L_eff K_eff r : ℕ} {Q : ℝ}
    (hr_odd : Odd r) (hr_lt : r < 2 ^ K_eff)
    (hQ_ge : (L_eff : ℝ) / ((K_eff : ℝ) + 37) ≤ 2 * Q)
    {s : QuietStreakRec}
    (hs_a : 10 ≤ s.a_bot) (hs_b : 14 ≤ s.b_top)
    (hs_m : 1 + s.m_bot ≤ L_eff) (hs_3 : 2 ^ K_eff < 3 ^ (1 + s.m_bot))
    (hs_nz : s.b_val ≠ 0) (hs_abs : |s.b_val| < (2 : ℤ) ^ (s.a_bot - 7))
    (hs_dvd : (2 : ℤ) ^ s.b_top ∣ ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r : ℤ))) :
    (s.b_top : ℝ) ≤ ((C_BL : ℝ) * (Real.log (max (16 * Q) 4)) ^ 2) *
      ((K_eff : ℝ) + (s.a_bot : ℝ)) := by
  have hb_odd : Odd s.b_val := by
    have h2dvd : (2 : ℤ) ∣ ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r : ℤ)) :=
      (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ s.b_top)).trans hs_dvd
    have hr_z : Odd (r : ℤ) := by exact_mod_cast hr_odd
    have h3_z : Odd ((3 : ℤ) ^ (1 + s.m_bot)) := Odd.pow (by decide : Odd (3 : ℤ))
    rcases h2dvd with ⟨q, hq⟩; rcases hr_z with ⟨u, hu⟩; rcases h3_z with ⟨t, ht⟩
    by_contra hnot
    rcases Int.not_odd_iff_even.mp hnot with ⟨w, hw⟩
    have : 2 * q = 2 * ((2 * t + 1) * w - u) - 1 := by rw [ht, hw, hu] at hq; linarith
    omega
  have hne : (3 : ℤ) ^ (1 + s.m_bot) * s.b_val ≠ (r : ℤ) := by
    intro heq
    have hnat : 3 ^ (1 + s.m_bot) * s.b_val.natAbs = r := by
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using congrArg Int.natAbs heq
    have hb1 : 1 ≤ s.b_val.natAbs := Int.natAbs_pos.mpr hs_nz
    have hge : 3 ^ (1 + s.m_bot) ≤ r := by rw [← hnat]; exact Nat.le_mul_of_pos_right _ hb1
    omega
  let H := max K_eff s.a_bot
  have hH1 : 1 ≤ H := by dsimp only [H]; omega
  have h8H : K_eff + 37 ≤ 8 * H := by dsimp only [H]; omega
  have hb_lt : s.b_val.natAbs < 2 ^ H := by
    have h1 : (s.b_val.natAbs : ℤ) < (2 : ℤ) ^ (s.a_bot - 7) := by
      simpa [Int.natCast_natAbs] using hs_abs
    exact lt_of_lt_of_le (by exact_mod_cast h1) (Nat.pow_le_pow_right (by decide) (by dsimp only [H]; omega))
  have hr_ltH : r < 2 ^ H := lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hval_ge : s.b_top ≤ padicValNat 2 ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r : ℤ)).natAbs := by
    have hd_nat : 2 ^ s.b_top ∣ ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r : ℤ)).natAbs :=
      Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hs_dvd)
    have hne_abs : ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r : ℤ)).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
    rw [Nat.padicValNat_def]
    have hfac := (Nat.factorization_le_iff_dvd (by positivity) hne_abs).mpr hd_nat 2
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self (by decide : Nat.Prime 2), mul_one] at hfac
    simpa [Nat.factorization_def _ (by decide : Nat.Prime 2)] using hfac
  have hbl := unconditional_bugeaud_laurent_two_adic_ratio_bound (e := 1 + s.m_bot) (H := H)
    hb_odd hr_odd hH1 hb_lt hr_ltH hne
  have heH_le : ((1 + s.m_bot : ℕ) : ℝ) / (H : ℝ) ≤ 16 * Q := by
    have h1 : ((1 + s.m_bot : ℕ) : ℝ) / (H : ℝ) ≤ (L_eff : ℝ) / (H : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hs_m) (by positivity)
    have h2 : (L_eff : ℝ) / (H : ℝ) ≤ 8 * ((L_eff : ℝ) / ((K_eff : ℝ) + 37)) := by
      have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
      have hK_pos : (0 : ℝ) < (K_eff : ℝ) + 37 := by positivity
      have h8H_r : (K_eff : ℝ) + 37 ≤ 8 * (H : ℝ) := by exact_mod_cast h8H
      rw [show 8 * ((L_eff : ℝ) / ((K_eff : ℝ) + 37)) = (8 * (L_eff : ℝ)) / ((K_eff : ℝ) + 37) by ring,
        div_le_div_iff₀ hH_pos hK_pos]
      nlinarith only [h8H_r, show (0 : ℝ) ≤ (L_eff : ℝ) by positivity]
    linarith
  have hlog_mono : Real.log (max (((1 + s.m_bot : ℕ) : ℝ) / (H : ℝ)) 4) ≤ Real.log (max (16 * Q) 4) :=
    Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) (max_le_max_right 4 heH_le)
  have hlog_nn : 0 ≤ Real.log (max (((1 + s.m_bot : ℕ) : ℝ) / (H : ℝ)) 4) :=
    Real.log_nonneg (by linarith [le_max_right (((1 + s.m_bot : ℕ) : ℝ) / (H : ℝ)) 4])
  have hH_le : (H : ℝ) ≤ (K_eff : ℝ) + (s.a_bot : ℝ) := by
    exact_mod_cast (show max K_eff s.a_bot ≤ K_eff + s.a_bot by omega)
  have hval_r : (s.b_top : ℝ) ≤
      (padicValNat 2 ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r : ℤ)).natAbs : ℝ) := by
    exact_mod_cast hval_ge
  calc (s.b_top : ℝ)
      ≤ (C_BL : ℝ) * (H : ℝ) * (Real.log (max (((1 + s.m_bot : ℕ) : ℝ) / (H : ℝ)) 4)) ^ 2 := hval_r.trans hbl
    _ ≤ (C_BL : ℝ) * ((K_eff : ℝ) + (s.a_bot : ℝ)) * (Real.log (max (16 * Q) 4)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hH_le (by positivity))
          (pow_le_pow_left₀ hlog_nn hlog_mono 2) (sq_nonneg _) (by positivity)
    _ = ((C_BL : ℝ) * (Real.log (max (16 * Q) 4)) ^ 2) * ((K_eff : ℝ) + (s.a_bot : ℝ)) := by ring

private lemma telescope_streaks_BL {L_eff K_eff r : ℕ} {Q : ℝ}
    (hr_odd : Odd r) (hr_lt : r < 2 ^ K_eff)
    (hQ_ge : (L_eff : ℝ) / ((K_eff : ℝ) + 37) ≤ 2 * Q)
    (l : List QuietStreakRec)
    (hval : IsValidDisjointStreaks L_eff 14 K_eff r l) :
    let F : ℝ := (C_BL : ℝ) * (Real.log (max (16 * Q) 4)) ^ 2
    (K_eff : ℝ) + (topOfBL l : ℝ) ≤ (3 * F) ^ l.length * ((K_eff : ℝ) + (gapBelowBL l : ℝ)) := by
  dsimp only
  set F : ℝ := (C_BL : ℝ) * (Real.log (max (16 * Q) 4)) ^ 2
  have hF_ge1 : (1 : ℝ) ≤ F := by
    have hlog4 : (1 : ℝ) ≤ Real.log (max (16 * Q) 4) :=
      log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (le_max_right _ _))
    have hC1 : (1 : ℝ) ≤ (C_BL : ℝ) := by unfold C_BL; norm_num
    dsimp only [F]; nlinarith
  induction l with
  | nil => simp [topOfBL, gapBelowBL, spanSum]
  | cons s rest ih =>
      have hval_r : IsValidDisjointStreaks L_eff 14 K_eff r rest :=
        ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx), (List.pairwise_cons.mp hval.2).2⟩
      have hih := ih hval_r
      have hs := hval.1 s (List.mem_cons_self ..)
      have hb_le : (s.b_top : ℝ) ≤ F * ((K_eff : ℝ) + (s.a_bot : ℝ)) :=
        streak_b_top_le_F_ratio hr_odd hr_lt hQ_ge hs.1 hs.2.2.1 hs.2.2.2.2.1
          hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
      have ha_le : (s.a_bot : ℝ) ≤ (gapBelowBL (s :: rest) : ℝ) + (topOfBL rest : ℝ) := by
        exact_mod_cast a_bot_le_gap_add_top_BL hval
      have hg_le : (gapBelowBL rest : ℝ) ≤ (gapBelowBL (s :: rest) : ℝ) := by
        exact_mod_cast gapBelowBL_tail_le hval
      have hpow_ge1 : (1 : ℝ) ≤ (3 * F) ^ rest.length := one_le_pow₀ (by linarith)
      have hih' : (K_eff : ℝ) + (topOfBL rest : ℝ) ≤
          (3 * F) ^ rest.length * ((K_eff : ℝ) + (gapBelowBL (s :: rest) : ℝ)) :=
        hih.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      change (K_eff : ℝ) + (s.b_top : ℝ) ≤
        (3 * F) ^ (rest.length + 1) * ((K_eff : ℝ) + (gapBelowBL (s :: rest) : ℝ))
      rw [pow_succ']
      have hg_nn : (0 : ℝ) ≤ (gapBelowBL (s :: rest) : ℝ) := Nat.cast_nonneg _
      have hK_nn : (0 : ℝ) ≤ (K_eff : ℝ) := Nat.cast_nonneg _
      have ht_nn : (0 : ℝ) ≤ (topOfBL rest : ℝ) := Nat.cast_nonneg _
      have hp_pos : (0 : ℝ) ≤ (3 * F) ^ rest.length := by positivity
      calc (K_eff : ℝ) + (s.b_top : ℝ)
          ≤ (K_eff : ℝ) + F * ((K_eff : ℝ) + (gapBelowBL (s :: rest) : ℝ) + (topOfBL rest : ℝ)) := by nlinarith
        _ = (K_eff : ℝ) + F * (gapBelowBL (s :: rest) : ℝ) + F * ((K_eff : ℝ) + (topOfBL rest : ℝ)) := by ring
        _ ≤ (2 * F) * ((K_eff : ℝ) + (gapBelowBL (s :: rest) : ℝ)) +
            F * ((3 * F) ^ rest.length * ((K_eff : ℝ) + (gapBelowBL (s :: rest) : ℝ))) := by nlinarith
        _ ≤ (2 * F * (3 * F) ^ rest.length) * ((K_eff : ℝ) + (gapBelowBL (s :: rest) : ℝ)) +
            (F * (3 * F) ^ rest.length) * ((K_eff : ℝ) + (gapBelowBL (s :: rest) : ℝ)) := by
              have : 2 * F ≤ 2 * F * (3 * F) ^ rest.length := le_mul_of_one_le_right (by linarith) hpow_ge1
              nlinarith
        _ = 3 * F * (3 * F) ^ rest.length * ((K_eff : ℝ) + (gapBelowBL (s :: rest) : ℝ)) := by ring

/-- **Theorem 2 (`0` Axioms, Height-Ratio `minLoud` Lower Bound):**
Replaces `log L_eff` in `#605` Theorem 2 with `log (max (16 * Q) 4)` where
`Q = (L_eff - t) / (K_eff + 37)`. -/
theorem unconditional_minLoud_ratio_bound
    (L_eff K_eff r t m : ℕ)
    (hLeff : 16 ≤ L_eff) (hr_odd : Odd r) (hr_lt : r < 2 ^ K_eff)
    (hKt : K_eff ≤ t) (ht_lt : t < L_eff) (hhalf : L_eff ≤ 2 * (L_eff - t))
    (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t) :
    let Q : ℝ := ((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37)
    Real.log Q ≤
      (((minLoud L_eff (L_eff - 14) r t m : ℕ) : ℝ) + 2) *
        (Real.log (6 * (C_BL : ℝ)) + 2 * Real.log (Real.log (max (16 * Q) 4))) := by
  dsimp only
  set Q : ℝ := ((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37)
  set t_stop := L_eff - 14
  set M := minLoud L_eff t_stop r t m
  have hQ_ge : (L_eff : ℝ) / ((K_eff : ℝ) + 37) ≤ 2 * Q := by
    have h1 : (L_eff : ℝ) ≤ 2 * ((L_eff - t : ℕ) : ℝ) := by exact_mod_cast hhalf
    have hd : (L_eff : ℝ) / ((K_eff : ℝ) + 37) ≤ (2 * ((L_eff - t : ℕ) : ℝ)) / ((K_eff : ℝ) + 37) :=
      div_le_div_of_nonneg_right h1 (by positivity)
    linarith [show (2 * ((L_eff - t : ℕ) : ℝ)) / ((K_eff : ℝ) + 37) = 2 * Q by dsimp only [Q]; ring]
  obtain ⟨streaks, hval, htop, hlen, hcov⟩ :=
    exists_quiet_streak_decomp_with_top_bound L_eff t_stop 14 K_eff r (by omega) le_rfl hr_odd t m hKt hle hmt
  have htel := telescope_streaks_BL hr_odd hr_lt hQ_ge streaks hval
  set F : ℝ := (C_BL : ℝ) * (Real.log (max (16 * Q) 4)) ^ 2
  have hF_ge1 : (1 : ℝ) ≤ F := by
    have hlog4 : (1 : ℝ) ≤ Real.log (max (16 * Q) 4) :=
      log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (le_max_right _ _))
    have hC1 : (1 : ℝ) ≤ (C_BL : ℝ) := by unfold C_BL; norm_num
    dsimp only [F]; nlinarith
  have htop_le : topOfBL streaks ≤ L_eff - t := by
    cases streaks with
    | nil => simp [topOfBL]
    | cons s rs => exact htop s (List.mem_cons_self ..)
  have hsp_le : spanSum streaks ≤ topOfBL streaks := spanSum_le_topOfBL hval
  have hgap_le : gapBelowBL streaks ≤ 8 * M + 37 := by dsimp only [gapBelowBL]; omega
  have hlen_pow : (3 * F) ^ streaks.length ≤ (3 * F) ^ (M + 1) :=
    pow_le_pow_right₀ (by linarith) hlen
  have hLt_le : ((L_eff - t : ℕ) : ℝ) ≤ ((K_eff : ℝ) + 37) * (6 * F) ^ (M + 2) := by
    have hsum_bd : ((L_eff - t : ℕ) : ℝ) ≤ (8 * (M : ℝ) + 37) + (topOfBL streaks : ℝ) := by
      exact_mod_cast (show L_eff - t ≤ (8 * M + 37) + topOfBL streaks by omega)
    have hK_bd : (K_eff : ℝ) + (gapBelowBL streaks : ℝ) ≤ (K_eff : ℝ) + 37 + 8 * (M : ℝ) := by
      have : (gapBelowBL streaks : ℝ) ≤ 8 * (M : ℝ) + 37 := by exact_mod_cast hgap_le
      linarith
    have h1 : (K_eff : ℝ) + (topOfBL streaks : ℝ) ≤
        (3 * F) ^ (M + 1) * ((K_eff : ℝ) + 37 + 8 * (M : ℝ)) :=
      htel.trans (mul_le_mul hlen_pow hK_bd (by positivity) (by positivity))
    have h2 : (8 * (M : ℝ) + 37) ≤ (3 * F) ^ (M + 1) * ((K_eff : ℝ) + 37 + 8 * (M : ℝ)) := by
      have hp1 : (1 : ℝ) ≤ (3 * F) ^ (M + 1) := one_le_pow₀ (by linarith)
      nlinarith [show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]
    have h3 : (K_eff : ℝ) + 37 + 8 * (M : ℝ) ≤ ((K_eff : ℝ) + 37) * (2 : ℝ) ^ (M + 1) := by
      have hM_le : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (M + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := M + 1)).le
      nlinarith [show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]
    have h4 : 2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1) ≤ (6 * F) ^ (M + 2) := by
      have heq : 2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1) = 2 * (6 * F) ^ (M + 1) := by
        rw [mul_assoc, ← mul_pow, show (3 * F) * 2 = 6 * F by ring]
      rw [heq, pow_succ' (6 * F) (M + 1)]
      exact mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 6 * F) (by positivity)
    calc ((L_eff - t : ℕ) : ℝ)
        ≤ (8 * (M : ℝ) + 37) + ((K_eff : ℝ) + (topOfBL streaks : ℝ)) := by
            linarith [show (0 : ℝ) ≤ (K_eff : ℝ) by positivity]
      _ ≤ 2 * (3 * F) ^ (M + 1) * ((K_eff : ℝ) + 37 + 8 * (M : ℝ)) := by linarith
      _ ≤ 2 * (3 * F) ^ (M + 1) * (((K_eff : ℝ) + 37) * (2 : ℝ) ^ (M + 1)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((K_eff : ℝ) + 37) * (2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1)) := by ring
      _ ≤ ((K_eff : ℝ) + 37) * (6 * F) ^ (M + 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hdiv_le : Q ≤ (6 * F) ^ (M + 2) := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hdiv_pos : 0 < Q := div_pos (by exact_mod_cast (by omega : 0 < L_eff - t)) (by positivity)
  have hlog := Real.log_le_log hdiv_pos hdiv_le
  rw [Real.log_pow] at hlog
  have hlog6F : Real.log (6 * F) =
      Real.log (6 * (C_BL : ℝ)) + 2 * Real.log (Real.log (max (16 * Q) 4)) := by
    rw [show 6 * F = (6 * (C_BL : ℝ)) * (Real.log (max (16 * Q) 4)) ^ 2 by dsimp only [F]; ring,
      Real.log_mul (by unfold C_BL; norm_num) (pow_ne_zero 2 (Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))).ne'), Real.log_pow]
    push_cast; ring
  rw [hlog6F] at hlog
  simpa [Nat.cast_add] using hlog

/-! ## 3. Exponential Ratio Bound on `‖ballotNu‖` (`0` Axioms) -/

lemma norm_ballotNu_le_exp_ratio_bound
    {L K : ℕ} {r : ℤ} (_hK1 : 1 ≤ K) (h2K : 2 * K + 42 ≤ L)
    (hL_ge : 64 ≤ L) (hr1 : 1 ≤ r.natAbs) (hr_lt : r.natAbs < 2 ^ K)
    (hQ4 : (4 : ℝ) ≤ ((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) :
    let Q0 : ℝ := ((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)
    ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤
      Real.exp (-(Real.log (1 / lamBal)) *
        (Real.log Q0 / (Real.log (6 * (C_BL : ℝ)) + 2 * Real.log (Real.log (16 * Q0))) - 2)) := by
  dsimp only
  set Q0 : ℝ := ((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)
  obtain ⟨v, r_odd, hr_odd, hfac⟩ := nat_factor_two_pow_odd (by omega : r.natAbs ≠ 0)
  have hv_lt : v < K := by
    by_contra hge; push Not at hge
    have hr_pos : 1 ≤ r_odd := by rcases hr_odd with ⟨k, rfl⟩; omega
    have hge_pow : 2 ^ K ≤ r.natAbs := by
      rw [hfac]; exact (Nat.pow_le_pow_right (by decide) hge).trans (Nat.le_mul_of_pos_right _ hr_pos)
    omega
  let L_eff := L - v; let K_eff := K - v; let t_stop := L_eff - 14
  have hL_eq : L = L_eff + v := by dsimp only [L_eff]; omega
  have hr_odd_lt : r_odd < 2 ^ K_eff := by
    have : 2 ^ v * r_odd < 2 ^ v * 2 ^ K_eff := by
      rw [← pow_add, show v + K_eff = K by dsimp only [K_eff]; omega, ← hfac]; exact hr_lt
    exact Nat.lt_of_mul_lt_mul_left this
  have hstep1 := norm_ballotNu_le_adapt_stop_of_int L L_eff t_stop r hr1 v r_odd hfac hL_eq
  have hstep2 : ballotAdaptU2Stop L L_eff t_stop 0 0 r_odd ≤
      Real.exp (-(Real.log (1 / lamBal)) *
        (Real.log Q0 / (Real.log (6 * (C_BL : ℝ)) + 2 * Real.log (Real.log (16 * Q0))) - 2)) := by
    refine ballotAdaptU2Stop_le_of_depth_bound L L_eff t_stop r_odd K_eff _
      (by dsimp only [t_stop]; omega) (by dsimp only [L_eff]; omega)
      (by dsimp only [t_stop, L_eff, K_eff]; omega) (fun t m ht_lo ht_hi hle hmt => ?_)
      K_eff 0 0 (by omega) (by omega) (by decide) (by omega)
    have hsup := ballotAdaptU2Stop_le_lamBal_pow_minLoud L L_eff t_stop r_odd
      (by dsimp only [t_stop]; omega) (by dsimp only [L_eff]; omega) t m hle
    have hhalf : L_eff ≤ 2 * (L_eff - t) := by dsimp only [L_eff, K_eff] at ht_hi ⊢; omega
    have hmb := unconditional_minLoud_ratio_bound L_eff K_eff r_odd t m
      (by dsimp only [L_eff]; omega) hr_odd hr_odd_lt ht_lo
      (by dsimp only [L_eff, K_eff]; omega) hhalf hle hmt
    set Qt : ℝ := ((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37)
    have hQ_le : Q0 ≤ Qt :=
      div_le_div₀ (by positivity)
        (by exact_mod_cast (by dsimp only [L_eff, K_eff]; omega : L - K - 4 ≤ L_eff - t))
        (by positivity)
        (add_le_add_left (by exact_mod_cast (Nat.sub_le K v) : (K_eff : ℝ) ≤ (K : ℝ)) 37)
    dsimp only at hmb
    have hmax_eq : max (16 * Qt) 4 = 16 * Qt := max_eq_left (by linarith)
    rw [hmax_eq] at hmb
    have hden_pos : 0 < Real.log (6 * (C_BL : ℝ)) + 2 * Real.log (Real.log (16 * Qt)) := by
      have h1 := log_six_C_BL_gt_two
      have h2 : 0 ≤ Real.log (Real.log (16 * Qt)) :=
        Real.log_nonneg (log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (by linarith [hQ4, hQ_le])))
      linarith
    have hm_ge : Real.log Q0 / (Real.log (6 * (C_BL : ℝ)) + 2 * Real.log (Real.log (16 * Q0))) - 2 ≤
        ((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ) := by
      have hmono := minLoud_ratio_fn_mono hQ4 hQ_le
      have hdiv := (div_le_iff₀ hden_pos).mpr hmb
      linarith
    have hlam_eq : lamBal ^ minLoud L_eff t_stop r_odd t m =
        Real.exp (-(Real.log (1 / lamBal)) * ((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ)) := by
      rw [show -(Real.log (1 / lamBal)) = Real.log lamBal by rw [one_div, Real.log_inv, neg_neg],
        Real.exp_mul, Real.exp_log lamBal_pos, Real.rpow_natCast]
    have hlog_lam_pos : 0 < Real.log (1 / lamBal) :=
      Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)
    exact hsup.trans (by rw [hlam_eq]; exact Real.exp_le_exp.mpr (by nlinarith))
  exact hstep1.trans hstep2

end

end CollatzAnalytic.UnconditionalMinLoudRatioBase

/- APAF Bioinformatics | UnconditionalMinLoudRatioBase.lean | Approved | 2026-12-20 -/
