/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.TwoAdicTwoLogTheoremBase
import CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase

/-!
# Unconditional `minLoud` Lower Bound & Subexponential/Quasi-Linear Fourier Decay (`#605` Base)

Zero-axiom quantitative telescoping of Theorem 1 (`C_2log = 94080000`) across all disjoint
`h = 7` quiet streaks on the actual unweighted Collatz strict-ballot tree `C_L`:
1. `unconditional_minLoud_log_bound` (Theorem 2)
2. `unconditional_subexponential_ballot_fourier_decay` (Theorem 3A, `K = ⌊L^{1-ε}⌋`)
3. `unconditional_quasilinear_ballot_fourier_vanishing` (Theorem 3B, `log(L / (K+1)) / log log L → ∞`)
-/

namespace CollatzAnalytic.UnconditionalMinLoudAndSubexpBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdaptiveBallotSupermartingaleBase
open CollatzAnalytic.TruncatedBallotSupermartingaleBase
open CollatzAnalytic.MultiStreakIntervalPeelingAndMinLoudBase
open CollatzAnalytic.TwoAdicTwoLogTheoremBase

/-! ## 1. Elementary Log-Ratio Growth Helpers -/

lemma log_four_gt_one_real : (1 : ℝ) < Real.log 4 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  push_cast; linarith [Real.log_two_gt_d9]

lemma tendsto_log_log_atTop :
    Filter.Tendsto (fun L : ℕ => Real.log (Real.log (L : ℝ))) Filter.atTop Filter.atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma tendsto_log_div_log_log_atTop :
    Filter.Tendsto (fun L : ℕ => Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))
      Filter.atTop Filter.atTop := by
  have hx_top : Filter.Tendsto (fun x : ℝ => x / Real.log x) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_
      (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2)
        (Real.tendsto_sqrt_atTop))
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
      have h1 := Real.log_le_sub_one_of_pos hsq_pos
      have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
        calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [Real.sq_sqrt (by linarith)]
          _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
      linarith
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hlog_pos]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
    nlinarith
  exact hx_top.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

lemma exp_mul_ge_lin_of_big {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∀ᶠ u : ℝ in Filter.atTop, b * (1 + u) ≤ Real.exp (a * u) := by
  have hq : Filter.Tendsto (fun u : ℝ => a * u) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.const_mul_atTop ha
  filter_upwards [Filter.eventually_ge_atTop (max 1 (4 * b / a ^ 2))] with u hu
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu2 : 4 * b / a ^ 2 ≤ u := (le_max_right _ _).trans hu
  have hquad : (a * u) ^ 2 / 2 ≤ Real.exp (a * u) := by
    have h1 := Real.sum_le_exp_of_nonneg (mul_nonneg ha.le (by linarith : 0 ≤ u)) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at h1
    linarith [mul_nonneg ha.le (by linarith : 0 ≤ u)]
  have hlb : b * (1 + u) ≤ (a * u) ^ 2 / 2 := by
    have ha2 : 0 < a ^ 2 := by positivity
    have hmul : 4 * b ≤ a ^ 2 * u := by linarith [(div_le_iff₀ ha2).mp hu2]
    have h1 : 2 * b * u ≤ a ^ 2 * u ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right hmul (by linarith : 0 ≤ u); linarith
    have h2 : b * (1 + u) ≤ 2 * b * u := by nlinarith
    have h3 : (a * u) ^ 2 / 2 = a ^ 2 * u ^ 2 / 2 := by ring
    linarith
  exact hlb.trans hquad

/-! ## 2. Theorem 2: Unconditional `minLoud` `Ω(log L / log log L)` Lower Bound -/

private def topOf : List QuietStreakRec → ℕ
  | [] => 0
  | s :: _ => s.b_top

private def gapBelow (l : List QuietStreakRec) : ℕ :=
  topOf l - spanSum l

private lemma spanSum_le_topOf_of_valid {L_eff C_lo K_eff r : ℕ} {l : List QuietStreakRec}
    (hval : IsValidDisjointStreaks L_eff C_lo K_eff r l) :
    spanSum l ≤ topOf l := by
  rcases hval with ⟨hmem, hpw⟩
  induction l with
  | nil => simp [spanSum, topOf]
  | cons s rest ih =>
      have hs := hmem s (List.mem_cons_self ..)
      have hpw' := List.pairwise_cons.mp hpw
      have hih := ih (fun x hx => hmem x (List.mem_cons_of_mem s hx)) hpw'.2
      have htop_le : topOf rest ≤ s.a_bot := by
        cases rest with
        | nil => simp [topOf]
        | cons s' rs => exact hpw'.1 s' (List.mem_cons_self ..)
      simp only [spanSum, List.map_cons, List.sum_cons, topOf]
      change (s.b_top - s.a_bot) + spanSum rest ≤ s.b_top
      omega

private lemma gapBelow_tail_le {L_eff C_lo K_eff r : ℕ} {s : QuietStreakRec}
    {rest : List QuietStreakRec}
    (hval : IsValidDisjointStreaks L_eff C_lo K_eff r (s :: rest)) :
    gapBelow rest ≤ gapBelow (s :: rest) := by
  have hmem := hval.1 s (List.mem_cons_self ..)
  have hpw := (List.pairwise_cons.mp hval.2).1
  have htop_le : topOf rest ≤ s.a_bot := by
    cases rest with
    | nil => simp [topOf]
    | cons s' rs => exact hpw s' (List.mem_cons_self ..)
  have hsp_le : spanSum rest ≤ topOf rest :=
    spanSum_le_topOf_of_valid ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx),
      (List.pairwise_cons.mp hval.2).2⟩
  dsimp only [gapBelow, topOf]
  simp only [spanSum, List.map_cons, List.sum_cons]
  change topOf rest - spanSum rest ≤ s.b_top - ((s.b_top - s.a_bot) + spanSum rest)
  omega

private lemma a_bot_le_gap_add_top {L_eff C_lo K_eff r : ℕ} {s : QuietStreakRec}
    {rest : List QuietStreakRec}
    (hval : IsValidDisjointStreaks L_eff C_lo K_eff r (s :: rest)) :
    s.a_bot ≤ gapBelow (s :: rest) + topOf rest := by
  have hmem := hval.1 s (List.mem_cons_self ..)
  have hpw := (List.pairwise_cons.mp hval.2).1
  have htop_le : topOf rest ≤ s.a_bot := by
    cases rest with
    | nil => simp [topOf]
    | cons s' rs => exact hpw s' (List.mem_cons_self ..)
  have hsp_le : spanSum rest ≤ topOf rest :=
    spanSum_le_topOf_of_valid ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx),
      (List.pairwise_cons.mp hval.2).2⟩
  dsimp only [gapBelow, topOf]
  simp only [spanSum, List.map_cons, List.sum_cons]
  change s.a_bot ≤ (s.b_top - ((s.b_top - s.a_bot) + spanSum rest)) + topOf rest
  omega

private lemma streak_b_top_le_F_mul {L_eff K_eff r : ℕ}
    (hLeff : 4 ≤ L_eff) (hr_odd : Odd r) (hr_lt : r < 2 ^ K_eff)
    {s : QuietStreakRec}
    (hs_a : 10 ≤ s.a_bot) (hs_b : 14 ≤ s.b_top)
    (hs_m : 1 + s.m_bot ≤ L_eff) (hs_3 : 2 ^ K_eff < 3 ^ (1 + s.m_bot))
    (hs_nz : s.b_val ≠ 0) (hs_abs : |s.b_val| < (2 : ℤ) ^ (s.a_bot - 7))
    (hs_dvd : (2 : ℤ) ^ s.b_top ∣ ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r : ℤ))) :
    (s.b_top : ℝ) ≤ ((C_2log : ℝ) * (Real.log (L_eff : ℝ)) ^ 2) *
      ((K_eff : ℝ) + (s.a_bot : ℝ)) := by
  have hb_odd : Odd s.b_val := by
    have h2dvd : (2 : ℤ) ∣ ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r : ℤ)) :=
      (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ s.b_top)).trans hs_dvd
    have hr_z : Odd (r : ℤ) := by exact_mod_cast hr_odd
    have h3_z : Odd ((3 : ℤ) ^ (1 + s.m_bot)) := Odd.pow (by decide : Odd (3 : ℤ))
    rcases h2dvd with ⟨q, hq⟩
    rcases hr_z with ⟨u, hu⟩
    by_contra hnot
    have hbev : Even s.b_val := Int.not_odd_iff_even.mp hnot
    rcases hbev with ⟨w, hw⟩
    rcases h3_z with ⟨t, ht⟩
    have : 2 * q = 2 * ((2 * t + 1) * w - u) - 1 := by rw [ht, hw, hu] at hq; linarith
    omega
  have hne : (3 : ℤ) ^ (1 + s.m_bot) * s.b_val ≠ (r : ℤ) := by
    intro heq
    have hnat : 3 ^ (1 + s.m_bot) * s.b_val.natAbs = r := by
      have := congrArg Int.natAbs heq
      simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using this
    have hb1 : 1 ≤ s.b_val.natAbs := Int.natAbs_pos.mpr hs_nz
    have hge : 3 ^ (1 + s.m_bot) ≤ r := by rw [← hnat]; exact Nat.le_mul_of_pos_right _ hb1
    omega
  let H := max K_eff s.a_bot
  have hH1 : 1 ≤ H := by dsimp only [H]; omega
  have hb_lt : s.b_val.natAbs < 2 ^ H := by
    have h1 : (s.b_val.natAbs : ℤ) < (2 : ℤ) ^ (s.a_bot - 7) := by
      simpa [Int.natCast_natAbs] using hs_abs
    have h2 : s.b_val.natAbs < 2 ^ (s.a_bot - 7) := by exact_mod_cast h1
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by dsimp only [H]; omega))
  have hr_ltH : r < 2 ^ H :=
    lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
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
  have h2log := unconditional_two_adic_two_log_three_pow_mul_sub_bound (e := 1 + s.m_bot) (H := H)
    hb_odd hr_odd hH1 hb_lt hr_ltH hne
  have hlog_mono : Real.log (max ((1 + s.m_bot : ℕ) : ℝ) 4) ≤ Real.log (L_eff : ℝ) :=
    Real.log_le_log (by positivity) (max_le (by exact_mod_cast hs_m) (by exact_mod_cast hLeff))
  have hlog_nn : 0 ≤ Real.log (max ((1 + s.m_bot : ℕ) : ℝ) 4) :=
    Real.log_nonneg (by linarith [le_max_right ((1 + s.m_bot : ℕ) : ℝ) 4])
  have hH_le : (H : ℝ) ≤ (K_eff : ℝ) + (s.a_bot : ℝ) := by
    exact_mod_cast (show max K_eff s.a_bot ≤ K_eff + s.a_bot by omega)
  have hval_r : (s.b_top : ℝ) ≤
      (padicValNat 2 ((3 : ℤ) ^ (1 + s.m_bot) * s.b_val - (r : ℤ)).natAbs : ℝ) := by
    exact_mod_cast hval_ge
  have hsq_le : (Real.log (max ((1 + s.m_bot : ℕ) : ℝ) 4)) ^ 2 ≤ (Real.log (L_eff : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hlog_mono 2
  calc (s.b_top : ℝ)
      ≤ (C_2log : ℝ) * (H : ℝ) * (Real.log (max ((1 + s.m_bot : ℕ) : ℝ) 4)) ^ 2 :=
        hval_r.trans h2log
    _ ≤ (C_2log : ℝ) * ((K_eff : ℝ) + (s.a_bot : ℝ)) * (Real.log (L_eff : ℝ)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hH_le (by positivity)) hsq_le (sq_nonneg _) (by positivity)
    _ = ((C_2log : ℝ) * (Real.log (L_eff : ℝ)) ^ 2) * ((K_eff : ℝ) + (s.a_bot : ℝ)) := by ring

private lemma telescope_streaks {L_eff K_eff r : ℕ}
    (hLeff : 4 ≤ L_eff) (hr_odd : Odd r) (hr_lt : r < 2 ^ K_eff)
    (l : List QuietStreakRec)
    (hval : IsValidDisjointStreaks L_eff 14 K_eff r l) :
    let F : ℝ := (C_2log : ℝ) * (Real.log (L_eff : ℝ)) ^ 2
    (K_eff : ℝ) + (topOf l : ℝ) ≤ (3 * F) ^ l.length * ((K_eff : ℝ) + (gapBelow l : ℝ)) := by
  dsimp only
  set F : ℝ := (C_2log : ℝ) * (Real.log (L_eff : ℝ)) ^ 2
  have hF_ge1 : (1 : ℝ) ≤ F := by
    have hlogL : (1 : ℝ) ≤ Real.log (L_eff : ℝ) :=
      log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hLeff))
    have hC1 : (1 : ℝ) ≤ (C_2log : ℝ) := by unfold C_2log; norm_num
    dsimp only [F]; nlinarith
  induction l with
  | nil => simp [topOf, gapBelow, spanSum]
  | cons s rest ih =>
      have hval_r : IsValidDisjointStreaks L_eff 14 K_eff r rest :=
        ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx), (List.pairwise_cons.mp hval.2).2⟩
      have hih := ih hval_r
      have hs := hval.1 s (List.mem_cons_self ..)
      have hb_le : (s.b_top : ℝ) ≤ F * ((K_eff : ℝ) + (s.a_bot : ℝ)) :=
        streak_b_top_le_F_mul hLeff hr_odd hr_lt hs.1 hs.2.2.1 hs.2.2.2.2.1
          hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
      have ha_le : (s.a_bot : ℝ) ≤ (gapBelow (s :: rest) : ℝ) + (topOf rest : ℝ) := by
        exact_mod_cast a_bot_le_gap_add_top hval
      have hg_le : (gapBelow rest : ℝ) ≤ (gapBelow (s :: rest) : ℝ) := by
        exact_mod_cast gapBelow_tail_le hval
      have hpow_ge1 : (1 : ℝ) ≤ (3 * F) ^ rest.length := one_le_pow₀ (by linarith)
      have hih' : (K_eff : ℝ) + (topOf rest : ℝ) ≤
          (3 * F) ^ rest.length * ((K_eff : ℝ) + (gapBelow (s :: rest) : ℝ)) :=
        hih.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      change (K_eff : ℝ) + (s.b_top : ℝ) ≤
        (3 * F) ^ (rest.length + 1) * ((K_eff : ℝ) + (gapBelow (s :: rest) : ℝ))
      rw [pow_succ']
      have hg_nn : (0 : ℝ) ≤ (gapBelow (s :: rest) : ℝ) := Nat.cast_nonneg _
      have hK_nn : (0 : ℝ) ≤ (K_eff : ℝ) := Nat.cast_nonneg _
      have ht_nn : (0 : ℝ) ≤ (topOf rest : ℝ) := Nat.cast_nonneg _
      have hp_pos : (0 : ℝ) ≤ (3 * F) ^ rest.length := by positivity
      calc (K_eff : ℝ) + (s.b_top : ℝ)
          ≤ (K_eff : ℝ) + F * ((K_eff : ℝ) + (gapBelow (s :: rest) : ℝ) + (topOf rest : ℝ)) := by
              nlinarith
        _ = (K_eff : ℝ) + F * (gapBelow (s :: rest) : ℝ) + F * ((K_eff : ℝ) + (topOf rest : ℝ)) := by ring
        _ ≤ (2 * F) * ((K_eff : ℝ) + (gapBelow (s :: rest) : ℝ)) +
            F * ((3 * F) ^ rest.length * ((K_eff : ℝ) + (gapBelow (s :: rest) : ℝ))) := by
              nlinarith
        _ ≤ (2 * F * (3 * F) ^ rest.length) * ((K_eff : ℝ) + (gapBelow (s :: rest) : ℝ)) +
            (F * (3 * F) ^ rest.length) * ((K_eff : ℝ) + (gapBelow (s :: rest) : ℝ)) := by
              have : 2 * F ≤ 2 * F * (3 * F) ^ rest.length := le_mul_of_one_le_right (by linarith) hpow_ge1
              nlinarith
        _ = 3 * F * (3 * F) ^ rest.length * ((K_eff : ℝ) + (gapBelow (s :: rest) : ℝ)) := by ring

/-- **Theorem 2 (`0` Axioms):** Effective unconditional `minLoud` lower bound on actual `C_L`. -/
theorem unconditional_minLoud_log_bound
    (L_eff K_eff r t m : ℕ)
    (hLeff : 16 ≤ L_eff) (hr_odd : Odd r) (hr_lt : r < 2 ^ K_eff)
    (hKt : K_eff ≤ t) (ht_lt : t < L_eff) (hle : 2 ^ t ≤ 3 ^ m) (hmt : m ≤ t) :
    Real.log (((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37)) ≤
      (((minLoud L_eff (L_eff - 14) r t m : ℕ) : ℝ) + 2) *
        (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L_eff : ℝ))) := by
  set t_stop := L_eff - 14
  set M := minLoud L_eff t_stop r t m
  have hband : t_stop + 14 ≤ L_eff := by dsimp only [t_stop]; omega
  obtain ⟨streaks, hval, htop, hlen, hcov⟩ :=
    exists_quiet_streak_decomp_with_top_bound L_eff t_stop 14 K_eff r hband le_rfl hr_odd t m hKt hle hmt
  have htel := telescope_streaks (by omega : 4 ≤ L_eff) hr_odd hr_lt streaks hval
  set F : ℝ := (C_2log : ℝ) * (Real.log (L_eff : ℝ)) ^ 2
  have hlogL : (1 : ℝ) < Real.log (L_eff : ℝ) :=
    lt_of_lt_of_le log_four_gt_one_real
      (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L_eff)))
  have hC1 : (1 : ℝ) ≤ (C_2log : ℝ) := by unfold C_2log; norm_num
  have hF_ge1 : (1 : ℝ) ≤ F := by dsimp only [F]; nlinarith
  have htop_le : topOf streaks ≤ L_eff - t := by
    cases streaks with
    | nil => simp [topOf]
    | cons s rs => exact htop s (List.mem_cons_self ..)
  have hsp_le : spanSum streaks ≤ topOf streaks := spanSum_le_topOf_of_valid hval
  have hgap_le : gapBelow streaks ≤ 8 * M + 37 := by
    dsimp only [gapBelow]; omega
  have hlen_pow : (3 * F) ^ streaks.length ≤ (3 * F) ^ (M + 1) :=
    pow_le_pow_right₀ (by linarith) hlen
  have hLt_le : ((L_eff - t : ℕ) : ℝ) ≤ ((K_eff : ℝ) + 37) * (6 * F) ^ (M + 2) := by
    have hsum_bd : ((L_eff - t : ℕ) : ℝ) ≤ (8 * (M : ℝ) + 37) + (topOf streaks : ℝ) := by
      have : L_eff - t ≤ (8 * M + 37) + topOf streaks := by omega
      exact_mod_cast this
    have hK_bd : (K_eff : ℝ) + (gapBelow streaks : ℝ) ≤ (K_eff : ℝ) + 37 + 8 * (M : ℝ) := by
      have : (gapBelow streaks : ℝ) ≤ 8 * (M : ℝ) + 37 := by exact_mod_cast hgap_le
      linarith
    have h1 : (K_eff : ℝ) + (topOf streaks : ℝ) ≤
        (3 * F) ^ (M + 1) * ((K_eff : ℝ) + 37 + 8 * (M : ℝ)) :=
      htel.trans (mul_le_mul hlen_pow hK_bd (by positivity) (by positivity))
    have h2 : (8 * (M : ℝ) + 37) ≤ (3 * F) ^ (M + 1) * ((K_eff : ℝ) + 37 + 8 * (M : ℝ)) := by
      have hp1 : (1 : ℝ) ≤ (3 * F) ^ (M + 1) := one_le_pow₀ (by linarith)
      have hK_nn : (0 : ℝ) ≤ (K_eff : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h3 : (K_eff : ℝ) + 37 + 8 * (M : ℝ) ≤ ((K_eff : ℝ) + 37) * (2 : ℝ) ^ (M + 1) := by
      have hM_le : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (M + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := M + 1)).le
      have hK_nn : (0 : ℝ) ≤ (K_eff : ℝ) := Nat.cast_nonneg _
      nlinarith
    have h4 : 2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1) ≤ (6 * F) ^ (M + 2) := by
      have heq : 2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1) = 2 * (6 * F) ^ (M + 1) := by
        rw [mul_assoc, ← mul_pow, show (3 * F) * 2 = 6 * F by ring]
      rw [heq]; rw [pow_succ' (6 * F) (M + 1)]
      exact mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 6 * F)
        (pow_nonneg (by linarith : 0 ≤ 6 * F) (M + 1))
    calc ((L_eff - t : ℕ) : ℝ)
        ≤ (8 * (M : ℝ) + 37) + ((K_eff : ℝ) + (topOf streaks : ℝ)) := by
            linarith [Nat.cast_nonneg (α := ℝ) K_eff]
      _ ≤ 2 * (3 * F) ^ (M + 1) * ((K_eff : ℝ) + 37 + 8 * (M : ℝ)) := by linarith
      _ ≤ 2 * (3 * F) ^ (M + 1) * (((K_eff : ℝ) + 37) * (2 : ℝ) ^ (M + 1)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((K_eff : ℝ) + 37) * (2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1)) := by ring
      _ ≤ ((K_eff : ℝ) + 37) * (6 * F) ^ (M + 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hdiv_le : ((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37) ≤ (6 * F) ^ (M + 2) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hdiv_pos : (0 : ℝ) < ((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37) :=
    div_pos (by exact_mod_cast (by omega : 0 < L_eff - t)) (by positivity)
  have hlog := Real.log_le_log hdiv_pos hdiv_le
  rw [Real.log_pow] at hlog
  have hlog6F : Real.log (6 * F) = Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L_eff : ℝ)) := by
    rw [show 6 * F = (6 * (C_2log : ℝ)) * (Real.log (L_eff : ℝ)) ^ 2 by dsimp only [F]; ring,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast; ring
  rw [hlog6F] at hlog
  simpa [Nat.cast_add] using hlog

/-! ## 3. Theorem 3: Effective Subexponential & Quasi-Linear Unconditional Fourier Decay -/

private lemma norm_ballotNu_le_exp_of_minLoud_log
    {L K : ℕ} {r : ℤ} (hK1 : 1 ≤ K) (h2K : 2 * K + 42 ≤ L)
    (hL_ge : 64 ≤ L) (hr1 : 1 ≤ r.natAbs) (hr_lt : r.natAbs < 2 ^ K) :
    ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤
      Real.exp (-(Real.log (1 / lamBal)) *
        (Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L : ℝ))) - 2)) := by
  obtain ⟨v, r_odd, hr_odd, hfac⟩ := nat_factor_two_pow_odd (by omega : r.natAbs ≠ 0)
  have hv_lt : v < K := by
    by_contra hge; push Not at hge
    have hr_pos : 1 ≤ r_odd := by rcases hr_odd with ⟨k, rfl⟩; omega
    have hge_pow : 2 ^ K ≤ r.natAbs := by
      rw [hfac]; exact (Nat.pow_le_pow_right (by decide) hge).trans (Nat.le_mul_of_pos_right _ hr_pos)
    omega
  let L_eff := L - v
  let K_eff := K - v
  let t_stop := L_eff - 14
  have hL_eq : L = L_eff + v := by dsimp only [L_eff]; omega
  have hr_odd_lt : r_odd < 2 ^ K_eff := by
    have : 2 ^ v * r_odd < 2 ^ v * 2 ^ K_eff := by
      rw [← pow_add, show v + K_eff = K by dsimp only [K_eff]; omega, ← hfac]
      exact hr_lt
    exact Nat.lt_of_mul_lt_mul_left this
  have hstep1 := norm_ballotNu_le_adapt_stop_of_int L L_eff t_stop r hr1 v r_odd hfac hL_eq
  have hlogD_pos : 0 < Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L : ℝ)) := by
    have hC1 : (1 : ℝ) < 6 * (C_2log : ℝ) := by unfold C_2log; norm_num
    have hlogL : (1 : ℝ) < Real.log (L : ℝ) :=
      lt_of_lt_of_le log_four_gt_one_real
        (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 4 ≤ L)))
    linarith [Real.log_pos hC1, Real.log_pos hlogL]
  have hstep2 : ballotAdaptU2Stop L L_eff t_stop 0 0 r_odd ≤
      Real.exp (-(Real.log (1 / lamBal)) *
        (Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L : ℝ))) - 2)) := by
    refine ballotAdaptU2Stop_le_of_depth_bound L L_eff t_stop r_odd K_eff _
      (by dsimp only [t_stop]; omega) (by dsimp only [L_eff]; omega)
      (by dsimp only [t_stop, L_eff, K_eff]; omega) (fun t m ht_lo ht_hi hle hmt => ?_)
      K_eff 0 0 (by omega) (by omega) (by decide) (by omega)
    have hsup := ballotAdaptU2Stop_le_lamBal_pow_minLoud L L_eff t_stop r_odd
      (by dsimp only [t_stop]; omega) (by dsimp only [L_eff]; omega) t m hle
    have hmb := unconditional_minLoud_log_bound L_eff K_eff r_odd t m
      (by dsimp only [L_eff]; omega) hr_odd hr_odd_lt ht_lo
      (by dsimp only [L_eff, K_eff]; omega) hle hmt
    have hD_mono : Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L_eff : ℝ)) ≤
        Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L : ℝ)) := by
      have hlogLeff : (1 : ℝ) < Real.log (L_eff : ℝ) :=
        lt_of_lt_of_le log_four_gt_one_real
          (Real.log_le_log (by norm_num) (by exact_mod_cast (by dsimp only [L_eff]; omega : 4 ≤ L_eff)))
      have hll : Real.log (Real.log (L_eff : ℝ)) ≤ Real.log (Real.log (L : ℝ)) :=
        Real.log_le_log (by linarith)
          (Real.log_le_log (by exact_mod_cast (by dsimp only [L_eff]; omega : 0 < L_eff))
            (by exact_mod_cast (by dsimp only [L_eff]; omega : L_eff ≤ L)))
      linarith
    have hratio_mono : ((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37) ≤
        ((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37) :=
      div_le_div₀ (by positivity)
        (by exact_mod_cast (by dsimp only [L_eff, K_eff]; omega : L - K - 4 ≤ L_eff - t))
        (by positivity)
        (add_le_add_left (show (K_eff : ℝ) ≤ (K : ℝ) by exact_mod_cast (Nat.sub_le K v)) 37)
    have hlog_mono : Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) ≤
        Real.log (((L_eff - t : ℕ) : ℝ) / ((K_eff : ℝ) + 37)) :=
      Real.log_le_log (div_pos (by exact_mod_cast (by omega : 0 < L - K - 4)) (by positivity)) hratio_mono
    have hm_ge : Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
        (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L : ℝ))) - 2 ≤
        ((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ) := by
      have h1 : Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) ≤
          (((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ) + 2) *
            (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L : ℝ))) :=
        (hlog_mono.trans hmb).trans (mul_le_mul_of_nonneg_left hD_mono (by positivity))
      linarith [(div_le_iff₀ hlogD_pos).mpr h1]
    have hlam_eq : lamBal ^ minLoud L_eff t_stop r_odd t m =
        Real.exp (-(Real.log (1 / lamBal)) * ((minLoud L_eff t_stop r_odd t m : ℕ) : ℝ)) := by
      have hlog_inv : -(Real.log (1 / lamBal)) = Real.log lamBal := by
        rw [one_div, Real.log_inv, neg_neg]
      rw [hlog_inv, Real.exp_mul, Real.exp_log lamBal_pos, Real.rpow_natCast]
    have hlog_lam_pos : 0 < Real.log (1 / lamBal) :=
      Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)
    refine hsup.trans (by rw [hlam_eq]; exact Real.exp_le_exp.mpr (by nlinarith))
  exact hstep1.trans hstep2

/-- **Theorem 3A (Effective Subexponential Decay, `0` Axioms):** -/
theorem unconditional_subexponential_ballot_fourier_decay {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (c_ε : ℝ) (L₀ : ℕ), 0 < c_ε ∧
      ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ, 1 ≤ r.natAbs →
        r.natAbs < 2 ^ Nat.floor ((L : ℝ) ^ (1 - ε)) →
        ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤
          Real.exp (-c_ε * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
  have hlog_lam_pos : 0 < Real.log (1 / lamBal) :=
    Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)
  let c_ε : ℝ := Real.log (1 / lamBal) * (ε / 8)
  have hc_pos : 0 < c_ε := by dsimp only [c_ε]; positivity
  have hev : ∀ᶠ L : ℕ in Filter.atTop,
      64 ≤ L ∧ (L : ℝ) ^ ε ≥ 10000 ∧
      Real.log (6 * (C_2log : ℝ)) + 2 ≤ Real.log (Real.log (L : ℝ)) ∧
      48 / ε ≤ Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 64,
      ((tendsto_rpow_atTop hε0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 10000,
      tendsto_log_log_atTop.eventually_ge_atTop (Real.log (6 * (C_2log : ℝ)) + 2),
      tendsto_log_div_log_log_atTop.eventually_ge_atTop (48 / ε)] with L h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨c_ε, L₀, hc_pos, fun L hL r hr1 hr_lt => ?_⟩
  obtain ⟨hL64, hpow_big, hll, hrat⟩ := hL₀ L hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by positivity
  let K : ℕ := Nat.floor ((L : ℝ) ^ (1 - ε))
  have hK1 : 1 ≤ K :=
    Nat.floor_pos.mpr (Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ L)) (by linarith))
  have hK_le : (K : ℝ) ≤ (L : ℝ) ^ (1 - ε) := Nat.floor_le (by positivity)
  have hL_split : (L : ℝ) = (L : ℝ) ^ (1 - ε) * (L : ℝ) ^ ε := by
    rw [← Real.rpow_add hL_pos]; norm_num
  have hK_small : 40 * (K : ℝ) ≤ (L : ℝ) / 2 := by
    have : 80 * (L : ℝ) ^ (1 - ε) ≤ (L : ℝ) := by
      calc 80 * (L : ℝ) ^ (1 - ε) = (L : ℝ) ^ (1 - ε) * 80 := by ring
        _ ≤ (L : ℝ) ^ (1 - ε) * (L : ℝ) ^ ε :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hL_pos.le _)
        _ = (L : ℝ) := hL_split.symm
    linarith
  have h2K : 2 * K + 42 ≤ L := by
    have : (2 * K + 42 : ℝ) ≤ (L : ℝ) := by
      have hK_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      have hL_big : (80 : ℝ) ≤ (L : ℝ) := by
        have h1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 - ε) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ L)) (by linarith)
        rw [hL_split]; nlinarith
      linarith
    exact_mod_cast this
  have hbase := norm_ballotNu_le_exp_of_minLoud_log (L := L) (K := K) (r := r) hK1 h2K hL64 hr1 hr_lt
  have hratio_ge : (L : ℝ) ^ ε / 100 ≤ ((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37) := by
    have hnum : (L : ℝ) / 2 ≤ ((L - K - 4 : ℕ) : ℝ) := by
      have hsub : ((L - K - 4 : ℕ) : ℝ) = (L : ℝ) - (K : ℝ) - 4 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      have hK_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      linarith
    have hden : (K : ℝ) + 37 ≤ 50 * (L : ℝ) ^ (1 - ε) := by
      have h1 : (1 : ℝ) ≤ (L : ℝ) ^ (1 - ε) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ L)) (by linarith)
      linarith
    calc (L : ℝ) ^ ε / 100
        = ((L : ℝ) / 2) / (50 * (L : ℝ) ^ (1 - ε)) := by
            have hp : (L : ℝ) ^ (1 - ε) ≠ 0 := by positivity
            calc (L : ℝ) ^ ε / 100
                = ((L : ℝ) ^ (1 - ε) * (L : ℝ) ^ ε / 2) / (50 * (L : ℝ) ^ (1 - ε)) := by
                    field_simp [hp]; ring
              _ = ((L : ℝ) / 2) / (50 * (L : ℝ) ^ (1 - ε)) := by rw [← hL_split]
      _ ≤ ((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
  have hlog_num : (ε / 2) * Real.log (L : ℝ) ≤ Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (L : ℝ) ^ ε / 100) hratio_ge
    rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hL_pos] at h1
    have h100_sq : (100 : ℝ) ^ 2 ≤ (L : ℝ) ^ ε := by linarith
    have hl_sq := Real.log_le_log (by norm_num : (0 : ℝ) < (100 : ℝ) ^ 2) h100_sq
    rw [Real.log_pow, Real.log_rpow hL_pos] at hl_sq
    push_cast at hl_sq; linarith
  have hlogC_pos : 0 < Real.log (6 * (C_2log : ℝ)) := Real.log_pos (by unfold C_2log; norm_num)
  have hll_pos : 0 < Real.log (Real.log (L : ℝ)) := by linarith
  have hlogD_le : Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L : ℝ)) ≤
      3 * Real.log (Real.log (L : ℝ)) := by linarith
  have hlogD_pos : 0 < Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L : ℝ)) := by linarith
  have hexp_ge : (ε / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) ≤
      Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
        (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L : ℝ))) - 2 := by
    have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
    have hq : ((ε / 2) * Real.log (L : ℝ)) / (3 * Real.log (Real.log (L : ℝ))) ≤
        Real.log (((L - K - 4 : ℕ) : ℝ) / ((K : ℝ) + 37)) /
          (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L : ℝ))) :=
      div_le_div₀ ((mul_nonneg (by positivity) hlogL_pos.le).trans hlog_num) hlog_num hlogD_pos hlogD_le
    have h2 : (2 : ℝ) ≤ (ε / 24) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by
      calc (2 : ℝ) = (ε / 24) * (48 / ε) := by field_simp [hε0.ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hrat (by positivity)
    have hsum : (ε / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) +
        (ε / 24) * (Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) =
        ((ε / 2) * Real.log (L : ℝ)) / (3 * Real.log (Real.log (L : ℝ))) := by ring
    linarith
  refine hbase.trans (Real.exp_le_exp.mpr ?_)
  dsimp only [c_ε]
  have hrw : -(Real.log (1 / lamBal) * (ε / 8)) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)) =
      -Real.log (1 / lamBal) * ((ε / 8) * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ))) := by ring
  rw [hrw]; nlinarith

/-- **Theorem 3B (Uniform `o(1)` on Quasi-Linear Bandwidth `L / (log L)^{ω(1)}`, `0` Axioms):** -/
theorem unconditional_quasilinear_ballot_fourier_vanishing (K : ℕ → ℕ)
    (hK1 : ∀ L, 1 ≤ K L)
    (hK_half : ∀ᶠ L in Filter.atTop, 2 * K L ≤ L)
    (hK_super : Filter.Tendsto
      (fun L : ℕ => Real.log ((L : ℝ) / ((K L : ℝ) + 1)) / Real.log (Real.log (L : ℝ)))
      Filter.atTop Filter.atTop) :
    ∀ η : ℝ, 0 < η → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ r : ℤ,
      1 ≤ r.natAbs → r.natAbs < 2 ^ (K L) →
      ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ < η := by
  intro η hη
  have hlog_lam_pos : 0 < Real.log (1 / lamBal) :=
    Real.log_pos (one_lt_one_div lamBal_pos lamBal_lt_one)
  let M_req : ℝ := max 0 (Real.log (1 / η) / Real.log (1 / lamBal)) + 4
  have hM_nn : 0 ≤ M_req := by dsimp only [M_req]; positivity
  have hev : ∀ᶠ L : ℕ in Filter.atTop,
      200 ≤ L ∧ 2 * K L ≤ L ∧
      Real.log (6 * (C_2log : ℝ)) + 2 ≤ Real.log (Real.log (L : ℝ)) ∧
      3 * M_req + 100 ≤ Real.log ((L : ℝ) / ((K L : ℝ) + 1)) / Real.log (Real.log (L : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 200, hK_half,
      tendsto_log_log_atTop.eventually_ge_atTop (Real.log (6 * (C_2log : ℝ)) + 2),
      hK_super.eventually_ge_atTop (3 * M_req + 100)] with L h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨L₀, fun L hL r hr1 hr_lt => ?_⟩
  obtain ⟨hL200, _h2K, hll, hsup⟩ := hL₀ L hL
  have hlogC_ge1 : (1 : ℝ) ≤ Real.log (6 * (C_2log : ℝ)) := by
    have hC : (4 : ℝ) ≤ 6 * (C_2log : ℝ) := by unfold C_2log; norm_num
    exact log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) hC)
  have hll_pos : 0 < Real.log (Real.log (L : ℝ)) := by linarith
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log (L : ℝ)) := by linarith
  have hlogD_le : Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L : ℝ)) ≤
      3 * Real.log (Real.log (L : ℝ)) := by linarith
  have hlogD_pos : 0 < Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L : ℝ)) := by linarith
  have hK_ratio_big : (L : ℝ) / ((K L : ℝ) + 1) ≥ 200 := by
    have hlog_ge : 100 ≤ Real.log ((L : ℝ) / ((K L : ℝ) + 1)) := by
      have := (le_div_iff₀ hll_pos).mp (by linarith : 100 ≤ Real.log ((L : ℝ) / ((K L : ℝ) + 1)) / Real.log (Real.log (L : ℝ)))
      nlinarith
    have h200 : Real.log (200 : ℝ) ≤ 100 := by
      have h1 : (200 : ℝ) ≤ (2 : ℝ) ^ (8 : ℕ) := by norm_num
      have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 200) h1
      rw [Real.log_pow] at hl; push_cast at hl
      linarith [Real.log_two_lt_d9]
    have he := Real.exp_le_exp.mpr (h200.trans hlog_ge)
    rwa [Real.exp_log (by norm_num), Real.exp_log (by positivity)] at he
  have h2K42 : 2 * K L + 42 ≤ L := by
    have h1 : 200 * ((K L : ℝ) + 1) ≤ (L : ℝ) := (le_div_iff₀ (by positivity)).mp hK_ratio_big
    have : (2 * K L + 42 : ℝ) ≤ (L : ℝ) := by linarith
    exact_mod_cast this
  have hbase := norm_ballotNu_le_exp_of_minLoud_log (hK1 L) h2K42 (by omega) hr1 hr_lt
  have hrat_lo : ((L : ℝ) / ((K L : ℝ) + 1)) / 80 ≤ ((L - K L - 4 : ℕ) : ℝ) / ((K L : ℝ) + 37) := by
    have hsub : ((L - K L - 4 : ℕ) : ℝ) = (L : ℝ) - (K L : ℝ) - 4 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have h1 : 200 * ((K L : ℝ) + 1) ≤ (L : ℝ) := (le_div_iff₀ (by positivity)).mp hK_ratio_big
    have hnum : (L : ℝ) / 2 ≤ ((L - K L - 4 : ℕ) : ℝ) := by linarith
    have hden : (K L : ℝ) + 37 ≤ 40 * ((K L : ℝ) + 1) := by
      have hK1_r : (1 : ℝ) ≤ (K L : ℝ) := by exact_mod_cast hK1 L
      linarith
    calc ((L : ℝ) / ((K L : ℝ) + 1)) / 80
        = ((L : ℝ) / 2) / (40 * ((K L : ℝ) + 1)) := by
            have hk : ((K L : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hk]; ring
      _ ≤ ((L - K L - 4 : ℕ) : ℝ) / ((K L : ℝ) + 37) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
  have hlog80 : Real.log ((L : ℝ) / ((K L : ℝ) + 1)) - Real.log 80 ≤
      Real.log (((L - K L - 4 : ℕ) : ℝ) / ((K L : ℝ) + 37)) := by
    have h1 := Real.log_le_log (by positivity) hrat_lo
    rwa [Real.log_div (by positivity) (by norm_num)] at h1
  have h80_ll : Real.log 80 ≤ 80 * Real.log (Real.log (L : ℝ)) := by
    have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 80) (by norm_num : (80 : ℝ) ≤ (2 : ℝ) ^ (7 : ℕ))
    rw [Real.log_pow] at hl; push_cast at hl
    linarith [Real.log_two_lt_d9]
  have hquot_ge : M_req ≤
      Real.log (((L - K L - 4 : ℕ) : ℝ) / ((K L : ℝ) + 37)) /
        (Real.log (6 * (C_2log : ℝ)) + 2 * Real.log (Real.log (L : ℝ))) - 2 := by
    have hnum_ge : (3 * (M_req + 2)) * Real.log (Real.log (L : ℝ)) ≤
        Real.log (((L - K L - 4 : ℕ) : ℝ) / ((K L : ℝ) + 37)) := by
      have := (le_div_iff₀ hll_pos).mp hsup
      linarith
    have hq := div_le_div₀
      ((mul_nonneg (by linarith [hM_nn] : 0 ≤ 3 * (M_req + 2)) hll_pos.le).trans hnum_ge)
      hnum_ge hlogD_pos hlogD_le
    have hsimp : (3 * (M_req + 2)) * Real.log (Real.log (L : ℝ)) / (3 * Real.log (Real.log (L : ℝ))) =
        M_req + 2 := by field_simp [hll_pos.ne']
    linarith
  have hexp_lt : Real.exp (-Real.log (1 / lamBal) * M_req) < η := by
    have h1 : Real.log (1 / η) < Real.log (1 / lamBal) * M_req := by
      dsimp only [M_req]
      have hm := (div_le_iff₀ hlog_lam_pos).mp (le_max_right 0 (Real.log (1 / η) / Real.log (1 / lamBal)))
      nlinarith
    have h2 : -Real.log (1 / lamBal) * M_req < Real.log η := by
      rw [one_div, Real.log_inv] at h1; linarith
    calc Real.exp (-Real.log (1 / lamBal) * M_req) < Real.exp (Real.log η) :=
          Real.exp_lt_exp.mpr h2
      _ = η := Real.exp_log hη
  exact (hbase.trans (Real.exp_le_exp.mpr (by nlinarith))).trans_lt hexp_lt

end

end CollatzAnalytic.UnconditionalMinLoudAndSubexpBase

/- APAF Bioinformatics | UnconditionalMinLoudAndSubexpBase.lean | Approved | 2026-12-20 -/
