/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase
import CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase
import CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase
import CollatzAnalytic.ThreeAdicBallotSupermartingaleAndStreaksBase
import CollatzAnalytic.UnconditionalMinLoudAndSubexpBase

/-!
# Unconditional Ratio-Dependent `minLoud3` Bound on Actual `C_L` (`#607` Base 4A, `0` Axioms)

Telescopes `3`-adic Bugeaud-Laurent (`C_BL3 = 345,600`) across `#607`'s disjoint `h₃ = 5`
quiet streaks on the actual unweighted Collatz strict-ballot tree `C_L`:
- Constants `deltaBL3 = exp(-exp 19)`, `cRatioBL3 = log(1 / lamBal3) / 8`.
- **Theorem 3 (`unconditional_minLoud3_ratio_bound`):** ratio-dependent `minLoud3` lower bound.
- **Master Bridge (`norm_ballotNu_smooth_ray_le_exp`):** turns `3`-adic depth `D_3` into an
  explicit `exp(-(2 * cRatioBL3) * log Q / log log Q)` upper bound on `‖ballotNu 0 0 L r‖`
  for every `{2, 3}`-smooth composite ray `r = ± 2^u * a * 3^v`.
-/

namespace CollatzAnalytic.UnconditionalMinLoud3RatioBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase
open CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase
open CollatzAnalytic.ThreeAdicBallotTransferAndForcingBase
open CollatzAnalytic.ThreeAdicBallotSupermartingaleAndStreaksBase
open CollatzAnalytic.UnconditionalMinLoudAndSubexpBase

/-! ## 1. Explicit Constants, Negation Symmetry, & Elementary Log Bounds -/

/-- Explicit unconditional `3`-adic linear-cofactor threshold `deltaBL3 = exp(-exp 19)`. -/
noncomputable def deltaBL3 : ℝ := Real.exp (-Real.exp 19)

/-- Explicit positive decay constant in `exp(-cRatioBL3 * log Q / log log Q)`. -/
noncomputable def cRatioBL3 : ℝ := Real.log (1 / lamBal3) / 8

lemma deltaBL3_pos : 0 < deltaBL3 := Real.exp_pos _

lemma cRatioBL3_pos : 0 < cRatioBL3 := by
  unfold cRatioBL3
  exact div_pos (Real.log_pos (one_lt_one_div lamBal3_pos lamBal3_lt_one)) (by norm_num)

lemma log_six_C_BL3_lt_twenty_two : Real.log (6 * (C_BL3 : ℝ)) < 15 := by
  have h1 : (6 * (C_BL3 : ℝ)) ≤ (2 : ℝ) ^ (21 : ℕ) := by unfold C_BL3; norm_num
  have hlog := Real.log_le_log (by unfold C_BL3; norm_num) h1
  rw [Real.log_pow] at hlog; push_cast at hlog
  linarith [Real.log_two_lt_d9]

lemma log_six_C_BL3_gt_two : (2 : ℝ) < Real.log (6 * (C_BL3 : ℝ)) := by
  have h1 : (4 : ℝ) ^ (2 : ℕ) ≤ 6 * (C_BL3 : ℝ) := by unfold C_BL3; norm_num
  have hlog := Real.log_le_log (by norm_num) h1
  rw [Real.log_pow] at hlog; push_cast at hlog
  linarith [log_four_gt_one_real]

lemma log_three_bounds_hr : (1.09 : ℝ) < Real.log 3 ∧ Real.log 3 < (1.11 : ℝ) := by
  constructor
  · have h1 := Real.log_lt_log (by positivity) (by norm_num : (2 : ℝ) ^ (19 : ℕ) < (3 : ℝ) ^ (12 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_gt_d9]
  · have h1 := Real.log_lt_log (by positivity) (by norm_num : (3 : ℝ) ^ (10 : ℕ) < (2 : ℝ) ^ (16 : ℕ))
    rw [Real.log_pow, Real.log_pow] at h1; push_cast at h1; linarith [Real.log_two_lt_d9]

lemma eReal_neg_eq_conj (x : ℝ) : eReal (-x) = starRingEnd ℂ (eReal x) := by
  unfold eReal
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]

/-- Exact complex-conjugation symmetry `‖ballotNu3Raw L (-r)‖ = ‖ballotNu3Raw L r‖`. -/
lemma norm_ballotNu3Raw_neg (L : ℕ) (r : ℤ) :
    ‖ballotNu3Raw L (-r)‖ = ‖ballotNu3Raw L r‖ := by
  unfold ballotNu3Raw
  have hnum : ∑ w ∈ ballotFinset 0 0 L,
        eReal (((-r : ℤ) : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w) =
      starRingEnd ℂ (∑ w ∈ ballotFinset 0 0 L,
        eReal ((r : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [show ((-r : ℤ) : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w =
      -((r : ℝ) * (z3Output L w : ℝ) / (3 : ℝ) ^ finOnes L w) by push_cast; ring]
    exact eReal_neg_eq_conj _
  rw [hnum, norm_div, norm_div, RCLike.norm_conj]

/-! ## 2. Theorem 3: Ratio-Dependent `minLoud3` Lower Bound (`0` Axioms) -/

def topOfBL3 : List QuietStreak3Rec → ℕ
  | [] => 0
  | s :: _ => s.k_bot

def gapBelowBL3 (l : List QuietStreak3Rec) : ℕ :=
  topOfBL3 l - spanSumK3 l

lemma spanSumK3_le_topOfBL3 {t_stop a : ℕ} {l : List QuietStreak3Rec}
    (hval : IsValidDisjointStreaks3 t_stop a l) :
    spanSumK3 l ≤ topOfBL3 l := by
  rcases hval with ⟨hmem, hpw⟩
  induction l with
  | nil => simp [spanSumK3, topOfBL3]
  | cons s rest ih =>
      have hs := hmem s (List.mem_cons_self ..)
      have hpw' := List.pairwise_cons.mp hpw
      have hih := ih (fun x hx => hmem x (List.mem_cons_of_mem s hx)) hpw'.2
      have htop_le : topOfBL3 rest ≤ s.k_top := by
        cases rest with
        | nil => simp [topOfBL3]
        | cons s' rs => exact hpw'.1 s' (List.mem_cons_self ..)
      simp only [spanSumK3, List.map_cons, List.sum_cons, topOfBL3]
      change (s.k_bot - s.k_top) + spanSumK3 rest ≤ s.k_bot
      omega

lemma gapBelowBL3_tail_le {t_stop a : ℕ} {s : QuietStreak3Rec}
    {rest : List QuietStreak3Rec}
    (hval : IsValidDisjointStreaks3 t_stop a (s :: rest)) :
    gapBelowBL3 rest ≤ gapBelowBL3 (s :: rest) := by
  have hmem := hval.1 s (List.mem_cons_self ..)
  have hpw := (List.pairwise_cons.mp hval.2).1
  have htop_le : topOfBL3 rest ≤ s.k_top := by
    cases rest with
    | nil => simp [topOfBL3]
    | cons s' rs => exact hpw s' (List.mem_cons_self ..)
  have hsp_le : spanSumK3 rest ≤ topOfBL3 rest :=
    spanSumK3_le_topOfBL3 ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx),
      (List.pairwise_cons.mp hval.2).2⟩
  dsimp only [gapBelowBL3, topOfBL3]
  simp only [spanSumK3, List.map_cons, List.sum_cons]
  change topOfBL3 rest - spanSumK3 rest ≤ s.k_bot - ((s.k_bot - s.k_top) + spanSumK3 rest)
  omega

lemma k_top_le_gap_add_top_BL3 {t_stop a : ℕ} {s : QuietStreak3Rec}
    {rest : List QuietStreak3Rec}
    (hval : IsValidDisjointStreaks3 t_stop a (s :: rest)) :
    s.k_top ≤ gapBelowBL3 (s :: rest) + topOfBL3 rest := by
  have hmem := hval.1 s (List.mem_cons_self ..)
  have hpw := (List.pairwise_cons.mp hval.2).1
  have htop_le : topOfBL3 rest ≤ s.k_top := by
    cases rest with
    | nil => simp [topOfBL3]
    | cons s' rs => exact hpw s' (List.mem_cons_self ..)
  have hsp_le : spanSumK3 rest ≤ topOfBL3 rest :=
    spanSumK3_le_topOfBL3 ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx),
      (List.pairwise_cons.mp hval.2).2⟩
  dsimp only [gapBelowBL3, topOfBL3]
  simp only [spanSumK3, List.map_cons, List.sum_cons]
  change s.k_top ≤ (s.k_bot - ((s.k_bot - s.k_top) + spanSumK3 rest)) + topOfBL3 rest
  omega

lemma streak3_k_bot_le_F_ratio {t_stop a K_a D_3 : ℕ} {M_ratio : ℝ}
    (ha_odd : Odd a) (ha3 : ¬ (3 ∣ a)) (ha_lt : a < 3 ^ K_a)
    (hMR_pos : 1 ≤ M_ratio) (htD : (t_stop : ℝ) ≤ M_ratio * (D_3 : ℝ))
    {s : QuietStreak3Rec}
    (hs_k6 : 6 ≤ s.k_top) (_hs_kb : s.k_top ≤ s.k_bot)
    (hs_eb : 1 ≤ s.e_bot) (hs_et : s.e_bot ≤ s.e_top) (hs_et_le : s.e_top ≤ t_stop)
    (_hs_bv0 : s.b_val ≠ 0) (hs_bv3 : ¬ ((3 : ℤ) ∣ s.b_val))
    (hs_abs : |s.b_val| < (3 : ℤ) ^ (s.k_top - 5))
    (hs_dvd : (3 : ℤ) ^ s.k_bot ∣ ((2 : ℤ) ^ s.e_top * s.b_val - (a : ℤ))) :
    let Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 37)
    (s.k_bot : ℝ) ≤ ((C_BL3 : ℝ) * (Real.log (max (8 * M_ratio * Q) 4)) ^ 2) *
      ((K_a : ℝ) + (s.k_top : ℝ)) := by
  dsimp only
  set Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 37)
  have hne : (2 : ℤ) ^ s.e_top * s.b_val ≠ (a : ℤ) := by
    intro heq
    have h2dvd : (2 : ℤ) ∣ (a : ℤ) := by
      rw [← heq]
      exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    have h2n : 2 ∣ a := Int.natCast_dvd_natCast.mp h2dvd
    rcases ha_odd with ⟨t, rfl⟩; omega
  let H := max K_a s.k_top
  have hH1 : 1 ≤ H := by dsimp only [H]; omega
  have h8H : K_a + 37 ≤ 8 * H := by dsimp only [H]; omega
  have hb_lt : s.b_val.natAbs < 3 ^ H := by
    have h1 : (s.b_val.natAbs : ℤ) < (3 : ℤ) ^ (s.k_top - 5) := by
      simpa [Int.natCast_natAbs] using hs_abs
    exact lt_of_lt_of_le (by exact_mod_cast h1)
      (Nat.pow_le_pow_right (by decide) (by dsimp only [H]; omega))
  have ha_ltH : a < 3 ^ H := lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hval_ge : s.k_bot ≤ padicValNat 3 ((2 : ℤ) ^ s.e_top * s.b_val - (a : ℤ)).natAbs := by
    have hd_nat : 3 ^ s.k_bot ∣ ((2 : ℤ) ^ s.e_top * s.b_val - (a : ℤ)).natAbs :=
      Int.natCast_dvd_natCast.mp (by simpa [Int.dvd_natAbs] using hs_dvd)
    have hne_abs : ((2 : ℤ) ^ s.e_top * s.b_val - (a : ℤ)).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
    rw [Nat.padicValNat_def]
    have hfac := (Nat.factorization_le_iff_dvd (by positivity) hne_abs).mpr hd_nat 3
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.Prime.factorization_self Nat.prime_three, mul_one] at hfac
    simpa [Nat.factorization_def _ Nat.prime_three] using hfac
  have hbl := unconditional_bugeaud_laurent_three_adic_ratio_bound (e := s.e_top) (H := H)
    (b := s.b_val) (a := (a : ℤ)) hs_bv3 (fun h => ha3 (Int.natCast_dvd_natCast.mp h))
    hH1 hb_lt (by simpa using ha_ltH) hne
  have heH_le : (s.e_top : ℝ) / (H : ℝ) ≤ 8 * M_ratio * Q := by
    have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
    have hK_pos : (0 : ℝ) < (K_a : ℝ) + 37 := by positivity
    have h1 : (s.e_top : ℝ) ≤ M_ratio * (D_3 : ℝ) :=
      (by exact_mod_cast hs_et_le : (s.e_top : ℝ) ≤ (t_stop : ℝ)).trans htD
    have h8H_r : (K_a : ℝ) + 37 ≤ 8 * (H : ℝ) := by exact_mod_cast h8H
    have hdiv : (s.e_top : ℝ) / (H : ℝ) ≤ (M_ratio * (D_3 : ℝ)) / (H : ℝ) :=
      div_le_div_of_nonneg_right h1 hH_pos.le
    have hdiv2 : (M_ratio * (D_3 : ℝ)) / (H : ℝ) ≤ 8 * M_ratio * Q := by
      dsimp only [Q]
      rw [show 8 * M_ratio * ((D_3 : ℝ) / ((K_a : ℝ) + 37)) =
        (8 * M_ratio * (D_3 : ℝ)) / ((K_a : ℝ) + 37) by ring, div_le_div_iff₀ hH_pos hK_pos]
      have hnn : 0 ≤ M_ratio * (D_3 : ℝ) := by positivity
      nlinarith only [h8H_r, hnn]
    exact hdiv.trans hdiv2
  have hlog_mono : Real.log (max ((s.e_top : ℝ) / (H : ℝ)) 4) ≤ Real.log (max (8 * M_ratio * Q) 4) :=
    Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) (max_le_max_right 4 heH_le)
  have hlog_nn : 0 ≤ Real.log (max ((s.e_top : ℝ) / (H : ℝ)) 4) :=
    Real.log_nonneg (by linarith [le_max_right ((s.e_top : ℝ) / (H : ℝ)) 4])
  have hH_le : (H : ℝ) ≤ (K_a : ℝ) + (s.k_top : ℝ) := by
    exact_mod_cast (show max K_a s.k_top ≤ K_a + s.k_top by omega)
  have hval_r : (s.k_bot : ℝ) ≤ (padicValNat 3 ((2 : ℤ) ^ s.e_top * s.b_val - (a : ℤ)).natAbs : ℝ) := by
    exact_mod_cast hval_ge
  calc (s.k_bot : ℝ)
      ≤ (C_BL3 : ℝ) * (H : ℝ) * (Real.log (max ((s.e_top : ℝ) / (H : ℝ)) 4)) ^ 2 := hval_r.trans hbl
    _ ≤ (C_BL3 : ℝ) * ((K_a : ℝ) + (s.k_top : ℝ)) * (Real.log (max (8 * M_ratio * Q) 4)) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hH_le (by positivity))
          (pow_le_pow_left₀ hlog_nn hlog_mono 2) (sq_nonneg _) (by positivity)
    _ = ((C_BL3 : ℝ) * (Real.log (max (8 * M_ratio * Q) 4)) ^ 2) * ((K_a : ℝ) + (s.k_top : ℝ)) := by ring

lemma telescope_streaks_BL3 {t_stop a K_a D_3 : ℕ} {M_ratio : ℝ}
    (ha_odd : Odd a) (ha3 : ¬ (3 ∣ a)) (ha_lt : a < 3 ^ K_a)
    (hMR_pos : 1 ≤ M_ratio) (htD : (t_stop : ℝ) ≤ M_ratio * (D_3 : ℝ))
    (l : List QuietStreak3Rec)
    (hval : IsValidDisjointStreaks3 t_stop a l) :
    let Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 37)
    let F : ℝ := (C_BL3 : ℝ) * (Real.log (max (8 * M_ratio * Q) 4)) ^ 2
    (K_a : ℝ) + (topOfBL3 l : ℝ) ≤ (3 * F) ^ l.length * ((K_a : ℝ) + (gapBelowBL3 l : ℝ)) := by
  dsimp only
  set Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 37)
  set F : ℝ := (C_BL3 : ℝ) * (Real.log (max (8 * M_ratio * Q) 4)) ^ 2
  have hF_ge1 : (1 : ℝ) ≤ F := by
    have hlog4 : (1 : ℝ) ≤ Real.log (max (8 * M_ratio * Q) 4) :=
      log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (le_max_right _ _))
    have hC1 : (1 : ℝ) ≤ (C_BL3 : ℝ) := by unfold C_BL3; norm_num
    dsimp only [F]; nlinarith
  induction l with
  | nil => simp [topOfBL3, gapBelowBL3, spanSumK3]
  | cons s rest ih =>
      have hval_r : IsValidDisjointStreaks3 t_stop a rest :=
        ⟨fun x hx => hval.1 x (List.mem_cons_of_mem s hx), (List.pairwise_cons.mp hval.2).2⟩
      have hih := ih hval_r
      have hs := hval.1 s (List.mem_cons_self ..)
      have hb_le : (s.k_bot : ℝ) ≤ F * ((K_a : ℝ) + (s.k_top : ℝ)) :=
        streak3_k_bot_le_F_ratio ha_odd ha3 ha_lt hMR_pos htD
          hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2.1
          hs.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2
      have ha_le : (s.k_top : ℝ) ≤ (gapBelowBL3 (s :: rest) : ℝ) + (topOfBL3 rest : ℝ) := by
        exact_mod_cast k_top_le_gap_add_top_BL3 hval
      have hg_le : (gapBelowBL3 rest : ℝ) ≤ (gapBelowBL3 (s :: rest) : ℝ) := by
        exact_mod_cast gapBelowBL3_tail_le hval
      have hpow_ge1 : (1 : ℝ) ≤ (3 * F) ^ rest.length := one_le_pow₀ (by linarith)
      have hih' : (K_a : ℝ) + (topOfBL3 rest : ℝ) ≤
          (3 * F) ^ rest.length * ((K_a : ℝ) + (gapBelowBL3 (s :: rest) : ℝ)) :=
        hih.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      change (K_a : ℝ) + (s.k_bot : ℝ) ≤
        (3 * F) ^ (rest.length + 1) * ((K_a : ℝ) + (gapBelowBL3 (s :: rest) : ℝ))
      rw [pow_succ']
      have hg_nn : (0 : ℝ) ≤ (gapBelowBL3 (s :: rest) : ℝ) := Nat.cast_nonneg _
      have hK_nn : (0 : ℝ) ≤ (K_a : ℝ) := Nat.cast_nonneg _
      have ht_nn : (0 : ℝ) ≤ (topOfBL3 rest : ℝ) := Nat.cast_nonneg _
      have hp_pos : (0 : ℝ) ≤ (3 * F) ^ rest.length := by positivity
      calc (K_a : ℝ) + (s.k_bot : ℝ)
          ≤ (K_a : ℝ) + F * ((K_a : ℝ) + (gapBelowBL3 (s :: rest) : ℝ) + (topOfBL3 rest : ℝ)) := by nlinarith
        _ = (K_a : ℝ) + F * (gapBelowBL3 (s :: rest) : ℝ) + F * ((K_a : ℝ) + (topOfBL3 rest : ℝ)) := by ring
        _ ≤ (2 * F) * ((K_a : ℝ) + (gapBelowBL3 (s :: rest) : ℝ)) +
            F * ((3 * F) ^ rest.length * ((K_a : ℝ) + (gapBelowBL3 (s :: rest) : ℝ))) := by nlinarith
        _ ≤ (2 * F * (3 * F) ^ rest.length) * ((K_a : ℝ) + (gapBelowBL3 (s :: rest) : ℝ)) +
            (F * (3 * F) ^ rest.length) * ((K_a : ℝ) + (gapBelowBL3 (s :: rest) : ℝ)) := by
              have : 2 * F ≤ 2 * F * (3 * F) ^ rest.length := le_mul_of_one_le_right (by linarith) hpow_ge1
              nlinarith
        _ = 3 * F * (3 * F) ^ rest.length * ((K_a : ℝ) + (gapBelowBL3 (s :: rest) : ℝ)) := by ring

/-- **Theorem 3 (`0` Axioms, Ratio-Dependent `minLoud3` Lower Bound on Actual `C_L`):**
Whenever `3 ^ (v + D_3 + 11) ≤ 2 ^ (L - u)` with `1 ≤ D_3` and `(L - u) ≤ M_ratio * D_3`,
`log Q_3 ≤ (minLoud3 (L - u) v a 0 0 + 2) * (log (6 * C_BL3) + 2 * log (log (max (8 * M_ratio * Q_3) 4)))`. -/
theorem unconditional_minLoud3_ratio_bound
    (L u v a K_a D_3 : ℕ) (M_ratio : ℝ)
    (_hu : u ≤ L) (ha_odd : Odd a) (ha3 : ¬ (3 ∣ a)) (ha_lt : a < 3 ^ K_a)
    (hD1 : 1 ≤ D_3) (hdepth : 3 ^ (v + D_3 + 11) ≤ 2 ^ (L - u))
    (hMR_pos : 1 ≤ M_ratio) (htD : ((L - u : ℕ) : ℝ) ≤ M_ratio * (D_3 : ℝ)) :
    let Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 37)
    Real.log Q ≤
      (((minLoud3 (L - u) v a 0 0 : ℕ) : ℝ) + 2) *
        (Real.log (6 * (C_BL3 : ℝ)) + 2 * Real.log (Real.log (max (8 * M_ratio * Q) 4))) := by
  dsimp only
  set t_stop := L - u
  set Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 37)
  by_cases hD5 : 5 ≤ D_3
  swap
  · have hQ_lt1 : Q ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (K_a : ℝ) + 37)]
      have : (D_3 : ℝ) ≤ 4 := by exact_mod_cast (show D_3 ≤ 4 by omega)
      linarith [Nat.cast_nonneg (α := ℝ) K_a]
    have hlog_np : Real.log Q ≤ 0 := Real.log_nonpos (by positivity) hQ_lt1
    have hrhs_nn : 0 ≤ (((minLoud3 t_stop v a 0 0 : ℕ) : ℝ) + 2) *
        (Real.log (6 * (C_BL3 : ℝ)) + 2 * Real.log (Real.log (max (8 * M_ratio * Q) 4))) := by
      have h1 := log_six_C_BL3_gt_two
      have h2 : 0 ≤ Real.log (Real.log (max (8 * M_ratio * Q) 4)) :=
        Real.log_nonneg (log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (le_max_right _ _)))
      exact mul_nonneg (by positivity) (by linarith)
    linarith
  have hdepth16 : 3 ^ (v + 16) ≤ 2 ^ t_stop :=
    (Nat.pow_le_pow_right (by decide) (by omega : v + 16 ≤ v + D_3 + 11)).trans hdepth
  obtain ⟨t₀, m₀, ht₀_le, hle₀, hvm₀, hm₀_hi, hml₀_le⟩ :=
    exists_entry_ge_v5_of_minLoud3 t_stop v a hdepth16 0 0 (Nat.zero_le _) (by simp) (Nat.zero_le _)
  obtain ⟨t_end, m_end, streaks, hte_le, hte16, hlea, hme, hval, hlen, hbots, hcov⟩ :=
    exists_quiet3_streak_decomp_of_minLoud3 t_stop v a ha3 t₀ m₀ ht₀_le hle₀ hvm₀
  have hD_le_kend : D_3 ≤ m_end + 1 - v := by
    have h2s : 2 ^ t_stop ≤ 2 ^ (t_end + 15) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2m : 2 ^ (t_end + 15) < 3 ^ (m_end + 10) := by
      rw [pow_add, pow_add]
      have h15_10 : 2 ^ 15 < 3 ^ 10 := by decide
      exact (Nat.mul_le_mul_right _ hlea).trans_lt (Nat.mul_lt_mul_of_pos_left h15_10 (by positivity))
    have h3lt : 3 ^ (v + D_3 + 11) < 3 ^ (m_end + 10) := lt_of_le_of_lt (hdepth.trans h2s) h2m
    have hlt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp h3lt
    omega
  set M := minLoud3 t_stop v a 0 0
  have hM0_le : minLoud3 t_stop v a t₀ m₀ ≤ M := hml₀_le
  have htel := telescope_streaks_BL3 ha_odd ha3 ha_lt hMR_pos htD streaks hval
  set F : ℝ := (C_BL3 : ℝ) * (Real.log (max (8 * M_ratio * Q) 4)) ^ 2
  have hF_ge1 : (1 : ℝ) ≤ F := by
    have hlog4 : (1 : ℝ) ≤ Real.log (max (8 * M_ratio * Q) 4) :=
      log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (le_max_right _ _))
    have hC1 : (1 : ℝ) ≤ (C_BL3 : ℝ) := by unfold C_BL3; norm_num
    dsimp only [F]; nlinarith
  have htop_le : topOfBL3 streaks ≤ m_end + 1 - v := by
    cases streaks with
    | nil => simp [topOfBL3]
    | cons s rs => exact hbots s (List.mem_cons_self ..)
  have hsp_le : spanSumK3 streaks ≤ topOfBL3 streaks := spanSumK3_le_topOfBL3 hval
  have hgap_le : gapBelowBL3 streaks ≤ 8 * M + 29 := by dsimp only [gapBelowBL3]; omega
  have hlen_pow : (3 * F) ^ streaks.length ≤ (3 * F) ^ (M + 1) :=
    pow_le_pow_right₀ (by linarith) (hlen.trans (Nat.add_le_add_right hM0_le 1))
  have hD_le_bd : (D_3 : ℝ) ≤ ((K_a : ℝ) + 37) * (6 * F) ^ (M + 2) := by
    have hsum_bd : (D_3 : ℝ) ≤ (8 * (M : ℝ) + 29) + (topOfBL3 streaks : ℝ) := by
      exact_mod_cast (show D_3 ≤ (8 * M + 29) + topOfBL3 streaks by omega)
    have hK_bd : (K_a : ℝ) + (gapBelowBL3 streaks : ℝ) ≤ (K_a : ℝ) + 37 + 8 * (M : ℝ) := by
      have : (gapBelowBL3 streaks : ℝ) ≤ 8 * (M : ℝ) + 29 := by exact_mod_cast hgap_le
      linarith
    have h1 : (K_a : ℝ) + (topOfBL3 streaks : ℝ) ≤
        (3 * F) ^ (M + 1) * ((K_a : ℝ) + 37 + 8 * (M : ℝ)) :=
      htel.trans (mul_le_mul hlen_pow hK_bd (by positivity) (by positivity))
    have h2 : (8 * (M : ℝ) + 29) ≤ (3 * F) ^ (M + 1) * ((K_a : ℝ) + 37 + 8 * (M : ℝ)) := by
      have hp1 : (1 : ℝ) ≤ (3 * F) ^ (M + 1) := one_le_pow₀ (by linarith)
      nlinarith [show (0 : ℝ) ≤ (K_a : ℝ) by positivity]
    have h3 : (K_a : ℝ) + 37 + 8 * (M : ℝ) ≤ ((K_a : ℝ) + 37) * (2 : ℝ) ^ (M + 1) := by
      have hM_le : (M : ℝ) + 1 ≤ (2 : ℝ) ^ (M + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := M + 1)).le
      nlinarith [show (0 : ℝ) ≤ (K_a : ℝ) by positivity]
    have h4 : 2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1) ≤ (6 * F) ^ (M + 2) := by
      have heq : 2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1) = 2 * (6 * F) ^ (M + 1) := by
        rw [mul_assoc, ← mul_pow, show (3 * F) * 2 = 6 * F by ring]
      rw [heq, pow_succ' (6 * F) (M + 1)]
      exact mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ 6 * F) (by positivity)
    calc (D_3 : ℝ)
        ≤ (8 * (M : ℝ) + 29) + ((K_a : ℝ) + (topOfBL3 streaks : ℝ)) := by
            linarith [show (0 : ℝ) ≤ (K_a : ℝ) by positivity]
      _ ≤ 2 * (3 * F) ^ (M + 1) * ((K_a : ℝ) + 37 + 8 * (M : ℝ)) := by linarith
      _ ≤ 2 * (3 * F) ^ (M + 1) * (((K_a : ℝ) + 37) * (2 : ℝ) ^ (M + 1)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ((K_a : ℝ) + 37) * (2 * (3 * F) ^ (M + 1) * (2 : ℝ) ^ (M + 1)) := by ring
      _ ≤ ((K_a : ℝ) + 37) * (6 * F) ^ (M + 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
  have hdiv_le : Q ≤ (6 * F) ^ (M + 2) := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hdiv_pos : 0 < Q := div_pos (by exact_mod_cast (by omega : 0 < D_3)) (by positivity)
  have hlog := Real.log_le_log hdiv_pos hdiv_le
  rw [Real.log_pow] at hlog
  have hlog6F : Real.log (6 * F) =
      Real.log (6 * (C_BL3 : ℝ)) + 2 * Real.log (Real.log (max (8 * M_ratio * Q) 4)) := by
    rw [show 6 * F = (6 * (C_BL3 : ℝ)) * (Real.log (max (8 * M_ratio * Q) 4)) ^ 2 by dsimp only [F]; ring,
      Real.log_mul (by unfold C_BL3; norm_num)
        (pow_ne_zero 2 (Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))).ne'),
      Real.log_pow]
    push_cast; ring
  rw [hlog6F] at hlog
  simpa [Nat.cast_add] using hlog

/-! ## 3. Core Bridge: `‖ballotNu 0 0 L (± 2^u a 3^v)‖` via Adelic Duality + Theorem 3 -/

lemma ratio_fn_lower_3_of_sq {Q M_ratio : ℝ}
    (hQ_ge : Real.exp (Real.exp 17) ≤ Q) (hMR_pos : 1 ≤ M_ratio)
    (hMR_le : 8 * M_ratio * Q ≤ 16 * Q ^ 2) :
    (1 / 4 : ℝ) * (Real.log Q / Real.log (Real.log Q)) ≤
      Real.log Q / (Real.log (6 * (C_BL3 : ℝ)) + 2 * Real.log (Real.log (max (8 * M_ratio * Q) 4))) - 2 := by
  have hlogQ_ge : Real.exp 17 ≤ Real.log Q := by
    have := Real.log_le_log (Real.exp_pos _) hQ_ge; rwa [Real.log_exp] at this
  have hll17 : 17 ≤ Real.log (Real.log Q) := by
    have := Real.log_le_log (Real.exp_pos _) hlogQ_ge; rwa [Real.log_exp] at this
  have hQ16 : 16 ≤ Q := by
    have he17 : (16 : ℝ) ≤ Real.exp 17 := by linarith [Real.add_one_le_exp (17 : ℝ)]
    have he2 : Real.exp 17 ≤ Real.exp (Real.exp 17) :=
      Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp (17 : ℝ)])
    linarith
  have hmax_le : max (8 * M_ratio * Q) 4 ≤ 16 * Q ^ 2 :=
    max_le hMR_le (by nlinarith)
  have hlogQ_pos : 0 < Real.log Q := lt_of_lt_of_le (Real.exp_pos 17) hlogQ_ge
  have hll_ub : Real.log (Real.log (max (8 * M_ratio * Q) 4)) ≤ 1.11 + Real.log (Real.log Q) := by
    have h16_le : 16 * Q ^ 2 ≤ Q ^ 3 := by nlinarith
    have h1 := Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) (hmax_le.trans h16_le)
    rw [Real.log_pow] at h1; push_cast at h1
    have h2 := Real.log_le_log
      (Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 4) (le_max_right _ _))) h1
    rw [Real.log_mul (by norm_num) hlogQ_pos.ne'] at h2
    have hlog3 : Real.log 3 < 1.11 := log_three_bounds_hr.2
    linarith [hlog3]
  -- note: 15 + 2*(1.11 + ll) = 17.22 + 2*ll; since ll >= 17, 17.22 <= 1.02*ll so den <= 3.02*ll
  -- Wait: use 1/4 directly with tight constant!
  have hden_le : Real.log (6 * (C_BL3 : ℝ)) + 2 * Real.log (Real.log (max (8 * M_ratio * Q) 4)) ≤
      (31 / 10 : ℝ) * Real.log (Real.log Q) := by
    linarith [log_six_C_BL3_lt_twenty_two]
  have hden_pos : 0 < Real.log (6 * (C_BL3 : ℝ)) +
      2 * Real.log (Real.log (max (8 * M_ratio * Q) 4)) := by
    have h1 := log_six_C_BL3_gt_two
    have h2 : 0 ≤ Real.log (Real.log (max (8 * M_ratio * Q) 4)) :=
      Real.log_nonneg (log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (le_max_right _ _)))
    linarith
  have hq : Real.log Q / ((31 / 10 : ℝ) * Real.log (Real.log Q)) ≤
      Real.log Q / (Real.log (6 * (C_BL3 : ℝ)) + 2 * Real.log (Real.log (max (8 * M_ratio * Q) 4))) :=
    div_le_div₀ hlogQ_pos.le le_rfl hden_pos hden_le
  have hbig : 30 ≤ Real.log Q / Real.log (Real.log Q) := by
    rw [le_div_iff₀ (by linarith : 0 < Real.log (Real.log Q))]
    have ht := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ Real.log (Real.log Q)) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at ht
    have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
    rw [hfac3] at ht
    have hll_sq : (17 : ℝ) ^ 2 ≤ (Real.log (Real.log Q)) ^ 2 := by nlinarith only [hll17]
    have hterm3 : 0 ≤ (Real.log (Real.log Q)) ^ 3 / 6 :=
      div_nonneg (pow_nonneg (by linarith) 3) (by norm_num)
    have h2 : 30 * Real.log (Real.log Q) ≤ Real.exp (Real.log (Real.log Q)) := by
      nlinarith only [ht, hll17, hll_sq, hterm3]
    rwa [Real.exp_log hlogQ_pos] at h2
  have hrw : Real.log Q / ((31 / 10 : ℝ) * Real.log (Real.log Q)) =
      (10 / 31 : ℝ) * (Real.log Q / Real.log (Real.log Q)) := by ring
  linarith

/-- Master bridge turning any `3`-adic depth `D_3` into an explicit bound on `‖ballotNu 0 0 L r‖`
for any signed `{2, 3}`-smooth composite ray `r = ± 2^u * a * 3^v` with `|r| ≤ 2^{(1 - ε) L}`. -/
lemma norm_ballotNu_smooth_ray_le_exp
    {L u v a K_a D_3 : ℕ} {r : ℤ} {ε M_ratio : ℝ}
    (hL : 1 ≤ L) (_hε_pos : 0 < ε)
    (hr_eq : r.natAbs = 2 ^ u * a * 3 ^ v)
    (hr_bd : (r.natAbs : ℝ) ≤ (2 : ℝ) ^ ((1 - ε) * (L : ℝ)))
    (ha_odd : Odd a) (ha3 : ¬ (3 ∣ a)) (ha_lt : a < 3 ^ K_a)
    (hu : u ≤ L) (hv : 3 ^ v ≤ 2 ^ L)
    (hD5 : 5 ≤ D_3) (hdepth : 3 ^ (v + D_3 + 11) ≤ 2 ^ (L - u))
    (hMR_pos : 1 ≤ M_ratio) (htD : ((L - u : ℕ) : ℝ) ≤ M_ratio * (D_3 : ℝ))
    (hQ_ge : Real.exp (Real.exp 17) ≤ (D_3 : ℝ) / ((K_a : ℝ) + 37))
    (hMR_le : 8 * M_ratio * ((D_3 : ℝ) / ((K_a : ℝ) + 37)) ≤
      16 * ((D_3 : ℝ) / ((K_a : ℝ) + 37)) ^ 2) :
    let Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 37)
    ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤
      2 * Real.pi * (L : ℝ) / (3 * (2 : ℝ) ^ (ε * (L : ℝ))) +
        Real.exp (-(2 * cRatioBL3) * (Real.log Q / Real.log (Real.log Q))) := by
  dsimp only
  set Q : ℝ := (D_3 : ℝ) / ((K_a : ℝ) + 37)
  have htr := exact_adelic_two_three_duality_and_fourier_transfer hL r
  have htr_err : 2 * Real.pi * (r.natAbs : ℝ) * (L : ℝ) / (3 * (2 : ℝ) ^ L) ≤
      2 * Real.pi * (L : ℝ) / (3 * (2 : ℝ) ^ (ε * (L : ℝ))) := by
    have h2e : (2 : ℝ) ^ ((1 - ε) * (L : ℝ)) * (2 : ℝ) ^ (ε * (L : ℝ)) = (2 : ℝ) ^ L := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (1 - ε) * (L : ℝ) + ε * (L : ℝ) = (L : ℝ) by ring, Real.rpow_natCast]
    have h2L_pos : (0 : ℝ) < 3 * (2 : ℝ) ^ L := by positivity
    have h2e_pos : (0 : ℝ) < 3 * (2 : ℝ) ^ (ε * (L : ℝ)) := by positivity
    rw [div_le_div_iff₀ h2L_pos h2e_pos]
    have hpiL_nn : 0 ≤ 2 * Real.pi * (L : ℝ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hr_bd (by positivity : 0 ≤ (2 : ℝ) ^ (ε * (L : ℝ))),
      mul_le_mul_of_nonneg_left h2e.le hpiL_nn]
  have hnu3_eq : ‖ballotNu3Raw L r‖ = ‖ballotNu3 L u v a‖ := by
    have hsign : r = ((r.natAbs : ℕ) : ℤ) ∨ r = -((r.natAbs : ℕ) : ℤ) := by
      rcases Int.natAbs_eq r with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have hpos : ballotNu3 L u v a = ballotNu3Raw L ((r.natAbs : ℕ) : ℤ) := by
      rw [hr_eq]; exact ballotNu3_eq_ballotNu3Raw hL hu hv
    rcases hsign with h | h
    · rw [h, hpos]
    · rw [h, norm_ballotNu3Raw_neg, hpos]
  have hsup := (norm_ballotNu3_le_ballotAdaptU3Stop (u := u) (v := v) (a := a) hL).trans
    (ballotAdaptU3Stop_le_lamBal3_pow_minLoud3 L (L - u) v a (Nat.sub_le L u) 0 0 (by simp))
  have hmb := unconditional_minLoud3_ratio_bound L u v a K_a D_3 M_ratio
    hu ha_odd ha3 ha_lt (by omega) hdepth hMR_pos htD
  dsimp only at hmb
  have hden_pos : 0 < Real.log (6 * (C_BL3 : ℝ)) +
      2 * Real.log (Real.log (max (8 * M_ratio * Q) 4)) := by
    have h1 := log_six_C_BL3_gt_two
    have h2 : 0 ≤ Real.log (Real.log (max (8 * M_ratio * Q) 4)) :=
      Real.log_nonneg (log_four_gt_one_real.le.trans (Real.log_le_log (by norm_num) (le_max_right _ _)))
    linarith
  have hm_ge : (1 / 4 : ℝ) * (Real.log Q / Real.log (Real.log Q)) ≤
      ((minLoud3 (L - u) v a 0 0 : ℕ) : ℝ) := by
    have hq := ratio_fn_lower_3_of_sq hQ_ge hMR_pos hMR_le
    have hdiv := (div_le_iff₀ hden_pos).mpr hmb
    linarith
  have hlam_eq : lamBal3 ^ minLoud3 (L - u) v a 0 0 =
      Real.exp (-(Real.log (1 / lamBal3)) * ((minLoud3 (L - u) v a 0 0 : ℕ) : ℝ)) := by
    rw [show -(Real.log (1 / lamBal3)) = Real.log lamBal3 by rw [one_div, Real.log_inv, neg_neg],
      Real.exp_mul, Real.exp_log lamBal3_pos, Real.rpow_natCast]
  have hlog_lam_pos : 0 < Real.log (1 / lamBal3) :=
    Real.log_pos (one_lt_one_div lamBal3_pos lamBal3_lt_one)
  have hnu3_bd : ‖ballotNu3Raw L r‖ ≤
      Real.exp (-(2 * cRatioBL3) * (Real.log Q / Real.log (Real.log Q))) := by
    rw [hnu3_eq]
    refine hsup.trans ?_
    rw [hlam_eq]
    apply Real.exp_le_exp.mpr
    unfold cRatioBL3
    nlinarith only [hlog_lam_pos, hm_ge]
  have htri : ‖ballotNu 0 0 L (r : ZMod (2 ^ L))‖ ≤
      ‖ballotNu 0 0 L (r : ZMod (2 ^ L)) - ballotNu3Raw L r‖ + ‖ballotNu3Raw L r‖ := by
    simpa [sub_add_cancel] using norm_add_le (ballotNu 0 0 L (r : ZMod (2 ^ L)) - ballotNu3Raw L r) (ballotNu3Raw L r)
  exact htri.trans (add_le_add (htr.trans htr_err) hnu3_bd)


end

end CollatzAnalytic.UnconditionalMinLoud3RatioBase

/- APAF Bioinformatics | UnconditionalMinLoud3RatioBase.lean | Approved | 2026-12-20 -/
