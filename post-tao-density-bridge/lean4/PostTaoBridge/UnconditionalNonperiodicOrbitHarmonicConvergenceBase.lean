/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import PostTaoBridge.ExactErgodicStoppingTimeLaw

/-!
# Track 84A Base: Dyadic-Shell Summability & Syracuse-to-Shortcut Embedding

Extracted from `PostTaoBridge.UnconditionalNonperiodicOrbitHarmonicConvergenceCore` so every
module stays well below `800` lines: ergodic constant bounds, summability helpers, and
strictly monotone embedding of non-periodic odd Syracuse orbits into `collatzShortcut`.
-/

namespace PostTaoBridge.UnconditionalNonperiodicOrbitHarmonicConvergenceCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.ExactErgodicStoppingTimeLaw

/-! ## 1. Ergodic Constant Bound & Dyadic-Shell Summability Helpers -/

lemma ergodic_gamma_add_tenth_lt_five :
    2 / (2 - Real.log 3 / Real.log 2) + (1 / 10 : ℝ) < 5 := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (3 : ℝ) ^ 17 < (2 : ℝ) ^ 27 := by norm_num
  have hlog : 17 * Real.log 3 < 27 * Real.log 2 := by
    have hl := Real.log_lt_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow] at hl
  have hratio : Real.log 3 / Real.log 2 < 27 / 17 :=
    (div_lt_iff₀ hl2).mpr (by linarith)
  have hden : (7 / 17 : ℝ) < 2 - Real.log 3 / Real.log 2 := by linarith
  have hfrac : 2 / (2 - Real.log 3 / Real.log 2) < 2 / (7 / 17) :=
    div_lt_div_of_pos_left (by norm_num) (by norm_num) hden
  linarith

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hs : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-(1 / 2 : ℝ)) ≠ 0)]
  have hmul : Real.exp (1 / 2 : ℝ) * (1 / 2 : ℝ) <
      Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) :=
    mul_lt_mul_of_pos_left hs (Real.exp_pos _)
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  linarith

lemma exp_one_lt_four : Real.exp 1 < 4 := by
  calc Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
        rw [← Real.exp_add]; norm_num
    _ < 2 * 2 := mul_lt_mul'' exp_half_lt_two exp_half_lt_two (Real.exp_pos _).le (Real.exp_pos _).le
    _ = 4 := by norm_num

lemma bad_shell_log_pow_density_summable (p : ℕ) :
    Summable (fun K : ℕ =>
      (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) := by
  let m : ℕ := max 4 (2 ^ (p + 1))
  rw [← summable_nat_add_iff m]
  have h_inv_sq : Summable (fun n : ℕ => ((2 * Real.log 2) ^ p) / (((n + m : ℕ) : ℝ) ^ 2)) := by
    have hbase : Summable (fun K : ℕ => (1 : ℝ) / ((K : ℝ) ^ 2)) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
    have hshift := ((summable_nat_add_iff m).mpr hbase).mul_left ((2 * Real.log 2) ^ p)
    refine Summable.congr hshift fun n => ?_
    ring
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h_inv_sq
  let K := n + m
  have hm4 : 4 ≤ m := le_max_left _ _
  have hmp : 2 ^ (p + 1) ≤ m := le_max_right _ _
  have hKp : 2 ^ (p + 1) ≤ K := le_trans hmp (by dsimp [K]; omega)
  have hK_posN : 0 < K := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hKp
  have hlogp : p + 1 ≤ Nat.log 2 K :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hK_posN.ne').mpr hKp
  have hlog_ge : p + 2 ≤ Nat.log 2 K + 1 := by omega
  have hsq : (p + 2) * (Nat.log 2 K + 1) ≤ (Nat.log 2 K + 1) ^ 2 := by nlinarith
  have hK_le : K < 2 ^ (Nat.log 2 K + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
  have hpow_p2 : K ^ (p + 2) ≤ 2 ^ ((Nat.log 2 K + 1) ^ 2) := by
    calc K ^ (p + 2) ≤ (2 ^ (Nat.log 2 K + 1)) ^ (p + 2) := Nat.pow_le_pow_left hK_le.le (p + 2)
      _ = 2 ^ ((p + 2) * (Nat.log 2 K + 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ ((Nat.log 2 K + 1) ^ 2) := Nat.pow_le_pow_right (by decide) hsq
  have hpowR : (K : ℝ) ^ (p + 2) ≤ (2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2) := by exact_mod_cast hpow_p2
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_posN
  have hinv : (1 : ℝ) / (2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2) ≤ 1 / (K : ℝ) ^ (p + 2) :=
    one_div_le_one_div_of_le (by positivity) hpowR
  have hrpow : (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) =
      1 / (2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have hK1_le : ((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ (K : ℝ) * (2 * Real.log 2) := by
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by
      have : K + 1 ≤ 2 * K := by omega
      exact_mod_cast this
    have hl2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    calc ((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ (2 * (K : ℝ)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hK1 hl2_nn
      _ = (K : ℝ) * (2 * Real.log 2) := by ring
  have hpow_num : (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p ≤ ((K : ℝ) * (2 * Real.log 2)) ^ p :=
    pow_le_pow_left₀ (by positivity) hK1_le p
  change (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
      (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) ≤
    ((2 * Real.log 2) ^ p) / ((K : ℝ) ^ 2)
  rw [hrpow]
  calc (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * (1 / (2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2))
      ≤ ((K : ℝ) * (2 * Real.log 2)) ^ p * (1 / (K : ℝ) ^ (p + 2)) :=
        mul_le_mul hpow_num hinv (by positivity) (by positivity)
    _ = ((2 * Real.log 2) ^ p) / ((K : ℝ) ^ 2) := by
        rw [mul_pow, pow_add]
        have hKp_ne : (K : ℝ) ^ p ≠ 0 := pow_ne_zero p hK_pos.ne'
        field_simp [hKp_ne]

private lemma log_sq_div_le_eventually {C : ℝ} (hC : 0 < C) :
    ∀ᶠ K : ℕ in atTop,
      Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1 ≤
        2 * (2 : ℝ) ^ ((K : ℝ) / 4) := by
  have hc_pos : 0 < Real.log 2 / (4 * C) := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have htend_inv : Tendsto (fun K : ℕ => 64 * (2 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ)) atTop (nhds 0) := by
    have hpow : Tendsto (fun K : ℕ => (1 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ)) atTop (nhds 0) := by
      have h := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)
      have hcomp := h.comp tendsto_natCast_atTop_atTop
      refine Tendsto.congr' ?_ hcomp
      filter_upwards [eventually_ge_atTop 1] with K _
      have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      simp only [Function.comp_apply, Real.rpow_neg hK0, one_div]
    simpa [div_eq_mul_inv] using hpow.const_mul (64 * (2 : ℝ))
  filter_upwards [htend_inv.eventually (gt_mem_nhds hc_pos), eventually_ge_atTop 4] with K hKb hK4
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  let y : ℝ := ((K + 1 : ℕ) : ℝ) * Real.log 2
  have hy_ge2 : 2 ≤ y := by
    have h5 : (5 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ K + 1)
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
      have hl := Real.log_lt_log (Real.exp_pos _) exp_half_lt_two
      rwa [Real.log_exp] at hl
    dsimp [y]; nlinarith
  have hy_pos : 0 < y := by linarith
  have hy_le_2K : y ≤ 2 * (K : ℝ) := by
    have hK1 : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 * K)
    have hl2_le1 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hl := Real.log_le_log (by norm_num) this
      rwa [Real.log_exp] at hl
    dsimp [y]
    calc ((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ (2 * (K : ℝ)) * 1 :=
          mul_le_mul hK1 hl2_le1 (Real.log_pos (by norm_num)).le (by positivity)
      _ = 2 * (K : ℝ) := by ring
  have hlog_y : Real.log y ≤ 8 * y ^ (1 / 8 : ℝ) := by
    have hy8_pos : 0 < y ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hy_pos _
    have h1 := Real.log_le_sub_one_of_pos hy8_pos
    have hpow_log : Real.log y = 8 * Real.log (y ^ (1 / 8 : ℝ)) := by
      rw [Real.log_rpow hy_pos]; ring
    linarith
  have hlog_y_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlog_sq : (Real.log y) ^ 2 ≤ 64 * y ^ (1 / 4 : ℝ) := by
    have hsq := pow_le_pow_left₀ hlog_y_nn hlog_y 2
    have hrw : (8 * y ^ (1 / 8 : ℝ)) ^ 2 = 64 * y ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (y ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hy_pos.le]
      norm_num
    linarith
  have hy14_le : y ^ (1 / 4 : ℝ) ≤ (2 : ℝ) * (K : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : y ^ (1 / 4 : ℝ) ≤ (2 * (K : ℝ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hy_pos.le hy_le_2K (by norm_num)
    rw [Real.mul_rpow (by norm_num) hK_pos.le] at h1
    have h2_le : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
      Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    nlinarith [Real.rpow_pos_of_pos hK_pos (1 / 4 : ℝ)]
  have hdiv_lt : (Real.log y) ^ 2 / (K : ℝ) < Real.log 2 / (4 * C) := by
    have h1 : (Real.log y) ^ 2 / (K : ℝ) ≤ (64 * (2 * (K : ℝ) ^ (1 / 4 : ℝ))) / (K : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hK_pos.le
      linarith
    have h2 : (64 * (2 * (K : ℝ) ^ (1 / 4 : ℝ))) / (K : ℝ) =
        64 * (2 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ) := by
      calc (64 * (2 * (K : ℝ) ^ (1 / 4 : ℝ))) / (K : ℝ)
          = 64 * (2 : ℝ) * ((K : ℝ) ^ (1 / 4 : ℝ) / (K : ℝ) ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
        _ = 64 * (2 : ℝ) * (K : ℝ) ^ ((1 / 4 : ℝ) - 1) := by rw [← Real.rpow_sub hK_pos]
        _ = 64 * (2 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ) := by
              rw [show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num, Real.rpow_neg hK_pos.le,
                div_eq_mul_inv]; ring
    rw [h2] at h1
    have hk_norm : 64 * (2 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ) < Real.log 2 / (4 * C) := by
      have hnn : 0 ≤ 64 * (2 : ℝ) / (K : ℝ) ^ (3 / 4 : ℝ) := by positivity
      simpa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hKb
    exact h1.trans_lt hk_norm
  have hmul : C * (Real.log y) ^ 2 ≤ Real.log 2 * ((K : ℝ) / 4) := by
    have h1 := (div_lt_iff₀ hK_pos).mp hdiv_lt
    have h2 := mul_lt_mul_of_pos_left h1 hC
    have hrew : C * (Real.log 2 / (4 * C) * (K : ℝ)) = Real.log 2 * ((K : ℝ) / 4) := by
      field_simp [hC.ne']
    linarith
  have hrpow2 : (Real.log y) ^ (2 : ℝ) = (Real.log y) ^ 2 := by rw [Real.rpow_two]
  have hexp_le : Real.exp (C * (Real.log y) ^ (2 : ℝ)) ≤ (2 : ℝ) ^ ((K : ℝ) / 4) := by
    rw [hrpow2, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr hmul
  have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) / 4) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  change Real.exp (C * (Real.log y) ^ (2 : ℝ)) + 1 ≤ 2 * (2 : ℝ) ^ ((K : ℝ) / 4)
  linarith

private lemma poly_log_le_quarter_pow_eventually (p : ℕ) :
    ∀ᶠ K : ℕ in atTop,
      (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * ((5 * K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((K : ℝ) / 4) := by
  have hc : 0 < Real.log 2 / 4 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have ht0 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (p + 1)).comp
    (tendsto_id.const_mul_atTop hc)
  have ht_x : Tendsto (fun x : ℝ => x ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * x)))
      atTop (nhds 0) := by
    have hmul := ht0.const_mul ((4 / Real.log 2) ^ (p + 1))
    rw [mul_zero] at hmul
    refine Tendsto.congr' ?_ hmul
    filter_upwards with x
    have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    simp only [Function.comp_apply, id_eq]
    calc (4 / Real.log 2) ^ (p + 1) * ((Real.log 2 / 4 * x) ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * x)))
        = ((4 / Real.log 2) * (Real.log 2 / 4 * x)) ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * x)) := by
            rw [← mul_assoc, ← mul_pow]
      _ = x ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * x)) := by
            have hsimp : (4 / Real.log 2) * (Real.log 2 / 4 * x) = x := by field_simp [hl2]
            rw [hsimp]
  have ht_N := ht_x.comp tendsto_natCast_atTop_atTop
  have hC_pos : (0 : ℝ) < (Real.log 2) ^ p * (2 ^ p * 6) := by positivity
  have hinv_pos : (0 : ℝ) < 1 / ((Real.log 2) ^ p * (2 ^ p * 6)) := div_pos (by norm_num) hC_pos
  filter_upwards [ht_N.eventually (gt_mem_nhds hinv_pos),
    eventually_ge_atTop 1] with K hKb hK1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 * K)
  have h5K_le : ((5 * K + 1 : ℕ) : ℝ) ≤ 6 * (K : ℝ) := by exact_mod_cast (by omega : 5 * K + 1 ≤ 6 * K)
  have hl2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hpoly_le : (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * ((5 * K + 1 : ℕ) : ℝ) ≤
      ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1) := by
    have hp1 : (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p ≤ (2 * (K : ℝ) * Real.log 2) ^ p :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hK1_le hl2_nn) p
    calc (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * ((5 * K + 1 : ℕ) : ℝ)
        ≤ (2 * (K : ℝ) * Real.log 2) ^ p * (6 * (K : ℝ)) :=
          mul_le_mul hp1 h5K_le (by positivity) (by positivity)
      _ = ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1) := by
          rw [mul_pow, mul_pow, pow_succ]; ring
  have hKb' : (K : ℝ) ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * (K : ℝ))) <
      1 / ((Real.log 2) ^ p * (2 ^ p * 6)) := by
    have hnn : 0 ≤ (K : ℝ) ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * (K : ℝ))) := by positivity
    simpa [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hKb
  have hmul_lt : ((Real.log 2) ^ p * (2 ^ p * 6)) *
      ((K : ℝ) ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * (K : ℝ)))) < 1 := by
    have h1 := mul_lt_mul_of_pos_left hKb' hC_pos
    rwa [mul_one_div_cancel hC_pos.ne'] at h1
  have hexp_pos : 0 < Real.exp ((Real.log 2 / 4) * (K : ℝ)) := Real.exp_pos _
  have h2pow_eq : (2 : ℝ) ^ ((K : ℝ) / 4) = Real.exp ((Real.log 2 / 4) * (K : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [h2pow_eq]
  have hprod_le : ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1) ≤
      Real.exp ((Real.log 2 / 4) * (K : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hmul_lt.le hexp_pos.le
    calc ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1)
        = (((Real.log 2) ^ p * (2 ^ p * 6)) *
            ((K : ℝ) ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * (K : ℝ))))) *
              Real.exp ((Real.log 2 / 4) * (K : ℝ)) := by
            have hcan : Real.exp (-(Real.log 2 / 4 * (K : ℝ))) * Real.exp ((Real.log 2 / 4) * (K : ℝ)) = 1 := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
            calc ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1)
                = ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1) * 1 := by ring
              _ = ((Real.log 2) ^ p * (2 ^ p * 6)) * (K : ℝ) ^ (p + 1) *
                    (Real.exp (-(Real.log 2 / 4 * (K : ℝ))) * Real.exp ((Real.log 2 / 4) * (K : ℝ))) := by
                  rw [hcan]
              _ = (((Real.log 2) ^ p * (2 ^ p * 6)) *
                    ((K : ℝ) ^ (p + 1) * Real.exp (-(Real.log 2 / 4 * (K : ℝ))))) *
                      Real.exp ((Real.log 2 / 4) * (K : ℝ)) := by ring
      _ ≤ 1 * Real.exp ((Real.log 2 / 4) * (K : ℝ)) := h1
      _ = Real.exp ((Real.log 2 / 4) * (K : ℝ)) := one_mul _
  exact hpoly_le.trans hprod_le

lemma good_shell_log_pow_quasi_polylog_div_two_pow_summable (C : ℝ) (hC : 0 < C) (p : ℕ) :
    Summable (fun K : ℕ =>
      (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
          ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K)) := by
  have hgeom : Summable (fun K : ℕ => (2 : ℝ) * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K) := by
    have hlt : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 :=
      Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
    exact (summable_geometric_of_lt_one (by positivity) hlt).mul_left 2
  have hev_le : ∀ᶠ K : ℕ in atTop,
      (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
          ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K) ≤
      2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K := by
    filter_upwards [poly_log_le_quarter_pow_eventually p, log_sq_div_le_eventually hC] with K hpoly hE
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
    have hnum : (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
          ((5 * K + 1 : ℕ) : ℝ)) ≤
        2 * ((2 : ℝ) ^ ((K : ℝ) / 4) * (2 : ℝ) ^ ((K : ℝ) / 4)) := by
      have hrew : (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
          ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
            ((5 * K + 1 : ℕ) : ℝ)) =
          (Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
            ((((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p * ((5 * K + 1 : ℕ) : ℝ)) := by ring
      rw [hrew]
      have hmul := mul_le_mul hE hpoly (by positivity) (by positivity)
      linarith
    have hadd : (2 : ℝ) ^ ((K : ℝ) / 4) * (2 : ℝ) ^ ((K : ℝ) / 4) = (2 : ℝ) ^ ((K : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [hadd] at hnum
    have hdiv : (2 : ℝ) ^ ((K : ℝ) / 2) / (2 : ℝ) ^ K = ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K := by
      rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_sub (by norm_num),
        ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) K,
        ← Real.rpow_mul (by norm_num), one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    calc (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
          ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
            ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K)
        = ((((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
            ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
              ((5 * K + 1 : ℕ) : ℝ))) / (2 : ℝ) ^ K := by ring
      _ ≤ (2 * (2 : ℝ) ^ ((K : ℝ) / 2)) / (2 : ℝ) ^ K :=
          div_le_div_of_nonneg_right hnum h2pow_pos.le
      _ = 2 * ((2 : ℝ) ^ ((K : ℝ) / 2) / (2 : ℝ) ^ K) := by ring
      _ = 2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K := by rw [hdiv]
  refine Summable.of_norm_bounded_eventually hgeom (by
    rw [Filter.eventually_cofinite]
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hev_le
    refine (Set.finite_lt_nat K₀).subset fun K hK => ?_
    by_contra hge
    have hK_ge : K₀ ≤ K := Nat.le_of_not_lt hge
    apply hK
    have hnn : 0 ≤ (((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
          ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K) := by positivity
    have hle' := hK₀ K hK_ge
    change ‖(((K + 1 : ℕ) : ℝ) * Real.log 2) ^ p *
        ((Real.exp (C * (Real.log (((K + 1 : ℕ) : ℝ) * Real.log 2)) ^ (2 : ℝ)) + 1) *
          ((5 * K + 1 : ℕ) : ℝ) / (2 : ℝ) ^ K)‖ ≤ 2 * ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ K
    rwa [Real.norm_of_nonneg hnn])

/-! ## 2. Shortcut Orbit Positivity & Syracuse-to-Shortcut Embedding -/

lemma collatzShortcut_pos {x : ℕ} (hx : 1 ≤ x) : 1 ≤ collatzShortcut x := by
  unfold collatzShortcut
  split_ifs <;> omega

lemma collatzShortcut_iterate_pos (n : ℕ) {x₀ : ℕ} (hx : 1 ≤ x₀) :
    1 ≤ collatzShortcut^[n] x₀ := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact collatzShortcut_pos ih

private lemma collatzShortcut_iterate_pow2_mul (y k : ℕ) :
    ∀ j : ℕ, j ≤ k → collatzShortcut^[j] (2 ^ k * y) = 2 ^ (k - j) * y
  | 0, _ => by simp
  | j + 1, hj => by
    rw [Function.iterate_succ_apply', collatzShortcut_iterate_pow2_mul y k j (by omega)]
    have hev : (2 ^ (k - j) * y) % 2 = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) y)
    unfold collatzShortcut
    simp only [hev, ↓reduceIte]
    rw [show 2 ^ (k - j) = 2 ^ (k - (j + 1)) * 2 by
      rw [← pow_succ, show k - (j + 1) + 1 = k - j by omega], mul_right_comm,
      Nat.mul_div_cancel _ (by decide)]

lemma syracuse_step_embeds_into_collatzShortcut {x y a : ℕ} (hx_odd : x % 2 = 1) (ha : 1 ≤ a)
    (hstep : 2 ^ a * y = 3 * x + 1) :
    collatzShortcut^[a] x = y := by
  have h1 : collatzShortcut x = 2 ^ (a - 1) * y := by
    unfold collatzShortcut
    simp only [show x % 2 ≠ 0 by omega, ↓reduceIte]
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
    rw [← hstep, hpow, mul_assoc, Nat.mul_div_right _ (by decide)]
  rw [show a = (a - 1) + 1 by omega, Function.iterate_succ_apply, h1]
  simpa using collatzShortcut_iterate_pow2_mul y (a - 1) (a - 1) le_rfl

private lemma iterate_eventually_periodic_of_noninj {α : Type*} (f : α → α) {x₀ : α}
    (hnot : ¬ Function.Injective (fun n : ℕ => f^[n] x₀)) :
    ∃ N d : ℕ, 1 ≤ d ∧ ∀ n : ℕ, ∃ m < N + d, f^[n] x₀ = f^[m] x₀ := by
  rw [Function.Injective] at hnot
  push Not at hnot
  rcases hnot with ⟨n₁, n₂, heq, hne⟩
  wlog hlt : n₁ < n₂ generalizing n₁ n₂
  · exact this n₂ n₁ heq.symm hne.symm (by omega)
  let d := n₂ - n₁
  have hd : 1 ≤ d := by omega
  refine ⟨n₁, d, hd, fun n => ?_⟩
  by_cases hn : n < n₁ + d
  · exact ⟨n, hn, rfl⟩
  · have hge : n₁ ≤ n := by omega
    have hper : ∀ q : ℕ, f^[n₁ + q * d] x₀ = f^[n₁] x₀ := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [show n₁ + (q + 1) * d = d + (n₁ + q * d) by ring, Function.iterate_add_apply, ih,
          ← Function.iterate_add_apply, show d + n₁ = n₂ by omega, heq]
    let q := (n - n₁) / d
    let r := (n - n₁) % d
    have hr_lt : r < d := Nat.mod_lt _ hd
    have hdm : d * q + r = n - n₁ := Nat.div_add_mod (n - n₁) d
    have hdecomp : n = r + (n₁ + q * d) := by
      have hmul : q * d = d * q := Nat.mul_comm q d
      omega
    refine ⟨n₁ + r, by omega, ?_⟩
    rw [hdecomp, Function.iterate_add_apply, hper q, ← Function.iterate_add_apply, add_comm]

theorem syracuse_orbit_embeds_strictMono_into_shortcut {u : ℕ → ℕ}
    (hodd : ∀ t : ℕ, 1 ≤ u t ∧ u t % 2 = 1)
    (hinj : Function.Injective u)
    (hstep : ∀ t : ℕ, ∃ a : ℕ, 1 ≤ a ∧ 2 ^ a * u (t + 1) = 3 * u t + 1) :
    ∃ idx : ℕ → ℕ, StrictMono idx ∧ (∀ t : ℕ, collatzShortcut^[idx t] (u 0) = u t) ∧
      Function.Injective (fun n : ℕ => collatzShortcut^[n] (u 0)) := by
  let a_seq : ℕ → ℕ := fun t => (hstep t).choose
  let idx : ℕ → ℕ := Nat.rec 0 (fun t acc => acc + a_seq t)
  have ha_ge : ∀ t : ℕ, 1 ≤ a_seq t := fun t => (hstep t).choose_spec.1
  have hstrict : StrictMono idx := by
    refine strictMono_nat_of_lt_succ fun t => ?_
    change idx t < idx t + a_seq t
    have := ha_ge t
    omega
  have hemb : ∀ t : ℕ, collatzShortcut^[idx t] (u 0) = u t := by
    intro t
    induction t with
    | zero => simp [idx]
    | succ t ih =>
      have hidx_succ : idx (t + 1) = a_seq t + idx t := by
        change idx t + a_seq t = a_seq t + idx t; ring
      rw [hidx_succ, Function.iterate_add_apply, ih]
      exact syracuse_step_embeds_into_collatzShortcut (hodd t).2 (ha_ge t)
        (hstep t).choose_spec.2
  have hinj_sc : Function.Injective (fun n : ℕ => collatzShortcut^[n] (u 0)) := by
    by_contra hnot
    obtain ⟨N, d, _, hfin⟩ := iterate_eventually_periodic_of_noninj collatzShortcut hnot
    let g : Fin (N + d) → Set ℕ :=
      fun m => {t : ℕ | collatzShortcut^[idx t] (u 0) = collatzShortcut^[m.1] (u 0)}
    have hcov : Set.univ ⊆ ⋃ m : Fin (N + d), g m := fun t _ => by
      obtain ⟨m, hm, hmeq⟩ := hfin (idx t)
      exact Set.mem_iUnion.mpr ⟨⟨m, hm⟩, hmeq⟩
    have hfinite_univ : (Set.univ : Set ℕ).Finite := by
      refine (Set.finite_iUnion fun m : Fin (N + d) => ?_).subset hcov
      refine Set.Subsingleton.finite fun t₁ ht1 t₂ ht2 => ?_
      have heq12 : u t₁ = u t₂ := by
        rw [← hemb t₁, ← hemb t₂]; exact ht1.trans ht2.symm
      exact hinj heq12
    exact Set.infinite_univ hfinite_univ
  exact ⟨idx, hstrict, hemb, hinj_sc⟩

end PostTaoBridge.UnconditionalNonperiodicOrbitHarmonicConvergenceCore

/- APAF Bioinformatics | UnconditionalNonperiodicOrbitHarmonicConvergenceBase.lean | Approved | 2026-12-26 -/
