/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SturmianSwapTwoThreeValuationSieve
import CollatzAnalytic.TwoLogMeasureSharp

/-!
# Campaign 14 Track 14A Part 1: Dual `(2^m2, 3^m3)` Pinch & Effective Finiteness for Adjacent-Swap Cycles

Closes all sufficiently large adjacent-swap (`Δ = 3`) Christoffel Collatz cycle equations
`(2^S - 3^A) ∣ wordC S (swapFront01 S wc)` unconditionally:
- `sturmianSwapYTilde2`: `2`-adic stripped companion `(Y - ε * D) / 2^m2` (`m2 = min s_j* (S - r)`);
- `sturmianSwap_dual_two_adic_strip_and_log_compression`: proves `Y_tilde2 ≠ 0`, exact `mod-D`
  divisibility equivalence, `|Y_tilde2| < 4 * 2^(S - m2)`, and Padé `κ = 14` logarithmic shift
  compression `m2 ≤ 14 * Nat.log 2 S + 210`;
- `bezout_pade_four_corner_contradiction` & `pow2_ge_linear_pade_of_base`: reusable Bezout-Padé
  four-corner engine shared with `RunTranspositionEffectiveFiniteness`;
- `adjacent_swap_christoffel_effective_finiteness`: unconditional effective finiteness
  `∃ S₀, ∀ A S c, S₀ ≤ S → ... → ¬ ((2^S - 3^A) ∣ wordC S (swapFront01 S wc))`.
-/

namespace CollatzAnalytic.AdjacentSwapEffectiveFiniteness

open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ChristoffelClosedFormModD
open CollatzAnalytic.AdjacentSwapChristoffelReduction
open CollatzAnalytic.SturmianSwapTwoThreeValuationSieve

/-! ## 1. Reusable Padé Logarithmic Compression & Bezout Four-Corner Engine -/

/-- Dual `2`-adic stripped integer `(sturmianSwapY - ε * (2^S - 3^A)) / 2 ^ min (mechPos) (S - r)`. -/
def sturmianSwapYTilde2 (A S c r A_r jStar : ℕ) (ε : ℤ) : ℤ :=
  let m2 := min (mechPos A S c jStar) (S - r)
  (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ (mechPos A S c jStar - m2) +
    ε * ((2 : ℤ) ^ (S - r - m2) * (3 : ℤ) ^ A_r - (2 : ℤ) ^ (S - m2))

lemma pow2_le_pade_scale (A S K : ℕ) (M : ℝ) (hM : 0 ≤ M) (hA : 2 ≤ A) (hAS : A < S)
    (hlt : 3 ^ A < 2 ^ S) (hK : (2 : ℝ) ^ K * ((2 ^ S - 3 ^ A : ℕ) : ℝ) ≤ M * (2 : ℝ) ^ S) :
    (2 : ℝ) ^ K ≤ 30 * 10 ^ 55 * M * (S : ℝ) ^ 14 := by
  have h15_ge1 : (1 : ℝ) ≤ (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14 := by
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
    have hS14 : (1 : ℝ) ≤ (S : ℝ) ^ 14 := one_le_pow₀ hS1
    nlinarith [show (1 : ℝ) ≤ (15 * 10 ^ 55 : ℝ) by norm_num]
  have hpow2_pade : (2 : ℝ) ^ S ≤ (30 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
    by_cases h2 : 2 ^ S ≤ 2 * 3 ^ A
    · have hlin := CollatzAnalytic.linear_form_kappa14_tight_small S A (by omega) hAS.le
      have hpow_sub := CollatzAnalytic.pow_sub_ge_linear_form A S
      have hlog_pos : 0 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
        have h1 : (1 : ℝ) < (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
          rw [one_lt_div (by positivity : (0 : ℝ) < (3 : ℝ) ^ A)]; exact_mod_cast hlt
        have hexp : Real.exp ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
          rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
            Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        have := Real.log_pos h1
        rwa [← hexp, Real.log_exp] at this
      rw [abs_of_pos hlog_pos] at hlin
      have hDeq : ((2 ^ S - 3 ^ A : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
        have hsub : (2 ^ S - 3 ^ A : ℕ) + 3 ^ A = 2 ^ S := Nat.sub_add_cancel hlt.le
        have hR : ((2 ^ S - 3 ^ A : ℕ) : ℝ) + (3 : ℝ) ^ A = (2 : ℝ) ^ S := by exact_mod_cast hsub
        linarith
      have hmul := mul_le_mul_of_nonneg_left hpow_sub (by positivity : (0 : ℝ) ≤ (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)
      have h3A_cap : (3 : ℝ) ^ A ≤ (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
        rw [hDeq]; nlinarith [hlin, hmul]
      have h2S_R : (2 : ℝ) ^ S ≤ 2 * (3 : ℝ) ^ A := by exact_mod_cast h2
      linarith
    · have hlt2 : 2 * 3 ^ A < 2 ^ S := Nat.not_le.mp h2
      have h2S_le_D : 2 ^ S < 2 * (2 ^ S - 3 ^ A) := by omega
      have h2S_R : (2 : ℝ) ^ S ≤ 2 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by exact_mod_cast h2S_le_D.le
      have hD_nn : (0 : ℝ) ≤ ((2 ^ S - 3 ^ A : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hD_pos : (0 : ℝ) < ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
    have : 0 < 2 ^ S - 3 ^ A := Nat.sub_pos_of_lt hlt
    exact_mod_cast this
  have hmul : (2 : ℝ) ^ K * ((2 ^ S - 3 ^ A : ℕ) : ℝ) ≤
      (30 * 10 ^ 55 * M * (S : ℝ) ^ 14) * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ K * ((2 ^ S - 3 ^ A : ℕ) : ℝ) ≤ M * (2 : ℝ) ^ S := hK
      _ ≤ M * ((30 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow2_pade hM
      _ = (30 * 10 ^ 55 * M * (S : ℝ) ^ 14) * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hD_pos

lemma pow2_le_of_mul_pow14_120 (S m2 : ℕ) (hS : 1 ≤ S) (hle : 2 ^ m2 ≤ 120 * 10 ^ 55 * S ^ 14) :
    m2 ≤ 14 * Nat.log 2 S + 210 := by
  have hS_lt : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
  have h14 : S ^ 14 < 2 ^ (14 * Nat.log 2 S + 14) := by
    calc S ^ 14 < (2 ^ (Nat.log 2 S + 1)) ^ 14 := Nat.pow_lt_pow_left hS_lt (by decide)
      _ = 2 ^ (14 * Nat.log 2 S + 14) := by rw [← pow_mul]; congr 1; ring
  have h120 : 120 * 10 ^ 55 < 2 ^ 190 := by decide
  have htot : 2 ^ m2 < 2 ^ (14 * Nat.log 2 S + 210) := by
    calc 2 ^ m2 ≤ 120 * 10 ^ 55 * S ^ 14 := hle
      _ < 2 ^ 190 * 2 ^ (14 * Nat.log 2 S + 14) := mul_lt_mul' h120.le h14 (by positivity) (by positivity)
      _ = 2 ^ (14 * Nat.log 2 S + 204) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (14 * Nat.log 2 S + 210) := Nat.pow_le_pow_right (by decide) (by omega)
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp htot)

lemma pow3_le_of_mul_pow14_180 (S m3 : ℕ) (hS : 1 ≤ S) (hle : 3 ^ m3 ≤ 180 * 10 ^ 55 * S ^ 14) :
    m3 ≤ 9 * Nat.log 2 S + 130 := by
  have hS_lt : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
  have h14 : S ^ 14 < (2 ^ 14) ^ (Nat.log 2 S + 1) := by
    calc S ^ 14 < (2 ^ (Nat.log 2 S + 1)) ^ 14 := Nat.pow_lt_pow_left hS_lt (by decide)
      _ = (2 ^ 14) ^ (Nat.log 2 S + 1) := by rw [← pow_mul, mul_comm, pow_mul]
  have h214_39 : 2 ^ 14 < 3 ^ 9 := by decide
  have hS14_3 : S ^ 14 < 3 ^ (9 * Nat.log 2 S + 9) := by
    have hpow := Nat.pow_lt_pow_left h214_39 (Nat.succ_ne_zero (Nat.log 2 S))
    have h9 : (3 ^ 9) ^ (Nat.log 2 S + 1) = 3 ^ (9 * Nat.log 2 S + 9) := by rw [← pow_mul, mul_add, mul_one]
    exact h14.trans (hpow.trans_eq h9)
  have h180 : 180 * 10 ^ 55 < 3 ^ 121 := by decide
  have htot : 3 ^ m3 < 3 ^ (9 * Nat.log 2 S + 130) := by
    calc 3 ^ m3 ≤ 180 * 10 ^ 55 * S ^ 14 := hle
      _ < 3 ^ 121 * 3 ^ (9 * Nat.log 2 S + 9) := mul_lt_mul' h180.le hS14_3 (by positivity) (by positivity)
      _ = 3 ^ (9 * Nat.log 2 S + 130) := by rw [← pow_add]; congr 1; omega
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp htot)

private lemma real_log2_lt_one : Real.log 2 < 1 := by
  have h2_lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) h2_lt
    _ = 1 := Real.log_exp 1

private lemma real_log3_lt_two : Real.log 3 < 2 := by
  have h3_lt : (3 : ℝ) < Real.exp 2 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    calc (3 : ℝ) < 2 ^ 2 := by norm_num
      _ < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ h2e (by positivity) (by decide)
      _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
  calc Real.log 3 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h3_lt
    _ = 2 := Real.log_exp 2

lemma bezout_small_pair_contradiction (A S r_st A_st : ℕ) (sign : ℤ)
    (_hAS : A < S) (hlt : 3 ^ A < 2 ^ S) (hsub : 2 ^ S < 2 * 3 ^ A)
    (hr1 : 1 ≤ r_st) (hAr_le : A_st ≤ r_st) (hsign : sign = 1 ∨ sign = -1)
    (hbez : (r_st : ℤ) * (A : ℤ) = (A_st : ℤ) * (S : ℤ) + sign)
    (hS_big : 15 * 10 ^ 55 * (r_st + 2) ^ 15 < S) :
    False := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hgap_pos : 0 < (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
    have h1 : (1 : ℝ) < (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
      rw [one_lt_div (by positivity : (0 : ℝ) < (3 : ℝ) ^ A)]; exact_mod_cast hlt
    have hexp : Real.exp ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    have := Real.log_pos h1; rwa [← hexp, Real.log_exp] at this
  have hgap_lt : (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 < 1 := by
    have h2 : (2 : ℝ) ^ S / (3 : ℝ) ^ A < 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ A)]; exact_mod_cast hsub
    have hexp : Real.exp ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
    have hlog2 : Real.log ((2 : ℝ) ^ S / (3 : ℝ) ^ A) < Real.log 2 :=
      Real.log_lt_log (div_pos (by positivity) (by positivity)) h2
    rw [← hexp, Real.log_exp] at hlog2
    exact hlog2.trans real_log2_lt_one
  have hbezR : (r_st : ℝ) * (A : ℝ) = (A_st : ℝ) * (S : ℝ) + (sign : ℝ) := by exact_mod_cast hbez
  have hS_lin : (S : ℝ) * ((r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3) =
      (r_st : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) + (sign : ℝ) * Real.log 3 := by
    calc (S : ℝ) * ((r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3)
        = (r_st : ℝ) * ((S : ℝ) * Real.log 2) - ((A_st : ℝ) * (S : ℝ)) * Real.log 3 := by ring
      _ = (r_st : ℝ) * ((S : ℝ) * Real.log 2) - ((r_st : ℝ) * (A : ℝ) - (sign : ℝ)) * Real.log 3 := by
          rw [show (A_st : ℝ) * (S : ℝ) = (r_st : ℝ) * (A : ℝ) - (sign : ℝ) by linarith]
      _ = (r_st : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) + (sign : ℝ) * Real.log 3 := by ring
  have hS_abs : (S : ℝ) * |(r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3| < (r_st : ℝ) + 2 := by
    have htri := abs_add_le ((r_st : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3))
      ((sign : ℝ) * Real.log 3)
    have hr_nn : (0 : ℝ) ≤ (r_st : ℝ) := Nat.cast_nonneg _
    have hsign_abs : |(sign : ℝ)| = 1 := by rcases hsign with rfl | rfl <;> simp
    have h1 : |(r_st : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3)| < (r_st : ℝ) := by
      rw [abs_mul, abs_of_nonneg hr_nn, abs_of_pos hgap_pos]
      have : (0 : ℝ) < (r_st : ℝ) := by exact_mod_cast hr1
      nlinarith
    have h2 : |(sign : ℝ) * Real.log 3| < 2 := by
      rw [abs_mul, hsign_abs, one_mul, abs_of_pos (Real.log_pos (by norm_num))]
      exact real_log3_lt_two
    have hLHS : (S : ℝ) * |(r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3| =
        |(r_st : ℝ) * ((S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3) + (sign : ℝ) * Real.log 3| := by
      rw [← hS_lin, abs_mul, abs_of_pos hS_pos]
    linarith [htri, h1, h2, hLHS]
  have hpade := CollatzAnalytic.linear_form_kappa14_tight_small r_st A_st hr1 hAr_le
  have hS_pade : (S : ℝ) ≤ (S : ℝ) * |(r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3| *
      ((15 * 10 ^ 55 : ℝ) * (r_st : ℝ) ^ 14) := by
    calc (S : ℝ) = (S : ℝ) * 1 := (mul_one _).symm
      _ ≤ (S : ℝ) * (|(r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3| *
            ((15 * 10 ^ 55 : ℝ) * (r_st : ℝ) ^ 14)) := mul_le_mul_of_nonneg_left hpade hS_pos.le
      _ = _ := by ring
  have hr2_le : (r_st : ℝ) ^ 14 * ((r_st : ℝ) + 2) ≤ ((r_st + 2 : ℕ) : ℝ) ^ 15 := by
    have h1 : (r_st : ℝ) ≤ (r_st : ℝ) + 2 := by linarith
    have h2 : (r_st : ℝ) ^ 14 ≤ ((r_st : ℝ) + 2) ^ 14 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 14
    calc (r_st : ℝ) ^ 14 * ((r_st : ℝ) + 2) ≤ ((r_st : ℝ) + 2) ^ 14 * ((r_st : ℝ) + 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = ((r_st + 2 : ℕ) : ℝ) ^ 15 := by push_cast; ring
  have hS_lt_R : (S : ℝ) < (15 * 10 ^ 55 : ℝ) * ((r_st + 2 : ℕ) : ℝ) ^ 15 := by
    have hpos_coef : 0 < (15 * 10 ^ 55 : ℝ) * (r_st : ℝ) ^ 14 := by
      have : (0 : ℝ) < (r_st : ℝ) := by exact_mod_cast hr1
      positivity
    calc (S : ℝ) ≤ ((S : ℝ) * |(r_st : ℝ) * Real.log 2 - (A_st : ℝ) * Real.log 3|) *
          ((15 * 10 ^ 55 : ℝ) * (r_st : ℝ) ^ 14) := hS_pade
      _ < ((r_st : ℝ) + 2) * ((15 * 10 ^ 55 : ℝ) * (r_st : ℝ) ^ 14) := mul_lt_mul_of_pos_right hS_abs hpos_coef
      _ = (15 * 10 ^ 55 : ℝ) * ((r_st : ℝ) ^ 14 * ((r_st : ℝ) + 2)) := by ring
      _ ≤ (15 * 10 ^ 55 : ℝ) * ((r_st + 2 : ℕ) : ℝ) ^ 15 :=
          mul_le_mul_of_nonneg_left hr2_le (by norm_num)
  have hS_big_R : (15 * 10 ^ 55 : ℝ) * ((r_st + 2 : ℕ) : ℝ) ^ 15 < (S : ℝ) := by exact_mod_cast hS_big
  linarith

private lemma mechPos_corner_contradiction (A S c jStar L : ℕ)
    (hA : 2 ≤ A) (hS_le_2A : S ≤ 2 * A) (hjStar_mod : (jStar * S + c) % A = A - 1)
    (hAj_L : A - jStar ≤ L) (hsj_L : mechPos A S c jStar ≤ L) (hS_gt : 3 * L + 3 < S) :
    False := by
  have hdm : A * mechPos A S c jStar + (jStar * S + c) % A = jStar * S + c := Nat.div_add_mod _ _
  rw [hjStar_mod] at hdm
  have hjs_ub : jStar * S ≤ A * (L + 1) := by
    have hmul : A * mechPos A S c jStar ≤ A * L := Nat.mul_le_mul_left A hsj_L
    calc jStar * S ≤ jStar * S + c := Nat.le_add_right _ _
      _ = A * mechPos A S c jStar + (A - 1) := hdm.symm
      _ ≤ A * L + A := by omega
      _ = A * (L + 1) := by ring
  have hAL_le : L ≤ A := by omega
  have hj_mul : (A - L) * S ≤ jStar * S := Nat.mul_le_mul_right S (by omega)
  have hAS_sub : A * S - L * S = (A - L) * S := (Nat.sub_mul A L S).symm
  have hAS_ub : A * S ≤ L * S + A * (L + 1) := by omega
  have hLS : L * S ≤ 2 * L * A := by
    calc L * S ≤ L * (2 * A) := Nat.mul_le_mul_left L hS_le_2A
      _ = 2 * L * A := by ring
  have hAS_fin : S * A ≤ (3 * L + 1) * A := by
    calc S * A = A * S := mul_comm S A
      _ ≤ 2 * L * A + A * (L + 1) := by omega
      _ = (3 * L + 1) * A := by ring
  have hS_fin : S ≤ 3 * L + 1 := Nat.le_of_mul_le_mul_right hAS_fin (by omega)
  omega

/-- Reusable 4-corner Bezout-Padé contradiction shared across adjacent-swap and single-run
Christoffel effective finiteness theorems. -/
lemma bezout_pade_four_corner_contradiction (A S c r jStar L : ℕ)
    (hA : 2 ≤ A) (hAS : A < S) (_hc : c ≤ S - 2) (hcop : Nat.Coprime A S)
    (hlt : 3 ^ A < 2 ^ S) (hsub : 2 ^ S < 2 * 3 ^ A)
    (hr : r < S) (hrm : (r * A) % S = S - 1)
    (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1)
    (hm3_le : min (A - jStar) ((r * A + 1) / S) ≤ L)
    (hm2_le : min (mechPos A S c jStar) (S - r) ≤ L)
    (hS_big : 15 * 10 ^ 55 * (2 * L + 2) ^ 15 < S ∧ 3 * L + 3 < S) :
    False := by
  obtain ⟨r', hr'_lt, hr'_mod, hSAr', hr'_pos, hAr'_pos, hAr'_le, _, _⟩ :=
    stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
  obtain ⟨_, _, hr'_uniq⟩ := exists_unique_carry_index (by omega : 1 ≤ S) hcop.symm
  have hr_eq : r = r' :=
    (hr'_uniq.2 r (Finset.mem_range.mpr hr) hrm).trans
      (hr'_uniq.2 r' (Finset.mem_range.mpr hr'_lt) hr'_mod).symm
  subst hr_eq
  set A_r := (r * A + 1) / S
  have hSAr_mul : A_r * S = r * A + 1 := (mul_comm A_r S).trans hSAr'
  have hS_le_2A : S ≤ 2 * A := by
    have h34 : 3 ^ A < 4 ^ A := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2S : 2 ^ S < 2 ^ (2 * A + 1) := by
      calc 2 ^ S < 2 * 3 ^ A := hsub
        _ < 2 * 4 ^ A := by omega
        _ = 2 ^ (2 * A + 1) := by
            rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm 2 A, pow_succ']
    have hltS : S < 2 * A + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2S
    omega
  by_cases hAr_L : A_r ≤ L
  · have hr_le : r ≤ 2 * L := by
      have hmul : r * A ≤ 2 * L * A := by
        calc r * A ≤ A_r * S := by omega
          _ ≤ L * (2 * A) := Nat.mul_le_mul hAr_L hS_le_2A
          _ = 2 * L * A := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have hAr_le_r : A_r ≤ r := by
      have h1 : r + 1 ≤ r * A := by
        have : r * 2 ≤ r * A := Nat.mul_le_mul_left r hA
        omega
      have h2 : A_r * S ≤ r * S := by
        calc A_r * S = r * A + 1 := hSAr_mul
          _ ≤ r * (S - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left r (by omega)) 1
          _ = r * S - r + 1 := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
          _ ≤ r * S := by
              have : r ≤ r * S := Nat.le_mul_of_pos_right r (by omega)
              omega
      exact Nat.le_of_mul_le_mul_right h2 (by omega)
    have hS_r : 15 * 10 ^ 55 * (r + 2) ^ 15 < S := by
      have hpow : (r + 2) ^ 15 ≤ (2 * L + 2) ^ 15 := Nat.pow_le_pow_left (by omega) 15
      have : 15 * 10 ^ 55 * (r + 2) ^ 15 ≤ 15 * 10 ^ 55 * (2 * L + 2) ^ 15 := Nat.mul_le_mul_left _ hpow
      omega
    have hbezZ : (r : ℤ) * (A : ℤ) = (A_r : ℤ) * (S : ℤ) + (-1 : ℤ) := by
      have hZ : (A_r : ℤ) * (S : ℤ) = (r : ℤ) * (A : ℤ) + 1 := by exact_mod_cast hSAr_mul
      linarith
    exact bezout_small_pair_contradiction A S r A_r (-1) hAS hlt hsub hr'_pos hAr_le_r (Or.inr rfl)
      hbezZ hS_r
  · have hAj_L : A - jStar ≤ L := by omega
    by_cases hSr_L : S - r ≤ L
    · set r' := S - r
      set A' := A - A_r
      have hr'_ge1 : 1 ≤ r' := by omega
      have hbezZ : (r' : ℤ) * (A : ℤ) = (A' : ℤ) * (S : ℤ) + 1 := by
        have h1Z : (A_r : ℤ) * (S : ℤ) = (r : ℤ) * (A : ℤ) + 1 := by exact_mod_cast hSAr_mul
        dsimp only [r', A']
        rw [Int.ofNat_sub hr'_lt.le, Int.ofNat_sub hAr'_le]
        linarith
      have hA'_le_r' : A' ≤ r' := by
        have hbez_nat : r' * A = A' * S + 1 := by exact_mod_cast hbezZ
        have hmul : A' * S ≤ r' * S := by
          calc A' * S ≤ r' * A := by omega
            _ ≤ r' * S := Nat.mul_le_mul_left r' hAS.le
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      have hS_r' : 15 * 10 ^ 55 * (r' + 2) ^ 15 < S := by
        have hpow : (r' + 2) ^ 15 ≤ (2 * L + 2) ^ 15 := Nat.pow_le_pow_left (by omega) 15
        have : 15 * 10 ^ 55 * (r' + 2) ^ 15 ≤ 15 * 10 ^ 55 * (2 * L + 2) ^ 15 := Nat.mul_le_mul_left _ hpow
        omega
      exact bezout_small_pair_contradiction A S r' A' 1 hAS hlt hsub hr'_ge1 hA'_le_r' (Or.inl rfl)
        hbezZ hS_r'
    · have hsj_L : mechPos A S c jStar ≤ L := by omega
      exact mechPos_corner_contradiction A S c jStar L hA hS_le_2A hjStar_mod hAj_L hsj_L hS_big.2

/-- Exponential-dominates-polynomial induction lemma (`C * (a * k + b)^15 < 2^k` for all `k ≥ K₀`). -/
lemma pow2_ge_linear_pade_of_base (a b C K₀ : ℕ) (_ha : 1 ≤ a) (hstep_lin : 30 * a ≤ a * K₀ + b)
    (hbase : C * (a * K₀ + b) ^ 15 < 2 ^ K₀) :
    ∀ k : ℕ, K₀ ≤ k → C * (a * k + b) ^ 15 < 2 ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact hbase
  | succ m hm ih =>
    have h30_31 : 30 * (a * (m + 1) + b) ≤ 31 * (a * m + b) := by
      have : a * K₀ ≤ a * m := Nat.mul_le_mul_left a hm
      nlinarith
    have hpow30 : 30 ^ 15 * (a * (m + 1) + b) ^ 15 ≤ 31 ^ 15 * (a * m + b) ^ 15 := by
      rw [← mul_pow, ← mul_pow]
      exact Nat.pow_le_pow_left h30_31 15
    have h31_lt : 31 ^ 15 < 2 * 30 ^ 15 := by decide
    have hpow_step : (a * (m + 1) + b) ^ 15 < 2 * (a * m + b) ^ 15 := by
      have hpos : 0 < (a * m + b) ^ 15 := by
        have h1 : 1 ≤ a * m + b := by
          have : a * K₀ ≤ a * m := Nat.mul_le_mul_left a hm
          omega
        exact Nat.one_le_pow 15 (a * m + b) h1
      have hmul : 30 ^ 15 * (a * (m + 1) + b) ^ 15 < 30 ^ 15 * (2 * (a * m + b) ^ 15) := by
        calc 30 ^ 15 * (a * (m + 1) + b) ^ 15 ≤ 31 ^ 15 * (a * m + b) ^ 15 := hpow30
          _ < 2 * 30 ^ 15 * (a * m + b) ^ 15 := Nat.mul_lt_mul_of_pos_right h31_lt hpos
          _ = 30 ^ 15 * (2 * (a * m + b) ^ 15) := by ring
      exact Nat.lt_of_mul_lt_mul_left hmul
    by_cases hC : C = 0
    · subst hC; simp only [zero_mul]; positivity
    · have hC_pos : 0 < C := Nat.pos_of_ne_zero hC
      calc C * (a * (m + 1) + b) ^ 15 < C * (2 * (a * m + b) ^ 15) := Nat.mul_lt_mul_of_pos_left hpow_step hC_pos
        _ = 2 * (C * (a * m + b) ^ 15) := by ring
        _ < 2 * 2 ^ m := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ (m + 1) := by rw [pow_succ']

/-! ## 2. Dual `2`-Adic Strip & Unconditional Adjacent-Swap Effective Finiteness -/

lemma sturmianSwapYTilde2_eq (A S c r A_r jStar : ℕ) (_hr : r ≤ S) (ε : ℤ) :
    let m2 := min (mechPos A S c jStar) (S - r)
    sturmianSwapY A S c r A_r jStar ε - ε * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
      (2 : ℤ) ^ m2 * sturmianSwapYTilde2 A S c r A_r jStar ε := by
  intro m2
  have hm2_sj : m2 ≤ mechPos A S c jStar := min_le_left _ _
  have hm2_Sr : m2 ≤ S - r := min_le_right _ _
  have hm2_S : m2 ≤ S := le_trans hm2_Sr (Nat.sub_le S r)
  have h1 : (2 : ℤ) ^ m2 * (2 : ℤ) ^ (mechPos A S c jStar - m2) = (2 : ℤ) ^ mechPos A S c jStar := by
    rw [← pow_add, Nat.add_sub_cancel' hm2_sj]
  have h2 : (2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - r - m2) = (2 : ℤ) ^ (S - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hm2_Sr]
  have h3 : (2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2) = (2 : ℤ) ^ S := by
    rw [← pow_add, Nat.add_sub_cancel' hm2_S]
  dsimp only [sturmianSwapY, sturmianSwapYTilde2]
  calc (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
        ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) -
        ε * ((2 : ℤ) ^ S - (3 : ℤ) ^ A)
      = (3 : ℤ) ^ (A - jStar) * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (mechPos A S c jStar - m2)) +
          ε * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - r - m2) * (3 : ℤ) ^ A_r -
            (2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2)) := by rw [h1, h2, h3]; ring
    _ = (2 : ℤ) ^ m2 * ((3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ (mechPos A S c jStar - m2) +
          ε * ((2 : ℤ) ^ (S - r - m2) * (3 : ℤ) ^ A_r - (2 : ℤ) ^ (S - m2))) := by ring

lemma smooth_strip_two_sub_three_dvd_iff (A S m2 : ℕ) (hlt : 3 ^ A < 2 ^ S) (Y YTilde2 ε : ℤ)
    (heq : Y - ε * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) = (2 : ℤ) ^ m2 * YTilde2) :
    ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ Y) ↔ ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ YTilde2) := by
  have hsub_iff : ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ Y) ↔
      ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ Y - ε * ((2 : ℤ) ^ S - (3 : ℤ) ^ A)) := by
    constructor <;> intro h
    · exact dvd_sub h (dvd_mul_of_dvd_right dvd_rfl _)
    · have hsum := dvd_add h (dvd_mul_of_dvd_right dvd_rfl ε); simpa using hsum
  rw [hsub_iff, heq]
  have hodd : (2 ^ S - 3 ^ A) % 2 = 1 := by
    have hS0 : 1 ≤ S := by
      by_contra hS
      have hSz : S = 0 := by omega
      subst hSz
      have : 1 ≤ 3 ^ A := Nat.one_le_pow A 3 (by decide)
      omega
    have h2S : 2 ^ S % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (Nat.ne_of_gt hS0))
    have h3A : 3 ^ A % 2 = 1 := by simp [Nat.pow_mod]
    omega
  have hc_nat : Nat.Coprime (2 ^ m2) (2 ^ S - 3 ^ A) :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr (by omega)).pow_left m2
  have hD_cast : ((2 ^ S - 3 ^ A : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by zify [hlt.le]
  have hcop2 : IsCoprime ((2 : ℤ) ^ m2) ((2 : ℤ) ^ S - (3 : ℤ) ^ A) := by
    simpa [hD_cast] using (hc_nat.isCoprime : IsCoprime ((2 ^ m2 : ℕ) : ℤ) ((2 ^ S - 3 ^ A : ℕ) : ℤ))
  exact ⟨fun h => hcop2.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩

/-- **Principal Declaration 1 (`sturmianSwap_dual_two_adic_strip_and_log_compression`):**
1. Exact `2`-adic factoring `sturmianSwapY - ε * D = 2 ^ m2 * sturmianSwapYTilde2`;
2. Universal non-vanishing `sturmianSwapYTilde2 ≠ 0` (from `3 ∣ Y` vs `3 ∤ D`), `mod-D`
   divisibility equivalence, and `|sturmianSwapYTilde2| < 4 * 2 ^ (S - m2)`;
3. Unconditional Padé `κ = 14` compression: `(2^S - 3^A) ∣ wordC S (swapFront01 S wc)` implies
   `min (mechPos A S c jStar) (S - r) ≤ 14 * Nat.log 2 S + 210`. -/
theorem sturmianSwap_dual_two_adic_strip_and_log_compression (A S c r jStar : ℕ)
    (hA : 2 ≤ A) (hAS : A < S) (hc : c ≤ S - 2) (hcop : Nat.Coprime A S) (hlt : 3 ^ A < 2 ^ S)
    (hr : r < S) (hrm : (r * A) % S = S - 1)
    (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1) :
    let A_r := (r * A + 1) / S
    let m2 := min (mechPos A S c jStar) (S - r)
    let wc : ℕ → Bool := fun k => decide (isMechOne A S c (k % S))
    (∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      sturmianSwapY A S c r A_r jStar ε - ε * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
        (2 : ℤ) ^ m2 * sturmianSwapYTilde2 A S c r A_r jStar ε ∧
      sturmianSwapYTilde2 A S c r A_r jStar ε ≠ 0 ∧
      (((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianSwapY A S c r A_r jStar ε) ↔
        ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianSwapYTilde2 A S c r A_r jStar ε)) ∧
      |sturmianSwapYTilde2 A S c r A_r jStar ε| < 4 * (2 : ℤ) ^ (S - m2)) ∧
    (wc 0 ≠ wc 1 →
      (2 ^ S - 3 ^ A) ∣ wordC S (swapFront01 S wc) →
      m2 ≤ 14 * Nat.log 2 S + 210) := by
  intro A_r m2 wc
  have hval := (sturmianSwapY_sharp_three_mul_two_pow_and_val_floor A S c r jStar hA hAS hc hcop hlt
    hr hrm hjStar hjStar_mod).1
  have hstrip : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      sturmianSwapY A S c r A_r jStar ε - ε * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
        (2 : ℤ) ^ m2 * sturmianSwapYTilde2 A S c r A_r jStar ε ∧
      sturmianSwapYTilde2 A S c r A_r jStar ε ≠ 0 ∧
      (((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianSwapY A S c r A_r jStar ε) ↔
        ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianSwapYTilde2 A S c r A_r jStar ε)) ∧
      |sturmianSwapYTilde2 A S c r A_r jStar ε| < 4 * (2 : ℤ) ^ (S - m2) := by
    intro ε hε
    obtain ⟨hY_lt, ⟨hm3_ge1, h3_dvd⟩, _⟩ := hval ε hε
    have heq := sturmianSwapYTilde2_eq A S c r A_r jStar hr.le ε
    have hm2_le_S : m2 ≤ S := le_trans (min_le_right _ _) (Nat.sub_le S r)
    have hD_pos : (0 : ℤ) < (2 : ℤ) ^ S - (3 : ℤ) ^ A := by
      have hltZ : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by exact_mod_cast hlt
      linarith
    have hne : sturmianSwapYTilde2 A S c r A_r jStar ε ≠ 0 := by
      intro hz
      dsimp only at heq
      rw [hz, mul_zero] at heq
      have hY_eq : sturmianSwapY A S c r A_r jStar ε = ε * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) := sub_eq_zero.mp heq
      have h3_Y : (3 : ℤ) ∣ sturmianSwapY A S c r A_r jStar ε :=
        dvd_trans (pow_dvd_pow (3 : ℤ) hm3_ge1 |> fun h => by simpa using h) h3_dvd
      rw [hY_eq] at h3_Y
      have h3_D : (3 : ℤ) ∣ (2 : ℤ) ^ S - (3 : ℤ) ^ A := by
        rcases h3_Y with ⟨q, hq⟩
        rcases hε with rfl | rfl
        · exact ⟨q, by linarith⟩
        · exact ⟨-q, by linarith⟩
      have h3_3A : (3 : ℤ) ∣ (3 : ℤ) ^ A := by simpa using pow_dvd_pow (3 : ℤ) (by omega : 1 ≤ A)
      have h3_2S : (3 : ℤ) ∣ (2 : ℤ) ^ S := by
        rcases h3_D with ⟨q1, hq1⟩; rcases h3_3A with ⟨q2, hq2⟩; exact ⟨q1 + q2, by linarith⟩
      exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mp
        (Nat.Coprime.pow_right S (by decide : Nat.Coprime 3 2)) (Int.natCast_dvd_natCast.mp h3_2S)
    have hiff := smooth_strip_two_sub_three_dvd_iff A S m2 hlt
      (sturmianSwapY A S c r A_r jStar ε) (sturmianSwapYTilde2 A S c r A_r jStar ε) ε heq
    have hlt4 : |sturmianSwapYTilde2 A S c r A_r jStar ε| < 4 * (2 : ℤ) ^ (S - m2) := by
      have heps_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
      have htri := abs_sub (sturmianSwapY A S c r A_r jStar ε) (ε * ((2 : ℤ) ^ S - (3 : ℤ) ^ A))
      rw [abs_mul, heps_abs, one_mul, abs_of_pos hD_pos] at htri
      dsimp only at heq
      rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ m2)] at htri
      have h2S_eq : (2 : ℤ) ^ m2 * (4 * (2 : ℤ) ^ (S - m2)) = 4 * (2 : ℤ) ^ S := by
        calc (2 : ℤ) ^ m2 * (4 * (2 : ℤ) ^ (S - m2)) = 4 * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2)) := by ring
          _ = 4 * (2 : ℤ) ^ S := by rw [← pow_add, Nat.add_sub_cancel' hm2_le_S]
      have hD_lt : (2 : ℤ) ^ S - (3 : ℤ) ^ A < (2 : ℤ) ^ S := by
        have h3p : (0 : ℤ) < (3 : ℤ) ^ A := by positivity
        linarith
      have hlt_mul : (2 : ℤ) ^ m2 * |sturmianSwapYTilde2 A S c r A_r jStar ε| <
          (2 : ℤ) ^ m2 * (4 * (2 : ℤ) ^ (S - m2)) := by
        linarith [htri, hY_lt, hD_lt, h2S_eq]
      exact lt_of_mul_lt_mul_left hlt_mul (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m2)
    exact ⟨heq, hne, hiff, hlt4⟩
  refine ⟨hstrip, ?_⟩
  intro hne hdvd
  have hiff := (one_swap_and_adjacent_swap_christoffel_three_term_iff A S c r jStar hA hAS hc hcop hlt
    hr hrm hjStar hjStar_mod).2 hne
  obtain ⟨hdvdY, _⟩ := hiff.mp hdvd
  set ε : ℤ := if wc 0 = true ∧ wc 1 = false then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by dsimp only [ε]; split_ifs <;> simp
  obtain ⟨_, hne2, hiff2, hlt4⟩ := hstrip ε hε
  have hdvd2 : (2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianSwapYTilde2 A S c r A_r jStar ε := hiff2.mp hdvdY
  have hle_D : (2 : ℤ) ^ S - (3 : ℤ) ^ A ≤ |sturmianSwapYTilde2 A S c r A_r jStar ε| :=
    Int.le_abs_of_dvd hne2 hdvd2
  have h2m2_D : (2 : ℤ) ^ m2 * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ≤ 4 * (2 : ℤ) ^ S := by
    have hm2_le_S : m2 ≤ S := le_trans (min_le_right _ _) (Nat.sub_le S r)
    have hmul := mul_le_mul_of_nonneg_left (le_trans hle_D hlt4.le) (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m2)
    have hpow : (2 : ℤ) ^ m2 * (4 * (2 : ℤ) ^ (S - m2)) = 4 * (2 : ℤ) ^ S := by
      calc (2 : ℤ) ^ m2 * (4 * (2 : ℤ) ^ (S - m2)) = 4 * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2)) := by ring
        _ = 4 * (2 : ℤ) ^ S := by rw [← pow_add, Nat.add_sub_cancel' hm2_le_S]
    linarith
  have h2m2_R : (2 : ℝ) ^ m2 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) ≤ (4 : ℝ) * (2 : ℝ) ^ S := by
    have hD_cast : ((2 ^ S - 3 ^ A : ℕ) : ℝ) = ((2 : ℤ) ^ S - (3 : ℤ) ^ A : ℝ) := by
      have hsub : (2 ^ S - 3 ^ A : ℕ) + 3 ^ A = 2 ^ S := Nat.sub_add_cancel hlt.le
      have hR : ((2 ^ S - 3 ^ A : ℕ) : ℝ) + (3 : ℝ) ^ A = (2 : ℝ) ^ S := by exact_mod_cast hsub
      push_cast; linarith
    rw [hD_cast]; exact_mod_cast h2m2_D
  have hpade := pow2_le_pade_scale A S m2 4 (by norm_num) hA hAS hlt h2m2_R
  have hnat : 2 ^ m2 ≤ 120 * 10 ^ 55 * S ^ 14 := by exact_mod_cast hpade
  exact pow2_le_of_mul_pow14_120 S m2 (by omega) hnat

/-- **Principal Declaration 2 (`adjacent_swap_christoffel_effective_finiteness`):**
Unconditional effective finiteness for all adjacent-swap (`Δ = 3`) Christoffel cycles:
there exists an explicit threshold `S₀` (`2 ^ 420`) such that for all `S ≥ S₀`,
`(2 ^ S - 3 ^ A) ∤ wordC S (swapFront01 S wc)`. -/
private lemma adj_swap_threshold_bounds (k : ℕ) (hk : 420 ≤ k) :
    15 * 10 ^ 55 * (28 * k + 422) ^ 15 < 2 ^ k ∧ 3 * (14 * k + 210) + 3 < 2 ^ k := by
  have hpade : 15 * 10 ^ 55 * (28 * k + 422) ^ 15 < 2 ^ k := by
    refine pow2_ge_linear_pade_of_base 28 422 (15 * 10 ^ 55) 420 (by decide) (by decide) ?_ k hk
    have h1 : 15 * 10 ^ 55 < 2 ^ 187 := by decide
    have h2 : 28 * 420 + 422 < 2 ^ 14 := by decide
    have h2p : (28 * 420 + 422) ^ 15 < 2 ^ (14 * 15) := by
      calc (28 * 420 + 422) ^ 15 < (2 ^ 14) ^ 15 := Nat.pow_lt_pow_left h2 (by decide)
        _ = 2 ^ (14 * 15) := by rw [← pow_mul]
    have hstep1 : 15 * 10 ^ 55 * (28 * 420 + 422) ^ 15 < 2 ^ 187 * (28 * 420 + 422) ^ 15 :=
      Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    have hstep2 : 2 ^ 187 * (28 * 420 + 422) ^ 15 < 2 ^ 187 * 2 ^ 210 :=
      Nat.mul_lt_mul_of_pos_left h2p (by positivity)
    have hstep3 : 2 ^ 187 * 2 ^ 210 < 2 ^ 210 * 2 ^ 210 :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide)) (by positivity)
    have h420 : 2 ^ 210 * 2 ^ 210 = 2 ^ 420 := by rw [← pow_add]
    exact lt_of_lt_of_eq (lt_trans hstep1 (lt_trans hstep2 hstep3)) h420
  have hlin : 3 * (14 * k + 210) + 3 < 2 ^ k := by
    have hpow : 2 * (28 * k + 422) ≤ 15 * 10 ^ 55 * (28 * k + 422) ^ 15 := by
      have h1 : 2 ≤ 15 * 10 ^ 55 := by decide
      have h2 := Nat.pow_le_pow_right (by clear hpade; omega : 1 ≤ 28 * k + 422) (by decide : 1 ≤ 15)
      rw [pow_one] at h2
      exact Nat.mul_le_mul h1 h2
    have h3L : 3 * (14 * k + 210) + 3 ≤ 2 * (28 * k + 422) := by
      clear hpade hpow
      omega
    exact lt_of_le_of_lt (h3L.trans hpow) hpade
  exact ⟨hpade, hlin⟩

/-- **Principal Declaration 2 (`adjacent_swap_christoffel_effective_finiteness`):**
Unconditional effective finiteness for all adjacent-swap (`Δ = 3`) Christoffel cycles:
there exists an explicit threshold `S₀` (`(2 ^ 210) ^ 2 = 2 ^ 420`) such that for all `S ≥ S₀`,
`(2 ^ S - 3 ^ A) ∤ wordC S (swapFront01 S wc)`. -/
theorem adjacent_swap_christoffel_effective_finiteness :
    ∃ S₀ : ℕ, ∀ (A S c : ℕ), S₀ ≤ S → 2 ≤ A → A < S → c ≤ S - 2 →
      Nat.Coprime A S → 3 ^ A < 2 ^ S →
      let wc : ℕ → Bool := fun k => decide (isMechOne A S c (k % S))
      wc 0 ≠ wc 1 →
      ¬ ((2 ^ S - 3 ^ A) ∣ wordC S (swapFront01 S wc)) := by
  refine ⟨(2 ^ 210) ^ 2, ?_⟩
  intro A S c hS_big hA hAS hc hcop hlt wc hne hdvd
  obtain ⟨r, hr, hrm, _⟩ := stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
  obtain ⟨⟨jStar, hjStar, hjStar_mod, _⟩, _⟩ :=
    christoffelC_general_shift_add_monomial A S c (by omega) hAS hc hcop
  have hnosub : 2 ^ S < 2 * 3 ^ A := by
    by_contra hsub
    exact (adjacent_swap_coprime_six_quotient_gap_and_subconvergent_exclusion A S c r jStar hA hAS
      hc hcop hlt hr hrm hjStar hjStar_mod).2 (Nat.not_lt.mp hsub) hne hdvd
  have hm3 : min (A - jStar) ((r * A + 1) / S) ≤ 9 * Nat.log 2 S + 130 :=
    adjacent_swap_logarithmic_shift_window_compression A S c r jStar hA hAS hc hcop hlt
      hr hrm hjStar hjStar_mod hne hdvd
  have hm2 : min (mechPos A S c jStar) (S - r) ≤ 14 * Nat.log 2 S + 210 :=
    (sturmianSwap_dual_two_adic_strip_and_log_compression A S c r jStar hA hAS hc hcop hlt
      hr hrm hjStar hjStar_mod).2 hne hdvd
  set k := Nat.log 2 S
  have hk_ge : 420 ≤ k := by
    have h1 : Nat.log 2 ((2 ^ 210) ^ 2) ≤ k := Nat.log_mono_right hS_big
    rw [← pow_mul, Nat.log_pow (by decide : 1 < 2)] at h1
    omega
  have h2k_le_S : 2 ^ k ≤ S := Nat.pow_log_le_self 2 (by omega)
  obtain ⟨hpade_ind, hlin_ind⟩ := adj_swap_threshold_bounds k hk_ge
  set L := 14 * k + 210
  have hL_eq : 2 * L + 2 = 28 * k + 422 := by dsimp [L]; omega
  refine bezout_pade_four_corner_contradiction A S c r jStar L hA hAS hc hcop hlt hnosub
    hr hrm hjStar hjStar_mod (le_trans hm3 (by dsimp [L]; omega)) hm2
    ⟨by rw [hL_eq]; exact lt_of_lt_of_le hpade_ind h2k_le_S, lt_of_lt_of_le hlin_ind h2k_le_S⟩

/-- For all `r ≥ 4` and `k : ℕ`, `(2 : ℤ)^r - (3 : ℤ)^k ≠ 1` and `(2 : ℤ)^r - (3 : ℤ)^k ≠ -1`. -/
lemma abs_pow2_sub_pow3_ne_one_of_four_le (r k : ℕ) (hr : 4 ≤ r) :
    (2 : ℤ) ^ r - (3 : ℤ) ^ k ≠ 1 ∧ (2 : ℤ) ^ r - (3 : ℤ) ^ k ≠ -1 := by
  have h8 : 8 ∣ 2 ^ r := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hr
    rw [ht, pow_add]; exact ⟨2 * 2 ^ t, by ring⟩
  have h3_mod8 : 3 ^ k % 8 = 1 ∨ 3 ^ k % 8 = 3 := by
    induction k with
    | zero => left; decide
    | succ m ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h | h <;> rw [h] <;> decide
  constructor
  · intro heq
    have hnatZ : (3 : ℤ) ^ k + 1 = (2 : ℤ) ^ r := by linarith
    have hnat : 3 ^ k + 1 = 2 ^ r := by exact_mod_cast hnatZ
    rcases h8 with ⟨q, hq⟩
    rw [hq] at hnat
    rcases h3_mod8 with h | h <;> omega
  · intro heq
    have hnatZ : (3 : ℤ) ^ k = (2 : ℤ) ^ r + 1 := by linarith
    have hnat : 3 ^ k = 2 ^ r + 1 := by exact_mod_cast hnatZ
    have hk_even : k % 2 = 0 := by
      have h3m : 3 ^ k % 8 = 1 := by rcases h8 with ⟨q, hq⟩; omega
      by_contra hodd
      have h3_neg : (3 ^ k) % 4 = 3 := by
        obtain ⟨m, hm⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
        rw [hm, pow_succ, pow_mul]
        have h9 : (3 ^ 2) ^ m % 4 = 1 := by
          have : 3 ^ 2 % 4 = 1 := by decide
          rw [Nat.pow_mod, this]; simp
        rw [Nat.mul_mod, h9]
      omega
    obtain ⟨t, ht⟩ : ∃ t, k = 2 * t := ⟨k / 2, by omega⟩
    rw [ht, mul_comm, pow_mul] at hnat
    set u := 3 ^ t
    have hu1 : 1 ≤ u := Nat.one_le_pow t 3 (by decide)
    have hfact : (u - 1) * (u + 1) = 2 ^ r := by
      calc (u - 1) * (u + 1) = u ^ 2 - 1 := by
            have : u ^ 2 = (u - 1) * (u + 1) + 1 := by zify [hu1]; ring
            omega
        _ = 2 ^ r := by omega
    have hd1 : u - 1 ∣ 2 ^ r := ⟨u + 1, hfact.symm⟩
    have hd2 : u + 1 ∣ 2 ^ r := ⟨u - 1, by rw [mul_comm]; exact hfact.symm⟩
    obtain ⟨a, _, ha⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hd1
    obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 2)).mp hd2
    have hdiff : 2 ^ b - 2 ^ a = 2 := by omega
    have ha1 : a ≤ 1 := by
      by_contra ha2
      have h4a : 4 ∣ 2 ^ a := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ a)
        rw [hd, pow_add]; exact ⟨2 ^ d, by ring⟩
      have hab : a < b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega)
      have h4b : 4 ∣ 2 ^ b := by
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ b)
        rw [hd, pow_add]; exact ⟨2 ^ d, by ring⟩
      omega
    have hu_le4 : u ≤ 4 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha1 with rfl | rfl <;> omega
    have ht1 : t ≤ 1 := by
      by_contra ht2
      have : 9 ≤ u := by
        calc 9 = 3 ^ 2 := by decide
          _ ≤ 3 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht1 with rfl | rfl
    · have h2r_pos : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
      simp only [u, pow_zero] at hnat
      omega
    · simp only [u, pow_one] at hfact
      have hr3 : r = 3 := (Nat.pow_right_injective (by decide : 1 < 2)) (by omega : 2 ^ r = 2 ^ 3)
      omega

end CollatzAnalytic.AdjacentSwapEffectiveFiniteness

/- APAF Bioinformatics | AdjacentSwapEffectiveFiniteness.lean | Approved | 2026-12-07 -/
