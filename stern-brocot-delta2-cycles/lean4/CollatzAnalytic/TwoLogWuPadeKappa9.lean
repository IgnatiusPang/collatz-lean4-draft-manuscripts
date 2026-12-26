/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TwoLogBounds
import CollatzAnalytic.TwoLogMeasure
import CollatzAnalytic.TwoLogPadeBeukersSharp
import CollatzAnalytic.TwoLogWuKernelCore

/-!
# Unconditional `κ = 9` Simultaneous Padé Two-Logarithm Measure (`TwoLogWuPadeKappa9`)

Combines `CollatzAnalytic.TwoLogWuKernelCore` with `lcmUpTo_le_2848_div_1000_pow` (`2.848^n`)
from `TwoLogPadeBeukersSharp` to establish:

1. **`wu_transfinite_kernel_bound_and_arithmetic`:**
   Uniform decay bound `|wuK t| ≤ 1 / wuMK` (`1 / (25 * 10^20)`) on `[-12, -8]`, exact
   `lcm(1..62ν+1)` linear-form arithmetic (`wuInt_arithmetic`), and step-1 integral sign
   separation `wuJ1 ν < 0 < wuJ2 ν`.
2. **`linear_form_two_log_kappa9_unconditional`:**
   Unconditional `∃ C₉ : ℝ, HasTwoLogMeasure 9 C₉`.
-/

namespace CollatzAnalytic.TwoLogWuPadeKappa9

open scoped BigOperators
open Real Polynomial
open CollatzAnalytic
open CollatzAnalytic.TwoLogWuKernelCert
open CollatzAnalytic.TwoLogWuKernelCore

/-! ## 1. Integral Signs, Decay, Growth, & `lcm(1..62ν+1)` Approximants -/

private lemma wuK_sq_le (t : ℝ) (hlo : -12 ≤ t) (hhi : t ≤ -8) :
    wuK t ^ 2 ≤ (1 / wuMK) ^ 2 := by
  have h := abs_le.mp (wuK_abs_le t hlo hhi)
  exact sq_le_sq' h.1 h.2

private lemma wuK_even_pow_nonneg (ν : ℕ) (t : ℝ) : 0 ≤ (wuK t) ^ (2 * ν) := by
  rw [pow_mul]; exact pow_nonneg (sq_nonneg _) ν

private lemma wuK_ne_zero_of_open {t : ℝ} (h8 : t ≠ -8) (h9 : t ≠ -9) (h10 : t ≠ -10)
    (h11 : t ≠ -11) (h12 : t ≠ -12) (h32 : 3 * t + 32 ≠ 0) (ht0 : t ≠ 0) :
    wuK t ≠ 0 := by
  unfold wuK
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_)
    (pow_ne_zero 31 ht0)
  · exact pow_ne_zero 12 (fun h => h8 (by linarith))
  · exact pow_ne_zero 20 (fun h => h9 (by linarith))
  · exact pow_ne_zero 4 (fun h => h10 (by linarith))
  · exact fun h => h11 (by linarith)
  · exact pow_ne_zero 22 (fun h => h12 (by linarith))
  · exact pow_ne_zero 3 h32

theorem wuJ1_neg (ν : ℕ) : wuJ1 ν < 0 := by
  have h : 0 < ∫ t in (-9 : ℝ)..(-8), -wuG ν t := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (wuG_integrable ν _ _ (by norm_num) (by norm_num)).neg _ (by norm_num)
    intro t ht
    have hne : wuK t ≠ 0 := wuK_ne_zero_of_open (by linarith [ht.2]) (by linarith [ht.1])
      (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.2])
    have hpow : 0 < (wuK t) ^ (2 * ν) := by
      rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hne) ν
    show 0 < -wuG ν t
    unfold wuG
    rw [← neg_div]
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (mul_pos (by linarith [ht.1]) hpow)) (by linarith [ht.2])
  rw [intervalIntegral.integral_neg] at h
  unfold wuJ1; linarith

theorem wuJ2_pos (ν : ℕ) : 0 < wuJ2 ν := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (wuG_integrable ν (-12) (-10) (by norm_num) (by norm_num))
    (wuG_integrable ν (-10) (-9) (by norm_num) (by norm_num))).symm
  have hleft : 0 ≤ ∫ t in (-12 : ℝ)..(-10), wuG ν t := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro t ht
    unfold wuG
    exact div_nonneg_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (wuK_even_pow_nonneg ν t))
      (by linarith [ht.2])
  have hright : 0 < ∫ t in (-10 : ℝ)..(-9), wuG ν t := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (wuG_integrable ν (-10) (-9) (by norm_num) (by norm_num)) _ (by norm_num)
    intro t ht
    have hne : wuK t ≠ 0 := wuK_ne_zero_of_open (by linarith [ht.2]) (by linarith [ht.2])
      (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.1]) (by linarith [ht.2])
    have hpow : 0 < (wuK t) ^ (2 * ν) := by
      rw [pow_mul]; exact pow_pos (sq_pos_of_ne_zero hne) ν
    unfold wuG
    exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by linarith [ht.2]) hpow) (by linarith [ht.2])
  unfold wuJ2; linarith

private lemma wuG_succ (ν : ℕ) (t : ℝ) : wuG (ν + 1) t = wuG ν t * wuK t ^ 2 := by
  unfold wuG
  rw [show 2 * (ν + 1) = 2 * ν + 2 by ring, pow_add]
  ring

private lemma wuJ1_succ (ν : ℕ) : -wuJ1 (ν + 1) ≤ (1 / wuMK) ^ 2 * -wuJ1 ν := by
  have e1 : -wuJ1 (ν + 1) = ∫ t in (-9 : ℝ)..(-8), -wuG (ν + 1) t := by
    rw [intervalIntegral.integral_neg]; rfl
  have e2 : (1 / wuMK) ^ 2 * -wuJ1 ν = ∫ t in (-9 : ℝ)..(-8), (1 / wuMK) ^ 2 * -wuG ν t := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]; rfl
  rw [e1, e2]
  apply intervalIntegral.integral_mono_on (by norm_num)
    (wuG_integrable (ν + 1) _ _ (by norm_num) (by norm_num)).neg
    ((wuG_integrable ν _ _ (by norm_num) (by norm_num)).neg.const_mul _)
  intro t ht
  show -wuG (ν + 1) t ≤ (1 / wuMK) ^ 2 * -wuG ν t
  rw [wuG_succ]
  have hn : 0 ≤ -wuG ν t := by
    unfold wuG; rw [← neg_div]
    exact div_nonneg_of_nonpos
      (neg_nonpos.mpr (mul_nonneg (by linarith [ht.1]) (wuK_even_pow_nonneg ν t)))
      (by linarith [ht.2])
  nlinarith [mul_le_mul_of_nonneg_left (wuK_sq_le t (by linarith [ht.1]) ht.2) hn]

private lemma wuJ2_succ (ν : ℕ) : wuJ2 (ν + 1) ≤ (1 / wuMK) ^ 2 * wuJ2 ν := by
  have e2 : (1 / wuMK) ^ 2 * wuJ2 ν = ∫ t in (-12 : ℝ)..(-9), (1 / wuMK) ^ 2 * wuG ν t := by
    rw [intervalIntegral.integral_const_mul]; rfl
  rw [e2]; unfold wuJ2
  apply intervalIntegral.integral_mono_on (by norm_num)
    (wuG_integrable (ν + 1) _ _ (by norm_num) (by norm_num))
    ((wuG_integrable ν _ _ (by norm_num) (by norm_num)).const_mul _)
  intro t ht
  rw [wuG_succ]
  have hn : 0 ≤ wuG ν t := by
    unfold wuG
    exact div_nonneg_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [ht.2]) (wuK_even_pow_nonneg ν t))
      (by linarith [ht.2])
  nlinarith [mul_le_mul_of_nonneg_left (wuK_sq_le t ht.1 (by linarith [ht.2])) hn]

private lemma wuJ1_abs_le (ν : ℕ) : |wuJ1 ν| ≤ (1 / wuMK) ^ (2 * ν) / 8 := by
  have hmk_pos : 0 < wuMK := by unfold wuMK; positivity
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-9 : ℝ)) (b := -8)
    (f := fun t => wuG ν t) (C := (1 / wuMK) ^ (2 * ν) / 8) (by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num)] at ht
      rw [Real.norm_eq_abs]; unfold wuG
      rw [abs_div, abs_mul, abs_pow, abs_of_neg (by linarith [ht.2] : t < 0)]
      have ht9 : |t + 9| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h8t : 8 ≤ -t := by linarith [ht.2]
      have hpow := pow_le_pow_left₀ (abs_nonneg _)
        (wuK_abs_le t (by linarith [ht.1]) ht.2) (2 * ν)
      calc |t + 9| * |wuK t| ^ (2 * ν) / -t
          ≤ 1 * (1 / wuMK) ^ (2 * ν) / 8 :=
            div_le_div₀ (by positivity) (mul_le_mul ht9 hpow (by positivity) (by positivity))
              (by norm_num) h8t
        _ = (1 / wuMK) ^ (2 * ν) / 8 := by ring)
  rw [Real.norm_eq_abs] at h; unfold wuJ1
  have e : |(-8 : ℝ) - -9| = 1 := by norm_num
  rwa [e, mul_one] at h

private lemma wuJ2_abs_le (ν : ℕ) : |wuJ2 ν| ≤ (1 / wuMK) ^ (2 * ν) / 4 * 3 := by
  have hmk_pos : 0 < wuMK := by unfold wuMK; positivity
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-12 : ℝ)) (b := -9)
    (f := fun t => wuG ν t) (C := (1 / wuMK) ^ (2 * ν) / 4) (by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num)] at ht
      rw [Real.norm_eq_abs]; unfold wuG
      rw [abs_div, abs_mul, abs_pow, abs_of_neg (by linarith [ht.2] : t < 0)]
      have hnt : 0 < -t := by linarith [ht.2]
      have ht9_le : |t + 9| ≤ (-t) / 4 := by
        rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1]
      have hpow := pow_le_pow_left₀ (abs_nonneg _)
        (wuK_abs_le t ht.1.le (by linarith [ht.2])) (2 * ν)
      calc |t + 9| * |wuK t| ^ (2 * ν) / -t
          ≤ ((-t) / 4 * (1 / wuMK) ^ (2 * ν)) / -t :=
            div_le_div_of_nonneg_right
              (mul_le_mul ht9_le hpow (by positivity) (by linarith)) hnt.le
        _ = (1 / wuMK) ^ (2 * ν) / 4 := by field_simp [(by linarith : t ≠ 0)])
  rw [Real.norm_eq_abs] at h; unfold wuJ2
  have e : |(-9 : ℝ) - -12| = 3 := by norm_num
  rwa [e] at h

private lemma wu_linear_pow_coeff_top (c k : ℕ) : ((X + C c : ℕ[X]) ^ k).coeff k = 1 := by
  rw [coeff_X_add_C_pow]; simp

private lemma wu_mul_three_coeff_top : ((C 3 * X + C 32 : ℕ[X]) ^ 3).coeff 3 ≥ 1 := by
  have h1 : (C 3 * X + C 32 : ℕ[X]).coeff 1 = 3 := by
    rw [coeff_add, coeff_C_mul_X, coeff_C]; simp
  have h2 := coeff_mul_ge (C 3 * X + C 32 : ℕ[X]) (C 3 * X + C 32 : ℕ[X]) 1 1
  have h3 := coeff_mul_ge ((C 3 * X + C 32 : ℕ[X]) ^ 2) (C 3 * X + C 32 : ℕ[X]) 2 1
  rw [← sq (C 3 * X + C 32 : ℕ[X])] at h2
  rw [pow_succ ((C 3 * X + C 32 : ℕ[X])) 2]
  rw [h1] at h2 h3
  nlinarith

private lemma wuPolyQ_coeff_62_ge_one : 1 ≤ wuPolyQ.coeff 62 := by
  unfold wuPolyQ
  have c1 := wu_linear_pow_coeff_top 8 12
  have c2 := wu_linear_pow_coeff_top 9 20
  have c3 := wu_linear_pow_coeff_top 10 4
  have c4 : (X + C 11 : ℕ[X]).coeff 1 = 1 := by simp
  have c5 := wu_linear_pow_coeff_top 12 22
  have c6 := wu_mul_three_coeff_top
  have h12 := coeff_mul_ge ((X + C 8) ^ 12) ((X + C 9) ^ 20) 12 20
  have h13 := coeff_mul_ge (((X + C 8) ^ 12 * (X + C 9) ^ 20)) ((X + C 10) ^ 4) 32 4
  have h14 := coeff_mul_ge (((X + C 8) ^ 12 * (X + C 9) ^ 20 * (X + C 10) ^ 4)) (X + C 11) 36 1
  have h15 := coeff_mul_ge
    (((X + C 8) ^ 12 * (X + C 9) ^ 20 * (X + C 10) ^ 4 * (X + C 11))) ((X + C 12) ^ 22) 37 22
  have h16 := coeff_mul_ge
    (((X + C 8) ^ 12 * (X + C 9) ^ 20 * (X + C 10) ^ 4 * (X + C 11) * (X + C 12) ^ 22))
    ((C 3 * X + C 32) ^ 3) 59 3
  rw [c1, c2] at h12; rw [c3] at h13; rw [c4] at h14; rw [c5] at h15
  nlinarith

private lemma wuPolyQ_coeff_0_ge_one : 1 ≤ wuPolyQ.coeff 0 := by
  have he : wuPolyQ.coeff 0 = wuPolyQ.eval 0 := by simp [coeff_zero_eq_eval_zero]
  rw [he]; unfold wuPolyQ
  simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]
  norm_num

private lemma wuQ_mono (ν : ℕ) : wuQ ν ≤ wuQ (ν + 1) := by
  have hq2 : 1 ≤ (wuPolyQ ^ 2).coeff 62 := by
    have hm := coeff_mul_ge wuPolyQ wuPolyQ 62 0
    rw [← sq] at hm
    nlinarith [wuPolyQ_coeff_62_ge_one, wuPolyQ_coeff_0_ge_one]
  have hp : wuPoly (ν + 1) = wuPoly ν * wuPolyQ ^ 2 := by
    unfold wuPoly
    rw [show 2 * (ν + 1) = 2 * ν + 2 by ring, pow_add, mul_assoc]
  have hm := coeff_mul_ge (wuPoly ν) (wuPolyQ ^ 2) (62 * ν) 62
  unfold wuQ
  rw [show 62 * (ν + 1) = 62 * ν + 62 by ring, hp]
  exact le_trans (Nat.le_mul_of_pos_right _ hq2) hm

theorem wuQ_pos (ν : ℕ) : 1 ≤ wuQ ν := by
  induction ν with
  | zero => unfold wuQ wuPoly; simp
  | succ ν ih => exact le_trans ih (wuQ_mono ν)

private lemma wuQ_le (ν : ℕ) : wuQ ν ≤ 19 * wuK_Q ^ (2 * ν) := by
  have h := coeff_mul_pow_le_eval (wuPoly ν) 10 (62 * ν)
  have hQ10 : wuPolyQ.eval 10 ≤ wuK_Q * 10 ^ 31 := by
    unfold wuPolyQ
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]
    simpa using wuPolyQ_eval_10_le
  have he : (wuPoly ν).eval 10 ≤ 19 * wuK_Q ^ (2 * ν) * 10 ^ (62 * ν) := by
    unfold wuPoly
    simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C]
    have hpow := Nat.pow_le_pow_left hQ10 (2 * ν)
    rw [mul_pow, ← pow_mul, show 31 * (2 * ν) = 62 * ν by ring] at hpow
    calc (10 + 9) * wuPolyQ.eval 10 ^ (2 * ν)
        = 19 * wuPolyQ.eval 10 ^ (2 * ν) := by norm_num
      _ ≤ 19 * (wuK_Q ^ (2 * ν) * 10 ^ (62 * ν)) := Nat.mul_le_mul_left 19 hpow
      _ = 19 * wuK_Q ^ (2 * ν) * 10 ^ (62 * ν) := by ring
  exact Nat.le_of_mul_le_mul_right (h.trans he) (by positivity)

/-! ## 2. Integer Approximant Sequences & Unconditional `HasTwoLogMeasure 9` -/

noncomputable def wuZ1 (n : ℕ) : ℤ :=
  Classical.choose (wuInt_arithmetic (n + 1) 9 8 (Or.inr (Or.inl rfl)) (Or.inl rfl))

noncomputable def wuZ2 (n : ℕ) : ℤ :=
  Classical.choose (wuInt_arithmetic (n + 1) 12 9 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))

noncomputable def wuq (n : ℕ) : ℤ :=
  ((lcmUpTo (62 * (n + 1) + 1) * wuQ (n + 1) : ℕ) : ℤ)

noncomputable def wup (n : ℕ) : ℤ := wuZ1 n + 2 * wuZ2 n
noncomputable def wur (n : ℕ) : ℤ := 2 * wuZ1 n + 3 * wuZ2 n

private lemma wuZ1_spec (n : ℕ) :
    (lcmUpTo (62 * (n + 1) + 1) : ℝ) * wuJ1 (n + 1)
      = (wuq n : ℝ) * (3 * log 2 - 2 * log 3) + wuZ1 n := by
  have h := Classical.choose_spec
    (wuInt_arithmetic (n + 1) 9 8 (Or.inr (Or.inl rfl)) (Or.inl rfl))
  rw [← log_eight_div_nine]
  unfold wuJ1 wuq wuZ1
  push_cast at h ⊢
  exact h

private lemma wuZ2_spec (n : ℕ) :
    (lcmUpTo (62 * (n + 1) + 1) : ℝ) * wuJ2 (n + 1)
      = (wuq n : ℝ) * (log 3 - 2 * log 2) + wuZ2 n := by
  have h := Classical.choose_spec
    (wuInt_arithmetic (n + 1) 12 9 (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)))
  rw [← log_nine_div_twelve]
  unfold wuJ2 wuq wuZ2
  push_cast at h ⊢
  exact h

private lemma wup_spec (n : ℕ) :
    (wuq n : ℝ) * log 2 - (wup n : ℝ)
      = -((lcmUpTo (62 * (n + 1) + 1) : ℝ) * (wuJ1 (n + 1) + 2 * wuJ2 (n + 1))) := by
  have s1 := wuZ1_spec n; have s2 := wuZ2_spec n
  unfold wup; push_cast; linear_combination s1 + 2 * s2

private lemma wur_spec (n : ℕ) :
    (wuq n : ℝ) * log 3 - (wur n : ℝ)
      = -((lcmUpTo (62 * (n + 1) + 1) : ℝ) * (2 * wuJ1 (n + 1) + 3 * wuJ2 (n + 1))) := by
  have s1 := wuZ1_spec n; have s2 := wuZ2_spec n
  unfold wur; push_cast; linear_combination 2 * s1 + 3 * s2

private lemma wu_small (ν : ℕ) (hν : 1 ≤ ν) : |2 * wuJ1 ν + 3 * wuJ2 ν| ≤ 1 / 100 := by
  have h1 := wuJ1_abs_le ν
  have h2 := wuJ2_abs_le ν
  have h3 := abs_add_le (2 * wuJ1 ν) (3 * wuJ2 ν)
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
  have hmk_ge : (1 / wuMK : ℝ) ≤ 1 / 1000 := by unfold wuMK; norm_num
  have hp : (1 / wuMK : ℝ) ^ (2 * ν) ≤ 1 / 1000 :=
    (pow_le_of_le_one (by unfold wuMK; positivity) (by unfold wuMK; norm_num) (by omega)).trans hmk_ge
  linarith

private lemma wu_nondeg (n : ℕ) : wup n * wur (n + 1) ≠ wup (n + 1) * wur n := by
  intro h
  have hR : (wup n : ℝ) * (wur (n + 1) : ℝ) = (wup (n + 1) : ℝ) * (wur n : ℝ) := by
    exact_mod_cast h
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (lcmUpTo (62 * (n + 1) + 1) : ℝ) := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : ℝ, D' = (lcmUpTo (62 * (n + 2) + 1) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (wuQ (n + 1) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : ℝ, Q' = (wuQ (n + 2) : ℝ) := ⟨_, rfl⟩
  obtain ⟨J1, hJ1⟩ : ∃ J : ℝ, J = wuJ1 (n + 1) := ⟨_, rfl⟩
  obtain ⟨J2, hJ2⟩ : ∃ J : ℝ, J = wuJ2 (n + 1) := ⟨_, rfl⟩
  obtain ⟨J1', hJ1'⟩ : ∃ J : ℝ, J = wuJ1 (n + 2) := ⟨_, rfl⟩
  obtain ⟨J2', hJ2'⟩ : ∃ J : ℝ, J = wuJ2 (n + 2) := ⟨_, rfl⟩
  have hDpos : 0 < D := hD ▸ lcm_cast_pos _
  have hD'pos : 0 < D' := hD' ▸ lcm_cast_pos _
  have hQ1 : 1 ≤ Q := by rw [hQ]; exact_mod_cast wuQ_pos _
  have hQQ : Q ≤ Q' := by rw [hQ, hQ']; exact_mod_cast wuQ_mono _
  have hq : (wuq n : ℝ) = D * Q := by rw [hD, hQ]; unfold wuq; push_cast; ring
  have hq' : (wuq (n + 1) : ℝ) = D' * Q' := by rw [hD', hQ']; unfold wuq; push_cast; ring
  have hp := wup_spec n; have hr := wur_spec n
  have hp' := wup_spec (n + 1); have hr' := wur_spec (n + 1)
  rw [hq, ← hD, ← hJ1, ← hJ2] at hp hr
  rw [hq', ← hD', ← hJ1', ← hJ2'] at hp' hr'
  have hA : J1 < 0 := hJ1 ▸ wuJ1_neg _
  have hB : 0 < J2 := hJ2 ▸ wuJ2_pos _
  have hA' : -J1' ≤ (1 / wuMK) ^ 2 * -J1 := by rw [hJ1', hJ1]; exact wuJ1_succ _
  have hB' : J2' ≤ (1 / wuMK) ^ 2 * J2 := by rw [hJ2', hJ2]; exact wuJ2_succ _
  have hs := abs_le.mp (hJ1 ▸ hJ2 ▸ wu_small (n + 1) (by omega))
  have hs' := abs_le.mp (hJ1' ▸ hJ2' ▸ wu_small (n + 2) (by omega))
  have hL1 : 0 < 2 * log 3 - 3 * log 2 := by linarith [two_log_three_gt]
  have hL2 : 0 < 2 * log 2 - log 3 := by linarith [log_three_lt_two_log_two]
  have hl3 := log_three_ge
  have hk_le : (1 / wuMK : ℝ) ^ 2 ≤ 1 / 10000 := by unfold wuMK; norm_num
  have hA'' : -J1' ≤ (1 / 10000 : ℝ) * -J1 :=
    hA'.trans (mul_le_mul_of_nonneg_right hk_le (by linarith))
  have hB'' : J2' ≤ (1 / 10000 : ℝ) * J2 :=
    hB'.trans (mul_le_mul_of_nonneg_right hk_le hB.le)
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = Q * log 3 + (2 * J1 + 3 * J2) := ⟨_, rfl⟩
  obtain ⟨R', hR'def⟩ : ∃ R' : ℝ, R' = Q' * log 3 + (2 * J1' + 3 * J2') := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = Q * log 2 + (J1 + 2 * J2) := ⟨_, rfl⟩
  obtain ⟨P', hP'def⟩ : ∃ P' : ℝ, P' = Q' * log 2 + (J1' + 2 * J2') := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = -J1 * (2 * log 2 - log 3) + J2 * (2 * log 3 - 3 * log 2) := ⟨_, rfl⟩
  obtain ⟨W', hW'def⟩ : ∃ W' : ℝ, W' = -J1' * (2 * log 2 - log 3) + J2' * (2 * log 3 - 3 * log 2) := ⟨_, rfl⟩
  have epn : (wup n : ℝ) = D * P := by rw [hPdef]; linear_combination -hp
  have ern : (wur n : ℝ) = D * R := by rw [hRdef]; linear_combination -hr
  have epn' : (wup (n + 1) : ℝ) = D' * P' := by rw [hP'def]; linear_combination -hp'
  have ern' : (wur (n + 1) : ℝ) = D' * R' := by rw [hR'def]; linear_combination -hr'
  rw [epn, ern, epn', ern'] at hR
  have hPR : P * R' = P' * R :=
    mul_left_cancel₀ (mul_pos hDpos hD'pos).ne' (by linear_combination hR)
  have hW1 : P * log 3 = R * log 2 + W := by rw [hPdef, hRdef, hWdef]; ring
  have hW1' : P' * log 3 = R' * log 2 + W' := by rw [hP'def, hR'def, hW'def]; ring
  have hWR : W * R' = W' * R := by linear_combination log 3 * hPR - R' * hW1 + R * hW1'
  have hWpos : 0 < W := by
    rw [hWdef]
    exact add_pos (mul_pos (by linarith) hL2) (mul_pos hB hL1)
  have hW' : W' ≤ (1 / 10000 : ℝ) * W := by
    rw [hWdef, hW'def]
    have t1 := mul_le_mul_of_nonneg_right hA'' hL2.le
    have t2 := mul_le_mul_of_nonneg_right hB'' hL1.le
    linarith
  have hx : 2 / 3 ≤ Q * log 3 :=
    calc (2 / 3 : ℝ) = 1 * (2 / 3) := by ring
      _ ≤ Q * log 3 := mul_le_mul hQ1 hl3 (by norm_num) (by linarith)
  have hx' : Q * log 3 ≤ Q' * log 3 := mul_le_mul_of_nonneg_right hQQ (by linarith)
  have hRle : R ≤ Q * log 3 + 1 / 100 := by rw [hRdef]; linarith [hs.2]
  have hRpos : 0 ≤ R := by rw [hRdef]; linarith [hs.1]
  have hR'ge : Q * log 3 - 1 / 100 ≤ R' := by rw [hR'def]; linarith [hs'.1]
  have h1 : W' * R ≤ (1 / 10000 : ℝ) * W * (Q * log 3 + 1 / 100) :=
    mul_le_mul hW' hRle hRpos (by positivity)
  have h2 : W * (Q * log 3 - 1 / 100) ≤ W * R' := mul_le_mul_of_nonneg_left hR'ge hWpos.le
  have h3 : (1 / 10000 : ℝ) * (Q * log 3 + 1 / 100) < Q * log 3 - 1 / 100 := by linarith
  have h4 := mul_lt_mul_of_pos_left h3 hWpos
  have h5 : (1 / 10000 : ℝ) * W * (Q * log 3 + 1 / 100) =
      W * ((1 / 10000 : ℝ) * (Q * log 3 + 1 / 100)) := by ring
  linarith

private noncomputable def wuD31 : ℝ := (2848 / 1000 : ℝ) ^ 31
private noncomputable def wuQStep : ℝ := ((wuK_Q : ℝ) * wuD31) ^ 2
private noncomputable def wuσStep : ℝ := (wuMK / wuD31) ^ 2

private lemma wu_qstep_le_sigma_9 : wuQStep ≤ wuσStep ^ 9 := by
  unfold wuQStep wuσStep wuMK wuD31
  rw [← pow_mul, mul_comm 2 9, pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ 2
  rw [div_pow ((25 * 10 ^ 20 : ℝ)) ((2848 / 1000 : ℝ) ^ 31) 9, le_div_iff₀ (by positivity)]
  have hR : (wuK_Q : ℝ) * ((2848 / 1000 : ℝ) ^ 31) ^ 10 ≤ (25 * 10 ^ 20 : ℝ) ^ 9 := by
    rw [← pow_mul, show (31 * 10 : ℕ) = 155 * 2 by decide, div_pow, mul_div_assoc',
      div_le_iff₀ (by positivity), pow_mul, pow_mul]
    exact_mod_cast wu_kappa9_nat_cert
  calc (wuK_Q : ℝ) * (2848 / 1000 : ℝ) ^ 31 * ((2848 / 1000 : ℝ) ^ 31) ^ 9
      = (wuK_Q : ℝ) * ((2848 / 1000 : ℝ) ^ 31) ^ 10 := by
          rw [mul_assoc, ← pow_succ']
    _ ≤ (25 * 10 ^ 20 : ℝ) ^ 9 := hR

private lemma wuq_growth {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (hlcm : ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n) (n : ℕ) :
    |(wuq n : ℝ)| ≤ (C_lcm * (2848 / 1000 : ℝ) * 19 * wuQStep) * wuQStep ^ n := by
  have hcl_nn : 0 ≤ C_lcm := le_trans zero_le_one hcl
  unfold wuq
  rw [abs_of_nonneg (by positivity)]
  have hlcm_n := hlcm (62 * (n + 1) + 1)
  have hq : (wuQ (n + 1) : ℝ) ≤ 19 * (wuK_Q : ℝ) ^ (2 * (n + 1)) := by
    exact_mod_cast wuQ_le (n + 1)
  push_cast
  calc (lcmUpTo (62 * (n + 1) + 1) : ℝ) * (wuQ (n + 1) : ℝ)
      ≤ (C_lcm * (2848 / 1000 : ℝ) ^ (62 * (n + 1) + 1)) *
          (19 * (wuK_Q : ℝ) ^ (2 * (n + 1))) :=
        mul_le_mul hlcm_n hq (by positivity) (by positivity)
    _ = (C_lcm * (2848 / 1000 : ℝ) * 19 * wuQStep) * wuQStep ^ n := by
        unfold wuQStep wuD31
        rw [pow_succ (2848 / 1000 : ℝ), show 62 * (n + 1) = 31 * (2 * (n + 1)) by ring,
          pow_mul (2848 / 1000 : ℝ) 31, show 2 * (n + 1) = 2 * n + 2 by ring,
          pow_add ((2848 / 1000 : ℝ) ^ 31), pow_add (wuK_Q : ℝ), pow_mul, pow_mul, mul_pow, mul_pow]
        ring

private lemma wu_err_bound {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (hlcm : ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n)
    (ν : ℕ) (x m : ℝ) (hx : |x| ≤ m * (1 / wuMK) ^ (2 * ν)) (hm : m ≤ 5 / 2) :
    (lcmUpTo (62 * ν + 1) : ℝ) * |x| ≤ C_lcm * 8 * (wuD31 / wuMK) ^ (2 * ν) := by
  have hcl_pos : 0 < C_lcm := lt_of_lt_of_le zero_lt_one hcl
  have hlcm_n := hlcm (62 * ν + 1)
  have hx2 : |x| ≤ (5 / 2 : ℝ) * (1 / wuMK) ^ (2 * ν) :=
    hx.trans (mul_le_mul_of_nonneg_right hm (by unfold wuMK; positivity))
  have hmul : (C_lcm * (2848 / 1000 : ℝ)) * (5 / 2 : ℝ) ≤ C_lcm * 8 := by nlinarith
  calc (lcmUpTo (62 * ν + 1) : ℝ) * |x|
      ≤ (C_lcm * (2848 / 1000 : ℝ) ^ (62 * ν + 1)) * ((5 / 2 : ℝ) * (1 / wuMK) ^ (2 * ν)) :=
        mul_le_mul hlcm_n hx2 (abs_nonneg _) (by positivity)
    _ = ((C_lcm * (2848 / 1000 : ℝ)) * (5 / 2 : ℝ)) * (wuD31 / wuMK) ^ (2 * ν) := by
        unfold wuD31
        rw [pow_succ, show 62 * ν = 31 * (2 * ν) by ring, pow_mul (2848 / 1000 : ℝ) 31,
          show (2848 / 1000 : ℝ) ^ 31 / wuMK = (2848 / 1000 : ℝ) ^ 31 * (1 / wuMK) by ring, mul_pow]
        ring
    _ ≤ (C_lcm * 8) * (wuD31 / wuMK) ^ (2 * ν) :=
        mul_le_mul_of_nonneg_right hmul (by unfold wuD31 wuMK; positivity)
    _ = C_lcm * 8 * (wuD31 / wuMK) ^ (2 * ν) := by ring

private lemma wu_decay_form {C_lcm : ℝ} (hcl : 1 ≤ C_lcm) (n : ℕ) (y : ℝ)
    (hy : y ≤ C_lcm * 8 * (wuD31 / wuMK) ^ (2 * (n + 1))) :
    y ≤ C_lcm / wuσStep ^ n := by
  have hcl_nn : 0 ≤ C_lcm := le_trans zero_le_one hcl
  have hsig : wuσStep ^ n = ((wuD31 / wuMK : ℝ) ^ (2 * n))⁻¹ := by
    unfold wuσStep
    rw [pow_mul, ← inv_pow]; congr 1; rw [← inv_pow, inv_div]
  have hstep : 8 * (wuD31 / wuMK) ^ 2 ≤ 1 := by unfold wuD31 wuMK; norm_num
  have hpow : 0 ≤ C_lcm * (wuD31 / wuMK) ^ (2 * n) := by unfold wuD31 wuMK; positivity
  rw [hsig, div_inv_eq_mul]
  calc y ≤ C_lcm * 8 * (wuD31 / wuMK) ^ (2 * (n + 1)) := hy
    _ = (8 * (wuD31 / wuMK) ^ 2) * (C_lcm * (wuD31 / wuMK) ^ (2 * n)) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring
    _ ≤ 1 * (C_lcm * (wuD31 / wuMK) ^ (2 * n)) := mul_le_mul_of_nonneg_right hstep hpow
    _ = C_lcm * (wuD31 / wuMK) ^ (2 * n) := one_mul _

private lemma wup_decay {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (hlcm : ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n) (n : ℕ) :
    |(wuq n : ℝ) * log 2 - (wup n : ℝ)| ≤ C_lcm / wuσStep ^ n := by
  apply wu_decay_form hcl
  rw [wup_spec, abs_neg, abs_mul, abs_of_pos (lcm_cast_pos _)]
  apply wu_err_bound hcl hlcm (n + 1) _ (13 / 8) _ (by norm_num)
  have h1 := wuJ1_abs_le (n + 1)
  have h2 := wuJ2_abs_le (n + 1)
  have h3 := abs_add_le (wuJ1 (n + 1)) (2 * wuJ2 (n + 1))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
  linarith

private lemma wur_decay {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (hlcm : ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n) (n : ℕ) :
    |(wuq n : ℝ) * log 3 - (wur n : ℝ)| ≤ C_lcm / wuσStep ^ n := by
  apply wu_decay_form hcl
  rw [wur_spec, abs_neg, abs_mul, abs_of_pos (lcm_cast_pos _)]
  apply wu_err_bound hcl hlcm (n + 1) _ (5 / 2) _ le_rfl
  have h1 := wuJ1_abs_le (n + 1)
  have h2 := wuJ2_abs_le (n + 1)
  have h3 := abs_add_le (2 * wuJ1 (n + 1)) (3 * wuJ2 (n + 1))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
  linarith

private lemma wu_exists_lcm_2848 :
    ∃ C_lcm : ℝ, 1 ≤ C_lcm ∧ ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n := by
  refine ⟨Clcm2848, ?_, lcmUpTo_le_2848_div_1000_pow⟩
  unfold Clcm2848; exact one_le_pow₀ (by norm_num)

/-! ## 3. Principal Machine-Checked Theorems -/

/-- **Principal Declaration 1 (`wu_transfinite_kernel_bound_and_arithmetic`):**
Packages the uniform `1 / (25 * 10^20)` kernel decay bound on `[-12, -8]`, exact
`lcm(1..62ν+1)` linear-form arithmetic over `{8, 9, 12}`, and step-1 integral sign separation
`wuJ1 ν < 0 < wuJ2 ν` for every `ν : ℕ`. -/
theorem wu_transfinite_kernel_bound_and_arithmetic :
    (∀ t : ℝ, -12 ≤ t → t ≤ -8 → |wuK t| ≤ 1 / wuMK) ∧
    (∀ ν αa αb : ℕ, (αa = 8 ∨ αa = 9 ∨ αa = 12) → (αb = 8 ∨ αb = 9 ∨ αb = 12) →
      ∃ z : ℤ, (lcmUpTo (62 * ν + 1) : ℝ) * ∫ t in (-(αa : ℝ))..(-(αb : ℝ)), wuG ν t
        = ((lcmUpTo (62 * ν + 1) * wuQ ν : ℕ) : ℝ) * Real.log ((αb : ℝ) / αa) + z) ∧
    (∀ ν : ℕ, wuJ1 ν < 0 ∧ 0 < wuJ2 ν) :=
  ⟨wuK_abs_le, wuInt_arithmetic, fun ν => ⟨wuJ1_neg ν, wuJ2_pos ν⟩⟩

/-- **Principal Declaration 2 (`linear_form_two_log_kappa9_unconditional`):**
Unconditional sharpening `κ = 13 → 9` for `|S * log 2 - A * log 3|` via Wu's `6`-factor
integer-transfinite-diameter kernel and Gear-3 `2.848^n` Chebyshev bounds. -/
theorem linear_form_two_log_kappa9_unconditional :
    ∃ C₉ : ℝ, HasTwoLogMeasure 9 C₉ := by
  obtain ⟨C_lcm, hcl, hlcm⟩ := wu_exists_lcm_2848
  have hcl_pos : (0 : ℝ) < C_lcm := lt_of_lt_of_le zero_lt_one hcl
  have hD31_pos : 0 < wuD31 := by unfold wuD31; positivity
  have hMK_pos : 0 < wuMK := by unfold wuMK; positivity
  have hσ_gt : (1 : ℝ) < wuσStep := by unfold wuσStep wuMK wuD31; norm_num
  have hQ_ge : (1 : ℝ) ≤ wuQStep := by unfold wuQStep wuK_Q wuD31; norm_num
  have hc1 : 1 ≤ 4 * C_lcm := by linarith
  let C0 : ℝ := C_lcm * (2848 / 1000 : ℝ) * 19 * wuQStep
  have hC0_pos : 0 < C0 := by
    dsimp [C0]; unfold wuQStep wuK_Q wuD31; positivity
  let approx : Approximants C0 C_lcm wuQStep wuσStep :=
    { q := wuq
      p := wup
      r := wur
      growth := wuq_growth hcl hlcm
      decay2 := wup_decay hcl hlcm
      decay3 := wur_decay hcl hlcm
      nondeg := wu_nondeg }
  let C₉ : ℝ := 2 * C0 * (4 * C_lcm * wuσStep ^ 2) ^ 9
  have hσ_pos : 0 < wuσStep := lt_trans zero_lt_one hσ_gt
  have hC₉_pos : 0 < C₉ :=
    mul_pos (mul_pos two_pos hC0_pos)
      (pow_pos (mul_pos (mul_pos (by norm_num) hcl_pos) (sq_pos_of_pos hσ_pos)) 9)
  refine ⟨C₉, by norm_num, hC₉_pos, fun S A hS hAS => ?_⟩
  have h := linear_form_poly_bound approx hσ_gt hQ_ge hC0_pos hc1 9 wu_qstep_le_sigma_9 S A hS hAS
  rw [show (S : ℝ) ^ (9 : ℝ) = (S : ℝ) ^ (9 : ℕ) by norm_cast]
  exact h

lemma pow_ten_div_factorial_le_three_pow (M : ℕ) :
    (M : ℝ) ^ (10 : ℕ) / (Nat.factorial 10 : ℝ) ≤ (3 : ℝ) ^ M := by
  have hlog3_gt1 : (1 : ℝ) < Real.log 3 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_zero, Nat.factorial_succ, pow_zero, pow_one, one_pow,
      Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, abs_one] at hb
    have he3 : Real.exp 1 < 3 := by linarith [(abs_le.mp hb).2]
    have h := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at h
  have harg_nn : 0 ≤ (M : ℝ) * Real.log 3 := by positivity
  have hterm : ((M : ℝ) * Real.log 3) ^ (10 : ℕ) / (Nat.factorial 10 : ℝ) ≤
      Real.exp ((M : ℝ) * Real.log 3) := by
    have hsum := Real.sum_le_exp_of_nonneg harg_nn 11
    have hsingle : ((M : ℝ) * Real.log 3) ^ (10 : ℕ) / (Nat.factorial 10 : ℝ) ≤
        ∑ i ∈ Finset.range 11, ((M : ℝ) * Real.log 3) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => ((M : ℝ) * Real.log 3) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by decide))
    exact hsingle.trans hsum
  rw [exp_nat_mul_log 3 (by norm_num) M] at hterm
  have hle : (M : ℝ) ≤ (M : ℝ) * Real.log 3 := by
    have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    nlinarith only [hlog3_gt1, hMnn]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg M) hle 10)
    (by positivity)).trans hterm

end CollatzAnalytic.TwoLogWuPadeKappa9

/- APAF Bioinformatics | TwoLogWuPadeKappa9.lean | Approved | 2026-12-10 -/
