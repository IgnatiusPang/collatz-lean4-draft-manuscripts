/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import CollatzAnalytic.TwoLogMeasureSharp
import CollatzAnalytic.LcmBase2848Cert
import CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit

/-!
# 2D Beukers–Rhin Saddle, Gear-3 `L = 27720` Asymptotics, & Unconditional `κ = 13` Cycle Cap

Ports the symbolic Beukers–Rhin `κ = 13` linear-form measure to `stern-brocot-delta2-cycles`
(with the finite `L = 27720` Chebyshev certificate isolated in `CollatzAnalytic.LcmBase2848Cert`)
and bridges it directly to `iterShortcut` Collatz cycles:

1. **`beukers_rhin_2d_rational_kernel_identity`:**
   Exact evaluation `∫ x in 0..1, ∫ y in 0..1, 1 / (2 + x + y)^2 = 2 * log 3 - 3 * log 2`
   and Laurent kernel factorisation.
2. **`beukers_rhin_2d_kernel_saddle_upper_bound`:**
   Uniform 2D saddle bound `135 * x * (1 - x) * y * (1 - y) ≤ (2 + x + y)^2` on `[0, 1]^2`
   and `[2, 3]` kernel bound `989 * (u - 2) * (3 - u) ≤ 100 * u`.
3. **`linear_form_two_log_kappa13_unconditional`:**
   Sharpens `lcmUpTo n ≤ Clcm2848 * (2848 / 1000)^n` via `LcmBase2848Cert.lcmUpTo_27720_mul_le`,
   proving `∃ C₁₃ : ℝ, HasTwoLogMeasure 13 C₁₃`.
4. **`shortcut_cycle_kappa13_and_parametric_min_cap`:**
   Proves that for every `HasTwoLogMeasure κ C_κ`, any minimum-shifted positive `iterShortcut`
   cycle `(S, x_min)` satisfies `(x_min : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (κ + 1)`, yielding an
   unconditional `O(S^14)` ceiling `(x_min : ℝ) ≤ (C₁₃ / 3) * (S : ℝ) ^ 14`.
-/

namespace CollatzAnalytic

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic.LcmBase2848Cert
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.CycleWordFoundations

/-! ## 1. 2D Beukers–Rhin Kernel Integral & `[2, 3]` Saddle Bound -/

/-- Generic two-logarithm linear-form measure predicate (`HasTwoLogMeasure κ C_κ`). -/
def HasTwoLogMeasure (κ C_κ : ℝ) : Prop :=
  0 < κ ∧ 0 < C_κ ∧
    ∀ S A : ℕ, 1 ≤ S → A ≤ S →
      (1 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| * (C_κ * (S : ℝ) ^ κ)

/-- **Principal Declaration 1 (`beukers_rhin_2d_rational_kernel_identity`):**
Exact evaluation of the 2D Beukers–Rhin rational double integral
`∫ x in 0..1, ∫ y in 0..1, 1 / (2 + x + y)^2 = 2 * log 3 - 3 * log 2`
together with the Laurent polynomial power identity `((u - 2) * (3 - u))^n = (u - 2)^n * (3 - u)^n`. -/
theorem beukers_rhin_2d_rational_kernel_identity :
    (∫ x in (0 : ℝ)..1, (∫ y in (0 : ℝ)..1, (1 : ℝ) / (2 + x + y) ^ 2)) =
        2 * Real.log 3 - 3 * Real.log 2 ∧
      ∀ (n : ℕ) (u : ℝ), ((u - 2) * (3 - u)) ^ n = (u - 2) ^ n * (3 - u) ^ n := by
  refine ⟨?_, fun n u => mul_pow _ _ n⟩
  have hinner : ∀ x : ℝ, x ∈ Set.uIcc (0 : ℝ) 1 →
      (∫ y in (0 : ℝ)..1, (1 : ℝ) / (2 + x + y) ^ 2) = 1 / (2 + x) - 1 / (3 + x) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => -(1 : ℝ) / (2 + x + t)) ((1 : ℝ) / (2 + x + y) ^ 2) y := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num)] at hy
      have hpos' : y + (2 + x) ≠ 0 := by linarith [hx.1, hy.1]
      have hinv := ((hasDerivAt_id y).add_const (2 + x)).inv hpos'
      have hf : (fun t : ℝ => -(1 : ℝ) / (2 + x + t)) = (fun t : ℝ => -((t + (2 + x))⁻¹)) := by
        ext t; ring
      have hd : (1 : ℝ) / (2 + x + y) ^ 2 = -(-(1 : ℝ) / (y + (2 + x)) ^ 2) := by ring
      rw [hf, hd]
      exact hinv.neg
    have hint : IntervalIntegrable (fun y : ℝ => (1 : ℝ) / (2 + x + y) ^ 2)
        MeasureTheory.volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le (by norm_num)]
      refine ContinuousOn.div continuousOn_const
        ((continuousOn_const.add continuousOn_id).pow 2) fun y hy => ?_
      have hpos : (0 : ℝ) < 2 + x + y := by linarith [hx.1, hy.1]
      exact pow_ne_zero 2 hpos.ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  rw [intervalIntegral.integral_congr hinner]
  have houter_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.log (2 + t) - Real.log (3 + t))
        (1 / (2 + x) - 1 / (3 + x)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have h2 : x + 2 ≠ 0 := by linarith [hx.1]
    have h3 : x + 3 ≠ 0 := by linarith [hx.1]
    have hd2 : HasDerivAt (fun t : ℝ => Real.log (2 + t)) (1 / (2 + x)) x := by
      have hf2 : (fun t : ℝ => Real.log (2 + t)) = (fun t : ℝ => Real.log (t + 2)) := by
        ext t; ring_nf
      have hdv2 : (1 : ℝ) / (2 + x) = 1 / (x + 2) := by ring
      rw [hf2, hdv2]
      exact ((hasDerivAt_id x).add_const (2 : ℝ)).log h2
    have hd3 : HasDerivAt (fun t : ℝ => Real.log (3 + t)) (1 / (3 + x)) x := by
      have hf3 : (fun t : ℝ => Real.log (3 + t)) = (fun t : ℝ => Real.log (t + 3)) := by
        ext t; ring_nf
      have hdv3 : (1 : ℝ) / (3 + x) = 1 / (x + 3) := by ring
      rw [hf3, hdv3]
      exact ((hasDerivAt_id x).add_const (3 : ℝ)).log h3
    exact hd2.sub hd3
  have houter_int : IntervalIntegrable (fun x : ℝ => 1 / (2 + x) - 1 / (3 + x))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le (by norm_num)]
    refine ContinuousOn.sub
      (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
        fun x hx => (by linarith [hx.1] : (0 : ℝ) < 2 + x).ne')
      (ContinuousOn.div continuousOn_const (continuousOn_const.add continuousOn_id)
        fun x hx => (by linarith [hx.1] : (0 : ℝ) < 3 + x).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt houter_deriv houter_int]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    ring
  rw [show (2 : ℝ) + 1 = 3 by norm_num, show (3 : ℝ) + 1 = 4 by norm_num,
    add_zero, add_zero, hlog4]
  ring

/-- **Principal Declaration 2 (`beukers_rhin_2d_kernel_saddle_upper_bound`):**
Uniform 2D kernel saddle bound `135 * x * (1 - x) * y * (1 - y) ≤ (2 + x + y)^2` on `[0, 1]^2`
paired with the unconditional `[2, 3]` kernel inequality `989 * (u - 2) * (3 - u) ≤ 100 * u`. -/
theorem beukers_rhin_2d_kernel_saddle_upper_bound :
    (∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 →
      135 * x * (1 - x) * y * (1 - y) ≤ (2 + x + y) ^ 2) ∧
    (∀ u : ℝ, 2 ≤ u → u ≤ 3 → 989 * (u - 2) * (3 - u) ≤ 100 * u) := by
  constructor
  · intro x y hx0 hx1 hy0 hy1
    let s := x + y
    let p := x * y
    have hs0 : 0 ≤ s := add_nonneg hx0 hy0
    have hs2 : s ≤ 2 := by linarith
    have h4p : 4 * p ≤ s ^ 2 := by
      have : 0 ≤ (x - y) ^ 2 := sq_nonneg _
      dsimp [s, p]; linarith
    have hprod_id : x * (1 - x) * y * (1 - y) = p * (1 - s + p) := by
      dsimp [s, p]; ring
    have h1sp_nn : 0 ≤ 1 - s + p := by
      have : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)
      dsimp [s, p]; linarith
    have h1sp_le : 4 * (1 - s + p) ≤ (2 - s) ^ 2 := by linarith
    have h16_le : 16 * (x * (1 - x) * y * (1 - y)) ≤ (s * (2 - s)) ^ 2 := by
      rw [hprod_id]
      have hmul : (4 * p) * (4 * (1 - s + p)) ≤ s ^ 2 * (2 - s) ^ 2 :=
        mul_le_mul h4p h1sp_le (mul_nonneg (by norm_num) h1sp_nn) (sq_nonneg s)
      linarith
    have hquad_pos : 0 ≤ 581 * s ^ 2 - 962 * s + 400 := by
      have hsq : 0 ≤ (581 * s - 481) ^ 2 + 1039 := by positivity
      nlinarith
    have hlin_bd : 581 * (s * (2 - s)) ≤ 200 * (2 + s) := by linarith
    have hsq_bd : (581 * (s * (2 - s))) ^ 2 ≤ (200 * (2 + s)) ^ 2 :=
      sq_le_sq' (by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs2)]) hlin_bd
    nlinarith
  · intro u _ _
    have hsq : 0 ≤ (1978 * u - 4845) ^ 2 + 879 * 1 := by positivity
    nlinarith

/-! ## 2. Gear-3 `2848 / 1000` Asymptotic Dominance & `κ = 13` Linear-Form Bound -/

private theorem ratio27720_piece_q :
    evalFivePrime (91, 46, 26, 21, 11) * 291 * 1000 ^ 214 ≤ 2848 ^ 214 * 100 := by
  norm_num [evalFivePrime]

private theorem ratio27720_piece_r1 :
    evalFivePrime (16, 17, 16, 7, 20) * 1000 ^ 112 ≤ 2848 ^ 112 := by
  norm_num [evalFivePrime]

private theorem ratio27720_piece_r2 :
    evalFivePrime (20, 17, 19, 7, 21) * 1000 ^ 142 ≤ 2848 ^ 142 := by
  norm_num [evalFivePrime]

private lemma beukers_lhs_combine (e1 e2 e3 : ℕ × ℕ × ℕ × ℕ × ℕ) (w b k1 k2 k3 m1 m2 : ℕ) :
    (evalFivePrime e1 * w * b ^ k1) ^ m1 * (evalFivePrime e2 * b ^ k2) ^ m2 * (evalFivePrime e3 * b ^ k3) =
      evalFivePrime (e1.1 * m1 + e2.1 * m2 + e3.1, e1.2.1 * m1 + e2.2.1 * m2 + e3.2.1,
        e1.2.2.1 * m1 + e2.2.2.1 * m2 + e3.2.2.1, e1.2.2.2.1 * m1 + e2.2.2.2.1 * m2 + e3.2.2.2.1,
        e1.2.2.2.2 * m1 + e2.2.2.2.2 * m2 + e3.2.2.2.2) *
        w ^ m1 * b ^ (k1 * m1 + k2 * m2 + k3) := by
  rw [mul_pow, mul_pow, mul_pow, evalFivePrime_pow, evalFivePrime_pow, ← pow_mul, ← pow_mul]
  calc (evalFivePrime (e1.1 * m1, e1.2.1 * m1, e1.2.2.1 * m1, e1.2.2.2.1 * m1, e1.2.2.2.2 * m1) *
          w ^ m1 * b ^ (k1 * m1)) *
          (evalFivePrime (e2.1 * m2, e2.2.1 * m2, e2.2.2.1 * m2, e2.2.2.2.1 * m2, e2.2.2.2.2 * m2) *
            b ^ (k2 * m2)) *
          (evalFivePrime e3 * b ^ k3)
      = (evalFivePrime (e1.1 * m1, e1.2.1 * m1, e1.2.2.1 * m1, e1.2.2.2.1 * m1, e1.2.2.2.2 * m1) *
            evalFivePrime (e2.1 * m2, e2.2.1 * m2, e2.2.2.1 * m2, e2.2.2.2.1 * m2, e2.2.2.2.2 * m2) *
            evalFivePrime e3) *
          w ^ m1 * (b ^ (k1 * m1) * b ^ (k2 * m2) * b ^ k3) := by ring
    _ = _ := by rw [evalFivePrime_mul, evalFivePrime_mul, ← pow_add, ← pow_add]

private lemma beukers_rhs_combine (c d k1 k2 k3 m1 m2 : ℕ) :
    (c ^ k1 * d) ^ m1 * (c ^ k2) ^ m2 * c ^ k3 = c ^ (k1 * m1 + k2 * m2 + k3) * d ^ m1 := by
  rw [mul_pow, ← pow_mul, ← pow_mul]
  calc (c ^ (k1 * m1) * d ^ m1) * c ^ (k2 * m2) * c ^ k3
      = (c ^ (k1 * m1) * c ^ (k2 * m2) * c ^ k3) * d ^ m1 := by ring
    _ = _ := by rw [← pow_add, ← pow_add]

private theorem ratio27720_dom_step :
    ratio27720 * 291 ^ 126 * 1000 ^ 27666 ≤ 2848 ^ 27666 * 100 ^ 126 := by
  have hq : (evalFivePrime (91, 46, 26, 21, 11) * 291 * 1000 ^ 214) ^ 126 ≤
      (2848 ^ 214 * 100) ^ 126 := Nat.pow_le_pow_left ratio27720_piece_q 126
  have hr1 : (evalFivePrime (16, 17, 16, 7, 20) * 1000 ^ 112) ^ 5 ≤
      (2848 ^ 112) ^ 5 := Nat.pow_le_pow_left ratio27720_piece_r1 5
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul hq hr1) ratio27720_piece_r2
  have hL := beukers_lhs_combine (91, 46, 26, 21, 11) (16, 17, 16, 7, 20) (20, 17, 19, 7, 21)
    291 1000 214 112 142 126 5
  have hL_eq :
      evalFivePrime (91 * 126 + 16 * 5 + 20, 46 * 126 + 17 * 5 + 17,
        26 * 126 + 16 * 5 + 19, 21 * 126 + 7 * 5 + 7, 11 * 126 + 20 * 5 + 21) *
        291 ^ 126 * 1000 ^ (214 * 126 + 112 * 5 + 142) =
      ratio27720 * 291 ^ 126 * 1000 ^ 27666 :=
    congrArg₂ (· * ·)
      (congrArg (· * 291 ^ 126) (congrArg evalFivePrime (by decide)))
      (congrArg (1000 ^ ·) (by decide))
  have hR := beukers_rhs_combine 2848 100 214 112 142 126 5
  have hR_eq : 2848 ^ (214 * 126 + 112 * 5 + 142) * 100 ^ 126 = 2848 ^ 27666 * 100 ^ 126 :=
    congrArg (· * 100 ^ 126) (congrArg (2848 ^ ·) (by decide))
  rw [hL, hL_eq, hR, hR_eq] at hmul
  exact hmul

private theorem beukers_poly54_base_piece : (47756 * 531 + 1 : ℕ) * 1000 ^ 17 ≤ 2848 ^ 17 := by
  norm_num

private lemma beukers_pow_combine_base {A b c k m r : ℕ} (h1 : A * b ^ k ≤ c ^ k) (h2 : b ≤ c) :
    A ^ m * b ^ (k * m + r) ≤ c ^ (k * m + r) := by
  have hm := Nat.pow_le_pow_left h1 m
  rw [mul_pow, ← pow_mul, ← pow_mul] at hm
  have hr := Nat.pow_le_pow_left h2 r
  calc A ^ m * b ^ (k * m + r)
      = (A ^ m * b ^ (k * m)) * b ^ r := by rw [pow_add, mul_assoc]
    _ ≤ c ^ (k * m) * c ^ r := Nat.mul_le_mul hm hr
    _ = c ^ (k * m + r) := by rw [← pow_add]

private theorem beukers_poly54_base : (47756 * 531 + 1 : ℕ) ^ 54 * 1000 ^ 955 ≤ 2848 ^ 955 := by
  have h := beukers_pow_combine_base (m := 54) (r := 37) beukers_poly54_base_piece (by decide : 1000 ≤ 2848)
  have hexp : 17 * 54 + 37 = 955 := by decide
  rw [hexp] at h
  exact h

private theorem beukers_poly54_step : 2 ^ 54 * 1000 ^ 54 ≤ 2848 ^ 54 := by
  norm_num

private theorem beukers_poly54_all {T : ℕ} (hT : 531 ≤ T) :
    (47756 * T + 1) ^ 54 * 1000 ^ (54 * T - 27719) ≤ 2848 ^ (54 * T - 27719) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hT
  clear hT
  induction k with
  | zero =>
    have h01 : 531 + 0 = 531 := by omega
    have h02 : 54 * 531 - 27719 = 955 := by decide
    rw [h01, h02]
    exact beukers_poly54_base
  | succ k ih =>
    have hm1 : 47756 * (531 + (k + 1)) + 1 ≤ 2 * (47756 * (531 + k) + 1) := by omega
    have hm54 : (47756 * (531 + (k + 1)) + 1) ^ 54 ≤ 2 ^ 54 * (47756 * (531 + k) + 1) ^ 54 := by
      calc (47756 * (531 + (k + 1)) + 1) ^ 54
          ≤ (2 * (47756 * (531 + k) + 1)) ^ 54 := Nat.pow_le_pow_left hm1 54
        _ = 2 ^ 54 * (47756 * (531 + k) + 1) ^ 54 := by rw [mul_pow]
    have hexp : 54 * (531 + (k + 1)) - 27719 = (54 * (531 + k) - 27719) + 54 := by omega
    rw [hexp, pow_add, pow_add]
    calc (47756 * (531 + (k + 1)) + 1) ^ 54 * (1000 ^ (54 * (531 + k) - 27719) * 1000 ^ 54)
        ≤ (2 ^ 54 * (47756 * (531 + k) + 1) ^ 54) * (1000 ^ (54 * (531 + k) - 27719) * 1000 ^ 54) :=
          Nat.mul_le_mul_right _ hm54
      _ = ((47756 * (531 + k) + 1) ^ 54 * 1000 ^ (54 * (531 + k) - 27719)) * (2 ^ 54 * 1000 ^ 54) := by
          ring
      _ ≤ 2848 ^ (54 * (531 + k) - 27719) * 2848 ^ 54 := Nat.mul_le_mul ih beukers_poly54_step

private theorem beukers_cheb27720_dom_all {T : ℕ} (hT : 531 ≤ T) :
    ((291 / 100 : ℝ) ^ (126 * T)) *
        (((47756 * T + 1) ^ 54 * ratio27720 ^ T : ℕ) : ℝ) ≤
      (2848 / 1000 : ℝ) ^ (27720 * T - 27719) := by
  have h1 : ((ratio27720 : ℝ) ^ T * (291 / 100 : ℝ) ^ (126 * T)) ≤ (2848 / 1000 : ℝ) ^ (27666 * T) := by
    have hpow := Nat.pow_le_pow_left ratio27720_dom_step T
    have hpowR : ((ratio27720 * 291 ^ 126 * 1000 ^ 27666) ^ T : ℝ) ≤
        ((2848 ^ 27666 * 100 ^ 126) ^ T : ℝ) := by
      exact_mod_cast hpow
    rw [div_pow, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hLpow : ((ratio27720 : ℝ) * 291 ^ 126 * 1000 ^ 27666) ^ T =
        (ratio27720 : ℝ) ^ T * 291 ^ (126 * T) * 1000 ^ (27666 * T) := by
      simp only [mul_pow, ← pow_mul]
    have hRpow : ((2848 : ℝ) ^ 27666 * 100 ^ 126) ^ T =
        2848 ^ (27666 * T) * 100 ^ (126 * T) := by
      simp only [mul_pow, ← pow_mul]
    rw [hLpow, hRpow] at hpowR
    linarith
  have h2R : (((47756 * T + 1) ^ 54 : ℕ) : ℝ) ≤ (2848 / 1000 : ℝ) ^ (54 * T - 27719) := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact_mod_cast beukers_poly54_all hT
  have hexp : 27666 * T + (54 * T - 27719) = 27720 * T - 27719 := by omega
  calc (291 / 100 : ℝ) ^ (126 * T) * (((47756 * T + 1) ^ 54 * ratio27720 ^ T : ℕ) : ℝ)
      = ((ratio27720 : ℝ) ^ T * (291 / 100 : ℝ) ^ (126 * T)) * (((47756 * T + 1) ^ 54 : ℕ) : ℝ) := by
          push_cast; ring
    _ ≤ (2848 / 1000 : ℝ) ^ (27666 * T) * (2848 / 1000 : ℝ) ^ (54 * T - 27719) :=
          mul_le_mul h1 h2R (by positivity) (by positivity)
    _ = (2848 / 1000 : ℝ) ^ (27720 * T - 27719) := by rw [← pow_add, hexp]

noncomputable def Clcm2848 : ℝ := (2910 / 2848 : ℝ) ^ (27720 * 531)

private lemma clcm2848_ge_one : (1 : ℝ) ≤ Clcm2848 := by
  unfold Clcm2848
  exact one_le_pow₀ (by norm_num)

/-- Gear-3 sharp `lcmUpTo` bound for all `n : ℕ`: `lcm(1, ..., n) ≤ Clcm2848 * (2848 / 1000) ^ n`. -/
lemma lcmUpTo_le_2848_div_1000_pow (n : ℕ) :
    (lcmUpTo n : ℝ) ≤ Clcm2848 * (2848 / 1000 : ℝ) ^ n := by
  rcases le_or_gt n (27720 * 531) with hn_small | hn_big
  · have h291 := lcmUpTo_le_291_div_100_pow_tight n
    have hratio : (291 / 100 : ℝ) ^ n ≤ Clcm2848 * (2848 / 1000 : ℝ) ^ n := by
      have h1 : (2910 / 2848 : ℝ) ^ n ≤ Clcm2848 := by
        unfold Clcm2848
        exact pow_le_pow_right₀ (by norm_num) hn_small
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2848 / 1000 : ℝ) ^ n)
      refine le_trans ?_ h2
      rw [← mul_pow]
      have heq : (291 / 100 : ℝ) = (2910 / 2848 : ℝ) * (2848 / 1000 : ℝ) := by norm_num
      rw [heq]
    exact h291.trans hratio
  · set T := (n + 27719) / 27720
    have hT : 531 ≤ T := by dsimp [T]; omega
    have hn_le : n ≤ 27720 * T := by dsimp [T]; omega
    have hexp_le : 27720 * T - 27719 ≤ n := by dsimp [T]; omega
    have h_lcm := le_trans (lcmUpTo_mono hn_le) (lcmUpTo_27720_mul_le T)
    have h_head := lcmUpTo_le_291_div_100_pow_tight (126 * T)
    have h_lcmR : (lcmUpTo n : ℝ) ≤
        (lcmUpTo (126 * T) : ℝ) * (((47756 * T + 1) ^ 54 * ratio27720 ^ T : ℕ) : ℝ) := by
      exact_mod_cast h_lcm
    have h_step := beukers_cheb27720_dom_all hT
    have h_mul := mul_le_mul_of_nonneg_right h_head
      (by positivity : (0 : ℝ) ≤ (((47756 * T + 1) ^ 54 * ratio27720 ^ T : ℕ) : ℝ))
    have h_pow : (2848 / 1000 : ℝ) ^ (27720 * T - 27719) ≤ (2848 / 1000 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) hexp_le
    have h_nocl : (lcmUpTo n : ℝ) ≤ (2848 / 1000 : ℝ) ^ n :=
      h_lcmR.trans (h_mul.trans (h_step.trans h_pow))
    have h_add : (2848 / 1000 : ℝ) ^ n ≤ Clcm2848 * (2848 / 1000 : ℝ) ^ n :=
      le_mul_of_one_le_left (by positivity) clcm2848_ge_one
    exact h_nocl.trans h_add

private noncomputable def D6Beukers : ℝ := (2848 / 1000 : ℝ) ^ 6
private noncomputable def QBeukers : ℝ := (D6Beukers * 237081600) ^ 2
private noncomputable def σBeukers : ℝ := (3815 / D6Beukers) ^ 2

private lemma d6_beukers_bound : 11 / 8 * (D6Beukers / 3815) ≤ 1 := by
  unfold D6Beukers; norm_num

private lemma twoq_growth_beukers {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (hlcm : ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n) (n : ℕ) :
    |(twoq n : ℝ)| ≤ (C_lcm * D6Beukers * 237081600) * QBeukers ^ n := by
  have _hcl_nn : 0 ≤ C_lcm := le_trans zero_le_one hcl
  unfold twoq
  rw [abs_of_nonneg (by positivity)]
  have h1 := hlcm (6 * (2 * n + 1))
  have h2 : (twoQ (2 * n + 1) : ℝ) ≤ (237081600 : ℝ) ^ (2 * n + 1) := by
    exact_mod_cast twoQ_le (2 * n + 1)
  push_cast
  calc (lcmUpTo (6 * (2 * n + 1)) : ℝ) * (twoQ (2 * n + 1) : ℝ)
      ≤ (C_lcm * (2848 / 1000 : ℝ) ^ (6 * (2 * n + 1))) * (237081600 : ℝ) ^ (2 * n + 1) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = (C_lcm * D6Beukers * 237081600) * QBeukers ^ n := by
        unfold QBeukers D6Beukers
        rw [pow_mul, mul_assoc C_lcm, ← mul_pow ((2848 / 1000 : ℝ) ^ 6) 237081600 (2 * n + 1),
          ← pow_mul, pow_succ]
        ring

private lemma two_err_bound_beukers {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (hlcm : ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n)
    (ν : ℕ) (x m : ℝ) (hx : |x| ≤ m * (1 / 3815 : ℝ) ^ ν) (hm : m ≤ 11 / 8) :
    (lcmUpTo (6 * ν) : ℝ) * |x| ≤ C_lcm * (11 / 8) * (D6Beukers / 3815 : ℝ) ^ ν := by
  have _hcl_nn : 0 ≤ C_lcm := le_trans zero_le_one hcl
  have h1 := hlcm (6 * ν)
  have hp : (0 : ℝ) ≤ (1 / 3815 : ℝ) ^ ν := by positivity
  have h2 : |x| ≤ 11 / 8 * (1 / 3815 : ℝ) ^ ν :=
    le_trans hx (mul_le_mul_of_nonneg_right hm hp)
  calc (lcmUpTo (6 * ν) : ℝ) * |x|
      ≤ (C_lcm * (2848 / 1000 : ℝ) ^ (6 * ν)) * (11 / 8 * (1 / 3815 : ℝ) ^ ν) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = C_lcm * (11 / 8) * (D6Beukers / 3815 : ℝ) ^ ν := by
        unfold D6Beukers
        rw [pow_mul, show (2848 / 1000 : ℝ) ^ 6 / 3815 = (2848 / 1000 : ℝ) ^ 6 * (1 / 3815) by ring,
          mul_pow]
        ring

private lemma two_decay_form_beukers {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (n : ℕ) (y : ℝ)
    (hy : y ≤ C_lcm * (11 / 8) * (D6Beukers / 3815 : ℝ) ^ (2 * n + 1)) :
    y ≤ C_lcm / σBeukers ^ n := by
  have hsig : σBeukers ^ n = ((D6Beukers / 3815 : ℝ) ^ (2 * n))⁻¹ := by
    unfold σBeukers
    rw [pow_mul, ← inv_pow]
    congr 1
    rw [← inv_pow, inv_div]
  have _hcl_nn : 0 ≤ C_lcm := le_trans zero_le_one hcl
  have hpow : (0 : ℝ) ≤ C_lcm * (D6Beukers / 3815 : ℝ) ^ (2 * n) := by
    unfold D6Beukers; positivity
  rw [hsig, div_inv_eq_mul]
  calc y ≤ C_lcm * (11 / 8) * (D6Beukers / 3815 : ℝ) ^ (2 * n + 1) := hy
    _ = (11 / 8 * (D6Beukers / 3815)) * (C_lcm * (D6Beukers / 3815 : ℝ) ^ (2 * n)) := by
        rw [pow_succ]; ring
    _ ≤ 1 * (C_lcm * (D6Beukers / 3815 : ℝ) ^ (2 * n)) :=
        mul_le_mul_of_nonneg_right d6_beukers_bound hpow
    _ = C_lcm * (D6Beukers / 3815 : ℝ) ^ (2 * n) := one_mul _

private lemma twop_decay_beukers {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (hlcm : ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n) (n : ℕ) :
    |(twoq n : ℝ) * Real.log 2 - (twop n : ℝ)| ≤ C_lcm / σBeukers ^ n := by
  apply two_decay_form_beukers hcl
  rw [twop_spec, abs_neg, abs_mul, abs_of_pos (lcm_cast_pos _)]
  apply two_err_bound_beukers hcl hlcm (2 * n + 1) _ (7 / 8) _ (by norm_num)
  have h1 := twoJ1_abs_le_3815 (2 * n + 1)
  have h2 := twoJ2_abs_le_3815 (2 * n + 1)
  have h3 := abs_add_le (twoJ1 (2 * n + 1)) (2 * twoJ2 (2 * n + 1))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h3
  linarith

private lemma twor_decay_beukers {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (hlcm : ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n) (n : ℕ) :
    |(twoq n : ℝ) * Real.log 3 - (twor n : ℝ)| ≤ C_lcm / σBeukers ^ n := by
  apply two_decay_form_beukers hcl
  rw [twor_spec, abs_neg, abs_mul, abs_of_pos (lcm_cast_pos _)]
  apply two_err_bound_beukers hcl hlcm (2 * n + 1) _ (11 / 8) _ le_rfl
  have h1 := twoJ1_abs_le_3815 (2 * n + 1)
  have h2 := twoJ2_abs_le_3815 (2 * n + 1)
  have h3 := abs_add_le (2 * twoJ1 (2 * n + 1)) (3 * twoJ2 (2 * n + 1))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
  linarith

private lemma q_beukers_le_sigma_13 : QBeukers ≤ σBeukers ^ 13 := by
  unfold QBeukers σBeukers
  have h13 : D6Beukers * 237081600 ≤ (3815 / D6Beukers) ^ 13 := by
    rw [div_pow, le_div_iff₀ (by unfold D6Beukers; positivity)]
    unfold D6Beukers
    have hnum : (2848 : ℝ) ^ 84 * 237081600 ≤ 3815 ^ 13 * 1000 ^ 84 := by norm_num
    have hdiv : ((2848 : ℝ) / 1000) ^ 84 * 237081600 ≤ 3815 ^ 13 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    calc ((2848 / 1000 : ℝ) ^ 6 * 237081600) * ((2848 / 1000 : ℝ) ^ 6) ^ 13
        = ((2848 / 1000 : ℝ) ^ 6 * ((2848 / 1000 : ℝ) ^ 6) ^ 13) * 237081600 := by ring
      _ = ((2848 : ℝ) / 1000) ^ 84 * 237081600 := by
          rw [← pow_mul, ← pow_add, show 6 + 6 * 13 = 84 by decide]
      _ ≤ 3815 ^ 13 := hdiv
  have hsq : (D6Beukers * 237081600) ^ 2 ≤ ((3815 / D6Beukers) ^ 13) ^ 2 := by
    refine pow_le_pow_left₀ ?_ h13 2
    unfold D6Beukers; positivity
  rw [← pow_mul, mul_comm 13 2, pow_mul] at hsq
  exact hsq

private lemma exists_lcm_2848 :
    ∃ C_lcm : ℝ, 1 ≤ C_lcm ∧ ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n :=
  ⟨Clcm2848, clcm2848_ge_one, lcmUpTo_le_2848_div_1000_pow⟩

/-- **Principal Declaration 3 (`linear_form_two_log_kappa13_unconditional`):**
Unconditional sharpening `κ = 14 → 13` for `|S * log 2 - A * log 3|` using Gear-3 `L = 27720`
(`b = 2848 / 1000`). -/
theorem linear_form_two_log_kappa13_unconditional :
    ∃ C₁₃ : ℝ, HasTwoLogMeasure 13 C₁₃ := by
  obtain ⟨C_lcm, hcl, hlcm⟩ := exists_lcm_2848
  have hcl_pos : 0 < C_lcm := lt_of_lt_of_le zero_lt_one hcl
  have hD6_pos : 0 < D6Beukers := by unfold D6Beukers; positivity
  have hσ : (1 : ℝ) < σBeukers := by unfold σBeukers D6Beukers; norm_num
  have hQ : (1 : ℝ) ≤ QBeukers := by unfold QBeukers D6Beukers; norm_num
  have hc1 : 1 ≤ 4 * C_lcm := by linarith
  let C0 : ℝ := C_lcm * D6Beukers * 237081600
  have hC0 : 0 < C0 := mul_pos (mul_pos hcl_pos hD6_pos) (by norm_num)
  let approx : Approximants C0 C_lcm QBeukers σBeukers :=
    { q := twoq
      p := twop
      r := twor
      growth := twoq_growth_beukers hcl hlcm
      decay2 := twop_decay_beukers hcl hlcm
      decay3 := twor_decay_beukers hcl hlcm
      nondeg := two_nondeg }
  let C₁₃ : ℝ := 2 * C0 * (4 * C_lcm * σBeukers ^ 2) ^ 13
  have hσ_pos : 0 < σBeukers := lt_trans zero_lt_one hσ
  have hC₁₃_pos : 0 < C₁₃ :=
    mul_pos (mul_pos two_pos hC0)
      (pow_pos (mul_pos (mul_pos (by norm_num) hcl_pos) (sq_pos_of_pos hσ_pos)) 13)
  refine ⟨C₁₃, by norm_num, hC₁₃_pos, fun S A hS hAS => ?_⟩
  have h := linear_form_poly_bound approx hσ hQ hC0 hc1 13
    q_beukers_le_sigma_13 S A hS hAS
  rw [show (S : ℝ) ^ (13 : ℝ) = (S : ℝ) ^ (13 : ℕ) by norm_cast]
  exact h

/-! ## 3. Parametric & Unconditional `κ = 13` (`O(S^14)`) Shortcut Cycle Minimum Cap -/

private lemma real_log_three_lt_five_thirds : Real.log 3 < 5 / 3 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    have := Real.add_one_le_exp (1 / 2 : ℝ)
    linarith
  have hcube : (3 / 2 : ℝ) ^ (3 : ℕ) ≤ (Real.exp (1 / 2)) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) h1 3
  have hexp32 : (Real.exp (1 / 2)) ^ (3 : ℕ) = Real.exp (3 / 2) := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h3_lt : (3 : ℝ) < Real.exp (3 / 2) := by linarith
  have hlog : Real.log 3 < Real.log (Real.exp (3 / 2)) :=
    Real.log_lt_log (by norm_num) h3_lt
  rw [Real.log_exp] at hlog
  linarith

/-- **Principal Declaration 4 (`shortcut_cycle_kappa13_and_parametric_min_cap`):**
1. Under any `HasTwoLogMeasure κ C_κ`, every minimum-shifted positive `iterShortcut` cycle `(S, x_min)`
   obeys `(x_min : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (κ + 1)`.
2. Instantiating `κ = 13` unconditionally yields `(x_min : ℝ) ≤ (C₁₃ / 3) * (S : ℝ) ^ 14`. -/
theorem shortcut_cycle_kappa13_and_parametric_min_cap :
    (∀ κ C_κ : ℝ, HasTwoLogMeasure κ C_κ →
      ∀ S x_min : ℕ, 1 ≤ S → 1 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        (x_min : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (κ + 1)) ∧
    (∃ C₁₃ : ℝ, 0 < C₁₃ ∧
      ∀ S x_min : ℕ, 1 ≤ S → 1 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        (x_min : ℝ) ≤ (C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)) := by
  have hparam : ∀ κ C_κ : ℝ, HasTwoLogMeasure κ C_κ →
      ∀ S x_min : ℕ, 1 ≤ S → 1 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        (x_min : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (κ + 1) := by
    intro κ C_κ ⟨_, hC_pos, hmeas⟩ S x_min hS hx1 hcyc hmin
    have hnc := nonconvergent_slice_subquadratic_min_and_barina_cutoff S x_min 0 hS hx1 hcyc hmin
    set m := shortcutOnes (parityVec S x_min)
    have hgap_pos : 0 < Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) := hnc.1.2.1
    have hgap_hi : Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ) < 1 / (5 * (x_min : ℝ)) := by
      simpa [iterShortcut] using hnc.1.2.2
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog2_lt_log3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
    have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    have hx_posR : (0 : ℝ) < (x_min : ℝ) := by exact_mod_cast hx1
    have hm_le_S : m ≤ S := by
      have hdiv_lt1 : Real.log 2 / Real.log 3 < 1 := (div_lt_one hlog3_pos).mpr hlog2_lt_log3
      have hmS_lt1 : (m : ℝ) / (S : ℝ) < 1 := by linarith
      have hm_lt_SR : (m : ℝ) < (S : ℝ) := (div_lt_one hS_posR).mp hmS_lt1
      exact Nat.le_of_lt (by exact_mod_cast hm_lt_SR)
    have hlin_pos : 0 < (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
      have hmul := mul_pos (mul_pos hS_posR hlog3_pos) hgap_pos
      have heq : (S : ℝ) * Real.log 3 * (Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ)) =
          (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
        field_simp [hS_posR.ne', hlog3_pos.ne']
      linarith
    have hlin_lt : (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 < (S : ℝ) / (3 * (x_min : ℝ)) := by
      have hmul := mul_lt_mul_of_pos_left hgap_hi (mul_pos hS_posR hlog3_pos)
      have heqL : (S : ℝ) * Real.log 3 * (Real.log 2 / Real.log 3 - (m : ℝ) / (S : ℝ)) =
          (S : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 := by
        field_simp [hS_posR.ne', hlog3_pos.ne']
      rw [heqL] at hmul
      have hlog3_lt := real_log_three_lt_five_thirds
      have hrhs : (S : ℝ) * Real.log 3 * (1 / (5 * (x_min : ℝ))) <
          (S : ℝ) * (5 / 3) * (1 / (5 * (x_min : ℝ))) := by
        have h1 : (S : ℝ) * Real.log 3 < (S : ℝ) * (5 / 3) :=
          mul_lt_mul_of_pos_left hlog3_lt hS_posR
        exact mul_lt_mul_of_pos_right h1 (by positivity)
      have hrhs_eq : (S : ℝ) * (5 / 3) * (1 / (5 * (x_min : ℝ))) = (S : ℝ) / (3 * (x_min : ℝ)) := by
        field_simp [hx_posR.ne']
      linarith
    have hmeas_SA := hmeas S m hS hm_le_S
    rw [abs_of_pos hlin_pos] at hmeas_SA
    have hSk_pos : (0 : ℝ) < (S : ℝ) ^ κ := Real.rpow_pos_of_pos hS_posR _
    have hCS_pos : 0 < C_κ * (S : ℝ) ^ κ := mul_pos hC_pos hSk_pos
    have hprod_lt : (1 : ℝ) < ((S : ℝ) / (3 * (x_min : ℝ))) * (C_κ * (S : ℝ) ^ κ) :=
      lt_of_le_of_lt hmeas_SA (mul_lt_mul_of_pos_right hlin_lt hCS_pos)
    have hcross : 3 * (x_min : ℝ) < (S : ℝ) * (C_κ * (S : ℝ) ^ κ) := by
      have h3x : (0 : ℝ) < 3 * (x_min : ℝ) := by positivity
      have hmul := mul_lt_mul_of_pos_left hprod_lt h3x
      have heq : 3 * (x_min : ℝ) * (((S : ℝ) / (3 * (x_min : ℝ))) * (C_κ * (S : ℝ) ^ κ)) =
          (S : ℝ) * (C_κ * (S : ℝ) ^ κ) := by
        field_simp [h3x.ne']
      linarith
    have hpow_comb : (S : ℝ) * (C_κ * (S : ℝ) ^ κ) = C_κ * (S : ℝ) ^ (κ + 1) := by
      rw [Real.rpow_add hS_posR, Real.rpow_one]
      ring
    linarith
  rcases linear_form_two_log_kappa13_unconditional with ⟨C₁₃, h13⟩
  refine ⟨hparam, C₁₃, h13.2.1, fun S x_min hS hx1 hcyc hmin => ?_⟩
  simpa [show (13 : ℝ) + 1 = 14 by norm_num] using hparam 13 C₁₃ h13 S x_min hS hx1 hcyc hmin

end CollatzAnalytic

/- APAF Bioinformatics | TwoLogPadeBeukersSharp.lean | Approved | 2026-12-07 -/
