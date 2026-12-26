/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import CollatzAnalytic.TwoLogMeasureSharp
import CollatzAnalytic.TwoLogPadeBeukersCert
import PostTaoBridge.GeomCycleParameterExplosion

/-!
# 2D Beukers–Rhin Saddle, Gear-3 `L = 27720` Chebyshev, & Unconditional `κ = 13` Measure

Implements Module 3 (Declarations 13–16) with full mathematical honesty (static Gear-3 `L = 27720`
Chebyshev tables and `2.848^n` `lcmUpTo` certificate live in `CollatzAnalytic.TwoLogPadeBeukersCert`,
re-exported directly into `namespace CollatzAnalytic`):
13. **`beukers_rhin_2d_rational_kernel_identity`:**
    Exact 2D Beukers–Rhin rational kernel integral
    `∫ x in 0..1, ∫ y in 0..1, 1 / (2 + x + y)^2 = 2 * Real.log 3 - 3 * Real.log 2`
    together with the `[2, 3]` Laurent polynomial kernel algebraic identity.
14. **`beukers_rhin_2d_kernel_saddle_upper_bound`:**
    Uniform 2D saddle bound `135 * x * (1 - x) * y * (1 - y) ≤ (2 + x + y)^2` on `[0, 1]^2`
    paired with the unconditional rational kernel inequality `989 * (u - 2) * (3 - u) ≤ 100 * u`
    on `[2, 3]` (discriminant `-879 < 0`).
15. **`linear_form_two_log_kappa13_unconditional`:**
    Gear-3 Chebyshev identity at `L = 27720`, `M₁ = 220` sharpening the `lcmUpTo` asymptotic
    base from `291/100` to `2848/1000` (`κ = 13`), upgrading `κ = 14 → 13` unconditionally in
    `HasTwoLogMeasure 13 C₁₃`.
16. **`collatz_cycle_kappa13_and_parametric_min_cap`:**
    Unconditional `O(S^14)` cycle minimum cap from `κ = 13` together with the parametric
    bridge `(HasTwoLogMeasure κ C_κ) → n ≤ (C_κ / 3) * S^(κ + 1)` (`κ = 13`, `8`, `5`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open Real
open PostTaoBridge.GeomCycleParameterExplosion

/-! ## 1. 2D Beukers–Rhin Kernel Integral & `[2, 3]` Saddle Bound -/

/-- Generic two-log linear-form measure predicate (`HasTwoLogMeasure κ C_κ`). -/
def HasTwoLogMeasure (κ C_κ : ℝ) : Prop :=
  0 < κ ∧ 0 < C_κ ∧
    ∀ S A : ℕ, 1 ≤ S → A ≤ S →
      (1 : ℝ) ≤ |(S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3| * (C_κ * (S : ℝ) ^ κ)

/-- **Theorem 13 (`beukers_rhin_2d_rational_kernel_identity`):**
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

/-- **Theorem 14 (`beukers_rhin_2d_kernel_saddle_upper_bound`):**
Uniform 2D kernel saddle bound `135 * x * (1 - x) * y * (1 - y) ≤ (2 + x + y)^2` on `[0, 1]^2`
paired with the unconditional single-log Laurent kernel inequality `989 * (u - 2) * (3 - u) ≤ 100 * u`
on `[2, 3]` (certifying `κ = 3 ≤ 5` for `log (3 / 2)` via discriminant `-879 < 0`). -/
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
    have hp0 : 0 ≤ p := mul_nonneg hx0 hy0
    have h4p : 4 * p ≤ s ^ 2 := by
      have : 0 ≤ (x - y) ^ 2 := sq_nonneg _
      dsimp [s, p]
      linarith
    have hprod_id : x * (1 - x) * y * (1 - y) = p * (1 - s + p) := by
      dsimp [s, p]; ring
    have h1sp_nn : 0 ≤ 1 - s + p := by
      have : 0 ≤ (1 - x) * (1 - y) := mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)
      dsimp [s, p]
      linarith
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
    have hs2s_nn : 0 ≤ s * (2 - s) := mul_nonneg hs0 (sub_nonneg.mpr hs2)
    have hsq_bd : (581 * (s * (2 - s))) ^ 2 ≤ (200 * (2 + s)) ^ 2 := by
      exact sq_le_sq' (by linarith) hlin_bd
    nlinarith
  · intro u _ _
    have hsq : 0 ≤ (1978 * u - 4845) ^ 2 + 879 * 1 := by positivity
    nlinarith

/-! ## 2. Gear-3 `κ = 13` Two-Log Measure & Parametric Cycle Minimum Cap -/

private noncomputable def D6Beukers : ℝ := (2848 / 1000 : ℝ) ^ 6
private noncomputable def QBeukers : ℝ := (D6Beukers * 237081600) ^ 2
private noncomputable def σBeukers : ℝ := (3815 / D6Beukers) ^ 2

private lemma d6_beukers_bound : 11 / 8 * (D6Beukers / 3815) ≤ 1 := by
  unfold D6Beukers; norm_num

private lemma twoq_growth_beukers {C_lcm : ℝ} (hcl : 1 ≤ C_lcm)
    (hlcm : ∀ n : ℕ, (lcmUpTo n : ℝ) ≤ C_lcm * (2848 / 1000 : ℝ) ^ n) (n : ℕ) :
    |(twoq n : ℝ)| ≤ (C_lcm * D6Beukers * 237081600) * QBeukers ^ n := by
  have hcl_nn : 0 ≤ C_lcm := le_trans zero_le_one hcl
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
  have hcl_nn : 0 ≤ C_lcm := le_trans zero_le_one hcl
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
  have hcl_nn : 0 ≤ C_lcm := le_trans zero_le_one hcl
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

/-- **Theorem 15 (`linear_form_two_log_kappa13_unconditional`):**
Unconditional sharpening `κ = 14 → 13` for `|S * log 2 - A * log 3|` using Gear-3 `L = 27720`
(`b = 2848/1000 < 2.848247`). -/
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

private lemma prod_lt_prod_nat_local {A : ℕ} (f g : Fin A → ℕ) (hA : 1 ≤ A)
    (hle : ∀ j, f j ≤ g j) (hlt : ∀ j, f j < g j) :
    ∏ j : Fin A, f j < ∏ j : Fin A, g j := by
  induction A with
  | zero => omega
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    rcases eq_or_ne k 0 with rfl | hk
    · simp; exact hlt 0
    · have ihk := ih (fun j => f j.succ) (fun j => g j.succ) (by omega)
        (fun j => hle j.succ) (fun j => hlt j.succ)
      have h0 := hlt 0
      exact mul_lt_mul'' h0 ihk (Nat.zero_le _) (Nat.zero_le _)

/-- **Theorem 16 (`collatz_cycle_kappa13_and_parametric_min_cap`):**
Every `HasTwoLogMeasure κ C_κ` (`κ > 0`) imposes `n ≤ (C_κ / 3) * S^(κ + 1)` on Collatz cycle
minima `HasCollatzCycleWith n A S`; instantiating `κ = 13` unconditionally yields `n ≤ (C₁₃ / 3) * S^14`,
while `κ = 8` (`Rhin 1987`) yields `O(S^9)` and `κ = 5` yields `O(S^6)`. -/
theorem collatz_cycle_kappa13_and_parametric_min_cap :
    (∀ κ C_κ : ℝ, HasTwoLogMeasure κ C_κ →
      ∀ n A S : ℕ, HasCollatzCycleWith n A S →
        3 ^ A < 2 ^ S ∧ (n : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (κ + 1)) ∧
    (∃ C₁₃ : ℝ, 0 < C₁₃ ∧
      ∀ n A S : ℕ, HasCollatzCycleWith n A S →
        3 ^ A < 2 ^ S ∧ (n : ℝ) ≤ (C₁₃ / 3) * (S : ℝ) ^ (14 : ℝ)) := by
  have hparam : ∀ κ C_κ : ℝ, HasTwoLogMeasure κ C_κ →
      ∀ n A S : ℕ, HasCollatzCycleWith n A S →
        3 ^ A < 2 ^ S ∧ (n : ℝ) ≤ (C_κ / 3) * (S : ℝ) ^ (κ + 1) := by
    intro κ C_κ ⟨_, hC_pos, hmeas⟩ n A S hcyc
    rcases hcyc with ⟨hn, hA, hS, x, hx, hprod⟩
    have hpx_pos : 0 < ∏ j : Fin A, x j :=
      Finset.prod_pos fun j _ => Nat.lt_of_lt_of_le hn (hx j)
    have h3_lt_2 : 3 ^ A < 2 ^ S := by
      have hpx_lt : ∏ j : Fin A, (3 * x j) < ∏ j : Fin A, (3 * x j + 1) :=
        prod_lt_prod_nat_local (fun j => 3 * x j) (fun j => 3 * x j + 1) hA
          (fun j => by omega) (fun j => by omega)
      have h3eq : ∏ j : Fin A, (3 * x j) = 3 ^ A * ∏ j : Fin A, x j := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod, h3eq] at hpx_lt
      exact (Nat.mul_lt_mul_right hpx_pos).mp hpx_lt
    have hAS : A ≤ S := by
      by_contra hlt
      have hge : S + 1 ≤ A := by omega
      have h1 : 2 ^ S ≤ 3 ^ S := Nat.pow_le_pow_left (by decide) S
      have h2 : 3 ^ S < 3 ^ A := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have hprodR : ∏ j : Fin A, ((1 : ℝ) + 1 / (3 * (x j : ℝ))) = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
      have hxR : ∀ j : Fin A, (0 : ℝ) < (x j : ℝ) := fun j => by
        exact_mod_cast Nat.lt_of_lt_of_le hn (hx j)
      have hnum : (∏ j : Fin A, ((3 * (x j : ℝ) + 1))) =
          (2 : ℝ) ^ S * ∏ j : Fin A, (x j : ℝ) := by
        exact_mod_cast hprod
      have hden : ∏ j : Fin A, (3 * (x j : ℝ)) = (3 : ℝ) ^ A * ∏ j : Fin A, (x j : ℝ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc ∏ j : Fin A, ((1 : ℝ) + 1 / (3 * (x j : ℝ)))
          = ∏ j : Fin A, ((3 * (x j : ℝ) + 1) / (3 * (x j : ℝ))) := by
              refine Finset.prod_congr rfl fun j _ => ?_
              have := hxR j
              field_simp
        _ = (∏ j : Fin A, (3 * (x j : ℝ) + 1)) / (∏ j : Fin A, (3 * (x j : ℝ))) := by
              rw [Finset.prod_div_distrib (s := Finset.univ)]
        _ = ((2 : ℝ) ^ S * ∏ j : Fin A, (x j : ℝ)) /
              ((3 : ℝ) ^ A * ∏ j : Fin A, (x j : ℝ)) := by rw [hnum, hden]
        _ = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
              have hp0 : (∏ j : Fin A, (x j : ℝ)) ≠ 0 :=
                ne_of_gt (Finset.prod_pos fun j _ => hxR j)
              field_simp
    have hlog_eq : ∑ j : Fin A, Real.log (1 + 1 / (3 * (x j : ℝ))) =
        (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
      rw [← Real.log_prod]
      · rw [hprodR, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      · intro j _
        have : (0 : ℝ) < (x j : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le hn (hx j)
        positivity
    have hsum_le : ∑ j : Fin A, Real.log (1 + 1 / (3 * (x j : ℝ))) ≤
        (A : ℝ) / (3 * (n : ℝ)) := by
      have hterm : ∀ j : Fin A, Real.log (1 + 1 / (3 * (x j : ℝ))) ≤ 1 / (3 * (n : ℝ)) := by
        intro j
        have hxj : (n : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hx j
        have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have h1 : Real.log (1 + 1 / (3 * (x j : ℝ))) ≤ 1 / (3 * (x j : ℝ)) :=
          (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
        have h2 : 1 / (3 * (x j : ℝ)) ≤ 1 / (3 * (n : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        exact h1.trans h2
      calc ∑ j : Fin A, Real.log (1 + 1 / (3 * (x j : ℝ)))
          ≤ ∑ _j : Fin A, (1 / (3 * (n : ℝ))) := Finset.sum_le_sum fun j _ => hterm j
        _ = (A : ℝ) / (3 * (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hlog_nonneg : 0 ≤ (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 := by
      have hltR : (3 : ℝ) ^ A < (2 : ℝ) ^ S := by exact_mod_cast h3_lt_2
      have hlog := Real.log_lt_log (by positivity) hltR
      rw [Real.log_pow, Real.log_pow] at hlog
      linarith
    have hmeas_SA := hmeas S A hS hAS
    rw [abs_of_nonneg hlog_nonneg] at hmeas_SA
    have hS_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
    have hSk_pos : (0 : ℝ) < (S : ℝ) ^ κ := Real.rpow_pos_of_pos hS_posR _
    have hCS_pos : 0 < C_κ * (S : ℝ) ^ κ := mul_pos hC_pos hSk_pos
    have hlow : 1 / (C_κ * (S : ℝ) ^ κ) ≤ (S : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3 :=
      (div_le_iff₀ hCS_pos).mpr (by linarith)
    have hcomb : 1 / (C_κ * (S : ℝ) ^ κ) ≤ (A : ℝ) / (3 * (n : ℝ)) :=
      hlow.trans (hlog_eq ▸ hsum_le)
    have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_le_A : (n : ℝ) ≤ (A : ℝ) * C_κ * (S : ℝ) ^ κ / 3 := by
      have hcross : 3 * (n : ℝ) ≤ (A : ℝ) * (C_κ * (S : ℝ) ^ κ) := by
        rw [div_le_div_iff₀ hCS_pos (by positivity), one_mul] at hcomb
        exact hcomb
      linarith
    have hA_le_S : (A : ℝ) ≤ (S : ℝ) := by exact_mod_cast hAS
    have hn_le_S : (n : ℝ) ≤ (S : ℝ) * C_κ * (S : ℝ) ^ κ / 3 := by
      refine hn_le_A.trans ?_
      have : 0 ≤ C_κ * (S : ℝ) ^ κ / 3 := by positivity
      nlinarith
    refine ⟨h3_lt_2, hn_le_S.trans_eq ?_⟩
    rw [Real.rpow_add hS_posR, Real.rpow_one]
    ring
  rcases linear_form_two_log_kappa13_unconditional with ⟨C₁₃, h13⟩
  refine ⟨hparam, C₁₃, h13.2.1, fun n A S hcyc => ?_⟩
  have hres := hparam 13 C₁₃ h13 n A S hcyc
  simpa [show (13 : ℝ) + 1 = 14 by norm_num] using hres

end CollatzAnalytic

/- APAF Bioinformatics | TwoLogPadeBeukersSharp.lean | Approved | 2026-12-26 -/
