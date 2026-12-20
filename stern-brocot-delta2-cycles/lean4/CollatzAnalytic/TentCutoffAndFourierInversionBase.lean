/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import CollatzAnalytic.AdelicTwoThreeBallotDualityBase

/-!
# Triangular Cutoff, Two-Fold Summation by Parts, & Fourier Inversion (`#612` Base 3B-i)

Reusable elementary harmonic-analysis primitives (`0` extra axioms, zero `sorryAx`,
zero `Lean.ofReduceBool`, zero `maxHeartbeats` overrides) supporting `#612`:
- `tentCutoff`, `tentCutoff_nonneg`, `tentCutoff_le_one`, `tentCutoff_zero`, `tentCutoff_self`,
  `tentCutoff_eq_one`
- `norm_sum_tentCutoff_mul_pow_le` (two-fold summation by parts: `4 / (m * ‖ζ - 1‖^2)`)
- `norm_eReal_sub_one_ge_signed` (signed distance lower bound `4 |d| / (q N)`)
- `sum_inv_sq_tail_le` (`∑_{j ∈ Ioc M K} 1 / j^2 ≤ 1 / M`)
- `zmod_fourier_inversion` & `char_orth_three_pow`
-/

namespace CollatzAnalytic.TentCutoffAndFourierInversionBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.AdelicTwoThreeBallotDualityBase

/-! ## 1. Triangular Cutoff & Two-Fold Summation by Parts -/

/-- Piecewise-linear triangular cutoff `h(z) = min(z, m, N - z) / m` on `[0, N]`. -/
def tentCutoff (N m z : ℕ) : ℝ :=
  ((min (min z m) (N - z) : ℕ) : ℝ) / (m : ℝ)

lemma tentCutoff_nonneg (N m z : ℕ) : 0 ≤ tentCutoff N m z := by
  unfold tentCutoff; positivity

lemma tentCutoff_le_one (N m z : ℕ) (hm : 1 ≤ m) : tentCutoff N m z ≤ 1 := by
  unfold tentCutoff
  rw [div_le_one (by exact_mod_cast hm)]
  have h1 : min (min z m) (N - z) ≤ m := (min_le_left _ _).trans (min_le_right _ _)
  exact_mod_cast h1

lemma tentCutoff_zero (N m : ℕ) : tentCutoff N m 0 = 0 := by
  simp [tentCutoff]

lemma tentCutoff_self (N m : ℕ) : tentCutoff N m N = 0 := by
  simp [tentCutoff]

lemma tentCutoff_eq_one {N m z : ℕ} (hm : 1 ≤ m) (hlo : m ≤ z) (hhi : z + m ≤ N) :
    tentCutoff N m z = 1 := by
  unfold tentCutoff
  have hmin : min (min z m) (N - z) = m := by
    rw [min_eq_right hlo, min_eq_left (by omega)]
  rw [hmin, div_self (by exact_mod_cast (by omega : m ≠ 0))]

private lemma sum_by_parts_one {N : ℕ} (h : ℕ → ℝ) (ζ : ℂ) (h0 : h 0 = 0) (hN : h N = 0) :
    (ζ - 1) * ∑ z ∈ Finset.range N, (h z : ℂ) * ζ ^ z =
      -∑ z ∈ Finset.range N, ((h (z + 1) - h z : ℝ) : ℂ) * ζ ^ (z + 1) := by
  have hlhs : (ζ - 1) * ∑ z ∈ Finset.range N, (h z : ℂ) * ζ ^ z =
      (∑ z ∈ Finset.range N, (h z : ℂ) * ζ ^ (z + 1)) -
      (∑ z ∈ Finset.range N, (h z : ℂ) * ζ ^ z) := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => ?_; rw [pow_succ]; ring
  have hshift : ∑ z ∈ Finset.range N, (h (z + 1) : ℂ) * ζ ^ (z + 1) =
      ∑ z ∈ Finset.range N, (h z : ℂ) * ζ ^ z := by
    have h1 := Finset.sum_range_succ (fun z => (h z : ℂ) * ζ ^ z) N
    have h2 := Finset.sum_range_succ' (fun z => (h z : ℂ) * ζ ^ z) N
    rw [hN, Complex.ofReal_zero, zero_mul, add_zero] at h1
    rw [h0, Complex.ofReal_zero, zero_mul, add_zero] at h2
    exact h2.symm.trans h1
  rw [hlhs, ← hshift, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_; push_cast; ring

private lemma sum_by_parts_two {N : ℕ} (hN : 1 ≤ N) (d : ℕ → ℝ) (ζ : ℂ) :
    (ζ - 1) * ∑ z ∈ Finset.range N, (d z : ℂ) * ζ ^ (z + 1) =
      (d (N - 1) : ℂ) * ζ ^ (N + 1) - (d 0 : ℂ) * ζ -
      ∑ z ∈ Finset.range (N - 1), ((d (z + 1) - d z : ℝ) : ℂ) * ζ ^ (z + 2) := by
  have hlhs : (ζ - 1) * ∑ z ∈ Finset.range N, (d z : ℂ) * ζ ^ (z + 1) =
      (∑ z ∈ Finset.range N, (d z : ℂ) * ζ ^ (z + 2)) -
      (∑ z ∈ Finset.range N, (d z : ℂ) * ζ ^ (z + 1)) := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => ?_
    rw [show z + 2 = (z + 1) + 1 by omega, pow_succ]; ring
  have h1 : ∑ z ∈ Finset.range N, (d z : ℂ) * ζ ^ (z + 2) =
      (∑ z ∈ Finset.range (N - 1), (d z : ℂ) * ζ ^ (z + 2)) + (d (N - 1) : ℂ) * ζ ^ (N + 1) := by
    have hs := Finset.sum_range_succ (fun z => (d z : ℂ) * ζ ^ (z + 2)) (N - 1)
    rw [show N - 1 + 1 = N by omega, show N - 1 + 2 = N + 1 by omega] at hs
    exact hs
  have h2 : ∑ z ∈ Finset.range N, (d z : ℂ) * ζ ^ (z + 1) =
      (∑ z ∈ Finset.range (N - 1), (d (z + 1) : ℂ) * ζ ^ (z + 2)) + (d 0 : ℂ) * ζ := by
    have hs := Finset.sum_range_succ' (fun z => (d z : ℂ) * ζ ^ (z + 1)) (N - 1)
    rw [show N - 1 + 1 = N by omega] at hs
    simpa [Nat.add_assoc] using hs
  rw [hlhs, h1, h2]
  have hsub : (∑ z ∈ Finset.range (N - 1), (d z : ℂ) * ζ ^ (z + 2)) -
      (∑ z ∈ Finset.range (N - 1), (d (z + 1) : ℂ) * ζ ^ (z + 2)) =
      -∑ z ∈ Finset.range (N - 1), ((d (z + 1) - d z : ℝ) : ℂ) * ζ ^ (z + 2) := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_; push_cast; ring
  linear_combination hsub

/-- **Exact `O(1 / (m * ‖ζ - 1‖^2))` triangular-cutoff exponential sum bound (`0` Axioms).** -/
theorem norm_sum_tentCutoff_mul_pow_le {N m : ℕ} {ζ : ℂ}
    (hm : 1 ≤ m) (h2m : 2 * m ≤ N) (hζ_norm : ‖ζ‖ = 1) (hζ_ne : ζ ≠ 1) :
    ‖∑ z ∈ Finset.range N, (tentCutoff N m z : ℂ) * ζ ^ z‖ ≤
      4 / ((m : ℝ) * ‖ζ - 1‖ ^ 2) := by
  let h := tentCutoff N m
  let d : ℕ → ℝ := fun z => h (z + 1) - h z
  have hN1 : 1 ≤ N := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have h1 := sum_by_parts_one h ζ (tentCutoff_zero N m) (tentCutoff_self N m)
  have h2 := sum_by_parts_two hN1 d ζ
  have hcomb : (ζ - 1) ^ 2 * ∑ z ∈ Finset.range N, (h z : ℂ) * ζ ^ z =
      -((d (N - 1) : ℂ) * ζ ^ (N + 1) - (d 0 : ℂ) * ζ -
        ∑ z ∈ Finset.range (N - 1), ((d (z + 1) - d z : ℝ) : ℂ) * ζ ^ (z + 2)) := by
    calc (ζ - 1) ^ 2 * ∑ z ∈ Finset.range N, (h z : ℂ) * ζ ^ z
        = (ζ - 1) * ((ζ - 1) * ∑ z ∈ Finset.range N, (h z : ℂ) * ζ ^ z) := by ring
      _ = (ζ - 1) * (-∑ z ∈ Finset.range N, (d z : ℂ) * ζ ^ (z + 1)) := by rw [h1]
      _ = -((ζ - 1) * ∑ z ∈ Finset.range N, (d z : ℂ) * ζ ^ (z + 1)) := by ring
      _ = _ := by rw [h2]
  have hd_val : ∀ z : ℕ, z < N →
      d z = if z < m then 1 / (m : ℝ) else if z + m < N then 0 else -(1 / (m : ℝ)) := by
    intro z hz
    dsimp only [d, h, tentCutoff]
    have hlo1 : min (min z m) (N - z) = if z < m then z else if z + m < N then m else N - z := by
      split_ifs with h1 h2
      · rw [min_eq_left h1.le, min_eq_left (by omega)]
      · rw [min_eq_right (by omega : m ≤ z), min_eq_left (by omega : m ≤ N - z)]
      · rw [min_eq_right (by omega : m ≤ z), min_eq_right (by omega : N - z ≤ m)]
    have hlo2 : min (min (z + 1) m) (N - (z + 1)) =
        if z < m then z + 1 else if z + m < N then m else N - z - 1 := by
      split_ifs with h1 h2
      · rw [min_eq_left (by omega : z + 1 ≤ m), min_eq_left (by omega : z + 1 ≤ N - (z + 1))]
      · rw [min_eq_right (by omega : m ≤ z + 1), min_eq_left (by omega : m ≤ N - (z + 1))]
      · rw [min_eq_right (by omega : m ≤ z + 1), min_eq_right (by omega : N - (z + 1) ≤ m)]
        omega
    rw [hlo1, hlo2]
    split_ifs with ha hb
    · push_cast; ring
    · simp
    · have hsub : ((N - z - 1 : ℕ) : ℝ) = ((N - z : ℕ) : ℝ) - 1 := by
        have hnat : N - z - 1 + 1 = N - z := by omega
        have hr : ((N - z - 1 : ℕ) : ℝ) + 1 = ((N - z : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      rw [hsub]; ring
  have hd0 : |d 0| = 1 / (m : ℝ) := by
    rw [hd_val 0 (by omega)]; simp only [show 0 < m by omega, ↓reduceIte]
    exact abs_of_pos (by positivity)
  have hdlast : |d (N - 1)| = 1 / (m : ℝ) := by
    rw [hd_val (N - 1) (by omega)]
    simp only [show ¬ (N - 1 < m) by omega, show ¬ (N - 1 + m < N) by omega, ↓reduceIte, abs_neg]
    exact abs_of_pos (by positivity)
  have hdd_sum : ∑ z ∈ Finset.range (N - 1), |d (z + 1) - d z| ≤ 2 / (m : ℝ) := by
    have hpt : ∀ z ∈ Finset.range (N - 1),
        |d (z + 1) - d z| ≤ (if z = m - 1 then 1 / (m : ℝ) else 0) +
          (if z = N - m - 1 then 1 / (m : ℝ) else 0) := by
      intro z hz
      have hz_lt : z < N - 1 := Finset.mem_range.mp hz
      by_cases hzm : z = m - 1
      · subst hzm
        have hd_prev : d (m - 1) = 1 / (m : ℝ) := by
          rw [hd_val (m - 1) (by omega), if_pos (by omega)]
        rw [hd_prev]
        by_cases hznm : m - 1 = N - m - 1
        · have hd_nxt : d (m - 1 + 1) = -(1 / (m : ℝ)) := by
            rw [hd_val (m - 1 + 1) (by omega), if_neg (by omega), if_neg (by omega)]
          rw [hd_nxt, ite_eq_left rfl, ite_eq_left hznm,
            show -(1 / (m : ℝ)) - 1 / (m : ℝ) = -(2 / (m : ℝ)) by ring, abs_neg,
            abs_of_pos (by positivity : (0 : ℝ) < 2 / (m : ℝ))]
          rw [show (1 : ℝ) / (m : ℝ) + 1 / (m : ℝ) = 2 / (m : ℝ) by ring]
        · have hd_nxt : d (m - 1 + 1) = 0 := by
            rw [hd_val (m - 1 + 1) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [hd_nxt, ite_eq_left rfl, ite_eq_right hznm, zero_sub, abs_neg,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ)), add_zero]
      · by_cases hznm : z = N - m - 1
        · subst hznm
          have hd_prev : d (N - m - 1) = 0 := by
            rw [hd_val (N - m - 1) (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          have hd_nxt : d (N - m - 1 + 1) = -(1 / (m : ℝ)) := by
            rw [hd_val (N - m - 1 + 1) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [hd_prev, hd_nxt, ite_eq_right hzm, ite_eq_left rfl, sub_zero, abs_neg,
            abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ)), zero_add]
        · rw [hd_val (z + 1) (by omega), hd_val z (by omega)]
          have hiff1 : (z + 1 < m) ↔ (z < m) := by omega
          have hiff2 : (z + 1 + m < N) ↔ (z + m < N) := by omega
          simp only [hiff1, hiff2, hzm, hznm, ↓reduceIte, sub_self, abs_zero, add_zero, le_refl]
    calc ∑ z ∈ Finset.range (N - 1), |d (z + 1) - d z|
        ≤ ∑ z ∈ Finset.range (N - 1),
            ((if z = m - 1 then 1 / (m : ℝ) else 0) +
             (if z = N - m - 1 then 1 / (m : ℝ) else 0)) := Finset.sum_le_sum hpt
      _ = (∑ z ∈ Finset.range (N - 1), if z = m - 1 then 1 / (m : ℝ) else 0) +
          (∑ z ∈ Finset.range (N - 1), if z = N - m - 1 then 1 / (m : ℝ) else 0) :=
            Finset.sum_add_distrib
      _ ≤ 1 / (m : ℝ) + 1 / (m : ℝ) := by
            refine add_le_add ?_ ?_
            · rw [Finset.sum_ite_eq']; split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
            · rw [Finset.sum_ite_eq']; split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (m : ℝ) by positivity]
      _ = 2 / (m : ℝ) := by ring
  have hnorm_rhs : ‖-((d (N - 1) : ℂ) * ζ ^ (N + 1) - (d 0 : ℂ) * ζ -
      ∑ z ∈ Finset.range (N - 1), ((d (z + 1) - d z : ℝ) : ℂ) * ζ ^ (z + 2))‖ ≤ 4 / (m : ℝ) := by
    rw [norm_neg]
    have htri1 := norm_sub_le ((d (N - 1) : ℂ) * ζ ^ (N + 1) - (d 0 : ℂ) * ζ)
      (∑ z ∈ Finset.range (N - 1), ((d (z + 1) - d z : ℝ) : ℂ) * ζ ^ (z + 2))
    have htri2 := norm_sub_le ((d (N - 1) : ℂ) * ζ ^ (N + 1)) ((d 0 : ℂ) * ζ)
    have ht_sum : ‖∑ z ∈ Finset.range (N - 1), ((d (z + 1) - d z : ℝ) : ℂ) * ζ ^ (z + 2)‖ ≤
        ∑ z ∈ Finset.range (N - 1), |d (z + 1) - d z| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
      rw [norm_mul, Complex.norm_real, norm_pow, hζ_norm, one_pow, mul_one, Real.norm_eq_abs]
    have hn1 : ‖(d (N - 1) : ℂ) * ζ ^ (N + 1)‖ = 1 / (m : ℝ) := by
      rw [norm_mul, Complex.norm_real, norm_pow, hζ_norm, one_pow, mul_one, Real.norm_eq_abs]; exact hdlast
    have hn2 : ‖(d 0 : ℂ) * ζ‖ = 1 / (m : ℝ) := by
      rw [norm_mul, Complex.norm_real, hζ_norm, mul_one, Real.norm_eq_abs]; exact hd0
    have hsum_bd : ‖(d (N - 1) : ℂ) * ζ ^ (N + 1) - (d 0 : ℂ) * ζ -
        ∑ z ∈ Finset.range (N - 1), ((d (z + 1) - d z : ℝ) : ℂ) * ζ ^ (z + 2)‖ ≤
        1 / (m : ℝ) + 1 / (m : ℝ) + 2 / (m : ℝ) := by
      linarith [htri1, htri2, ht_sum, hdd_sum, hn1, hn2]
    rwa [show (1 : ℝ) / (m : ℝ) + 1 / (m : ℝ) + 2 / (m : ℝ) = 4 / (m : ℝ) by ring] at hsum_bd
  have hζ_sub_pos : 0 < ‖ζ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne)
  have hnorm_lhs : ‖ζ - 1‖ ^ 2 * ‖∑ z ∈ Finset.range N, (h z : ℂ) * ζ ^ z‖ ≤ 4 / (m : ℝ) := by
    rw [← norm_pow, ← norm_mul, hcomb]; exact hnorm_rhs
  rw [le_div_iff₀ (by positivity)]
  calc ‖∑ z ∈ Finset.range N, (h z : ℂ) * ζ ^ z‖ * ((m : ℝ) * ‖ζ - 1‖ ^ 2)
      = (m : ℝ) * (‖ζ - 1‖ ^ 2 * ‖∑ z ∈ Finset.range N, (h z : ℂ) * ζ ^ z‖) := by ring
    _ ≤ (m : ℝ) * (4 / (m : ℝ)) := mul_le_mul_of_nonneg_left hnorm_lhs hm_pos.le
    _ = 4 := by field_simp [hm_pos.ne']

/-! ## 2. Circle-Chord Lower Bound & Tail Sum `∑_{j > M} 1 / j^2 ≤ 1 / M` -/

private lemma norm_eReal_sub_one_ge_four_abs {t : ℝ} (ht : |t| ≤ 1 / 2) :
    4 * |t| ≤ ‖eReal t - 1‖ := by
  have harg : eReal t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
    unfold eReal; push_cast; ring_nf
  rw [harg, Complex.exp_mul_I]
  set θ := 2 * Real.pi * t
  have hre : (Complex.cos θ + Complex.sin θ * Complex.I - 1).re = Real.cos θ - 1 := by
    simp [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : (Complex.cos θ + Complex.sin θ * Complex.I - 1).im = Real.sin θ := by
    simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im, Complex.sin_ofReal_re]
  have hsq : ‖Complex.cos θ + Complex.sin θ * Complex.I - 1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at this; linarith
    have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
    rw [hc, hs]; nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hnorm_eq : ‖Complex.cos θ + Complex.sin θ * Complex.I - 1‖ = 2 * |Real.sin (θ / 2)| := by
    have h1 := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
    exact h1
  rw [hnorm_eq, show θ / 2 = Real.pi * t by dsimp only [θ]; ring]
  have hsin_lb : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    have habs_le : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, ht]
    have hsin_eq : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
            (by rw [abs_of_nonneg ht0] at habs_le; linarith [Real.pi_pos]))]
      · rw [abs_of_neg ht0, show Real.pi * t = -(Real.pi * (-t)) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, ht0])
            (by rw [abs_of_neg ht0] at habs_le; linarith [Real.pi_pos]))]
    rw [hsin_eq]
    have hsm := Real.mul_le_sin (by positivity : 0 ≤ Real.pi * |t|) habs_le
    rwa [show 2 / Real.pi * (Real.pi * |t|) = 2 * |t| by field_simp [Real.pi_pos.ne']] at hsm
  linarith

/-- Signed-distance chord lower bound `4 |d| / (q N) ≤ ‖eReal(num / (q N)) - 1‖`. -/
theorem norm_eReal_sub_one_ge_signed {q N : ℕ} {num : ℤ}
    (hq : 1 ≤ q) (hN : 1 ≤ N) :
    let d : ℤ := num - ((q * N : ℕ) : ℤ) * ((num + ((q * N : ℕ) : ℤ) / 2) / ((q * N : ℕ) : ℤ))
    4 * (|d| : ℝ) / ((q * N : ℕ) : ℝ) ≤ ‖eReal ((num : ℝ) / ((q * N : ℕ) : ℝ)) - 1‖ ∧
    ((q * N : ℕ) : ℤ) ∣ (num - d) ∧
    |d| ≤ ((q * N : ℕ) : ℤ) / 2 := by
  dsimp only
  set Q : ℕ := q * N
  have hQ_pos : 0 < Q := Nat.mul_pos hq hN
  have hQz_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
  set shift : ℤ := (num + (Q : ℤ) / 2) / (Q : ℤ)
  set d : ℤ := num - (Q : ℤ) * shift
  have hrem_lo : 0 ≤ (num + (Q : ℤ) / 2) % (Q : ℤ) := Int.emod_nonneg _ hQz_pos.ne'
  have hrem_hi : (num + (Q : ℤ) / 2) % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos _ hQz_pos
  have hdiv : (Q : ℤ) * shift + (num + (Q : ℤ) / 2) % (Q : ℤ) = num + (Q : ℤ) / 2 :=
    Int.mul_ediv_add_emod _ _
  have hd_abs : |d| ≤ (Q : ℤ) / 2 := by rw [abs_le]; constructor <;> omega
  have hshift_eq : eReal ((num : ℝ) / (Q : ℝ)) = eReal ((d : ℝ) / (Q : ℝ)) := by
    have : (num : ℝ) / (Q : ℝ) = (d : ℝ) / (Q : ℝ) + (shift : ℝ) := by
      have hd_r : (num : ℝ) = (d : ℝ) + (Q : ℝ) * (shift : ℝ) := by
        exact_mod_cast (by omega : num = d + (Q : ℤ) * shift)
      rw [hd_r]; field_simp [show (Q : ℝ) ≠ 0 by exact_mod_cast hQ_pos.ne']
    rw [this, eReal_add_int]
  have ht_le : |(d : ℝ) / (Q : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos (by exact_mod_cast hQ_pos : (0 : ℝ) < (Q : ℝ)),
      div_le_div_iff₀ (by exact_mod_cast hQ_pos) (by norm_num : (0 : ℝ) < 2)]
    have h2d : 2 * |d| ≤ (Q : ℤ) := by omega
    have h2dr : 2 * (|d| : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h2d
    linarith
  refine ⟨?_, ⟨shift, by omega⟩, hd_abs⟩
  rw [hshift_eq]
  have hlb := norm_eReal_sub_one_ge_four_abs ht_le
  rw [abs_div, abs_of_pos (by exact_mod_cast hQ_pos : (0 : ℝ) < (Q : ℝ))] at hlb
  have hcast : (|(d : ℝ)|) = (|d| : ℝ) := by simp
  rw [hcast] at hlb
  simpa [mul_div_assoc] using hlb

/-- Elementary telescoping tail bound `∑_{j ∈ Ioc M K} 1 / j^2 ≤ 1 / M`. -/
theorem sum_inv_sq_tail_le (M K : ℕ) (hM : 1 ≤ M) :
    ∑ j ∈ Finset.Ioc M K, (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
  by_cases hMK : K ≤ M
  · rw [Finset.Ioc_eq_empty (by omega)]; simp
  · push Not at hMK
    have hstep : ∀ j : ℕ, 1 ≤ j →
        (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := fun j hj => by
      have hj_p : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      have hj1_p : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hdiff : 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) = 1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
        field_simp [hj_p.ne', hj1_p.ne']; push_cast; ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (by positivity)
        (by nlinarith [show (j : ℝ) ≤ ((j + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ j])
    have htele : ∀ n : ℕ,
        ∑ j ∈ Finset.Ioc M (M + n), (1 : ℝ) / ((j : ℝ) ^ 2) ≤ 1 / (M : ℝ) - 1 / ((M + n : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ t ih =>
          rw [show M + (t + 1) = (M + t) + 1 by omega,
            Finset.sum_Ioc_succ_top (by omega : M ≤ M + t)]
          linarith [hstep (M + t) (by omega)]
    have ht := htele (K - M)
    rw [show M + (K - M) = K by omega] at ht
    linarith [show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity]

/-! ## 3. Exact `ZMod (2^L)` Fourier Inversion & `3^k` Character Orthogonality -/

private lemma zmod_addCharB_orth (L : ℕ) (y : ZMod (2 ^ L)) :
    ∑ r : ZMod (2 ^ L), addCharB L (r * y) = if y = 0 then ((2 ^ L : ℕ) : ℂ) else 0 := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  by_cases hy : y = 0
  · subst hy; simp [addCharB_zero]
  · rw [ite_eq_right hy]
    have hsum : ∑ r : ZMod (2 ^ L), addCharB L (r * y) =
        ∑ j ∈ Finset.range (2 ^ L), (eReal ((y.val : ℝ) / (2 : ℝ) ^ L)) ^ j := by
      refine Finset.sum_bij (fun r _ => r.val)
        (fun r _ => Finset.mem_range.mpr (ZMod.val_lt r))
        (fun _ _ _ _ h => ZMod.val_injective _ h)
        (fun j hj => ⟨(j : ZMod (2 ^ L)), Finset.mem_univ _, by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)]⟩) ?_
      intro r _
      have hrw : r * y = ((r.val * y.val : ℕ) : ZMod (2 ^ L)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val r, ← ZMod.natCast_zmod_val y]
        rw [← Nat.cast_mul]
      rw [hrw, addCharB_natCast]; unfold e2Pow eReal; rw [← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hsum]
    set ζ := eReal ((y.val : ℝ) / (2 : ℝ) ^ L)
    have hζ_pow : ζ ^ (2 ^ L) = 1 := by
      dsimp only [ζ]; unfold eReal; rw [← Complex.exp_nat_mul]
      have : ((2 ^ L : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * ↑((y.val : ℝ) / (2 : ℝ) ^ L)) =
          (y.val : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp
      rw [this, Complex.exp_nat_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1; dsimp only [ζ] at h1; unfold eReal at h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have hre : (y.val : ℝ) / (2 : ℝ) ^ L = (k : ℝ) := by
        have him := congrArg Complex.im hk
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        nlinarith only [him, Real.pi_pos]
      have hyv : (y.val : ℝ) = (2 : ℝ) ^ L * (k : ℝ) := by
        rw [div_eq_iff (by positivity : (2 : ℝ) ^ L ≠ 0)] at hre; linarith
      have hdvd : ((2 ^ L : ℕ) : ℤ) ∣ (y.val : ℤ) := ⟨k, by exact_mod_cast hyv⟩
      exact hy (by
        rw [← ZMod.natCast_zmod_val y]
        exact (ZMod.natCast_eq_zero_iff y.val (2 ^ L)).mpr (Int.natCast_dvd_natCast.mp hdvd))
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

private lemma zmod_swap_fourier_sum (L : ℕ) (f : ZMod (2 ^ L) → ℂ) (x : ZMod (2 ^ L)) :
    ∑ r : ZMod (2 ^ L),
      (((∑ z : ZMod (2 ^ L), f z * addCharB L (-(r * z))) / ((2 ^ L : ℕ) : ℂ)) *
        addCharB L (r * x)) =
    (∑ z : ZMod (2 ^ L), f z * ∑ r : ZMod (2 ^ L), addCharB L (r * (x - z))) /
      ((2 ^ L : ℕ) : ℂ) := by
  have h1 : ∀ r : ZMod (2 ^ L),
      ((∑ z : ZMod (2 ^ L), f z * addCharB L (-(r * z))) / ((2 ^ L : ℕ) : ℂ)) *
        addCharB L (r * x) =
      (∑ z : ZMod (2 ^ L), f z * addCharB L (r * (x - z))) / ((2 ^ L : ℕ) : ℂ) := fun r => by
    rw [div_mul_eq_mul_div, Finset.sum_mul]
    refine congrArg (· / ((2 ^ L : ℕ) : ℂ)) (Finset.sum_congr rfl fun z _ => ?_)
    rw [mul_assoc, ← addCharB_add, show -(r * z) + r * x = r * (x - z) by ring]
  calc ∑ r : ZMod (2 ^ L),
        (((∑ z : ZMod (2 ^ L), f z * addCharB L (-(r * z))) / ((2 ^ L : ℕ) : ℂ)) *
          addCharB L (r * x))
      = ∑ r : ZMod (2 ^ L),
          (∑ z : ZMod (2 ^ L), f z * addCharB L (r * (x - z))) / ((2 ^ L : ℕ) : ℂ) :=
        Finset.sum_congr rfl fun r _ => h1 r
    _ = (∑ r : ZMod (2 ^ L), ∑ z : ZMod (2 ^ L), f z * addCharB L (r * (x - z))) /
          ((2 ^ L : ℕ) : ℂ) := (Finset.sum_div ..).symm
    _ = (∑ z : ZMod (2 ^ L), ∑ r : ZMod (2 ^ L), f z * addCharB L (r * (x - z))) /
          ((2 ^ L : ℕ) : ℂ) := by rw [Finset.sum_comm]
    _ = (∑ z : ZMod (2 ^ L), f z * ∑ r : ZMod (2 ^ L), addCharB L (r * (x - z))) /
          ((2 ^ L : ℕ) : ℂ) := by
        congr 1; refine Finset.sum_congr rfl fun z _ => (Finset.mul_sum ..).symm

/-- Exact discrete Fourier inversion of any function `f : ZMod (2^L) → ℂ` at `x`. -/
theorem zmod_fourier_inversion (L : ℕ) (f : ZMod (2 ^ L) → ℂ) (x : ZMod (2 ^ L)) :
    f x = ∑ r : ZMod (2 ^ L),
      (((∑ z : ZMod (2 ^ L), f z * addCharB L (-(r * z))) / ((2 ^ L : ℕ) : ℂ)) *
        addCharB L (r * x)) := by
  have h2L_ne : ((2 ^ L : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 ^ L ≠ 0)
  rw [zmod_swap_fourier_sum L f x]
  have heq : ∑ z : ZMod (2 ^ L), f z * ∑ r : ZMod (2 ^ L), addCharB L (r * (x - z)) =
      f x * ((2 ^ L : ℕ) : ℂ) := by
    have : ∀ z : ZMod (2 ^ L),
        f z * ∑ r : ZMod (2 ^ L), addCharB L (r * (x - z)) =
          if z = x then f x * ((2 ^ L : ℕ) : ℂ) else 0 := fun z => by
      rw [zmod_addCharB_orth L (x - z)]
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hzx)), ite_eq_right hzx, mul_zero]
    rw [Finset.sum_congr rfl (fun z _ => this z), Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)]
  rw [heq, mul_div_cancel_right₀ _ h2L_ne]

/-- Exact orthogonality of additive characters modulo any positive natural number `q`. -/
theorem char_orth_nat (q c z : ℕ) (hq_pos : 0 < q) (hc : c < q) :
    (∑ a ∈ Finset.range q,
      eReal ((a : ℝ) * ((z : ℝ) - (c : ℝ)) / (q : ℝ))) =
      if z % q = c then (q : ℂ) else 0 := by
  by_cases hmod : z % q = c
  · simp only [hmod, ↓reduceIte]
    have hq_div := Nat.div_add_mod z q
    have hdvd : q ∣ (z - c) := ⟨z / q, by
      have hzc : q * (z / q) = z - c := by omega
      exact hzc.symm⟩
    have hone : ∀ a ∈ Finset.range q, eReal ((a : ℝ) * ((z : ℝ) - (c : ℝ)) / (q : ℝ)) = 1 := by
      intro a _
      rcases hdvd with ⟨t, ht⟩
      have hr : (a : ℝ) * ((z : ℝ) - (c : ℝ)) / (q : ℝ) = ((a * t : ℕ) : ℝ) := by
        have hz : (z : ℝ) - (c : ℝ) = (q : ℝ) * (t : ℝ) := by
          have hz_n : z = q * t + c := by
            have hcz : c ≤ z := by rw [← hq_div, hmod]; exact Nat.le_add_left _ _
            have := Nat.eq_add_of_sub_eq hcz ht
            rw [this, add_comm]
          have hz_r : (z : ℝ) = (q : ℝ) * (t : ℝ) + (c : ℝ) := by exact_mod_cast hz_n
          linarith
        rw [hz]; push_cast; field_simp [show (q : ℝ) ≠ 0 by exact_mod_cast hq_pos.ne']
      rw [hr, show ((a * t : ℕ) : ℝ) = (((a * t : ℕ) : ℤ) : ℝ) by norm_cast, eReal_int]
    rw [Finset.sum_congr rfl hone]; simp
  · simp only [hmod, ↓reduceIte]
    set ζ := eReal (((z : ℝ) - (c : ℝ)) / (q : ℝ))
    have hsum : ∑ a ∈ Finset.range q, eReal ((a : ℝ) * ((z : ℝ) - (c : ℝ)) / (q : ℝ)) =
        ∑ a ∈ Finset.range q, ζ ^ a :=
      Finset.sum_congr rfl fun a _ => by
        dsimp only [ζ]; unfold eReal; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hsum]
    have hζ_pow : ζ ^ q = 1 := by
      dsimp only [ζ]; unfold eReal; rw [← Complex.exp_nat_mul]
      have : (q : ℂ) * (2 * ↑Real.pi * Complex.I * ↑(((z : ℝ) - (c : ℝ)) / (q : ℝ))) =
          (((z : ℤ) - (c : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; field_simp [show (q : ℂ) ≠ 0 by exact_mod_cast hq_pos.ne']
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ ≠ 1 := by
      intro h1; dsimp only [ζ] at h1; unfold eReal at h1
      obtain ⟨t, ht⟩ := Complex.exp_eq_one_iff.mp h1
      have hre : ((z : ℝ) - (c : ℝ)) / (q : ℝ) = (t : ℝ) := by
        have him := congrArg Complex.im ht
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
          Complex.re_ofNat, Complex.im_ofNat] at him
        nlinarith only [him, Real.pi_pos]
      have hdvd : (q : ℤ) ∣ ((z : ℤ) - (c : ℤ)) := ⟨t, by
        have : ((z : ℝ) - (c : ℝ)) = (q : ℝ) * (t : ℝ) := by
          rw [div_eq_iff (by exact_mod_cast hq_pos.ne')] at hre; linarith
        exact_mod_cast this⟩
      rcases hdvd with ⟨u, hu⟩
      have : (z : ℤ) % (q : ℤ) = (c : ℤ) := by
        have h1 : (z : ℤ) = (c : ℤ) + (q : ℤ) * u := by linarith
        rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hc)]
      exact hmod (by exact_mod_cast this)
    rw [geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

/-- Exact orthogonality of additive characters modulo `3^k`. -/
theorem char_orth_three_pow (k c z : ℕ) (hc : c < 3 ^ k) :
    (∑ a ∈ Finset.range (3 ^ k),
      eReal ((a : ℝ) * ((z : ℝ) - (c : ℝ)) / ((3 ^ k : ℕ) : ℝ))) =
      if z % 3 ^ k = c then ((3 ^ k : ℕ) : ℂ) else 0 :=
  char_orth_nat (3 ^ k) c z (by positivity) hc

end

end CollatzAnalytic.TentCutoffAndFourierInversionBase

/- APAF Bioinformatics | TentCutoffAndFourierInversionBase.lean | Approved | 2026-12-20 -/
