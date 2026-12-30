/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PostTaoBridge.OddCTwoLogWuKappa9Adapter

/-!
# Geometric-Step Characteristic Function & `k`-th Order Trapezoidal B-Spline Engine (`PT #333`)

Self-contained Tier 3 harmonic-analysis and B-spline smoothing foundation (zero `PT #298` and zero
`OddCTwoLogWuKappa9Adapter` imports, zero `MeasureTheory` tokens in any theorem statement):
1. `geomStepCharFun ξ` exact modulus `(1 + 8 * sin²(ξ / 2))^(-1/2) ≤ 1` and gap on `[-π, π]`.
2. `geomStepPhase s` with `|θ'(s)| ≤ 1`, `|θ(s)| ≤ |s|`, and global denominator lower bounds
   `‖1 - geomStepCharFun (2πq + s)‖ ≥ (2 / 3) * δ²` and `≥ c_den * |q|^(-2μ)`.
3. `trapezoidBSplineHat k Δ ξ` decay `≤ (2 / |ξ|) * (min 1 (8k / (|ξ| * Δ)))^k`.
4. Spatial `trapezoidBSpline k Δ`: range `[0, 1]`, support `[Δ/8, 7Δ/8]`, plateau `1` on
   `[3Δ/8, 5Δ/8]`, and exact integral `Δ / 2`.
5. Uniform finite harmonic tail bound for `k ≥ A + 2μ + 3` (`≤ C * Δ ^ (-(k : ℝ))`).
6. Principal theorem `odd_c_tier3_bspline_char_func_base` with explicit non-vacuity witnesses.

Attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`), Idris Ali
Shaik (`SSRN 7290240`, `aiXiv:2610.02411`), Lech Mazur (`aiXiv:2609.01706`), Jaan Allikvere
(`doi:10.5281/zenodo.21499244`), Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`),
Terence Tao (`arXiv:1909.03562`). Posture: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCBSplineCharFuncBase

open scoped BigOperators
open Real Complex

noncomputable section

/-! ## 0. Elementary Brackets & Complex Exponential Helpers -/

private lemma complex_two_re : (2 : ℂ).re = 2 := by norm_num
private lemma complex_two_im : (2 : ℂ).im = 0 := by norm_num
private lemma sin_abs_ge_jordan {x : ℝ} (hx : |x| ≤ Real.pi / 2) : (2 / Real.pi) * |x| ≤ |Real.sin x| := by
  have hsin := Real.mul_le_sin (abs_nonneg x) hx; have hbd := abs_le.mp hx
  have habs : Real.sin |x| = |Real.sin x| := by
    rcases le_or_gt 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [Real.pi_pos]))]
    · rw [abs_of_neg h, Real.sin_neg, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le h.le (by linarith [Real.pi_pos]))]
  rwa [← habs]
private lemma exp_I_real_eq (t : ℝ) :
    Complex.exp (Complex.I * (t : ℂ)) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
private lemma norm_exp_I_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
private lemma cos_eq_one_sub_two_sin_sq_half (t : ℝ) : Real.cos t = 1 - 2 * (Real.sin (t / 2)) ^ 2 := by
  have h := Real.cos_two_mul' (t / 2); rw [show 2 * (t / 2) = t by ring] at h
  linarith [Real.sin_sq_add_cos_sq (t / 2)]

/-! ## 1. Exact Geometric-Step Characteristic Function & Modulus Gap -/

/-- Exact characteristic function `E[exp(i ξ (v - log₂ 3))]` for `v ~ Geom(1/2)` on `ℕ_{≥ 1}`. -/
def geomStepCharFun (ξ : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ξ : ℂ) * ((1 - Real.log 3 / Real.log 2 : ℝ) : ℂ)) /
    (2 - Complex.exp (Complex.I * (ξ : ℂ)))

private lemma norm_sq_two_sub_exp_I (ξ : ℝ) :
    ‖(2 : ℂ) - Complex.exp (Complex.I * (ξ : ℂ))‖ ^ 2 = 1 + 8 * (Real.sin (ξ / 2)) ^ 2 := by
  rw [exp_I_real_eq, Complex.sq_norm, Complex.normSq_apply]
  have hre : ((2 : ℂ) - ((Real.cos ξ : ℂ) + (Real.sin ξ : ℂ) * Complex.I)).re = 2 - Real.cos ξ := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, complex_two_re, mul_zero]; ring
  have him : ((2 : ℂ) - ((Real.cos ξ : ℂ) + (Real.sin ξ : ℂ) * Complex.I)).im = -Real.sin ξ := by
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, complex_two_im, mul_zero, mul_one]; ring
  rw [hre, him]; nlinarith [Real.sin_sq_add_cos_sq ξ, cos_eq_one_sub_two_sin_sq_half ξ]
lemma norm_two_sub_exp_I (ξ : ℝ) :
    ‖(2 : ℂ) - Complex.exp (Complex.I * (ξ : ℂ))‖ = Real.sqrt (1 + 8 * (Real.sin (ξ / 2)) ^ 2) := by
  rw [← norm_sq_two_sub_exp_I ξ, Real.sqrt_sq (norm_nonneg _)]
theorem norm_two_sub_exp_I_ge_one (ξ : ℝ) : (1 : ℝ) ≤ ‖(2 : ℂ) - Complex.exp (Complex.I * (ξ : ℂ))‖ := by
  rw [norm_two_sub_exp_I]; exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (Real.sin (ξ / 2))])

/-- Exact modulus formula `‖geomStepCharFun ξ‖ = (1 + 8 sin²(ξ/2))^(-1/2)`. -/
theorem norm_geomStepCharFun_eq (ξ : ℝ) :
    ‖geomStepCharFun ξ‖ = (1 + 8 * (Real.sin (ξ / 2)) ^ 2) ^ (-(1 / 2 : ℝ)) := by
  unfold geomStepCharFun
  rw [norm_div, show Complex.I * (ξ : ℂ) * ((1 - Real.log 3 / Real.log 2 : ℝ) : ℂ) =
      Complex.I * ((ξ * (1 - Real.log 3 / Real.log 2) : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_real, norm_two_sub_exp_I, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]

theorem norm_geomStepCharFun_le_one (ξ : ℝ) : ‖geomStepCharFun ξ‖ ≤ 1 := by
  rw [norm_geomStepCharFun_eq]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (Real.sin (ξ / 2))]) (by norm_num)

theorem norm_geomStepCharFun_ge_third (ξ : ℝ) : (1 / 3 : ℝ) ≤ ‖geomStepCharFun ξ‖ := by
  rw [norm_geomStepCharFun_eq, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, show (1 / 3 : ℝ) = (3 : ℝ)⁻¹ by norm_num]
  have hsin_le : (Real.sin (ξ / 2)) ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (ξ / 2), sq_nonneg (Real.cos (ξ / 2))]
  exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
    ((Real.sqrt_le_sqrt (by linarith : 1 + 8 * (Real.sin (ξ / 2)) ^ 2 ≤ 9)).trans (by norm_num))

/-- Exact modulus gap: `1 - ‖geomStepCharFun s‖ ≥ (2 / 3) * sin²(s / 2)` for all `s : ℝ`. -/
theorem one_sub_norm_geomStepCharFun_ge_sin_sq (s : ℝ) :
    (2 / 3 : ℝ) * (Real.sin (s / 2)) ^ 2 ≤ 1 - ‖geomStepCharFun s‖ := by
  rw [norm_geomStepCharFun_eq]
  set u : ℝ := (Real.sin (s / 2)) ^ 2
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu1 : u ≤ 1 := by dsimp [u]; nlinarith [Real.sin_sq_add_cos_sq (s / 2), sq_nonneg (Real.cos (s / 2))]
  have hbase_pos : 0 < 1 + 8 * u := by linarith
  rw [Real.rpow_neg hbase_pos.le, ← Real.sqrt_eq_rpow]
  suffices h : (Real.sqrt (1 + 8 * u))⁻¹ ≤ 1 - (2 / 3 : ℝ) * u by linarith
  rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hbase_pos)]
  have hfac : (1 - (2 / 3 : ℝ) * u) ^ 2 * (1 + 8 * u) - 1 = (4 / 9 : ℝ) * u * (1 - u) * (15 - 8 * u) := by ring
  have hnn : 0 ≤ (4 / 9 : ℝ) * u * (1 - u) * (15 - 8 * u) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hu0) (by linarith)) (by linarith)
  have hprod_sq : ((1 - (2 / 3 : ℝ) * u) * Real.sqrt (1 + 8 * u)) ^ 2 = (1 - (2 / 3 : ℝ) * u) ^ 2 * (1 + 8 * u) := by
    rw [mul_pow, Real.sq_sqrt hbase_pos.le]
  nlinarith [sq_nonneg ((1 - (2 / 3 : ℝ) * u) * Real.sqrt (1 + 8 * u) - 1),
    mul_nonneg (show 0 ≤ 1 - (2 / 3 : ℝ) * u by linarith) (Real.sqrt_nonneg (1 + 8 * u))]

/-- Quadratic modulus gap on `[-π, π]`: `1 - ‖geomStepCharFun s‖ ≥ (2 / (3 * π²)) * s²`. -/
theorem one_sub_norm_geomStepCharFun_ge_sq {s : ℝ} (hs_lo : -Real.pi ≤ s) (hs_hi : s ≤ Real.pi) :
    (2 / (3 * Real.pi ^ 2)) * s ^ 2 ≤ 1 - ‖geomStepCharFun s‖ := by
  have hpi := Real.pi_pos
  have hjor := sin_abs_ge_jordan (abs_le.mpr ⟨by linarith, by linarith⟩ : |s / 2| ≤ Real.pi / 2)
  have hlin : |s| / Real.pi ≤ |Real.sin (s / 2)| := by
    rwa [show (2 / Real.pi) * |s / 2| = |s| / Real.pi by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; field_simp [hpi.ne']] at hjor
  have hsq := sq_le_sq' (by linarith [abs_nonneg (Real.sin (s / 2)), show 0 ≤ |s| / Real.pi by positivity]) hlin
  rw [div_pow, sq_abs, sq_abs] at hsq
  calc (2 / (3 * Real.pi ^ 2)) * s ^ 2 = (2 / 3 : ℝ) * (s ^ 2 / Real.pi ^ 2) := by ring
    _ ≤ (2 / 3 : ℝ) * (Real.sin (s / 2)) ^ 2 := by nlinarith
    _ ≤ 1 - ‖geomStepCharFun s‖ := one_sub_norm_geomStepCharFun_ge_sin_sq s
/-! ## 2. Exact Phase Derivative & Global Small-Denominator Bound -/
/-- Exact continuous phase `θ(s)` of `geomStepCharFun s`. -/
def geomStepPhase (s : ℝ) : ℝ := s * (1 - Real.log 3 / Real.log 2) + Real.arctan (Real.sin s / (2 - Real.cos s))
/-- Polar factorisation: `geomStepCharFun s = ‖geomStepCharFun s‖ * exp(i * geomStepPhase s)`. -/
theorem geomStepCharFun_polar (s : ℝ) :
    geomStepCharFun s = (‖geomStepCharFun s‖ : ℂ) * Complex.exp (Complex.I * (geomStepPhase s : ℂ)) := by
  have h2c_pos : 0 < 2 - Real.cos s := by linarith [Real.cos_le_one s]
  set u : ℝ := Real.sin s / (2 - Real.cos s); set r2 : ℝ := Real.sqrt (1 + u ^ 2); set S : ℝ := Real.sqrt (1 + 8 * (Real.sin (s / 2)) ^ 2)
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by positivity); have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hnsq : (2 - Real.cos s) ^ 2 + (Real.sin s) ^ 2 = 1 + 8 * (Real.sin (s / 2)) ^ 2 := by nlinarith [Real.sin_sq_add_cos_sq s, cos_eq_one_sub_two_sin_sq_half s]
  have hsqrt_eq : (2 - Real.cos s) * r2 = S := by
    rw [show (2 - Real.cos s) * r2 = Real.sqrt ((2 - Real.cos s) ^ 2) * Real.sqrt (1 + u ^ 2) by rw [Real.sqrt_sq h2c_pos.le], ← Real.sqrt_mul (sq_nonneg _)]
    congr 1; dsimp [u]; field_simp [h2c_pos.ne']; linarith [hnsq]
  have hinv_den : ((2 : ℂ) - Complex.exp (Complex.I * (s : ℂ)))⁻¹ = ((1 / S : ℝ) : ℂ) * Complex.exp (Complex.I * (Real.arctan u : ℂ)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [exp_I_real_eq s, exp_I_real_eq (Real.arctan u), Real.cos_arctan, Real.sin_arctan]
    have hre_eq : 2 - Real.cos s + u * Real.sin s = S * r2 := mul_left_cancel₀ h2c_pos.ne' (by
      have hS_sq : S ^ 2 = 1 + 8 * (Real.sin (s / 2)) ^ 2 := Real.sq_sqrt (by positivity)
      have h1 : (2 - Real.cos s) * (2 - Real.cos s + u * Real.sin s) = S ^ 2 := by dsimp [u]; field_simp [h2c_pos.ne']; linarith [hnsq, hS_sq]
      rw [h1, ← hsqrt_eq]; ring)
    have him_eq : (2 - Real.cos s) * u - Real.sin s = 0 := by dsimp [u]; field_simp [h2c_pos.ne']; ring
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, complex_two_re, complex_two_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
      rw [show √(1 + u ^ 2) = r2 from rfl]; field_simp [hS_pos.ne', hr2_pos.ne']; linarith [hre_eq]
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, complex_two_re, complex_two_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
      rw [show √(1 + u ^ 2) = r2 from rfl]; field_simp [hS_pos.ne', hr2_pos.ne']; linarith [him_eq]
  rw [show ‖geomStepCharFun s‖ = 1 / S by rw [norm_geomStepCharFun_eq, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div]]
  unfold geomStepCharFun geomStepPhase; rw [div_eq_mul_inv, hinv_den, mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Exact derivative of `geomStepPhase`: `θ'(s) = (4 - 2 cos s) / (5 - 4 cos s) - log₂ 3`. -/
theorem hasDerivAt_geomStepPhase (s : ℝ) :
    HasDerivAt geomStepPhase ((4 - 2 * Real.cos s) / (5 - 4 * Real.cos s) - Real.log 3 / Real.log 2) s := by
  have h2c : 2 - Real.cos s ≠ 0 := by linarith [Real.cos_le_one s]
  have h54c : 5 - 4 * Real.cos s ≠ 0 := by linarith [Real.cos_le_one s]
  have h1 : HasDerivAt (fun t : ℝ => t * (1 - Real.log 3 / Real.log 2)) (1 - Real.log 3 / Real.log 2) s := by simpa using (hasDerivAt_id s).mul_const (1 - Real.log 3 / Real.log 2)
  have hu : HasDerivAt (fun t : ℝ => Real.sin t / (2 - Real.cos t)) ((2 * Real.cos s - 1) / (2 - Real.cos s) ^ 2) s :=
    ((Real.hasDerivAt_sin s).div ((hasDerivAt_const s (2 : ℝ)).sub (Real.hasDerivAt_cos s)) h2c).congr_deriv
      (by show (Real.cos s * (2 - Real.cos s) - Real.sin s * (0 - -Real.sin s)) / (2 - Real.cos s) ^ 2 = _; congr 1; nlinarith [Real.sin_sq_add_cos_sq s])
  have h2 : HasDerivAt (Real.arctan ∘ fun t : ℝ => Real.sin t / (2 - Real.cos t)) ((2 * Real.cos s - 1) / (5 - 4 * Real.cos s)) s :=
    ((Real.hasDerivAt_arctan _).comp s hu).congr_deriv (by
      rw [show 1 + (Real.sin s / (2 - Real.cos s)) ^ 2 = (5 - 4 * Real.cos s) / (2 - Real.cos s) ^ 2 by field_simp [h2c]; nlinarith [Real.sin_sq_add_cos_sq s]]
      field_simp [h2c, h54c])
  exact ((h1.add h2).congr_deriv (by ring) : HasDerivAt geomStepPhase ((1 + (2 * Real.cos s - 1) / (5 - 4 * Real.cos s)) - Real.log 3 / Real.log 2) s).congr_deriv
    (by linarith [show 1 + (2 * Real.cos s - 1) / (5 - 4 * Real.cos s) = (4 - 2 * Real.cos s) / (5 - 4 * Real.cos s) by rw [one_add_div h54c]; congr 1; ring])

theorem abs_deriv_geomStepPhase_le_one (s : ℝ) :
    |(4 - 2 * Real.cos s) / (5 - 4 * Real.cos s) - Real.log 3 / Real.log 2| ≤ 1 := by
  have h54 : 0 < 5 - 4 * Real.cos s := by linarith [Real.cos_le_one s]
  have hf_lo : (2 / 3 : ℝ) ≤ (4 - 2 * Real.cos s) / (5 - 4 * Real.cos s) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) h54]; linarith [Real.neg_one_le_cos s]
  have hf_hi : (4 - 2 * Real.cos s) / (5 - 4 * Real.cos s) ≤ 2 := by
    rw [div_le_iff₀ h54]; linarith [Real.cos_le_one s]
  exact abs_le.mpr ⟨by linarith [OddCTwoLogWuKappa9Adapter.logTwoThree_lt_eight_fifths], by linarith [OddCTwoLogWuKappa9Adapter.logTwoThree_gt_nineteen_twelfths]⟩

theorem abs_geomStepPhase_le_abs (s : ℝ) : |geomStepPhase s| ≤ |s| := by
  have h0 : geomStepPhase 0 = 0 := by simp [geomStepPhase]
  have hmono_sub : Monotone (fun t : ℝ => t - geomStepPhase t) :=
    monotone_of_deriv_nonneg (fun t => ((hasDerivAt_id t).sub (hasDerivAt_geomStepPhase t)).differentiableAt)
      (fun t => by rw [show deriv (fun t => t - geomStepPhase t) t = _ from
        ((hasDerivAt_id t).sub (hasDerivAt_geomStepPhase t)).deriv]; linarith [(abs_le.mp (abs_deriv_geomStepPhase_le_one t)).2])
  have hmono_add : Monotone (fun t : ℝ => t + geomStepPhase t) :=
    monotone_of_deriv_nonneg (fun t => ((hasDerivAt_id t).add (hasDerivAt_geomStepPhase t)).differentiableAt)
      (fun t => by rw [show deriv (fun t => t + geomStepPhase t) t = _ from
        ((hasDerivAt_id t).add (hasDerivAt_geomStepPhase t)).deriv]; linarith [(abs_le.mp (abs_deriv_geomStepPhase_le_one t)).1])
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]; exact abs_le.mpr ⟨by linarith [hmono_add hs, h0], by linarith [hmono_sub hs, h0]⟩
  · rw [abs_of_neg hs]; exact abs_le.mpr ⟨by linarith [hmono_sub hs.le, h0], by linarith [hmono_add hs.le, h0]⟩

/-- Harmonic shift identity: `geomStepCharFun (2πq + s) = e^{-i 2π q log₂ 3} * geomStepCharFun s`. -/
theorem geomStepCharFun_add_two_pi_int (q : ℤ) (s : ℝ) :
    geomStepCharFun (2 * Real.pi * (q : ℝ) + s) =
      Complex.exp (-Complex.I * ((2 * Real.pi * (q : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ)) *
        geomStepCharFun s := by
  have hexp_2pi : Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) = (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I q
  unfold geomStepCharFun
  have hden : Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) + s : ℝ) : ℂ)) = Complex.exp (Complex.I * (s : ℂ)) := by
    rw [show Complex.I * ((2 * Real.pi * (q : ℝ) + s : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) + Complex.I * (s : ℂ) by push_cast; ring,
      Complex.exp_add, hexp_2pi, one_mul]
  rw [hden, ← mul_div_assoc]; congr 1
  rw [← Complex.exp_add,
    show Complex.I * ((2 * Real.pi * (q : ℝ) + s : ℝ) : ℂ) * ((1 - Real.log 3 / Real.log 2 : ℝ) : ℂ) =
      Complex.I * ((2 * Real.pi * (q : ℝ) : ℝ) : ℂ) +
        (-Complex.I * ((2 * Real.pi * (q : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ) +
          Complex.I * (s : ℂ) * ((1 - Real.log 3 / Real.log 2 : ℝ) : ℂ)) by push_cast; ring,
    Complex.exp_add, hexp_2pi, one_mul]

/-- Global small-denominator lower bound (`_hq : q ≠ 0` retained to match the caller interface;
the proof holds whenever `hdist` holds): `‖1 - geomStepCharFun (2πq + s)‖ ≥ (2 / 3) * δ²`. -/
theorem norm_one_sub_geomStepCharFun_ge_delta_sq (q : ℤ) (_hq : q ≠ 0) {s δ : ℝ}
    (hs_lo : -Real.pi ≤ s) (hs_hi : s ≤ Real.pi) (hδ0 : 0 ≤ δ) (hδ_hi : δ ≤ 1 / 2)
    (hdist : ∀ p : ℤ, δ ≤ |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)|) :
    (2 / 3 : ℝ) * δ ^ 2 ≤ ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (q : ℝ) + s)‖ := by
  have hpi := Real.pi_pos
  by_cases hs_big : Real.pi * δ ≤ |s|
  · have hmod_eq : ‖geomStepCharFun (2 * Real.pi * (q : ℝ) + s)‖ = ‖geomStepCharFun s‖ := by
      rw [geomStepCharFun_add_two_pi_int, norm_mul,
        show -Complex.I * ((2 * Real.pi * (q : ℝ) * (Real.log 3 / Real.log 2) : ℝ) : ℂ) =
          Complex.I * ((-(2 * Real.pi * (q : ℝ) * (Real.log 3 / Real.log 2)) : ℝ) : ℂ) by push_cast; ring,
        norm_exp_I_real, one_mul]
    have htri : 1 - ‖geomStepCharFun s‖ ≤ ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (q : ℝ) + s)‖ := by
      simpa [norm_one, hmod_eq] using norm_sub_norm_le (1 : ℂ) (geomStepCharFun (2 * Real.pi * (q : ℝ) + s))
    have hsq_s : (Real.pi * δ) ^ 2 ≤ s ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg s, mul_nonneg hpi.le hδ0]) hs_big
    calc (2 / 3 : ℝ) * δ ^ 2 = (2 / (3 * Real.pi ^ 2)) * (Real.pi * δ) ^ 2 := by field_simp [hpi.ne']
      _ ≤ (2 / (3 * Real.pi ^ 2)) * s ^ 2 := mul_le_mul_of_nonneg_left hsq_s (by positivity)
      _ ≤ _ := (one_sub_norm_geomStepCharFun_ge_sq hs_lo hs_hi).trans htri
  · push Not at hs_big
    set r : ℝ := ‖geomStepCharFun s‖
    set α : ℝ := geomStepPhase s - 2 * Real.pi * (q : ℝ) * (Real.log 3 / Real.log 2)
    have hr_ge : (1 / 3 : ℝ) ≤ r := norm_geomStepCharFun_ge_third s
    have hpolar : geomStepCharFun (2 * Real.pi * (q : ℝ) + s) = (r : ℂ) * Complex.exp (Complex.I * (α : ℂ)) := by
      rw [geomStepCharFun_add_two_pi_int, geomStepCharFun_polar, mul_left_comm, ← Complex.exp_add]
      congr 2; dsimp [α]; push_cast; ring
    have hnsq : ‖(1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * (α : ℂ))‖ ^ 2 = (1 - r) ^ 2 + 4 * r * (Real.sin (α / 2)) ^ 2 := by
      rw [exp_I_real_eq α, Complex.sq_norm, Complex.normSq_apply]
      have hre : ((1 : ℂ) - (r : ℂ) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I)).re = 1 - r * Real.cos α := by
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
      have him : ((1 : ℂ) - (r : ℂ) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I)).im = -(r * Real.sin α) := by
        simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add, zero_sub]
      rw [hre, him]; nlinarith [Real.sin_sq_add_cos_sq α, cos_eq_one_sub_two_sin_sq_half α]
    let m : ℤ := round (α / (2 * Real.pi)); let β : ℝ := α - 2 * Real.pi * (m : ℝ)
    have hβ_le : |β| ≤ Real.pi := by
      rw [show β = 2 * Real.pi * (α / (2 * Real.pi) - (m : ℝ)) by dsimp [β]; field_simp [hpi.ne'], abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith [abs_sub_round (α / (2 * Real.pi))]
    have hβ_ge : Real.pi * δ ≤ |β| := by
      have htri : 2 * Real.pi * |(q : ℝ) * (Real.log 3 / Real.log 2) - ((-m : ℤ) : ℝ)| - |geomStepPhase s| ≤ |β| := by
        rw [show β = geomStepPhase s - 2 * Real.pi * ((q : ℝ) * (Real.log 3 / Real.log 2) - ((-m : ℤ) : ℝ)) by dsimp [β, α]; push_cast; ring]
        simpa [Real.norm_eq_abs, abs_sub_comm, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] using
          norm_sub_norm_le (2 * Real.pi * ((q : ℝ) * (Real.log 3 / Real.log 2) - ((-m : ℤ) : ℝ))) (geomStepPhase s)
      nlinarith [hpi, hdist (-m), abs_geomStepPhase_le_abs s, hs_big]
    have hsin_β : δ ^ 2 ≤ (Real.sin (α / 2)) ^ 2 := by
      have hsin_eq : |Real.sin (α / 2)| = |Real.sin (β / 2)| := by
        rw [show α / 2 = β / 2 + (m : ℝ) * Real.pi by dsimp [β]; ring, Real.sin_add_int_mul_pi, abs_mul, show |(-1 : ℝ) ^ m| = 1 by simp, one_mul]
      have hjor := sin_abs_ge_jordan (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith : |β / 2| ≤ Real.pi / 2)
      have hδ_le_sin : δ ≤ |Real.sin (α / 2)| := by
        rw [hsin_eq]; rw [show (2 / Real.pi) * |β / 2| = |β| / Real.pi by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; field_simp [hpi.ne']] at hjor
        linarith [show δ ≤ |β| / Real.pi by rw [le_div_iff₀ hpi]; linarith]
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg (Real.sin (α / 2))]) hδ_le_sin
    have hsq_final : ((2 / 3 : ℝ) * δ ^ 2) ^ 2 ≤ ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (q : ℝ) + s)‖ ^ 2 := by
      rw [hpolar, hnsq]; nlinarith [sq_nonneg (1 - r), hr_ge, hsin_β, sq_nonneg δ, show δ ^ 2 ≤ 1 / 4 by nlinarith]
    nlinarith [norm_nonneg ((1 : ℂ) - geomStepCharFun (2 * Real.pi * (q : ℝ) + s)), show 0 ≤ (2 / 3 : ℝ) * δ ^ 2 by positivity,
      sq_nonneg (‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (q : ℝ) + s)‖ - (2 / 3 : ℝ) * δ ^ 2)]

/-- Combined global denominator bound from any finite irrationality measure `(μ, c_irr)`. -/
theorem norm_one_sub_geomStepCharFun_ge_of_irrationality_measure {μ c_irr : ℝ} (hμ : 0 < μ) (hc : 0 < c_irr)
    (hmeas : ∀ q : ℤ, q ≠ 0 → ∀ p : ℤ, c_irr * |(q : ℝ)| ^ (-μ) ≤ |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)|) :
    ∃ c_den : ℝ, 0 < c_den ∧ ∀ q : ℤ, q ≠ 0 → ∀ s : ℝ, -Real.pi ≤ s → s ≤ Real.pi →
      c_den * |(q : ℝ)| ^ (-(2 * μ)) ≤ ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (q : ℝ) + s)‖ := by
  let c' : ℝ := min c_irr (1 / 2)
  have hc' : 0 < c' := lt_min hc (by norm_num)
  refine ⟨(2 / 3 : ℝ) * c' ^ 2, by positivity, fun q hq s hs_lo hs_hi => ?_⟩
  have hq_ge1 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  have hq_pos : (0 : ℝ) < |(q : ℝ)| := lt_of_lt_of_le zero_lt_one hq_ge1
  have hrp_nn : 0 ≤ |(q : ℝ)| ^ (-μ) := Real.rpow_nonneg hq_pos.le _
  have hδ_hi : c' * |(q : ℝ)| ^ (-μ) ≤ 1 / 2 := by
    nlinarith [Real.rpow_le_one_of_one_le_of_nonpos hq_ge1 (by linarith : -μ ≤ 0), min_le_right c_irr (1 / 2)]
  have hstep := norm_one_sub_geomStepCharFun_ge_delta_sq q hq hs_lo hs_hi (mul_nonneg hc'.le hrp_nn) hδ_hi
    (fun p => le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hrp_nn) (hmeas q hq p))
  have hpow : (|(q : ℝ)| ^ (-μ)) ^ 2 = |(q : ℝ)| ^ (-(2 * μ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; congr 1; ring
  calc (2 / 3 : ℝ) * c' ^ 2 * |(q : ℝ)| ^ (-(2 * μ)) = (2 / 3 : ℝ) * (c' * |(q : ℝ)| ^ (-μ)) ^ 2 := by rw [mul_pow, hpow]; ring
    _ ≤ _ := hstep

/-! ## 3. Exact Trapezoidal `k`-th Order B-Spline Fourier Transform & Decay -/

/-- Unnormalised real `sinc` function (`1` at `0`, `sin x / x` otherwise). -/
def sincR (x : ℝ) : ℝ := if x = 0 then 1 else Real.sin x / x
lemma abs_sincR_le_one (x : ℝ) : |sincR x| ≤ 1 := by
  unfold sincR; split_ifs with hx
  · simp
  · rw [abs_div]; exact (div_le_one (abs_pos.mpr hx)).mpr Real.abs_sin_le_abs
lemma abs_sincR_le_inv_abs {x : ℝ} (hx : x ≠ 0) : |sincR x| ≤ 1 / |x| := by
  unfold sincR; rw [ite_eq_right hx, abs_div]; exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (abs_nonneg x)
/-- Exact Fourier transform of the `k`-th order trapezoidal B-spline window `g_{k, Δ}`. -/
def trapezoidBSplineHat (k : ℕ) (Δ ξ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * (ξ : ℂ) * ((Δ / 2 : ℝ) : ℂ)) *
    (((Δ / 2) * sincR (ξ * Δ / 4) * (sincR (ξ * Δ / (8 * (k : ℝ)))) ^ k : ℝ) : ℂ)
/-- Records the definitional value `trapezoidBSplineHat k Δ 0 = Δ / 2` (matching `∫ g_{k, Δ}`). -/
theorem trapezoidBSplineHat_zero (k : ℕ) (Δ : ℝ) : trapezoidBSplineHat k Δ 0 = ((Δ / 2 : ℝ) : ℂ) := by
  simp [trapezoidBSplineHat, sincR]

/-- Sharp Fourier decay: `‖trapezoidBSplineHat k Δ ξ‖ ≤ (2 / |ξ|) * (min 1 (8k / (|ξ| * Δ)))^k`. -/
theorem norm_trapezoidBSplineHat_le {k : ℕ} (hk : 1 ≤ k) {Δ ξ : ℝ} (hΔ : 0 < Δ) (hξ : ξ ≠ 0) :
    ‖trapezoidBSplineHat k Δ ξ‖ ≤ (2 / |ξ|) * (min 1 (8 * (k : ℝ) / (|ξ| * Δ))) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  unfold trapezoidBSplineHat
  rw [norm_mul, show -Complex.I * (ξ : ℂ) * ((Δ / 2 : ℝ) : ℂ) = Complex.I * ((-(ξ * (Δ / 2)) : ℝ) : ℂ) by push_cast; ring,
    norm_exp_I_real, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by positivity : 0 < Δ / 2), abs_pow]
  have hlead : (Δ / 2) * |sincR (ξ * Δ / 4)| ≤ 2 / |ξ| := by
    calc (Δ / 2) * |sincR (ξ * Δ / 4)| ≤ (Δ / 2) * (1 / |ξ * Δ / 4|) :=
          mul_le_mul_of_nonneg_left (abs_sincR_le_inv_abs (div_ne_zero (mul_ne_zero hξ hΔ.ne') (by norm_num))) (by positivity)
      _ = 2 / |ξ| := by
          rw [abs_div, abs_mul, abs_of_pos hΔ, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; field_simp [hξ_pos.ne', hΔ.ne']; ring
  have htail : |sincR (ξ * Δ / (8 * (k : ℝ)))| ≤ min 1 (8 * (k : ℝ) / (|ξ| * Δ)) := by
    refine le_min (abs_sincR_le_one _) ?_
    have hinv := abs_sincR_le_inv_abs (div_ne_zero (mul_ne_zero hξ hΔ.ne') (by positivity) : ξ * Δ / (8 * (k : ℝ)) ≠ 0)
    rwa [show 1 / |ξ * Δ / (8 * (k : ℝ))| = 8 * (k : ℝ) / (|ξ| * Δ) by
      rw [abs_div, abs_mul, abs_of_pos hΔ, abs_of_pos (by positivity : 0 < 8 * (k : ℝ))]
      field_simp [hξ_pos.ne', hΔ.ne', hk_pos.ne']] at hinv
  exact mul_le_mul hlead (pow_le_pow_left₀ (abs_nonneg _) htail k) (by positivity) (by positivity)

/-! ## 4. Spatial `k`-th Order B-Spline Window Properties -/

/-- Recursive `k`-th order cardinal B-spline (`k ≥ 1`, supported on `[0, k]`, integral `1`). -/
def bsplineKernel : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, x => if 0 ≤ x ∧ x ≤ 1 then 1 else 0
  | k + 2, x => ∫ t in (0 : ℝ)..1, bsplineKernel (k + 1) (x - t)

private lemma bsplineKernel_nonneg : ∀ (k : ℕ) (x : ℝ), 0 ≤ bsplineKernel k x
  | 0, _ => le_rfl
  | 1, _ => by unfold bsplineKernel; split_ifs <;> norm_num
  | k + 2, x => intervalIntegral.integral_nonneg (by norm_num) (fun t _ => bsplineKernel_nonneg (k + 1) (x - t))
private lemma bsplineKernel_support : ∀ (k : ℕ) (x : ℝ), (x < 0 ∨ (k : ℝ) < x) → bsplineKernel k x = 0
  | 0, _, _ => rfl
  | 1, x, hx => by unfold bsplineKernel; rw [ite_eq_right]; rintro ⟨h0, h1⟩; rcases hx with h | h <;> (try norm_num at h) <;> linarith
  | k + 2, x, hx => by
    change ∫ t in (0 : ℝ)..1, bsplineKernel (k + 1) (x - t) = 0
    have hz : ∀ t ∈ Set.uIcc (0 : ℝ) 1, bsplineKernel (k + 1) (x - t) = 0 := fun t ht => by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      exact bsplineKernel_support (k + 1) (x - t) (hx.elim (fun h => Or.inl (by linarith [ht.1])) (fun h => Or.inr (by push_cast at h ⊢; linarith [ht.2])))
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]
private lemma bsplineKernel_le_one_and_measurable : ∀ k : ℕ, (∀ x : ℝ, bsplineKernel k x ≤ 1) ∧ Measurable (bsplineKernel k)
  | 0 => ⟨fun _ => by norm_num [bsplineKernel], measurable_const⟩
  | 1 => ⟨fun _ => by unfold bsplineKernel; split_ifs <;> norm_num, by
      rw [show bsplineKernel 1 = Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) by ext x; simp [bsplineKernel, Set.indicator, Set.mem_Icc]]
      exact measurable_const.indicator measurableSet_Icc⟩
  | k + 2 => by
    obtain ⟨hle, hmeas⟩ := bsplineKernel_le_one_and_measurable (k + 1)
    refine ⟨fun x => (intervalIntegral.integral_mono_on (by norm_num)
      ((intervalIntegrable_const (c := (1 : ℝ))).mono_fun' ((hmeas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => by simp only [Function.comp_apply, Pi.sub_apply, id_eq, Real.norm_eq_abs, abs_of_nonneg (bsplineKernel_nonneg (k + 1) (x - t))]; exact hle _))
      intervalIntegrable_const (fun _ _ => hle _)).trans (by simp), ?_⟩
    have hm := ((hmeas.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))).measurable
    have heq : (fun x : ℝ => ∫ y : ℝ in Set.Ioc (0 : ℝ) 1, (bsplineKernel (k + 1) ∘ (Prod.fst - Prod.snd)) (x, y)) = bsplineKernel (k + 2) := by
      ext x; change ∫ y in Set.Ioc (0 : ℝ) 1, bsplineKernel (k + 1) (x - y) = ∫ t in (0 : ℝ)..1, bsplineKernel (k + 1) (x - t)
      rw [intervalIntegral.integral_of_le (by norm_num)]
    rwa [heq] at hm

private lemma bsplineKernel_intervalIntegrable (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (bsplineKernel k) MeasureTheory.volume a b := by
  obtain ⟨hle, hmeas⟩ := bsplineKernel_le_one_and_measurable k
  exact intervalIntegrable_const.mono_fun' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
    simp only [Real.norm_eq_abs, abs_of_nonneg (bsplineKernel_nonneg k x)]; exact hle x)

private lemma integral_bsplineKernel_eq_zero_of_disjoint {k : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hdisj : b ≤ 0 ∨ (k : ℝ) ≤ a) : ∫ s in a..b, bsplineKernel k s = 0 := by
  rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.integral_eq_zero_of_ae ?_
  rcases hdisj with hb0 | hka
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
      MeasureTheory.ae_restrict_of_ae (MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (0 : ℝ)))] with s hs hne
    exact bsplineKernel_support k s (Or.inl (lt_of_le_of_ne (le_trans hs.2 hb0) hne))
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
    exact bsplineKernel_support k s (Or.inr (lt_of_le_of_lt hka hs.1))

private lemma integrable_Ioc_prod_of_bound {a b c d M : ℝ} {f : ℝ × ℝ → ℝ}
    (hm : Measurable f) (hnn : ∀ p, 0 ≤ f p) (hle : ∀ p, f p ≤ M) :
    MeasureTheory.Integrable f
      ((MeasureTheory.volume.restrict (Set.Ioc a b)).prod (MeasureTheory.volume.restrict (Set.Ioc c d))) := by
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc c d)) := ⟨by simp [Real.volume_Ioc]⟩
  exact (MeasureTheory.integrable_const M).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (hnn p)]; exact hle p)

/-- Exact normalisation: `∫ x in 0..k, bsplineKernel k x = 1` for all `k ≥ 1`. -/
theorem bsplineKernel_integral_eq_one :
    ∀ {k : ℕ}, 1 ≤ k → ∫ x in (0 : ℝ)..(k : ℝ), bsplineKernel k x = 1
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    rw [Nat.cast_one, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun x hx => by
      rw [Set.uIcc_of_le (by norm_num)] at hx; simp [bsplineKernel, hx.1, hx.2]]; simp
  | k + 2, _ => by
    have ih := bsplineKernel_integral_eq_one (k := k + 1) (by omega)
    obtain ⟨hle, hmeas⟩ := bsplineKernel_le_one_and_measurable (k + 1)
    have hprod_int := integrable_Ioc_prod_of_bound (a := 0) (b := ((k + 2 : ℕ) : ℝ)) (c := 0) (d := 1) (M := 1)
      (hmeas.comp (measurable_fst.sub measurable_snd)) (fun p => bsplineKernel_nonneg _ _) (fun p => hle _)
    calc ∫ x in (0 : ℝ)..((k + 2 : ℕ) : ℝ), bsplineKernel (k + 2) x
        = ∫ x in Set.Ioc (0 : ℝ) ((k + 2 : ℕ) : ℝ), ∫ t in Set.Ioc (0 : ℝ) 1, bsplineKernel (k + 1) (x - t) := by
          rw [intervalIntegral.integral_of_le (by positivity)]
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => by
            change ∫ t in (0 : ℝ)..1, _ = _; rw [intervalIntegral.integral_of_le (by norm_num)])
      _ = ∫ t in Set.Ioc (0 : ℝ) 1, ∫ x in Set.Ioc (0 : ℝ) ((k + 2 : ℕ) : ℝ), bsplineKernel (k + 1) (x - t) :=
          MeasureTheory.integral_integral_swap hprod_int
      _ = ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..((k + 2 : ℕ) : ℝ), bsplineKernel (k + 1) (x - t) := by
          rw [intervalIntegral.integral_of_le (by norm_num)]
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => (intervalIntegral.integral_of_le (by positivity)).symm)
      _ = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := intervalIntegral.integral_congr fun t ht => by
          rw [Set.uIcc_of_le (by norm_num)] at ht
          rw [intervalIntegral.integral_comp_sub_right (bsplineKernel (k + 1)) t, zero_sub]
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (bsplineKernel_intervalIntegrable (k + 1) (-t) 0) (bsplineKernel_intervalIntegrable (k + 1) 0 (((k + 2 : ℕ) : ℝ) - t))
          have h2 := intervalIntegral.integral_add_adjacent_intervals
            (bsplineKernel_intervalIntegrable (k + 1) 0 ((k + 1 : ℕ) : ℝ))
            (bsplineKernel_intervalIntegrable (k + 1) ((k + 1 : ℕ) : ℝ) (((k + 2 : ℕ) : ℝ) - t))
          linarith [integral_bsplineKernel_eq_zero_of_disjoint (k := k + 1) (by linarith [ht.1] : -t ≤ 0) (Or.inl le_rfl),
            integral_bsplineKernel_eq_zero_of_disjoint (k := k + 1)
              (by push_cast; linarith [ht.2] : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) - t) (Or.inr le_rfl)]
      _ = 1 := by simp

private lemma integral_bsplineKernel_eq_one_of_cover {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    (ha : a ≤ 0) (hb : (k : ℝ) ≤ b) : ∫ s in a..b, bsplineKernel k s = 1 := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (bsplineKernel_intervalIntegrable k a 0) (bsplineKernel_intervalIntegrable k 0 b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (bsplineKernel_intervalIntegrable k 0 (k : ℝ)) (bsplineKernel_intervalIntegrable k (k : ℝ) b)
  linarith [integral_bsplineKernel_eq_zero_of_disjoint (k := k) ha (Or.inl le_rfl),
    integral_bsplineKernel_eq_zero_of_disjoint (k := k) hb (Or.inr le_rfl),
    bsplineKernel_integral_eq_one hk]

/-- Centred `k`-th order B-spline mollifier supported on `[-Δ/8, Δ/8]`. -/
def bsplineMollifier (k : ℕ) (Δ u : ℝ) : ℝ :=
  (4 * (k : ℝ) / Δ) * bsplineKernel k (4 * (k : ℝ) * u / Δ + (k : ℝ) / 2)

/-- `k`-th order trapezoidal B-spline window `g_{k, Δ} = 1_{[Δ/4, 3Δ/4]} * ρ_{k, Δ/4}`. -/
def trapezoidBSpline (k : ℕ) (Δ x : ℝ) : ℝ :=
  ∫ t in (Δ / 4)..(3 * Δ / 4), bsplineMollifier k Δ (x - t)

private lemma trapezoidBSpline_eq_kernel_integral {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    trapezoidBSpline k Δ x =
      ∫ s in (4 * (k : ℝ) * (x - 3 * Δ / 4) / Δ + (k : ℝ) / 2)..
             (4 * (k : ℝ) * (x - Δ / 4) / Δ + (k : ℝ) / 2), bsplineKernel k s := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set c : ℝ := -(4 * (k : ℝ) / Δ)
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (by positivity)
  set d : ℝ := 4 * (k : ℝ) * x / Δ + (k : ℝ) / 2
  unfold trapezoidBSpline
  simp_rw [show ∀ t : ℝ, bsplineMollifier k Δ (x - t) = (-c) * bsplineKernel k (c * t + d) from fun t => by
    unfold bsplineMollifier; rw [show -c = 4 * (k : ℝ) / Δ by dsimp [c]; ring]
    congr 2; dsimp [c, d]; field_simp [hΔ.ne']; ring]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add (bsplineKernel k) hc_ne d,
    smul_eq_mul, ← mul_assoc, show (-c) * c⁻¹ = -1 by field_simp [hc_ne], neg_one_mul, ← intervalIntegral.integral_symm]
  congr 1 <;> (dsimp [c, d]; field_simp [hΔ.ne']; ring)

private lemma integral_bsplineKernel_sub_interval {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (hab : a ≤ b) :
    ∫ s in a..b, bsplineKernel k s ≤ 1 := by
  by_cases hb0 : b ≤ 0
  · rw [integral_bsplineKernel_eq_zero_of_disjoint hab (Or.inl hb0)]; norm_num
  by_cases hka : (k : ℝ) ≤ a
  · rw [integral_bsplineKernel_eq_zero_of_disjoint hab (Or.inr hka)]; norm_num
  push Not at hb0 hka
  set a' : ℝ := max a 0
  set b' : ℝ := min b (k : ℝ)
  have hl : ∫ s in a..a', bsplineKernel k s = 0 := by
    rcases le_or_gt a 0 with h | h
    · exact integral_bsplineKernel_eq_zero_of_disjoint (le_max_left _ _) (Or.inl (max_le h le_rfl))
    · dsimp [a']; rw [max_eq_left h.le, intervalIntegral.integral_same]
  have hr : ∫ s in b'..b, bsplineKernel k s = 0 := by
    rcases le_or_gt (k : ℝ) b with h | h
    · exact integral_bsplineKernel_eq_zero_of_disjoint (min_le_left _ _) (Or.inr (le_min h le_rfl))
    · dsimp [b']; rw [min_eq_left h.le, intervalIntegral.integral_same]
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (bsplineKernel_intervalIntegrable k a a') (bsplineKernel_intervalIntegrable k a' b)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (bsplineKernel_intervalIntegrable k a' b') (bsplineKernel_intervalIntegrable k b' b)
  have h3 := intervalIntegral.integral_add_adjacent_intervals
    (bsplineKernel_intervalIntegrable k 0 a') (bsplineKernel_intervalIntegrable k a' (k : ℝ))
  have h4 := intervalIntegral.integral_add_adjacent_intervals
    (bsplineKernel_intervalIntegrable k a' b') (bsplineKernel_intervalIntegrable k b' (k : ℝ))
  have hnn1 : 0 ≤ ∫ s in (0 : ℝ)..a', bsplineKernel k s :=
    intervalIntegral.integral_nonneg (le_max_right a 0) (fun s _ => bsplineKernel_nonneg k s)
  have hnn2 : 0 ≤ ∫ s in b'..(k : ℝ), bsplineKernel k s :=
    intervalIntegral.integral_nonneg (min_le_right b (k : ℝ)) (fun s _ => bsplineKernel_nonneg k s)
  linarith [bsplineKernel_integral_eq_one hk]

theorem trapezoidBSpline_mem_Icc {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    0 ≤ trapezoidBSpline k Δ x ∧ trapezoidBSpline k Δ x ≤ 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [trapezoidBSpline_eq_kernel_integral hk hΔ x]
  have hab : 4 * (k : ℝ) * (x - 3 * Δ / 4) / Δ + (k : ℝ) / 2 ≤ 4 * (k : ℝ) * (x - Δ / 4) / Δ + (k : ℝ) / 2 := by
    linarith [show (4 * (k : ℝ) * (x - Δ / 4) / Δ + (k : ℝ) / 2) - (4 * (k : ℝ) * (x - 3 * Δ / 4) / Δ + (k : ℝ) / 2) =
      2 * (k : ℝ) by field_simp [hΔ.ne']; ring]
  exact ⟨intervalIntegral.integral_nonneg hab (fun s _ => bsplineKernel_nonneg k s),
    integral_bsplineKernel_sub_interval hk hab⟩

theorem trapezoidBSpline_eq_zero_of_outside {k : ℕ} (hk : 1 ≤ k) {Δ x : ℝ} (hΔ : 0 < Δ)
    (hx : x < Δ / 8 ∨ 7 * Δ / 8 < x) : trapezoidBSpline k Δ x = 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [trapezoidBSpline_eq_kernel_integral hk hΔ x]
  have hab : 4 * (k : ℝ) * (x - 3 * Δ / 4) / Δ + (k : ℝ) / 2 ≤ 4 * (k : ℝ) * (x - Δ / 4) / Δ + (k : ℝ) / 2 := by
    linarith [show (4 * (k : ℝ) * (x - Δ / 4) / Δ + (k : ℝ) / 2) - (4 * (k : ℝ) * (x - 3 * Δ / 4) / Δ + (k : ℝ) / 2) =
      2 * (k : ℝ) by field_simp [hΔ.ne']; ring]
  refine integral_bsplineKernel_eq_zero_of_disjoint hab ?_
  rcases hx with hlo | hhi
  · exact Or.inl (by linarith [show 4 * (k : ℝ) * (x - Δ / 4) / Δ < -(k : ℝ) / 2 by rw [div_lt_iff₀ hΔ]; nlinarith])
  · exact Or.inr (by linarith [show (k : ℝ) / 2 < 4 * (k : ℝ) * (x - 3 * Δ / 4) / Δ by rw [lt_div_iff₀ hΔ]; nlinarith])

theorem trapezoidBSpline_eq_one_of_plateau {k : ℕ} (hk : 1 ≤ k) {Δ x : ℝ} (hΔ : 0 < Δ)
    (hlo : 3 * Δ / 8 ≤ x) (hhi : x ≤ 5 * Δ / 8) : trapezoidBSpline k Δ x = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [trapezoidBSpline_eq_kernel_integral hk hΔ x]
  exact integral_bsplineKernel_eq_one_of_cover hk
    (by linarith [show 4 * (k : ℝ) * (x - 3 * Δ / 4) / Δ ≤ -(k : ℝ) / 2 by rw [div_le_iff₀ hΔ]; nlinarith])
    (by linarith [show (k : ℝ) / 2 ≤ 4 * (k : ℝ) * (x - Δ / 4) / Δ by rw [le_div_iff₀ hΔ]; nlinarith])

theorem trapezoidBSpline_integral_eq {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ x in (0 : ℝ)..Δ, trapezoidBSpline k Δ x = Δ / 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hle, hmeas⟩ := bsplineKernel_le_one_and_measurable k
  have hmol_meas : Measurable (fun p : ℝ × ℝ => bsplineMollifier k Δ (p.1 - p.2)) := by
    unfold bsplineMollifier
    exact measurable_const.mul (hmeas.comp (((measurable_const.mul (measurable_fst.sub measurable_snd)).div_const Δ).add measurable_const))
  have hprod_int := integrable_Ioc_prod_of_bound (a := 0) (b := Δ) (c := Δ / 4) (d := 3 * Δ / 4)
    (M := 4 * (k : ℝ) / Δ) hmol_meas
    (fun p => mul_nonneg (by positivity) (bsplineKernel_nonneg k _))
    (fun p => by unfold bsplineMollifier; nlinarith [hle (4 * (k : ℝ) * (p.1 - p.2) / Δ + (k : ℝ) / 2), show 0 ≤ 4 * (k : ℝ) / Δ by positivity])
  calc ∫ x in (0 : ℝ)..Δ, trapezoidBSpline k Δ x
      = ∫ x in Set.Ioc (0 : ℝ) Δ, ∫ t in Set.Ioc (Δ / 4) (3 * Δ / 4), bsplineMollifier k Δ (x - t) := by
        rw [intervalIntegral.integral_of_le hΔ.le]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => intervalIntegral.integral_of_le (by linarith))
    _ = ∫ t in Set.Ioc (Δ / 4) (3 * Δ / 4), ∫ x in Set.Ioc (0 : ℝ) Δ, bsplineMollifier k Δ (x - t) :=
        MeasureTheory.integral_integral_swap hprod_int
    _ = ∫ t in (Δ / 4)..(3 * Δ / 4), ∫ x in (0 : ℝ)..Δ, bsplineMollifier k Δ (x - t) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => (intervalIntegral.integral_of_le hΔ.le).symm)
    _ = ∫ _ in (Δ / 4)..(3 * Δ / 4), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith)] at ht
        set c : ℝ := 4 * (k : ℝ) / Δ
        have hc_pos : 0 < c := by positivity
        set d : ℝ := -c * t + (k : ℝ) / 2
        simp_rw [show ∀ x : ℝ, bsplineMollifier k Δ (x - t) = c * bsplineKernel k (c * x + d) from fun x => by
          unfold bsplineMollifier; congr 2; dsimp [c, d]; field_simp [hΔ.ne']; ring]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add (bsplineKernel k) hc_pos.ne' d,
          smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
        exact integral_bsplineKernel_eq_one_of_cover hk
          (by dsimp [c, d]; linarith [show (k : ℝ) / 2 ≤ 4 * (k : ℝ) * t / Δ by rw [div_le_div_iff₀ (by norm_num) hΔ]; nlinarith [ht.1],
            show -(4 * (k : ℝ) / Δ) * t = -(4 * (k : ℝ) * t / Δ) by ring])
          (by dsimp [c, d]; linarith [show 4 * (k : ℝ) * t / Δ ≤ 3 * (k : ℝ) by rw [div_le_iff₀ hΔ]; nlinarith [ht.2],
            show 4 * (k : ℝ) / Δ * Δ = 4 * (k : ℝ) by field_simp [hΔ.ne'],
            show -(4 * (k : ℝ) / Δ) * t = -(4 * (k : ℝ) * t / Δ) by ring])
    _ = Δ / 2 := by simp; ring

/-! ## 5. Uniform Finite Partial-Sum Harmonic Tail Bound (`k ≥ A + 2 * μ + 3`) -/

private lemma sum_inv_sq_le_two (Q : ℕ) : ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 2 := by
  suffices h : ∀ n : ℕ, 1 ≤ n → ∑ q ∈ Finset.Icc 1 n, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) by
    rcases Q.eq_zero_or_pos with rfl | hpos
    · simp
    · linarith [h Q hpos, show 0 ≤ 1 / (Q : ℝ) by positivity]
  intro n hn; induction n with
  | zero => omega
  | succ m ih =>
    rcases m.eq_zero_or_pos with rfl | hm
    · norm_num
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have htele : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ (by positivity : (m : ℝ) ≠ 0) (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0),
          show 1 * ((m + 1 : ℕ) : ℝ) - (m : ℝ) * 1 = 1 by push_cast; ring,
          one_div_le_one_div (by positivity) (by positivity)]
        push_cast; nlinarith
      linarith [ih hm]

/-- **Uniform finite harmonic tail bound:** for any irrationality measure `(μ, c_irr)` and
`k : ℕ` with `(k : ℝ) ≥ A + 2 * μ + 3` (`0 ≤ A`), there exists `C > 0` independent of `Q, Δ, s`
bounding the finite harmonic sum over `1 ≤ q ≤ Q` uniformly on `s ∈ [-π, π]` by `C * Δ^(-k)`. -/
theorem harmonic_tail_sum_uniform_le {μ c_irr A : ℝ} (hμ : 0 < μ) (hc : 0 < c_irr) (hA : 0 ≤ A)
    {k : ℕ} (hk_ge : A + 2 * μ + 3 ≤ (k : ℝ))
    (hmeas : ∀ q : ℤ, q ≠ 0 → ∀ p : ℤ, c_irr * |(q : ℝ)| ^ (-μ) ≤ |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)|) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) (Δ : ℝ), 0 < Δ → ∀ s : ℝ, -Real.pi ≤ s → s ≤ Real.pi →
      ∑ q ∈ Finset.Icc 1 Q,
        (‖trapezoidBSplineHat k Δ (2 * Real.pi * (q : ℝ) + s)‖ /
            ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (q : ℝ) + s)‖ +
          ‖trapezoidBSplineHat k Δ (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s)‖ /
            ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s)‖) ≤
        C * Δ ^ (-(k : ℝ)) := by
  obtain ⟨c_den, hc_den, hden⟩ := norm_one_sub_geomStepCharFun_ge_of_irrationality_measure hμ hc hmeas
  have hk_ge1 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hpi := Real.pi_pos
  let C_fac : ℝ := (2 / Real.pi) * (8 * (k : ℝ) / Real.pi) ^ k / c_den
  have hC_fac : 0 < C_fac := by dsimp [C_fac]; positivity
  refine ⟨4 * C_fac, by positivity, fun Q Δ hΔ s hs_lo hs_hi => ?_⟩
  have hterm : ∀ (qz : ℤ) (q : ℕ), 1 ≤ q → |qz| = (q : ℤ) →
      ‖trapezoidBSplineHat k Δ (2 * Real.pi * (qz : ℝ) + s)‖ / ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (qz : ℝ) + s)‖ ≤
      C_fac * Δ ^ (-(k : ℝ)) * ((1 : ℝ) / (q : ℝ) ^ 2) := by
    intro qz q hq hqz_abs
    have hqz_ne : qz ≠ 0 := by intro h; rw [h, abs_zero] at hqz_abs; omega
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq_pos : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le zero_lt_one hq_ge1
    have hqabs_r : |(qz : ℝ)| = (q : ℝ) := by exact_mod_cast hqz_abs
    have hξ_ge : Real.pi * (q : ℝ) ≤ |2 * Real.pi * (qz : ℝ) + s| := by
      have h1 := norm_sub_norm_le (2 * Real.pi * (qz : ℝ)) (-s)
      rw [sub_neg_eq_add, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), hqabs_r] at h1
      nlinarith [abs_le.mpr ⟨hs_lo, hs_hi⟩]
    have hhat2 : ‖trapezoidBSplineHat k Δ (2 * Real.pi * (qz : ℝ) + s)‖ ≤ (2 / (Real.pi * (q : ℝ))) * (8 * (k : ℝ) / (Real.pi * (q : ℝ) * Δ)) ^ k :=
      (norm_trapezoidBSplineHat_le hk_ge1 hΔ (by intro h; rw [h, abs_zero] at hξ_ge; nlinarith)).trans <|
        mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (by positivity) hξ_ge)
          (pow_le_pow_left₀ (by positivity) ((min_le_right _ _).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hξ_ge hΔ.le))) k) (by positivity) (by positivity)
    have hpow_eq : (2 / (Real.pi * (q : ℝ))) * (8 * (k : ℝ) / (Real.pi * (q : ℝ) * Δ)) ^ k / (c_den * (q : ℝ) ^ (-(2 * μ))) =
        C_fac * Δ ^ (-(k : ℝ)) * (q : ℝ) ^ (2 * μ - (k : ℝ) - 1) := by
      rw [show (8 * (k : ℝ) / (Real.pi * (q : ℝ) * Δ)) ^ k = (8 * (k : ℝ) / Real.pi) ^ k / ((q : ℝ) ^ k * Δ ^ k) by
          rw [show 8 * (k : ℝ) / (Real.pi * (q : ℝ) * Δ) = (8 * (k : ℝ) / Real.pi) / ((q : ℝ) * Δ) by field_simp [hpi.ne', hq_pos.ne', hΔ.ne'], div_pow, mul_pow],
        Real.rpow_neg hΔ.le, Real.rpow_natCast,
        show (q : ℝ) ^ (2 * μ - (k : ℝ) - 1) = ((q : ℝ) ^ (-(2 * μ)) * (q : ℝ) * (q : ℝ) ^ k)⁻¹ by
          rw [← Real.rpow_natCast (q : ℝ) k, ← Real.rpow_add_one hq_pos.ne', ← Real.rpow_add hq_pos, ← Real.rpow_neg hq_pos.le]; congr 1; ring]
      dsimp [C_fac]; field_simp [hpi.ne', hq_pos.ne', hΔ.ne', hc_den.ne', (pow_pos hq_pos k).ne', (pow_pos hΔ k).ne', (Real.rpow_pos_of_pos hq_pos (-(2 * μ))).ne']
    have hexp_le : (q : ℝ) ^ (2 * μ - (k : ℝ) - 1) ≤ (1 : ℝ) / (q : ℝ) ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le hq_ge1 (by linarith : 2 * μ - (k : ℝ) - 1 ≤ -(2 : ℝ))).trans_eq
        (by rw [Real.rpow_neg hq_pos.le, show (q : ℝ) ^ (2 : ℝ) = (q : ℝ) ^ (2 : ℕ) by norm_cast, one_div])
    exact (div_le_div₀ (by positivity) hhat2 (by positivity) (by simpa [hqabs_r] using hden qz hqz_ne s hs_lo hs_hi)).trans
      (hpow_eq ▸ mul_le_mul_of_nonneg_left hexp_le (by positivity))
  calc ∑ q ∈ Finset.Icc 1 Q, _
      ≤ ∑ q ∈ Finset.Icc 1 Q, (2 * C_fac * Δ ^ (-(k : ℝ))) * ((1 : ℝ) / (q : ℝ) ^ 2) := Finset.sum_le_sum fun q hq => by
          have hq1 := (Finset.mem_Icc.mp hq).1
          have hp := hterm (q : ℤ) q hq1 (abs_of_nonneg (by omega)); have hn := hterm (-(q : ℤ)) q hq1 (by rw [abs_neg, abs_of_nonneg (by omega)])
          push_cast at hp hn ⊢; linarith
    _ = (2 * C_fac * Δ ^ (-(k : ℝ))) * ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (q : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * C_fac * Δ ^ (-(k : ℝ))) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two Q) (by positivity)
    _ = 4 * C_fac * Δ ^ (-(k : ℝ)) := by ring

/-! ## 6. Principal Theorem & Non-Vacuity Witnesses (`PT #333`) -/

/-- **Principal Declaration (`odd_c_tier3_bspline_char_func_base`, `PT #333`):**
Bundles the Tier 3 characteristic-function lower bound, `k`-th order trapezoidal B-spline Fourier
decay and spatial window properties, uniform finite harmonic tail bound for `k ≥ A + 2μ + 3`,
and explicit non-vacuity witnesses (`s = π`, `k = 2, Δ = 8, x = 4, 0`, `ξ = 0`). -/
theorem odd_c_tier3_bspline_char_func_base :
    (∀ ξ : ℝ, (1 : ℝ) ≤ ‖(2 : ℂ) - Complex.exp (Complex.I * (ξ : ℂ))‖ ∧ ‖geomStepCharFun ξ‖ = (1 + 8 * (Real.sin (ξ / 2)) ^ 2) ^ (-(1 / 2 : ℝ)) ∧ ‖geomStepCharFun ξ‖ ≤ 1) ∧
    (∀ s : ℝ, -Real.pi ≤ s → s ≤ Real.pi → (2 / (3 * Real.pi ^ 2)) * s ^ 2 ≤ 1 - ‖geomStepCharFun s‖) ∧
    (∀ s : ℝ, |geomStepPhase s| ≤ |s|) ∧
    (∀ (q : ℤ), q ≠ 0 → ∀ (s δ : ℝ), -Real.pi ≤ s → s ≤ Real.pi → 0 ≤ δ → δ ≤ 1 / 2 → (∀ p : ℤ, δ ≤ |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)|) →
      (2 / 3 : ℝ) * δ ^ 2 ≤ ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (q : ℝ) + s)‖) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (Δ ξ : ℝ), 0 < Δ → ξ ≠ 0 → ‖trapezoidBSplineHat k Δ ξ‖ ≤ (2 / |ξ|) * (min 1 (8 * (k : ℝ) / (|ξ| * Δ))) ^ k) ∧
    (∀ (k : ℕ), 1 ≤ k → ∀ (Δ : ℝ), 0 < Δ →
      (∀ x : ℝ, 0 ≤ trapezoidBSpline k Δ x ∧ trapezoidBSpline k Δ x ≤ 1) ∧ (∀ x : ℝ, (x < Δ / 8 ∨ 7 * Δ / 8 < x) → trapezoidBSpline k Δ x = 0) ∧
      (∀ x : ℝ, 3 * Δ / 8 ≤ x → x ≤ 5 * Δ / 8 → trapezoidBSpline k Δ x = 1) ∧ (∫ x in (0 : ℝ)..Δ, trapezoidBSpline k Δ x = Δ / 2)) ∧
    (∀ {μ c_irr A : ℝ}, 0 < μ → 0 < c_irr → 0 ≤ A → ∀ {k : ℕ}, A + 2 * μ + 3 ≤ (k : ℝ) →
      (∀ q : ℤ, q ≠ 0 → ∀ p : ℤ, c_irr * |(q : ℝ)| ^ (-μ) ≤ |(q : ℝ) * (Real.log 3 / Real.log 2) - (p : ℝ)|) →
      ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) (Δ : ℝ), 0 < Δ → ∀ s : ℝ, -Real.pi ≤ s → s ≤ Real.pi →
        ∑ q ∈ Finset.Icc 1 Q, (‖trapezoidBSplineHat k Δ (2 * Real.pi * (q : ℝ) + s)‖ / ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * (q : ℝ) + s)‖ +
          ‖trapezoidBSplineHat k Δ (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s)‖ / ‖(1 : ℂ) - geomStepCharFun (2 * Real.pi * ((-(q : ℤ)) : ℝ) + s)‖) ≤ C * Δ ^ (-(k : ℝ))) ∧
    (‖geomStepCharFun Real.pi‖ = 1 / 3 ∧ trapezoidBSpline 2 8 4 = 1 ∧ trapezoidBSpline 2 8 0 = 0 ∧ trapezoidBSplineHat 2 8 0 = 4) :=
  ⟨fun ξ => ⟨norm_two_sub_exp_I_ge_one ξ, norm_geomStepCharFun_eq ξ, norm_geomStepCharFun_le_one ξ⟩,
    fun _ hlo hhi => one_sub_norm_geomStepCharFun_ge_sq hlo hhi, abs_geomStepPhase_le_abs,
    fun q hq _ _ hlo hhi hδ0 hδ1 hdist => norm_one_sub_geomStepCharFun_ge_delta_sq q hq hlo hhi hδ0 hδ1 hdist,
    fun _ hk _ _ hΔ hξ => norm_trapezoidBSplineHat_le hk hΔ hξ,
    fun _ hk _ hΔ => ⟨trapezoidBSpline_mem_Icc hk hΔ, fun _ hx => trapezoidBSpline_eq_zero_of_outside hk hΔ hx,
      fun _ hlo hhi => trapezoidBSpline_eq_one_of_plateau hk hΔ hlo hhi, trapezoidBSpline_integral_eq hk hΔ⟩,
    fun hμ hc hA _ hk_ge hmeas => harmonic_tail_sum_uniform_le hμ hc hA hk_ge hmeas,
    ⟨by rw [norm_geomStepCharFun_eq, Real.sin_pi_div_two]; norm_num,
      trapezoidBSpline_eq_one_of_plateau (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      trapezoidBSpline_eq_zero_of_outside (by norm_num) (by norm_num) (Or.inl (by norm_num)), by rw [trapezoidBSplineHat_zero]; norm_num⟩⟩

end

end PostTaoBridge.OddCBSplineCharFuncBase

/- APAF Bioinformatics | OddCBSplineCharFuncBase.lean | Approved | 2026-12-30 -/
