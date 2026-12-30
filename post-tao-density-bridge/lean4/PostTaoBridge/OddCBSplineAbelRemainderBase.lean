/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PostTaoBridge.OddCTwoLogWuKappa9Adapter
import PostTaoBridge.OddCBSplineCharFuncBase
import Mathlib.MeasureTheory.Integral.Prod
import PostTaoBridge.OddCBSplineFourierFejerBase
import PostTaoBridge.OddCBSplineRenewalInversionBase

/-!
# Analytic `r`-Independent Renewal Remainder Base (`OddCBSplineAbelRemainderBase`)

Split companion to `OddCBSplineAbelRenewalCore` (Part 1 of 2, zero `MeasureTheory` tokens in
exported theorem statements, zero `maxHeartbeats`):
0. Mean drift `μ_S = 2 - log₂ 3` brackets, complex-exponential Taylor bounds, and uniform
   lower bounds `‖1 - r φ(ξ)‖ ≥ |ξ| / 150` and `‖ε - i r μ_S ξ‖ ≥ |ξ| / 5` on `[-π, π]`.
1. Analytic `dslope` construction of the `r`-independent `C^∞` remainder
   `H_1(ξ) = 1/(1 - φ(ξ)) - 1/(-i μ_S ξ)` on `[-π, π]` and uniform `H_r`, `H_r - H_1` bounds.
2. Fixed `ContDiffBump` cutoff `π` (`rIn = π/2`, `rOut = 3π/4`) and `k`-fold 1D integration by
   parts bounding `∫_{-π}^π e^{-i ξ y} smoothH1(ξ) dξ` by `M / y^k`.

Attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`), Idris Ali
Shaik (`SSRN 7290240`, `aiXiv:2610.02411`), Lech Mazur (`aiXiv:2609.01706`), Jaan Allikvere
(`doi:10.5281/zenodo.21499244`), Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`,
`24665380`), `rStation collatz_10` (`fourier_wren`), Maxwell Siegel & Rory O'Dwyer
(`arXiv:2609.33018`), Terence Tao (`arXiv:1909.03562`). Posture: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCBSplineAbelRemainderBase

open scoped BigOperators
open Real Complex
open PostTaoBridge.OddCBSplineCharFuncBase
open PostTaoBridge.OddCBSplineFourierFejerBase
open PostTaoBridge.OddCBSplineRenewalInversionBase

noncomputable section

/-! ## 0. Drift Brackets, Exponential Taylor Bounds, & Denominator Lower Bounds -/

/-- Mean drift of the centred geometric halving step: `μ_S = 2 - log₂ 3 = log₂(4/3)`. -/
def muS : ℝ := 2 - Real.log 3 / Real.log 2
lemma muS_gt_two_fifths : (2 / 5 : ℝ) < muS := by unfold muS; linarith [OddCTwoLogWuKappa9Adapter.logTwoThree_lt_eight_fifths]
lemma muS_lt_five_twelfths : muS < (5 / 12 : ℝ) := by unfold muS; linarith [OddCTwoLogWuKappa9Adapter.logTwoThree_gt_nineteen_twelfths]
lemma muS_pos : 0 < muS := by linarith [muS_gt_two_fifths]

lemma norm_exp_I_mul_sub_one_le (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ ≤ |t| := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (s : ℂ))) s := fun s => by
    have h1 : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ)) Complex.I s := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul Complex.I
    simpa [mul_comm, Function.comp_def] using (Complex.hasDerivAt_exp (Complex.I * (s : ℂ))).scomp s h1
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (x := 0) (y := t) (C := 1)
    (fun s _ => (hd s).hasDerivWithinAt)
    (fun s _ => by rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I])
    convex_univ trivial trivial
  simpa [Real.norm_eq_abs] using hmv

lemma norm_exp_I_mul_sub_one_sub_I_le (t : ℝ) :
    ‖Complex.exp (Complex.I * (t : ℂ)) - 1 - Complex.I * (t : ℂ)‖ ≤ t ^ 2 / 2 := by
  let f : ℝ → ℂ := fun u => Complex.exp (Complex.I * (u : ℂ)) - 1 - Complex.I * (u : ℂ)
  have hf_deriv : ∀ u : ℝ, HasDerivAt f (Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1)) u := fun u => by
    have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul Complex.I
    have hd := (((Complex.hasDerivAt_exp (Complex.I * (u : ℂ))).scomp u h1).sub_const 1).sub h1
    exact hd.congr_deriv (by rw [smul_eq_mul]; ring)
  have hcont : Continuous (fun u : ℝ => Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1)) := by fun_prop
  have hftc : f t = ∫ u in (0 : ℝ)..t, Complex.I * (Complex.exp (Complex.I * (u : ℂ)) - 1) := by
    simpa [f] using (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hf_deriv u) (hcont.intervalIntegrable _ _) (a := 0) (b := t)).symm
  change ‖f t‖ ≤ t ^ 2 / 2; rw [hftc]
  rcases le_or_gt 0 t with ht | ht
  · refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ((intervalIntegral.integral_mono_on ht
      (hcont.norm.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _) fun u hu => by
        rw [norm_mul, Complex.norm_I, one_mul]; exact (norm_exp_I_mul_sub_one_le u).trans_eq (abs_of_nonneg hu.1)).trans_eq
      (by change ∫ u in (0 : ℝ)..t, u = t ^ 2 / 2; rw [integral_id]; ring))
  · rw [intervalIntegral.integral_symm, norm_neg]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.le).trans ((intervalIntegral.integral_mono_on ht.le
      (hcont.norm.intervalIntegrable _ _) (continuous_neg.intervalIntegrable _ _) fun u hu => by
        rw [norm_mul, Complex.norm_I, one_mul]; exact (norm_exp_I_mul_sub_one_le u).trans_eq (abs_of_nonpos hu.2)).trans_eq
      (by rw [intervalIntegral.integral_neg, integral_id]; ring))

/-- Quadratic Taylor bound: `‖(1 - geomStepCharFun ξ) + i μ_S ξ‖ ≤ 2 ξ²` for all `ξ : ℝ`. -/
theorem norm_one_sub_charFun_add_I_muS_le (ξ : ℝ) :
    ‖(1 : ℂ) - geomStepCharFun ξ + Complex.I * (muS : ℂ) * (ξ : ℂ)‖ ≤ 2 * ξ ^ 2 := by
  have hden_ge := norm_two_sub_exp_I_ge_one ξ
  have hden_ne : (2 : ℂ) - Complex.exp (Complex.I * (ξ : ℂ)) ≠ 0 := by intro h0; rw [h0, norm_zero] at hden_ge; linarith
  set a : ℝ := 1 - Real.log 3 / Real.log 2
  have ha_abs : |a| ≤ 1 := abs_le.mpr ⟨by dsimp [a]; linarith [OddCTwoLogWuKappa9Adapter.logTwoThree_lt_eight_fifths],
    by dsimp [a]; linarith [OddCTwoLogWuKappa9Adapter.logTwoThree_gt_nineteen_twelfths]⟩
  have hnum : (1 : ℂ) - geomStepCharFun ξ + Complex.I * (muS : ℂ) * (ξ : ℂ) =
      (-(Complex.exp (Complex.I * (ξ : ℂ)) - 1 - Complex.I * (ξ : ℂ)) -
        (Complex.exp (Complex.I * ((a * ξ : ℝ) : ℂ)) - 1 - Complex.I * ((a * ξ : ℝ) : ℂ)) +
        Complex.I * (muS : ℂ) * (ξ : ℂ) * (1 - Complex.exp (Complex.I * (ξ : ℂ)))) /
      ((2 : ℂ) - Complex.exp (Complex.I * (ξ : ℂ))) := by
    unfold geomStepCharFun; rw [eq_div_iff hden_ne]
    rw [show Complex.I * (ξ : ℂ) * (a : ℂ) = Complex.I * ((a * ξ : ℝ) : ℂ) by push_cast; ring,
      show (muS : ℂ) = 1 + (a : ℂ) by unfold muS; dsimp [a]; push_cast; ring]
    field_simp [hden_ne]; push_cast; ring
  rw [hnum, norm_div]
  have ht1 := norm_exp_I_mul_sub_one_sub_I_le ξ
  have ht2 : ‖Complex.exp (Complex.I * ((a * ξ : ℝ) : ℂ)) - 1 - Complex.I * ((a * ξ : ℝ) : ℂ)‖ ≤ ξ ^ 2 / 2 := by
    have ha2 : a ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha_abs]
    linarith [norm_exp_I_mul_sub_one_sub_I_le (a * ξ), show (a * ξ) ^ 2 ≤ ξ ^ 2 by nlinarith [sq_nonneg ξ]]
  have ht3 : ‖Complex.I * (muS : ℂ) * (ξ : ℂ) * (1 - Complex.exp (Complex.I * (ξ : ℂ)))‖ ≤ ξ ^ 2 / 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos muS_pos, norm_sub_rev]
    have h2 := mul_le_mul_of_nonneg_left (norm_exp_I_mul_sub_one_le ξ) (mul_nonneg muS_pos.le (abs_nonneg ξ))
    rw [show muS * |ξ| * |ξ| = muS * ξ ^ 2 by rw [mul_assoc, ← sq, sq_abs]] at h2
    nlinarith [muS_lt_five_twelfths, sq_nonneg ξ]
  refine (div_le_self (norm_nonneg _) hden_ge).trans ?_
  have h1 := norm_add_le (-(Complex.exp (Complex.I * (ξ : ℂ)) - 1 - Complex.I * (ξ : ℂ)) -
      (Complex.exp (Complex.I * ((a * ξ : ℝ) : ℂ)) - 1 - Complex.I * ((a * ξ : ℝ) : ℂ)))
    (Complex.I * (muS : ℂ) * (ξ : ℂ) * (1 - Complex.exp (Complex.I * (ξ : ℂ))))
  have h2 := norm_sub_le (-(Complex.exp (Complex.I * (ξ : ℂ)) - 1 - Complex.I * (ξ : ℂ)))
    (Complex.exp (Complex.I * ((a * ξ : ℝ) : ℂ)) - 1 - Complex.I * ((a * ξ : ℝ) : ℂ))
  rw [norm_neg] at h2; nlinarith [sq_nonneg ξ]

lemma norm_eps_sub_I_mul_ge {ε r ξ : ℝ} (hr : 1 / 2 ≤ r) :
    (1 / 5 : ℝ) * |ξ| ≤ ‖(ε : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ)‖ := by
  have h1 := Complex.abs_im_le_norm ((ε : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ))
  rw [show ((ε : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ)).im = -(r * muS * ξ) by simp [mul_assoc],
    abs_neg, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < r), abs_of_pos muS_pos] at h1
  exact (mul_le_mul_of_nonneg_right (by nlinarith [muS_gt_two_fifths, hr] : (1 / 5 : ℝ) ≤ r * muS) (abs_nonneg ξ)).trans h1

/-- Uniform lower bound `‖1 - r φ(ξ)‖ ≥ |ξ| / 150` for all `r ∈ [1/2, 1]` and `ξ ∈ [-π, π]`. -/
theorem norm_one_sub_r_charFun_ge {r ξ : ℝ} (hr_lo : 1 / 2 ≤ r) (hr_hi : r ≤ 1)
    (hξ_lo : -Real.pi ≤ ξ) (hξ_hi : ξ ≤ Real.pi) :
    (1 / 150 : ℝ) * |ξ| ≤ ‖(1 : ℂ) - (r : ℂ) * geomStepCharFun ξ‖ := by
  have hr_pos : 0 < r := by linarith
  by_cases hsmall : |ξ| ≤ 1 / 10
  · set ε : ℝ := 1 - r
    have hsplit : (1 : ℂ) - (r : ℂ) * geomStepCharFun ξ =
        ((ε : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ)) -
          (-((r : ℂ) * ((1 : ℂ) - geomStepCharFun ξ + Complex.I * (muS : ℂ) * (ξ : ℂ)))) := by
      dsimp [ε]; push_cast; ring
    have htri := norm_sub_norm_le ((ε : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ))
      (-((r : ℂ) * ((1 : ℂ) - geomStepCharFun ξ + Complex.I * (muS : ℂ) * (ξ : ℂ))))
    rw [← hsplit, norm_neg] at htri
    have hpole := Complex.abs_im_le_norm ((ε : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ))
    rw [show ((ε : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ)).im = -(r * muS * ξ) by simp [mul_assoc],
      abs_neg, abs_mul, abs_mul, abs_of_pos hr_pos, abs_of_pos muS_pos] at hpole
    have hrem : ‖(r : ℂ) * ((1 : ℂ) - geomStepCharFun ξ + Complex.I * (muS : ℂ) * (ξ : ℂ))‖ ≤ 2 * r * ξ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]; nlinarith [norm_one_sub_charFun_add_I_muS_le ξ]
    have hsq : ξ ^ 2 ≤ (1 / 10 : ℝ) * |ξ| := by rw [← sq_abs]; nlinarith [abs_nonneg ξ]
    linarith [htri, hpole, hrem, mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 2 * r),
      mul_le_mul_of_nonneg_right (by nlinarith [muS_gt_two_fifths, hr_lo] : (1 / 150 : ℝ) ≤ r * (muS - 1 / 5)) (abs_nonneg ξ)]
  · push Not at hsmall
    have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * geomStepCharFun ξ)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos] at htri
    have hcoeff : (1 / 15 : ℝ) ≤ 2 / (3 * Real.pi ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [Real.pi_pos, Real.pi_lt_d2]
    have hsq : (1 / 10 : ℝ) * |ξ| ≤ ξ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ξ]
    nlinarith [one_sub_norm_geomStepCharFun_ge_sq hξ_lo hξ_hi, htri, norm_nonneg (geomStepCharFun ξ), sq_nonneg ξ, abs_nonneg ξ]

lemma norm_one_sub_charFun_ge {ξ : ℝ} (hξ_lo : -Real.pi ≤ ξ) (hξ_hi : ξ ≤ Real.pi) :
    (1 / 150 : ℝ) * |ξ| ≤ ‖(1 : ℂ) - geomStepCharFun ξ‖ := by
  simpa using norm_one_sub_r_charFun_ge (r := 1) (by norm_num) le_rfl hξ_lo hξ_hi

/-! ## 1. Analytic `r`-Independent Remainder `H_1` & Uniform Difference Bounds -/

/-- Complex analytic continuation of `geomStepCharFun`. -/
def geomStepCharFunC (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * z * ((1 - Real.log 3 / Real.log 2 : ℝ) : ℂ)) / (2 - Complex.exp (Complex.I * z))

lemma analyticAt_one_sub_geomStepCharFunC {z : ℂ} (hden : (2 : ℂ) - Complex.exp (Complex.I * z) ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ => (1 : ℂ) - geomStepCharFunC w) z := by
  unfold geomStepCharFunC
  exact analyticAt_const.sub ((analyticAt_cexp.comp ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)).div
    (analyticAt_const.sub (analyticAt_cexp.comp (analyticAt_const.mul analyticAt_id))) hden)

/-- First and second divided differences of `1 - geomStepCharFunC` at `0`. -/
def d1C (z : ℂ) : ℂ := dslope (fun w : ℂ => (1 : ℂ) - geomStepCharFunC w) 0 z
def d2C (z : ℂ) : ℂ := dslope d1C 0 z

lemma d1C_zero : d1C 0 = -Complex.I * (muS : ℂ) := by
  unfold d1C; rw [dslope_same]
  have h1 : HasDerivAt (fun w : ℂ => Complex.I * w * ((1 - Real.log 3 / Real.log 2 : ℝ) : ℂ))
      (Complex.I * ((1 - Real.log 3 / Real.log 2 : ℝ) : ℂ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul Complex.I).mul_const ((1 - Real.log 3 / Real.log 2 : ℝ) : ℂ)
  have h2 : HasDerivAt (fun w : ℂ => Complex.I * w) Complex.I 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul Complex.I
  exact ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub
    (((Complex.hasDerivAt_exp _).comp 0 h1).div ((hasDerivAt_const (0 : ℂ) (2 : ℂ)).sub ((Complex.hasDerivAt_exp _).comp 0 h2))
      (by norm_num : (2 : ℂ) - Complex.exp (Complex.I * 0) ≠ 0))).congr_deriv (by
        unfold muS; simp only [Function.comp_apply, Pi.sub_apply, mul_zero, zero_mul, Complex.exp_zero]; push_cast; norm_num; ring) |>.deriv

lemma d1C_ne_zero_of_mem_Icc {ξ : ℝ} (hξ_lo : -Real.pi ≤ ξ) (hξ_hi : ξ ≤ Real.pi) : d1C (ξ : ℂ) ≠ 0 := by
  by_cases h0 : ξ = 0
  · subst h0; simp only [Complex.ofReal_zero, d1C_zero]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr muS_pos.ne')
  · have hz_ne : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    unfold d1C; rw [dslope_of_ne _ hz_ne, slope_def_field, sub_zero,
      show geomStepCharFunC 0 = 1 by unfold geomStepCharFunC; simp; norm_num, sub_self, sub_zero]
    refine div_ne_zero ?_ hz_ne
    intro heq; have hlb := norm_one_sub_charFun_ge hξ_lo hξ_hi
    change (1 : ℂ) - geomStepCharFun ξ = 0 at heq; rw [heq, norm_zero] at hlb; linarith [abs_pos.mpr h0]

/-- `r`-independent smooth remainder `H₁(ξ) = 1/(1 - φ(ξ)) - 1/(-i μ_S ξ)` extended via `dslope`. -/
def H1 (ξ : ℝ) : ℂ := d2C (ξ : ℂ) / (Complex.I * (muS : ℂ) * d1C (ξ : ℂ))

theorem H1_eq_sub {ξ : ℝ} (hξ_lo : -Real.pi ≤ ξ) (hξ_hi : ξ ≤ Real.pi) (hξ : ξ ≠ 0) :
    H1 ξ = ((1 : ℂ) - geomStepCharFun ξ)⁻¹ - (-Complex.I * (muS : ℂ) * (ξ : ℂ))⁻¹ := by
  have hz_ne : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
  have hmu_ne : (muS : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr muS_pos.ne'
  have hd1_eq : d1C (ξ : ℂ) = ((1 : ℂ) - geomStepCharFun ξ) / (ξ : ℂ) := by
    unfold d1C; rw [dslope_of_ne _ hz_ne, slope_def_field, sub_zero,
      show geomStepCharFunC 0 = 1 by unfold geomStepCharFunC; simp; norm_num, sub_self, sub_zero]; rfl
  have hd2_eq : d2C (ξ : ℂ) = (d1C (ξ : ℂ) + Complex.I * (muS : ℂ)) / (ξ : ℂ) := by
    unfold d2C; rw [dslope_of_ne _ hz_ne, slope_def_field, sub_zero, d1C_zero]; ring
  have h1phi_ne : (1 : ℂ) - geomStepCharFun ξ ≠ 0 := by
    intro h0; exact d1C_ne_zero_of_mem_Icc hξ_lo hξ_hi (by rw [hd1_eq, h0, zero_div])
  unfold H1; rw [hd2_eq, hd1_eq]; field_simp [hz_ne, hmu_ne, Complex.I_ne_zero, h1phi_ne]; ring

lemma contDiffAt_H1 {ξ : ℝ} (hξ_lo : -Real.pi ≤ ξ) (hξ_hi : ξ ≤ Real.pi) :
    ContDiffAt ℝ (⊤ : ℕ∞) H1 ξ := by
  have hden : (2 : ℂ) - Complex.exp (Complex.I * (ξ : ℂ)) ≠ 0 := by
    intro h0; have h := norm_two_sub_exp_I_ge_one ξ; rw [h0, norm_zero] at h; linarith
  have hA_d1 : AnalyticAt ℂ d1C (ξ : ℂ) := (analyticAt_one_sub_geomStepCharFunC hden).dslope 0
  have hA_H1C : AnalyticAt ℂ (fun w : ℂ => d2C w / (Complex.I * (muS : ℂ) * d1C w)) (ξ : ℂ) :=
    (hA_d1.dslope 0).div ((analyticAt_const.mul analyticAt_const).mul hA_d1)
      (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr muS_pos.ne'))
        (d1C_ne_zero_of_mem_Icc hξ_lo hξ_hi))
  exact ((hA_H1C.contDiffAt (n := (⊤ : ℕ∞))).restrict_scalars ℝ).comp ξ Complex.ofRealCLM.contDiff.contDiffAt

/-- Regularised remainder `H_r(ξ) = 1/(1 - r φ(ξ)) - 1/(ε - i r μ_S ξ)`. -/
def Hr (r ξ : ℝ) : ℂ :=
  ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)⁻¹ -
    (((1 - r : ℝ) : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ))⁻¹

theorem norm_Hr_le {r ξ : ℝ} (hr_lo : 1 / 2 ≤ r) (hr_hi : r ≤ 1)
    (hξ_lo : -Real.pi ≤ ξ) (hξ_hi : ξ ≤ Real.pi) (hξ : ξ ≠ 0) : ‖Hr r ξ‖ ≤ 1500 := by
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ
  have hd1 := norm_one_sub_r_charFun_ge hr_lo hr_hi hξ_lo hξ_hi
  have hd2 := norm_eps_sub_I_mul_ge (ε := 1 - r) hr_lo (ξ := ξ)
  have hd1_ne : (1 : ℂ) - (r : ℂ) * geomStepCharFun ξ ≠ 0 := by intro h; rw [h, norm_zero] at hd1; linarith
  have hd2_ne : ((1 - r : ℝ) : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at hd2; linarith
  have hfac : Hr r ξ = -((r : ℂ) * ((1 : ℂ) - geomStepCharFun ξ + Complex.I * (muS : ℂ) * (ξ : ℂ))) /
      (((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ) * (((1 - r : ℝ) : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ))) := by
    unfold Hr; rw [inv_sub_inv hd1_ne hd2_ne]; congr 1; push_cast; ring
  rw [hfac, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r)]
  have hden : (1 / 750 : ℝ) * ξ ^ 2 ≤
      ‖(1 : ℂ) - (r : ℂ) * geomStepCharFun ξ‖ * ‖((1 - r : ℝ) : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ)‖ := by
    have hm := mul_le_mul hd1 hd2 (by positivity) (norm_nonneg _)
    rwa [show (1 / 150 : ℝ) * |ξ| * ((1 / 5 : ℝ) * |ξ|) = (1 / 750 : ℝ) * ξ ^ 2 by
      rw [show (1 / 150 : ℝ) * |ξ| * ((1 / 5 : ℝ) * |ξ|) = (1 / 750 : ℝ) * |ξ| ^ 2 by ring, sq_abs]] at hm
  rw [div_le_iff₀ (by positivity)]
  nlinarith [norm_one_sub_charFun_add_I_muS_le ξ, sq_pos_of_ne_zero hξ, hden]

theorem norm_H1_le {ξ : ℝ} (hξ_lo : -Real.pi ≤ ξ) (hξ_hi : ξ ≤ Real.pi) : ‖H1 ξ‖ ≤ 1500 := by
  by_cases h0 : ξ = 0
  · subst h0
    refine le_of_tendsto ((continuous_norm.tendsto _).comp ((contDiffAt_H1 hξ_lo hξ_hi).continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0))))
      (Filter.Eventually.of_forall fun n => by
        have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
        have hle1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        dsimp only [Function.comp_apply]
        rw [H1_eq_sub (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]) hpos.ne']
        simpa [Hr] using norm_Hr_le (r := 1) (by norm_num) le_rfl (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]) hpos.ne')
  · rw [H1_eq_sub hξ_lo hξ_hi h0]; simpa [Hr] using norm_Hr_le (r := 1) (by norm_num) le_rfl hξ_lo hξ_hi h0

theorem norm_Hr_sub_H1_le {r ξ : ℝ} (hr_lo : 1 / 2 ≤ r) (hr_hi : r ≤ 1)
    (hξ_lo : -Real.pi ≤ ξ) (hξ_hi : ξ ≤ Real.pi) (hξ : ξ ≠ 0) :
    ‖Hr r ξ - H1 ξ‖ ≤ 22540 * (1 - r) / ξ ^ 2 := by
  have hξ_pos : 0 < |ξ| := abs_pos.mpr hξ; have hε0 : 0 ≤ 1 - r := by linarith
  have h1 := norm_one_sub_r_charFun_ge hr_lo hr_hi hξ_lo hξ_hi
  have h2 := norm_one_sub_charFun_ge hξ_lo hξ_hi
  have h3 := norm_eps_sub_I_mul_ge (ε := 1 - r) hr_lo (ξ := ξ)
  have h4 : (2 / 5 : ℝ) * |ξ| ≤ ‖-Complex.I * (muS : ℂ) * (ξ : ℂ)‖ := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos muS_pos]; nlinarith [muS_gt_two_fifths, abs_nonneg ξ]
  have hne1 : (1 : ℂ) - (r : ℂ) * geomStepCharFun ξ ≠ 0 := by intro h; rw [h, norm_zero] at h1; linarith
  have hne2 : (1 : ℂ) - geomStepCharFun ξ ≠ 0 := by intro h; rw [h, norm_zero] at h2; linarith
  have hne3 : ((1 - r : ℝ) : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at h3; linarith
  have hne4 : -Complex.I * (muS : ℂ) * (ξ : ℂ) ≠ 0 := by intro h; rw [h, norm_zero] at h4; linarith
  rw [H1_eq_sub hξ_lo hξ_hi hξ]; unfold Hr
  have hdiff : (((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)⁻¹ - (((1 - r : ℝ) : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ))⁻¹) -
      (((1 : ℂ) - geomStepCharFun ξ)⁻¹ - (-Complex.I * (muS : ℂ) * (ξ : ℂ))⁻¹) =
      (((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)⁻¹ - ((1 : ℂ) - geomStepCharFun ξ)⁻¹) -
      ((((1 - r : ℝ) : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ))⁻¹ - (-Complex.I * (muS : ℂ) * (ξ : ℂ))⁻¹) := by ring
  rw [hdiff]
  have ht1 : ‖((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)⁻¹ - ((1 : ℂ) - geomStepCharFun ξ)⁻¹‖ ≤ 22500 * (1 - r) / ξ ^ 2 := by
    rw [inv_sub_inv hne1 hne2, show (1 : ℂ) - geomStepCharFun ξ - ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ) =
      -((1 - r : ℝ) : ℂ) * geomStepCharFun ξ by push_cast; ring, norm_div, norm_mul, norm_neg,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0, norm_mul]
    have hd : (1 / 22500 : ℝ) * ξ ^ 2 ≤ ‖(1 : ℂ) - (r : ℂ) * geomStepCharFun ξ‖ * ‖(1 : ℂ) - geomStepCharFun ξ‖ := by
      have hm := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
      rwa [show (1 / 150 : ℝ) * |ξ| * ((1 / 150 : ℝ) * |ξ|) = (1 / 22500 : ℝ) * ξ ^ 2 by
        rw [show (1 / 150 : ℝ) * |ξ| * ((1 / 150 : ℝ) * |ξ|) = (1 / 22500 : ℝ) * |ξ| ^ 2 by ring, sq_abs]] at hm
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_ne_zero hξ)]
    calc (1 - r) * ‖geomStepCharFun ξ‖ * ξ ^ 2
        ≤ (1 - r) * 1 * ξ ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_geomStepCharFun_le_one ξ) hε0) (sq_nonneg ξ)
      _ = 22500 * (1 - r) * ((1 / 22500 : ℝ) * ξ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by linarith)
  have ht2 : ‖(((1 - r : ℝ) : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ))⁻¹ - (-Complex.I * (muS : ℂ) * (ξ : ℂ))⁻¹‖ ≤ 40 * (1 - r) / ξ ^ 2 := by
    rw [inv_sub_inv hne3 hne4,
      show -Complex.I * (muS : ℂ) * (ξ : ℂ) - (((1 - r : ℝ) : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ)) =
        -((1 - r : ℝ) : ℂ) * (1 + Complex.I * (muS : ℂ) * (ξ : ℂ)) by push_cast; ring,
      norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε0, norm_mul]
    have hfac_le : ‖(1 : ℂ) + Complex.I * (muS : ℂ) * (ξ : ℂ)‖ ≤ 3 := by
      have h1' := norm_add_le (1 : ℂ) (Complex.I * (muS : ℂ) * (ξ : ℂ))
      rw [norm_one, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos muS_pos] at h1'
      nlinarith [muS_lt_five_twelfths, Real.pi_lt_d2, abs_le.mpr ⟨hξ_lo, hξ_hi⟩]
    have hd : (2 / 25 : ℝ) * ξ ^ 2 ≤
        ‖((1 - r : ℝ) : ℂ) - Complex.I * (r : ℂ) * (muS : ℂ) * (ξ : ℂ)‖ * ‖-Complex.I * (muS : ℂ) * (ξ : ℂ)‖ := by
      have hm := mul_le_mul h3 h4 (by positivity) (norm_nonneg _)
      rwa [show (1 / 5 : ℝ) * |ξ| * ((2 / 5 : ℝ) * |ξ|) = (2 / 25 : ℝ) * ξ ^ 2 by
        rw [show (1 / 5 : ℝ) * |ξ| * ((2 / 5 : ℝ) * |ξ|) = (2 / 25 : ℝ) * |ξ| ^ 2 by ring, sq_abs]] at hm
    rw [div_le_div_iff₀ (by positivity) (sq_pos_of_ne_zero hξ)]
    calc (1 - r) * ‖(1 : ℂ) + Complex.I * (muS : ℂ) * (ξ : ℂ)‖ * ξ ^ 2
        ≤ (1 - r) * 3 * ξ ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_le hε0) (sq_nonneg ξ)
      _ ≤ 40 * (1 - r) * ((2 / 25 : ℝ) * ξ ^ 2) := by nlinarith [sq_nonneg ξ, hε0]
      _ ≤ _ := mul_le_mul_of_nonneg_left hd (by linarith)
  exact (norm_sub_le _ _).trans (by
    linarith [ht1, ht2, show 22500 * (1 - r) / ξ ^ 2 + 40 * (1 - r) / ξ ^ 2 = 22540 * (1 - r) / ξ ^ 2 by ring])

/-! ## 2. Fixed `ContDiffBump` Cutoff & `k`-Fold 1D Integration by Parts -/

/-- Fixed smooth bump `χ` equal to `1` on `[-π/2, π/2]` and `0` on `|ξ| ≥ 3π/4`. -/
def piBump : ContDiffBump (0 : ℝ) where
  rIn := Real.pi / 2
  rOut := 3 * Real.pi / 4
  rIn_pos := by linarith [Real.pi_pos]
  rIn_lt_rOut := by linarith [Real.pi_pos]

def smoothH1 (ξ : ℝ) : ℂ := (piBump ξ : ℂ) * H1 ξ

lemma smoothH1_eq_zero_of_abs_ge {ξ : ℝ} (hξ : 3 * Real.pi / 4 ≤ |ξ|) : smoothH1 ξ = 0 := by
  simp [smoothH1, piBump.zero_of_le_dist (by simpa [piBump, Real.dist_eq] using hξ)]

lemma contDiff_smoothH1 : ContDiff ℝ (⊤ : ℕ∞) smoothH1 := by
  rw [contDiff_iff_contDiffAt]; intro ξ
  by_cases h : |ξ| < Real.pi
  · have hb := abs_lt.mp h
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp ξ (piBump.contDiffAt (n := (⊤ : ℕ∞)))).mul (contDiffAt_H1 hb.1.le hb.2.le)
  · push Not at h
    exact contDiffAt_const.congr_of_eventuallyEq (Filter.eventually_of_mem
      ((isOpen_lt continuous_const continuous_abs).mem_nhds (show 3 * Real.pi / 4 < |ξ| by linarith [Real.pi_pos]))
      fun x hx => smoothH1_eq_zero_of_abs_ge hx.le)

lemma iteratedDeriv_smoothH1_boundary (j : ℕ) (s : ℝ) (hs : 3 * Real.pi / 4 < |s|) :
    iteratedDeriv j smoothH1 s = 0 := by
  have hev : smoothH1 =ᶠ[nhds s] fun _ => (0 : ℂ) := Filter.eventually_of_mem
    ((isOpen_lt continuous_const continuous_abs).mem_nhds hs) fun x hx => smoothH1_eq_zero_of_abs_ge hx.le
  rw [hev.iteratedDeriv_eq, iteratedDeriv_const]; cases j <;> simp

private lemma fourier_ibp_step {g : ℝ → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hlo : g (-Real.pi) = 0) (hhi : g Real.pi = 0) {y : ℝ} (hy : y ≠ 0) :
    ∫ ξ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * g ξ =
      (1 / (Complex.I * (y : ℂ))) *
        ∫ ξ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * deriv g ξ := by
  let u : ℝ → ℂ := fun ξ => Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) / (-Complex.I * (y : ℂ))
  have hu : ∀ ξ : ℝ, HasDerivAt u (Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ))) ξ := fun ξ => by
    have h1 : HasDerivAt (fun s : ℝ => -Complex.I * (s : ℂ) * (y : ℂ)) (-Complex.I * (y : ℂ)) ξ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := ξ)).const_mul (-Complex.I)).mul_const (y : ℂ)
    exact (((Complex.hasDerivAt_exp _).scomp ξ h1).div_const (-Complex.I * (y : ℂ))).congr_deriv (by
      have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy
      simp only [smul_eq_mul]; field_simp [Complex.I_ne_zero, hy_ne])
  have hcu : Continuous (fun ξ : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ))) := by fun_prop
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -Real.pi) (b := Real.pi)
    (fun ξ _ => (hg.differentiable (by simp)).differentiableAt.hasDerivAt) (fun ξ _ => hu ξ)
    ((hg.continuous_deriv (by simp)).intervalIntegrable _ _) (hcu.intervalIntegrable _ _)
  rw [hhi, hlo, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  rw [show ∫ ξ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * g ξ =
      ∫ ξ in (-Real.pi)..Real.pi, g ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) from
      intervalIntegral.integral_congr fun _ _ => mul_comm _ _, hibp,
    show ∫ ξ in (-Real.pi)..Real.pi, deriv g ξ * u ξ =
      (1 / (-Complex.I * (y : ℂ))) * ∫ ξ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * deriv g ξ by
        rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun _ _ => by dsimp [u]; ring]
  ring

/-- `k`-fold 1D integration by parts bound on `∫_{-π}^π e^{-i ξ y} smoothH1(ξ) dξ`. -/
theorem exists_fourier_smoothH1_decay (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, 0 < y →
      ‖∫ ξ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * smoothH1 ξ‖ ≤ M / y ^ k := by
  have hcd_k := contDiff_smoothH1.continuous_iteratedDeriv k (by simp)
  have hpi := Real.pi_pos
  obtain ⟨ξ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (⟨(0 : ℝ), by linarith, hpi.le⟩ : (Set.Icc (-Real.pi) Real.pi).Nonempty) hcd_k.norm.continuousOn
  set M_k : ℝ := ‖iteratedDeriv k smoothH1 ξ₀‖ + 1
  have hcd_iter : ∀ j : ℕ, ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j smoothH1) := fun j => by
    induction j with
    | zero => simpa [iteratedDeriv_zero] using contDiff_smoothH1
    | succ m ihm => rw [iteratedDeriv_succ]; exact (contDiff_succ_iff_deriv.mp (by simpa using ihm : ContDiff ℝ (↑(⊤ : ℕ∞) + 1) _)).2.2
  refine ⟨2 * Real.pi * M_k, by positivity, fun y hy => ?_⟩
  have hrec : ∀ j : ℕ,
      ∫ ξ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * smoothH1 ξ =
        (1 / (Complex.I * (y : ℂ))) ^ j * ∫ ξ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * iteratedDeriv j smoothH1 ξ := fun j => by
    induction j with
    | zero => simp [iteratedDeriv_zero]
    | succ j ih =>
      rw [ih, fourier_ibp_step (hcd_iter j)
        (iteratedDeriv_smoothH1_boundary j (-Real.pi) (by rw [abs_neg, abs_of_pos Real.pi_pos]; linarith [Real.pi_pos]))
        (iteratedDeriv_smoothH1_boundary j Real.pi (by rw [abs_of_pos Real.pi_pos]; linarith [Real.pi_pos])) hy.ne',
        ← iteratedDeriv_succ]; ring
  rw [hrec k, norm_mul, norm_pow, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy, one_div_pow]
  have hce : Continuous (fun ξ : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * iteratedDeriv k smoothH1 ξ) :=
    (by fun_prop : Continuous _).mul hcd_k
  have hint : ‖∫ ξ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ)) * iteratedDeriv k smoothH1 ξ‖ ≤ 2 * Real.pi * M_k :=
    (intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])).trans
      ((intervalIntegral.integral_mono_on (g := fun _ => M_k) (by linarith [Real.pi_pos]) (hce.norm.intervalIntegrable _ _) intervalIntegrable_const fun ξ hξ => by
        rw [norm_mul, show -Complex.I * (ξ : ℂ) * (y : ℂ) = Complex.I * ((-(ξ * y) : ℝ) : ℂ) by push_cast; ring,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact (hmax hξ).trans (by dsimp [M_k]; linarith)).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by ring)


/-! ## 1. Elementary Helpers & Main-Band `[-π, π]` Approximation -/

lemma continuous_sum_finset {ι α E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun _ => Finset.sum_insert ha
    rw [hfun]; exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma intervalIntegrable_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {a b : ℝ} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun _ => Finset.sum_insert hi
    rw [hfun]; exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma intervalIntegral_sum_finset {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {a b : ℝ} {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have hfun : (fun x => ∑ j ∈ insert i s, f j x) = fun x => f i x + ∑ j ∈ s, f j x :=
      funext fun _ => Finset.sum_insert hi
    rw [hfun, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_sum_finset s fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert hi, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

lemma continuous_H1_on : ContinuousOn H1 (Set.Icc (-Real.pi) Real.pi) :=
  fun _ hξ => (contDiffAt_H1 hξ.1 hξ.2).continuousAt.continuousWithinAt

lemma continuous_geomStepCharFun : Continuous geomStepCharFun := by
  unfold geomStepCharFun
  exact (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).div
    (continuous_const.sub (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    fun ξ h0 => by have h := norm_two_sub_exp_I_ge_one ξ; rw [h0, norm_zero] at h; linarith

lemma continuous_inv_one_sub_r_charFun {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Continuous (fun ξ : ℝ => ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)⁻¹) :=
  (continuous_const.sub (continuous_const.mul continuous_geomStepCharFun)).inv₀ fun ξ h0 => by
    have hlt : ‖(r : ℂ) * geomStepCharFun ξ‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; nlinarith [norm_geomStepCharFun_le_one ξ]
    have heq : (r : ℂ) * geomStepCharFun ξ = 1 := by
      change (1 : ℂ) - (r : ℂ) * geomStepCharFun ξ = 0 at h0; linear_combination -h0
    rw [heq, norm_one] at hlt; linarith

lemma norm_exp_neg_I_mul (ξ y : ℝ) : ‖Complex.exp (-Complex.I * (ξ : ℂ) * (y : ℂ))‖ = 1 := by
  rw [show -Complex.I * (ξ : ℂ) * (y : ℂ) = ((-(ξ * y) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

lemma norm_one_sub_r_charFun_lb {r : ℝ} (hr : 0 < r) (ξ : ℝ) :
    1 - r ≤ ‖(1 : ℂ) - (r : ℂ) * geomStepCharFun ξ‖ := by
  have h := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * geomStepCharFun ξ)
  rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h
  nlinarith [norm_geomStepCharFun_le_one ξ]

lemma continuous_fBase (k : ℕ) (Δ A_u : ℝ) :
    Continuous (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ))) :=
  (continuous_trapezoidBSplineHat k Δ).mul
    (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))

lemma continuous_fBase_div (k : ℕ) (Δ A_u r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    Continuous (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) /
      ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)) :=
  (continuous_fBase k Δ A_u).div (continuous_const.sub (continuous_const.mul continuous_geomStepCharFun)) fun ξ h0 => by
    have hlt : ‖(r : ℂ) * geomStepCharFun ξ‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]; nlinarith [norm_geomStepCharFun_le_one ξ]
    have heq : (r : ℂ) * geomStepCharFun ξ = 1 := by linear_combination -h0
    rw [heq, norm_one] at hlt; linarith

lemma H1_integral_bound {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : ℝ, 0 < M ∧ ∀ {Δ A_u : ℝ}, 0 < Δ → 0 < A_u →
      ‖∫ ξ in (-Real.pi)..Real.pi,
          trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) * H1 ξ‖ ≤
        Δ * M / A_u ^ k + 12000 * (16 * (k : ℝ) / (Real.pi * Δ)) ^ k := by
  obtain ⟨M, hM, hdec⟩ := exists_fourier_smoothH1_decay k
  refine ⟨M, hM, fun {Δ A_u} hΔ hAu => ?_⟩
  have hpi := Real.pi_pos
  have hcont_g := continuous_trapezoidBSpline hk hΔ
  have hcont_sH1 := contDiff_smoothH1.continuous
  have hcont_b := continuous_fBase k Δ A_u
  have hcont_tail : ContinuousOn (fun ξ : ℝ => ((1 - piBump ξ : ℝ) : ℂ) * H1 ξ) (Set.Icc (-Real.pi) Real.pi) :=
    (Complex.continuous_ofReal.comp (continuous_const.sub piBump.continuous)).continuousOn.mul continuous_H1_on
  have huIcc : Set.uIcc (-Real.pi) Real.pi = Set.Icc (-Real.pi) Real.pi := Set.uIcc_of_le (by linarith)
  have hsplit : ∫ ξ in (-Real.pi)..Real.pi, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) * H1 ξ =
      (∫ ξ in (-Real.pi)..Real.pi, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) * smoothH1 ξ) +
      (∫ ξ in (-Real.pi)..Real.pi, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) *
        (((1 - piBump ξ : ℝ) : ℂ) * H1 ξ)) := by
    have hi1 : IntervalIntegrable (fun ξ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) * smoothH1 ξ)
        MeasureTheory.volume (-Real.pi) Real.pi := (hcont_b.mul hcont_sH1).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun ξ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) *
        (((1 - piBump ξ : ℝ) : ℂ) * H1 ξ)) MeasureTheory.volume (-Real.pi) Real.pi :=
      ((hcont_b.continuousOn.mul hcont_tail).mono huIcc.le).intervalIntegrable
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun ξ _ => by unfold smoothH1; push_cast; ring
  rw [hsplit]
  have hsm : ‖∫ ξ in (-Real.pi)..Real.pi, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) * smoothH1 ξ‖ ≤
      Δ * M / A_u ^ k := by
    let K : ℝ × ℝ → ℂ := fun p => (trapezoidBSpline k Δ p.2 : ℂ) * Complex.exp (-Complex.I * (p.1 : ℂ) * ((p.2 + A_u : ℝ) : ℂ)) * smoothH1 p.1
    have hK_cont : Continuous K :=
      ((Complex.continuous_ofReal.comp (hcont_g.comp continuous_snd)).mul
        (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
          (Complex.continuous_ofReal.comp (continuous_snd.add continuous_const))))).mul (hcont_sH1.comp continuous_fst)
    have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by simp [Real.volume_Ioc]⟩
    have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Δ)) := ⟨by simp [Real.volume_Ioc]⟩
    obtain ⟨p₀, _, hpmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      (⟨((0 : ℝ), (0 : ℝ)), ⟨⟨by linarith, hpi.le⟩, ⟨le_rfl, hΔ.le⟩⟩⟩ : (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (0 : ℝ) Δ).Nonempty)
      hK_cont.norm.continuousOn
    have hprod_int : MeasureTheory.Integrable K
        ((MeasureTheory.volume.restrict (Set.Ioc (-Real.pi) Real.pi)).prod (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) Δ))) := by
      refine (MeasureTheory.integrable_const ‖K p₀‖).mono' hK_cont.aestronglyMeasurable ?_
      rw [MeasureTheory.Measure.prod_restrict]
      filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      exact hpmax ⟨⟨hp.1.1.le, hp.1.2⟩, ⟨hp.2.1.le, hp.2.2⟩⟩
    have hswap : ∫ ξ in (-Real.pi)..Real.pi, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) * smoothH1 ξ =
        ∫ x in (0 : ℝ)..Δ, (trapezoidBSpline k Δ x : ℂ) *
          (∫ ξ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (ξ : ℂ) * ((x + A_u : ℝ) : ℂ)) * smoothH1 ξ) := by
      have hrew : ∀ ξ : ℝ, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) * smoothH1 ξ =
          ∫ x in (0 : ℝ)..Δ, K (ξ, x) := fun ξ => by
        rw [← fourier_trapezoidBSpline_eq hk hΔ ξ, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun x _ => by
          have hexp : Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) =
              Complex.exp (-Complex.I * (ξ : ℂ) * ((x + A_u : ℝ) : ℂ)) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
          dsimp [K]
          calc (trapezoidBSpline k Δ x : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) *
                Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) * smoothH1 ξ
              = (trapezoidBSpline k Δ x : ℂ) * (Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ))) * smoothH1 ξ := by ring
            _ = _ := by rw [hexp]
      simp_rw [hrew, intervalIntegral.integral_of_le hΔ.le, intervalIntegral.integral_of_le (by linarith : -Real.pi ≤ Real.pi)]
      rw [MeasureTheory.integral_integral_swap hprod_int]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [K]; rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
    rw [hswap]
    have hcont_in : Continuous (fun x : ℝ => (trapezoidBSpline k Δ x : ℂ) *
        (∫ ξ in (-Real.pi)..Real.pi, Complex.exp (-Complex.I * (ξ : ℂ) * ((x + A_u : ℝ) : ℂ)) * smoothH1 ξ)) :=
      (Complex.continuous_ofReal.comp hcont_g).mul
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x ξ => Complex.exp (-Complex.I * (ξ : ℂ) * ((x + A_u : ℝ) : ℂ)) * smoothH1 ξ)
          ((Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul
            (Complex.continuous_ofReal.comp (continuous_fst.add continuous_const)))).mul (hcont_sH1.comp continuous_snd))
          (-Real.pi) Real.pi)
    refine (intervalIntegral.norm_integral_le_integral_norm hΔ.le).trans
      ((intervalIntegral.integral_mono_on (g := fun _ => M / A_u ^ k) hΔ.le (hcont_in.norm.intervalIntegrable _ _) intervalIntegrable_const fun x hx => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (trapezoidBSpline_mem_Icc hk hΔ x).1]
        have h2 := (hdec (x + A_u) (by linarith [hx.1])).trans (div_le_div_of_nonneg_left hM.le (pow_pos hAu k)
          (pow_le_pow_left₀ hAu.le (by linarith [hx.1]) k))
        exact (mul_le_mul_of_nonneg_right (trapezoidBSpline_mem_Icc hk hΔ x).2 (norm_nonneg _)).trans (by linarith)).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))
  have htl : ‖∫ ξ in (-Real.pi)..Real.pi, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) *
        (((1 - piBump ξ : ℝ) : ℂ) * H1 ξ)‖ ≤ 12000 * (16 * (k : ℝ) / (Real.pi * Δ)) ^ k := by
    have hci : IntervalIntegrable (fun ξ : ℝ => ‖trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) *
        (((1 - piBump ξ : ℝ) : ℂ) * H1 ξ)‖) MeasureTheory.volume (-Real.pi) Real.pi :=
      ((hcont_b.continuousOn.mul hcont_tail).norm.mono huIcc.le).intervalIntegrable
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
      ((intervalIntegral.integral_mono_on (g := fun _ => (6000 / Real.pi) * (16 * (k : ℝ) / (Real.pi * Δ)) ^ k)
        (by linarith) hci intervalIntegrable_const fun ξ hξ => by
        by_cases hmid : |ξ| ≤ Real.pi / 2
        · have hb : piBump ξ = 1 := piBump.one_of_mem_closedBall (by simpa [piBump, Real.dist_eq] using hmid)
          simp only [hb, sub_self, Complex.ofReal_zero, zero_mul, mul_zero, norm_zero]; positivity
        · push Not at hmid
          have hξ_ne : ξ ≠ 0 := by intro h; rw [h, abs_zero] at hmid; linarith
          rw [norm_mul, norm_mul, norm_mul, norm_exp_neg_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr piBump.le_one)]
          have hhat := (norm_trapezoidBSplineHat_le hk hΔ hξ_ne).trans (mul_le_mul
            (div_le_div_of_nonneg_left (by norm_num) (by linarith) hmid.le)
            (pow_le_pow_left₀ (by positivity) ((min_le_right _ _).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right hmid.le hΔ.le))) k) (by positivity) (by positivity))
          rw [show (2 / (Real.pi / 2)) * (8 * (k : ℝ) / (Real.pi / 2 * Δ)) ^ k = (4 / Real.pi) * (16 * (k : ℝ) / (Real.pi * Δ)) ^ k by
            field_simp [hpi.ne', hΔ.ne']; ring] at hhat
          calc _ ≤ ((4 / Real.pi) * (16 * (k : ℝ) / (Real.pi * Δ)) ^ k) * (1 * 1500) :=
                mul_le_mul hhat (mul_le_mul (by linarith [piBump.nonneg (x := ξ)]) (norm_H1_le hξ.1 hξ.2) (norm_nonneg _) zero_le_one)
                  (mul_nonneg (sub_nonneg.mpr piBump.le_one) (norm_nonneg _)) (by positivity)
            _ = _ := by ring).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hpi.ne']; ring))
  exact (norm_add_le _ _).trans (add_le_add hsm htl)

lemma main_band_approx {k : ℕ} (hk : 2 ≤ k) :
    ∃ M : ℝ, 0 < M ∧ ∀ {Δ A_u r δξ : ℝ}, 0 < Δ → 0 < A_u → 1 / 2 ≤ r → r < 1 → 0 < δξ → δξ ≤ Real.pi →
      ‖(1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-Real.pi)..Real.pi,
          trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ)) /
            ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)) -
        ((Δ / (2 * muS) : ℝ) : ℂ)‖ ≤
      (1 - r) * Δ * (A_u + Δ) / (2 * (r * muS) ^ 2) + 3 * Δ * (1 - r) +
        (2 / (Real.pi ^ 2 * r * muS * (k : ℝ))) * (8 * (k : ℝ) / (Real.pi * Δ)) ^ k +
        3000 * Δ * δξ + 22540 * Real.pi * Δ * (1 - r) / δξ ^ 2 +
        Δ * M / A_u ^ k + 12000 * (16 * (k : ℝ) / (Real.pi * Δ)) ^ k := by
  obtain ⟨M, hM, hH1⟩ := H1_integral_bound (k := k) (by omega)
  refine ⟨M, hM, fun {Δ A_u r δξ} hΔ hAu hr_lo hr_lt hδξ hδξ_le => ?_⟩
  have hpi := Real.pi_pos
  have hε : 0 < 1 - r := by linarith
  have hr_pos : 0 < r := by linarith
  have hμ : 0 < r * muS := mul_pos hr_pos muS_pos
  have hinv2pi : 1 / (2 * Real.pi) ≤ 1 := div_le_one_of_le₀ (by linarith [Real.pi_gt_three]) (by positivity)
  let fBase : ℝ → ℂ := fun ξ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (A_u : ℂ))
  have hcont_b : Continuous fBase := continuous_fBase k Δ A_u
  have hpole_c : Continuous (fun ξ : ℝ => fBase ξ / (((1 - r : ℝ) : ℂ) - Complex.I * ((r * muS : ℝ) : ℂ) * (ξ : ℂ))) :=
    hcont_b.div (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)) fun ξ h0 => by
      have hre := congr_arg Complex.re h0
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.zero_re] at hre; linarith
  have hHr_c : Continuous (fun ξ : ℝ => fBase ξ * Hr r ξ) :=
    ((hcont_b.mul (continuous_inv_one_sub_r_charFun hr_pos hr_lt)).sub hpole_c).congr fun ξ => by
      change fBase ξ * ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)⁻¹ - fBase ξ / (((1 - r : ℝ) : ℂ) - Complex.I * ((r * muS : ℝ) : ℂ) * (ξ : ℂ)) =
        fBase ξ * Hr r ξ
      unfold Hr; push_cast; simp only [div_eq_mul_inv]; ring
  have hH1_on : ContinuousOn (fun ξ : ℝ => fBase ξ * H1 ξ) (Set.Icc (-Real.pi) Real.pi) :=
    hcont_b.continuousOn.mul continuous_H1_on
  have hHr_eq : ∫ ξ in (-Real.pi)..Real.pi, fBase ξ / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ) =
      (∫ ξ in (-Real.pi)..Real.pi, fBase ξ / (((1 - r : ℝ) : ℂ) - Complex.I * ((r * muS : ℝ) : ℂ) * (ξ : ℂ))) +
      (∫ ξ in (-Real.pi)..Real.pi, fBase ξ * (Hr r ξ - H1 ξ)) +
      (∫ ξ in (-Real.pi)..Real.pi, fBase ξ * H1 ξ) := by
    have hdiff_i : IntervalIntegrable (fun ξ : ℝ => fBase ξ * (Hr r ξ - H1 ξ)) MeasureTheory.volume (-Real.pi) Real.pi :=
      (((hHr_c.continuousOn.sub hH1_on).congr fun ξ _ => by change fBase ξ * (Hr r ξ - H1 ξ) = fBase ξ * Hr r ξ - fBase ξ * H1 ξ; ring).mono (Set.uIcc_of_le (by linarith)).le).intervalIntegrable
    have h1_i : IntervalIntegrable (fun ξ : ℝ => fBase ξ * H1 ξ) MeasureTheory.volume (-Real.pi) Real.pi :=
      (hH1_on.mono (Set.uIcc_of_le (by linarith)).le).intervalIntegrable
    rw [← intervalIntegral.integral_add (hpole_c.intervalIntegrable _ _) hdiff_i,
      ← intervalIntegral.integral_add ((hpole_c.intervalIntegrable _ _).add hdiff_i) h1_i]
    exact intervalIntegral.integral_congr fun ξ _ => by unfold Hr; push_cast; ring
  have hpole_bd := exp_pole_fourier_compact_integral hk hΔ hpi hε hμ hAu.le
  have hshift_bd : ‖((Δ / (2 * (r * muS)) : ℝ) : ℂ) - ((Δ / (2 * muS) : ℝ) : ℂ)‖ ≤ 3 * Δ * (1 - r) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show Δ / (2 * (r * muS)) - Δ / (2 * muS) = Δ * (1 - r) * (1 / (2 * r * muS)) by field_simp [hr_pos.ne', muS_pos.ne'],
      abs_of_nonneg (mul_nonneg (mul_nonneg hΔ.le hε.le) (div_nonneg zero_le_one (by linarith [hμ] : 0 ≤ 2 * r * muS)))]
    have hinv : 1 / (2 * r * muS) ≤ 3 := by rw [div_le_iff₀ (by linarith [hμ] : 0 < 2 * r * muS)]; nlinarith [muS_gt_two_fifths, hr_lo]
    exact (mul_le_mul_of_nonneg_left hinv (mul_nonneg hΔ.le hε.le)).trans_eq (by ring)
  have hdiff_bd : ‖∫ ξ in (-Real.pi)..Real.pi, fBase ξ * (Hr r ξ - H1 ξ)‖ ≤
      3000 * Δ * δξ + 22540 * Real.pi * Δ * (1 - r) / δξ ^ 2 := by
    have hci_on : ContinuousOn (fun ξ : ℝ => ‖fBase ξ * (Hr r ξ - H1 ξ)‖) (Set.Icc (-Real.pi) Real.pi) :=
      ((hHr_c.continuousOn.sub hH1_on).congr fun ξ _ => by change fBase ξ * (Hr r ξ - H1 ξ) = fBase ξ * Hr r ξ - fBase ξ * H1 ξ; ring).norm
    have hi : ∀ a b : ℝ, a ≤ b → -Real.pi ≤ a → b ≤ Real.pi →
        IntervalIntegrable (fun ξ : ℝ => ‖fBase ξ * (Hr r ξ - H1 ξ)‖) MeasureTheory.volume a b := fun a b hab ha hb =>
      (hci_on.mono (by rw [Set.uIcc_of_le hab]; exact fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)).intervalIntegrable
    have hsplit_i : ∫ ξ in (-Real.pi)..Real.pi, ‖fBase ξ * (Hr r ξ - H1 ξ)‖ =
        (∫ ξ in (-Real.pi)..(-δξ), ‖fBase ξ * (Hr r ξ - H1 ξ)‖) +
        (∫ ξ in (-δξ)..δξ, ‖fBase ξ * (Hr r ξ - H1 ξ)‖) +
        (∫ ξ in δξ..Real.pi, ‖fBase ξ * (Hr r ξ - H1 ξ)‖) := by
      have h12 := intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) (-δξ) (by linarith) le_rfl (by linarith))
        (hi (-δξ) δξ (by linarith) (by linarith) (by linarith))
      have h23 := intervalIntegral.integral_add_adjacent_intervals (hi (-Real.pi) δξ (by linarith) le_rfl (by linarith))
        (hi δξ Real.pi (by linarith) (by linarith) le_rfl)
      linarith [h12, h23]
    have hfb : ∀ ξ : ℝ, ‖fBase ξ‖ ≤ Δ / 2 := fun ξ => by
      dsimp [fBase]; rw [norm_mul, norm_exp_neg_I_mul, mul_one]; exact norm_trapezoidBSplineHat_le_half_delta hΔ ξ
    have hae_ne : ∀ᵐ ξ : ℝ ∂MeasureTheory.volume, ξ ≠ 0 := MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton 0)
    have hmid : ∫ ξ in (-δξ)..δξ, ‖fBase ξ * (Hr r ξ - H1 ξ)‖ ≤ 3000 * Δ * δξ := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      have hle_ae : (fun ξ : ℝ => ‖fBase ξ * (Hr r ξ - H1 ξ)‖) ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (-δξ) δξ)] fun _ => 1500 * Δ := by
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc, MeasureTheory.ae_restrict_of_ae hae_ne] with ξ hξ hne
        rw [norm_mul]
        exact (mul_le_mul (hfb ξ) ((norm_sub_le _ _).trans (add_le_add
          (norm_Hr_le hr_lo hr_lt.le (by linarith [hξ.1]) (by linarith [hξ.2]) hne)
          (norm_H1_le (by linarith [hξ.1]) (by linarith [hξ.2])))) (norm_nonneg _) (by positivity)).trans_eq (by ring)
      exact (MeasureTheory.integral_mono_ae ((hci_on.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (MeasureTheory.integrable_const _) hle_ae).trans_eq (by
          rw [MeasureTheory.integral_const, smul_eq_mul, MeasureTheory.Measure.real, MeasureTheory.Measure.restrict_apply_univ,
            Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith : 0 ≤ δξ - -δξ)]; ring)
    have houter : ∀ a b : ℝ, a ≤ b → -Real.pi ≤ a → b ≤ Real.pi → (∀ ξ ∈ Set.Icc a b, δξ ≤ |ξ|) →
        ∫ ξ in a..b, ‖fBase ξ * (Hr r ξ - H1 ξ)‖ ≤ (b - a) * (11270 * Δ * (1 - r) / δξ ^ 2) := fun a b hab ha hb hge =>
      (intervalIntegral.integral_mono_on (g := fun _ => 11270 * Δ * (1 - r) / δξ ^ 2) hab (hi a b hab ha hb) intervalIntegrable_const fun ξ hξ => by
        have hξa := hge ξ hξ; have hne : ξ ≠ 0 := by intro h; rw [h, abs_zero] at hξa; linarith
        have hsq : δξ ^ 2 ≤ ξ ^ 2 := by simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg ξ]) hξa
        rw [norm_mul]
        exact (mul_le_mul (hfb ξ) ((norm_Hr_sub_H1_le hr_lo hr_lt.le (by linarith [hξ.1]) (by linarith [hξ.2]) hne).trans
          (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hδξ) hsq)) (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul])
    have hl := houter (-Real.pi) (-δξ) (by linarith) le_rfl (by linarith) fun ξ hξ => by rw [abs_of_nonpos (by linarith [hξ.2])]; linarith [hξ.2]
    have hr' := houter δξ Real.pi (by linarith) (by linarith) le_rfl fun ξ hξ => by rw [abs_of_nonneg (by linarith [hξ.1])]; linarith [hξ.1]
    have hsum_out : (-δξ - -Real.pi) * (11270 * Δ * (1 - r) / δξ ^ 2) + (Real.pi - δξ) * (11270 * Δ * (1 - r) / δξ ^ 2) ≤
        22540 * Real.pi * Δ * (1 - r) / δξ ^ 2 := by
      have hnum_le : 2 * (Real.pi - δξ) * Δ * (1 - r) ≤ 2 * Real.pi * Δ * (1 - r) := by
        have h1 : 0 ≤ Δ * (1 - r) := mul_nonneg hΔ.le hε.le
        nlinarith
      rw [show (-δξ - -Real.pi) * (11270 * Δ * (1 - r) / δξ ^ 2) + (Real.pi - δξ) * (11270 * Δ * (1 - r) / δξ ^ 2) =
        11270 * (2 * (Real.pi - δξ) * Δ * (1 - r)) / δξ ^ 2 by ring,
        show 22540 * Real.pi * Δ * (1 - r) / δξ ^ 2 = 11270 * (2 * Real.pi * Δ * (1 - r)) / δξ ^ 2 by ring]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg δξ)
    exact (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans (by linarith [hsplit_i, hl, hmid, hr', hsum_out])
  have hscal_le : ∀ z : ℂ, ‖(1 / (2 * Real.pi : ℂ)) * z‖ ≤ ‖z‖ := fun z => by
    rw [norm_mul, show (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith [norm_nonneg z, hinv2pi]
  rw [show (1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-Real.pi)..Real.pi, fBase ξ / ((1 : ℂ) - (r : ℂ) * geomStepCharFun ξ)) -
      ((Δ / (2 * muS) : ℝ) : ℂ) =
      ((1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-Real.pi)..Real.pi, fBase ξ / (((1 - r : ℝ) : ℂ) - Complex.I * ((r * muS : ℝ) : ℂ) * (ξ : ℂ))) -
        ((Δ / (2 * (r * muS)) : ℝ) : ℂ)) +
      (((Δ / (2 * (r * muS)) : ℝ) : ℂ) - ((Δ / (2 * muS) : ℝ) : ℂ)) +
      (1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-Real.pi)..Real.pi, fBase ξ * (Hr r ξ - H1 ξ)) +
      (1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-Real.pi)..Real.pi, fBase ξ * H1 ξ) by rw [hHr_eq]; ring]
  have htri3 : ∀ a b c d : ℂ, ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d =>
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  refine (htri3 _ _ _ _).trans ?_
  have hpole_eq : (2 / (Real.pi * (r * muS) * Real.pi * (k : ℝ))) = 2 / (Real.pi ^ 2 * r * muS * (k : ℝ)) := by ring
  rw [hpole_eq] at hpole_bd
  linarith [hpole_bd, hshift_bd, (hscal_le _).trans hdiff_bd, (hscal_le _).trans (hH1 hΔ hAu)]

end

end PostTaoBridge.OddCBSplineAbelRemainderBase

/- APAF Bioinformatics | OddCBSplineAbelRemainderBase.lean | Approved | 2026-12-30 -/
