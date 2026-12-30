/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import PostTaoBridge.OddCBSplineCharFuncBase

/-!
# Compact B-Spline Fourier Transform & Full-Line Inversion Base (`PT #337a`, Wave 106)

Modular split of Wave 105's `OddCBSplineRenewalInversionBase.lean` (Part 1 of 2).
Proves global Lipschitz regularity, continuity, exact compact Fourier transform
`fourier_trapezoidBSpline_eq`, integrability of `trapezoidBSplineHat` (`k ≥ 2`),
exact full-line Fourier inversion via Mathlib's `Continuous.fourierInv_fourier_eq`,
and compact `fejerKernel` bounds. Zero `MeasureTheory` tokens appear in exported theorem statements.

Attribution: Hiroyuki Nashida (`doi:10.5281/zenodo.22986670`, `22986677`, tag `r8`),
Idris Ali Shaik (`SSRN 7290240`, `aiXiv:2610.02411`, `FirstPassageLinearTransport`),
Lech Mazur (`aiXiv:2609.01706`, ProofAtlas / `Erdos1135`),
Jaan Allikvere (`doi:10.5281/zenodo.21499244`),
Naoufal El Jaouhari (`doi:10.5281/zenodo.23377671`, `24143728`, `24665380`),
rStation `collatz_10` (`fourier_wren`),
Maxwell Siegel & Rory O'Dwyer (`arXiv:2609.33018`),
and Terence Tao (`arXiv:1909.03562`).
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
-/

namespace PostTaoBridge.OddCBSplineFourierFejerBase

open scoped BigOperators FourierTransform
open Real Complex Filter
open PostTaoBridge.OddCBSplineCharFuncBase

noncomputable section

/-! ## 1. Lipschitz Regularity & Exact Compact Fourier Transform of `trapezoidBSpline` -/

lemma renInv_bsplineKernel_props :
    ∀ k : ℕ, (∀ x : ℝ, 0 ≤ bsplineKernel k x ∧ bsplineKernel k x ≤ 1) ∧
      (∀ x : ℝ, (x < 0 ∨ (k : ℝ) < x) → bsplineKernel k x = 0) ∧ Measurable (bsplineKernel k)
  | 0 => ⟨fun _ => ⟨le_rfl, by norm_num [bsplineKernel]⟩, fun _ _ => rfl, measurable_const⟩
  | 1 => ⟨fun _ => by unfold bsplineKernel; split_ifs <;> norm_num,
      fun x hx => by
        unfold bsplineKernel; rw [ite_eq_right]; rintro ⟨h0, h1⟩
        rcases hx with h | h <;> (try norm_num at h) <;> linarith,
      by rw [show bsplineKernel 1 = Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ => (1 : ℝ)) by
          ext x; simp [bsplineKernel, Set.indicator, Set.mem_Icc]]
         exact measurable_const.indicator measurableSet_Icc⟩
  | k + 2 => by
    obtain ⟨hbd, hsup, hmeas⟩ := renInv_bsplineKernel_props (k + 1)
    have hint : ∀ x : ℝ, IntervalIntegrable (fun t => bsplineKernel (k + 1) (x - t)) MeasureTheory.volume 0 1 :=
      fun x => (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
        ((hmeas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t => by
          simp only [Real.norm_eq_abs, abs_of_nonneg (hbd _).1]; exact (hbd _).2)
    refine ⟨fun x => ⟨intervalIntegral.integral_nonneg (by norm_num) fun t _ => (hbd (x - t)).1,
      (intervalIntegral.integral_mono_on (by norm_num) (hint x) intervalIntegrable_const
        fun t _ => (hbd (x - t)).2).trans (by simp)⟩,
      fun x hx => ?_, ?_⟩
    · change ∫ t in (0 : ℝ)..1, bsplineKernel (k + 1) (x - t) = 0
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        exact hsup (x - t) (hx.elim (fun h => Or.inl (by linarith [ht.1]))
          (fun h => Or.inr (by push_cast at h ⊢; linarith [ht.2]))), intervalIntegral.integral_zero]
    · have hm := ((hmeas.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable.integral_prod_right'
        (ν := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))).measurable
      have heq : (fun x : ℝ => ∫ y : ℝ in Set.Ioc (0 : ℝ) 1,
          (bsplineKernel (k + 1) ∘ (Prod.fst - Prod.snd)) (x, y)) = bsplineKernel (k + 2) := by
        ext x; change ∫ y in Set.Ioc (0 : ℝ) 1, bsplineKernel (k + 1) (x - y) =
          ∫ t in (0 : ℝ)..1, bsplineKernel (k + 1) (x - t)
        rw [intervalIntegral.integral_of_le (by norm_num)]
      rwa [heq] at hm

private lemma renInv_kernel_int (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (bsplineKernel k) MeasureTheory.volume a b := by
  obtain ⟨hbd, _, hmeas⟩ := renInv_bsplineKernel_props k
  exact (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      change |bsplineKernel k x| ≤ 1; rw [abs_of_nonneg (hbd x).1]; exact (hbd x).2)

private lemma renInv_prod_int_uncurry {a b c d M : ℝ} {F : ℝ → ℝ → ℂ}
    (hm : Measurable (Function.uncurry F)) (hle : ∀ p, ‖Function.uncurry F p‖ ≤ M) :
    MeasureTheory.Integrable (Function.uncurry F)
      ((MeasureTheory.volume.restrict (Set.Ioc a b)).prod (MeasureTheory.volume.restrict (Set.Ioc c d))) := by
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc a b)) := ⟨by simp [Real.volume_Ioc]⟩
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc c d)) := ⟨by simp [Real.volume_Ioc]⟩
  exact (MeasureTheory.integrable_const M).mono' hm.aestronglyMeasurable (Filter.Eventually.of_forall hle)

/-- Global Lipschitz continuity of `trapezoidBSpline k Δ` on `ℝ` with constant `8 * k / Δ`. -/
theorem trapezoidBSpline_lipschitz {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) (x y : ℝ) :
    |trapezoidBSpline k Δ x - trapezoidBSpline k Δ y| ≤ (8 * (k : ℝ) / Δ) * |x - y| := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hbd, _, _⟩ := renInv_bsplineKernel_props k
  have hrep : ∀ z : ℝ, trapezoidBSpline k Δ z =
      ∫ s in (4 * (k : ℝ) * (z - 3 * Δ / 4) / Δ + (k : ℝ) / 2)..
             (4 * (k : ℝ) * (z - Δ / 4) / Δ + (k : ℝ) / 2), bsplineKernel k s := fun z => by
    set c : ℝ := -(4 * (k : ℝ) / Δ); have hc_ne : c ≠ 0 := neg_ne_zero.mpr (by positivity)
    set d : ℝ := 4 * (k : ℝ) * z / Δ + (k : ℝ) / 2
    unfold trapezoidBSpline
    simp_rw [show ∀ t : ℝ, bsplineMollifier k Δ (z - t) = (-c) * bsplineKernel k (c * t + d) from fun t => by
      unfold bsplineMollifier; rw [show -c = 4 * (k : ℝ) / Δ by dsimp [c]; ring]
      congr 2; dsimp [c, d]; field_simp [hΔ.ne']; ring]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_add (bsplineKernel k) hc_ne d,
      smul_eq_mul, ← mul_assoc, show (-c) * c⁻¹ = -1 by field_simp [hc_ne], neg_one_mul, ← intervalIntegral.integral_symm]
    congr 1 <;> (dsimp [c, d]; field_simp [hΔ.ne']; ring)
  set ax := 4 * (k : ℝ) * (x - 3 * Δ / 4) / Δ + (k : ℝ) / 2
  set bx := 4 * (k : ℝ) * (x - Δ / 4) / Δ + (k : ℝ) / 2
  set ay := 4 * (k : ℝ) * (y - 3 * Δ / 4) / Δ + (k : ℝ) / 2
  set by_ := 4 * (k : ℝ) * (y - Δ / 4) / Δ + (k : ℝ) / 2
  rw [hrep x, hrep y]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (renInv_kernel_int k ax ay) (renInv_kernel_int k ay bx)
  have h2 := intervalIntegral.integral_add_adjacent_intervals (renInv_kernel_int k ay by_) (renInv_kernel_int k by_ bx)
  have hdiff : (∫ s in ax..bx, bsplineKernel k s) - (∫ s in ay..by_, bsplineKernel k s) =
      (∫ s in ax..ay, bsplineKernel k s) + (∫ s in by_..bx, bsplineKernel k s) := by linarith
  have hbd_int : ∀ u v : ℝ, |∫ s in u..v, bsplineKernel k s| ≤ |v - u| := fun u v => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (f := bsplineKernel k) (C := 1)
      fun s _ => by rw [Real.norm_eq_abs, abs_of_nonneg (hbd s).1]; exact (hbd s).2
    simpa [Real.norm_eq_abs] using h
  have ha_diff : |ay - ax| = (4 * (k : ℝ) / Δ) * |x - y| := by
    rw [show ay - ax = -(4 * (k : ℝ) / Δ) * (x - y) by dsimp [ax, ay]; field_simp [hΔ.ne']; ring,
      abs_mul, abs_neg, abs_of_pos (by positivity)]
  have hb_diff : |bx - by_| = (4 * (k : ℝ) / Δ) * |x - y| := by
    rw [show bx - by_ = (4 * (k : ℝ) / Δ) * (x - y) by dsimp [bx, by_]; field_simp [hΔ.ne']; ring,
      abs_mul, abs_of_pos (by positivity)]
  rw [hdiff]
  calc |(∫ s in ax..ay, bsplineKernel k s) + (∫ s in by_..bx, bsplineKernel k s)|
      ≤ |∫ s in ax..ay, bsplineKernel k s| + |∫ s in by_..bx, bsplineKernel k s| := abs_add_le _ _
    _ ≤ |ay - ax| + |bx - by_| := add_le_add (hbd_int ax ay) (hbd_int by_ bx)
    _ = (8 * (k : ℝ) / Δ) * |x - y| := by rw [ha_diff, hb_diff]; ring

theorem continuous_trapezoidBSpline {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) :
    Continuous (trapezoidBSpline k Δ) :=
  Metric.continuous_iff.mpr fun x ε hε =>
    ⟨ε / (8 * (k : ℝ) / Δ + 1), div_pos hε (by positivity), fun y hy => by
      rw [Real.dist_eq] at hy ⊢; rw [abs_sub_comm]
      have hpos : 0 < 8 * (k : ℝ) / Δ + 1 := by positivity
      calc |trapezoidBSpline k Δ x - trapezoidBSpline k Δ y|
          ≤ (8 * (k : ℝ) / Δ) * |y - x| := by simpa [abs_sub_comm x y] using trapezoidBSpline_lipschitz hk hΔ x y
        _ ≤ (8 * (k : ℝ) / Δ + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (8 * (k : ℝ) / Δ + 1) * (ε / (8 * (k : ℝ) / Δ + 1)) := mul_lt_mul_of_pos_left hy hpos
        _ = ε := mul_div_cancel₀ ε hpos.ne'⟩

private lemma renInv_fourier_box_ab {a b : ℝ} (_hab : a ≤ b) (ξ : ℝ) :
    ∫ t in a..b, Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) =
      Complex.exp (-Complex.I * (ξ : ℂ) * (((a + b) / 2 : ℝ) : ℂ)) *
        (((b - a) * sincR (ξ * (b - a) / 2) : ℝ) : ℂ) := by
  by_cases h0 : ξ * (b - a) / 2 = 0
  · rcases mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right (by norm_num)) with hξ | hba
    · subst hξ; simp [sincR]
    · have : b = a := sub_eq_zero.mp hba; subst this; simp [sincR]
  · have hξ : ξ ≠ 0 := fun h => h0 (by simp [h])
    have hba : b - a ≠ 0 := fun h => h0 (by simp [h])
    have hc_ne : (-Complex.I * (ξ : ℂ)) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hξ)
    have hd : ∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun u : ℝ => Complex.exp (-Complex.I * (ξ : ℂ) * (u : ℂ)) / (-Complex.I * (ξ : ℂ)))
          (Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun u : ℝ => -Complex.I * (ξ : ℂ) * (u : ℂ)) (-Complex.I * (ξ : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (ξ : ℂ))
      exact (h1.cexp.div_const (-Complex.I * (ξ : ℂ))).congr_deriv (mul_div_cancel_right₀ _ hc_ne)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable a b)]
    unfold sincR; rw [ite_eq_right h0]
    set θ : ℝ := ξ * (b - a) / 2
    have hθ_ne : (θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
    have hsin : ((Real.sin θ : ℝ) : ℂ) = (Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))) / (2 * Complex.I) := by
      rw [Complex.ofReal_sin, Complex.sin, show -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) by ring,
        show (θ : ℂ) * Complex.I = Complex.I * (θ : ℂ) by ring]; field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    have hexp_b : Complex.exp (-Complex.I * (ξ : ℂ) * (b : ℂ)) =
        Complex.exp (-Complex.I * (ξ : ℂ) * (((a + b) / 2 : ℝ) : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [θ]; push_cast; ring
    have hexp_a : Complex.exp (-Complex.I * (ξ : ℂ) * (a : ℂ)) =
        Complex.exp (-Complex.I * (ξ : ℂ) * (((a + b) / 2 : ℝ) : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [θ]; push_cast; ring
    rw [hexp_b, hexp_a]; push_cast; rw [← Complex.ofReal_sin, hsin]
    have hξ_eq : (ξ : ℂ) = 2 * (θ : ℂ) / ((b : ℂ) - (a : ℂ)) := by
      dsimp [θ]; push_cast; field_simp [show ((b : ℂ) - (a : ℂ)) ≠ 0 by exact_mod_cast hba]
    field_simp [hc_ne, hθ_ne, Complex.I_ne_zero]
    rw [hξ_eq]; field_simp [show ((b : ℂ) - (a : ℂ)) ≠ 0 by exact_mod_cast hba]; ring

private lemma renInv_kernel_complex_zero {k : ℕ} {a b : ℝ} (hab : a ≤ b) (η : ℝ)
    (hdisj : b ≤ 0 ∨ (k : ℝ) ≤ a) :
    ∫ s in a..b, ((bsplineKernel k s : ℝ) : ℂ) * Complex.exp (-Complex.I * (η : ℂ) * (s : ℂ)) = 0 := by
  obtain ⟨_, hsup, _⟩ := renInv_bsplineKernel_props k
  rw [intervalIntegral.integral_of_le hab]
  refine MeasureTheory.integral_eq_zero_of_ae ?_
  rcases hdisj with hb0 | hka
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc,
      MeasureTheory.ae_restrict_of_ae (MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (0 : ℝ)))] with s hs hne
    rw [hsup s (Or.inl (lt_of_le_of_ne (hs.2.trans hb0) hne))]; simp
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with s hs
    rw [hsup s (Or.inr (lt_of_le_of_lt hka hs.1))]; simp

private lemma renInv_kernel_complex_int (k : ℕ) (η a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => ((bsplineKernel k s : ℝ) : ℂ) * Complex.exp (-Complex.I * (η : ℂ) * (s : ℂ)))
      MeasureTheory.volume a b := by
  obtain ⟨hbd, _, hmeas⟩ := renInv_bsplineKernel_props k
  have hm : Measurable (fun s : ℝ => ((bsplineKernel k s : ℝ) : ℂ) * Complex.exp (-Complex.I * (η : ℂ) * (s : ℂ))) :=
    (Complex.continuous_ofReal.measurable.comp hmeas).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable
  exact (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => by
      change ‖((bsplineKernel k s : ℝ) : ℂ) * Complex.exp (-Complex.I * (η : ℂ) * (s : ℂ))‖ ≤ 1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbd s).1,
        show -Complex.I * (η : ℂ) * (s : ℂ) = ((-(η * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact (hbd s).2)

private lemma renInv_fourier_bsplineKernel :
    ∀ {k : ℕ}, 1 ≤ k → ∀ η : ℝ,
      ∫ s in (0 : ℝ)..(k : ℝ), ((bsplineKernel k s : ℝ) : ℂ) * Complex.exp (-Complex.I * (η : ℂ) * (s : ℂ)) =
        Complex.exp (-Complex.I * (η : ℂ) * (((k : ℝ) / 2 : ℝ) : ℂ)) * ((sincR (η / 2) : ℝ) : ℂ) ^ k
  | 0, hk, _ => absurd hk (by omega)
  | 1, _, η => by
    rw [Nat.cast_one, intervalIntegral.integral_congr (g := fun s => Complex.exp (-Complex.I * (η : ℂ) * (s : ℂ)))
      fun s hs => by rw [Set.uIcc_of_le (by norm_num)] at hs; simp [bsplineKernel, hs.1, hs.2]]
    simpa using renInv_fourier_box_ab (a := 0) (b := 1) (by norm_num) η
  | k + 2, _, η => by
    have ih := renInv_fourier_bsplineKernel (k := k + 1) (by omega) η
    obtain ⟨hbd, _, hmeas⟩ := renInv_bsplineKernel_props (k + 1)
    let F : ℝ → ℝ → ℂ := fun x t =>
      ((bsplineKernel (k + 1) (x - t) : ℝ) : ℂ) * Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ))
    have hF_meas : Measurable (Function.uncurry F) :=
      (Complex.continuous_ofReal.measurable.comp (hmeas.comp (measurable_fst.sub measurable_snd))).mul
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.comp measurable_fst)
    have hF_int := renInv_prod_int_uncurry (a := 0) (b := ((k + 2 : ℕ) : ℝ)) (c := 0) (d := 1) (M := 1) hF_meas
      fun p => by
        dsimp [Function.uncurry, F]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hbd _).1,
          show -Complex.I * (η : ℂ) * (p.1 : ℂ) = ((-(η * p.1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]; exact (hbd _).2
    calc ∫ x in (0 : ℝ)..((k + 2 : ℕ) : ℝ), ((bsplineKernel (k + 2) x : ℝ) : ℂ) * Complex.exp (-Complex.I * (η : ℂ) * (x : ℂ))
        = ∫ x in Set.Ioc (0 : ℝ) ((k + 2 : ℕ) : ℝ), ∫ t in Set.Ioc (0 : ℝ) 1, F x t := by
          rw [intervalIntegral.integral_of_le (by positivity)]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          change ((∫ t in (0 : ℝ)..1, bsplineKernel (k + 1) (x - t) : ℝ) : ℂ) * _ = _
          have hki : MeasureTheory.IntegrableOn (fun t : ℝ => bsplineKernel (k + 1) (x - t)) (Set.Ioc 0 1) := by
            have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp [Real.volume_Ioc]⟩
            exact (MeasureTheory.integrable_const (1 : ℝ)).mono' (hmeas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
              (Filter.Eventually.of_forall fun t => by
                change |bsplineKernel (k + 1) (x - t)| ≤ 1; rw [abs_of_nonneg (hbd _).1]; exact (hbd _).2)
          rw [intervalIntegral.integral_of_le (by norm_num), ← Complex.ofRealCLM_apply,
            ← ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hki, ← MeasureTheory.integral_mul_const]; rfl
      _ = ∫ t in Set.Ioc (0 : ℝ) 1, ∫ x in Set.Ioc (0 : ℝ) ((k + 2 : ℕ) : ℝ), F x t :=
          MeasureTheory.integral_integral_swap hF_int
      _ = ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..((k + 2 : ℕ) : ℝ), F x t := by
          rw [intervalIntegral.integral_of_le (by norm_num)]
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ =>
            (intervalIntegral.integral_of_le (by positivity)).symm)
      _ = ∫ t in (0 : ℝ)..1, Complex.exp (-Complex.I * (η : ℂ) * (t : ℂ)) *
            (Complex.exp (-Complex.I * (η : ℂ) * ((((k + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) * ((sincR (η / 2) : ℝ) : ℂ) ^ (k + 1)) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by norm_num)] at ht
          have hpull : (fun x : ℝ => F x t) = fun x => Complex.exp (-Complex.I * (η : ℂ) * (t : ℂ)) *
              (((bsplineKernel (k + 1) (x - t) : ℝ) : ℂ) * Complex.exp (-Complex.I * (η : ℂ) * ((x - t : ℝ) : ℂ))) := by
            ext x; dsimp [F]
            rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
            congr 2; push_cast; ring
          rw [hpull, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_right (fun s => ((bsplineKernel (k + 1) s : ℝ) : ℂ) * Complex.exp (-Complex.I * (η : ℂ) * (s : ℂ))) t, zero_sub]
          congr 1
          have h1 := intervalIntegral.integral_add_adjacent_intervals
            (renInv_kernel_complex_int (k + 1) η (-t) 0) (renInv_kernel_complex_int (k + 1) η 0 (((k + 2 : ℕ) : ℝ) - t))
          have h2 := intervalIntegral.integral_add_adjacent_intervals
            (renInv_kernel_complex_int (k + 1) η 0 ((k + 1 : ℕ) : ℝ))
            (renInv_kernel_complex_int (k + 1) η ((k + 1 : ℕ) : ℝ) (((k + 2 : ℕ) : ℝ) - t))
          have hz1 := renInv_kernel_complex_zero (k := k + 1) (by linarith [ht.1] : -t ≤ 0) η (Or.inl le_rfl)
          have hz2 := renInv_kernel_complex_zero (k := k + 1)
            (by push_cast; linarith [ht.2] : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) - t) η (Or.inr le_rfl)
          rw [← h1, ← h2, hz1, hz2, ih]; ring
      _ = Complex.exp (-Complex.I * (η : ℂ) * ((((k + 2 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) * ((sincR (η / 2) : ℝ) : ℂ) ^ (k + 2) := by
          rw [intervalIntegral.integral_mul_const, renInv_fourier_box_ab (a := 0) (b := 1) (by norm_num) η]
          simp only [zero_add, sub_zero, one_mul, mul_one, pow_succ]
          calc Complex.exp (-Complex.I * (η : ℂ) * ((1 / 2 : ℝ) : ℂ)) * ((sincR (η / 2) : ℝ) : ℂ) *
                (Complex.exp (-Complex.I * (η : ℂ) * ((((k + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ)) *
                  (((sincR (η / 2) : ℝ) : ℂ) ^ k * ((sincR (η / 2) : ℝ) : ℂ)))
              = (Complex.exp (-Complex.I * (η : ℂ) * ((1 / 2 : ℝ) : ℂ)) *
                  Complex.exp (-Complex.I * (η : ℂ) * ((((k + 1 : ℕ) : ℝ) / 2 : ℝ) : ℂ))) *
                  (((sincR (η / 2) : ℝ) : ℂ) ^ k * ((sincR (η / 2) : ℝ) : ℂ) * ((sincR (η / 2) : ℝ) : ℂ)) := by ring
            _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring

/-- Exact compact Fourier transform of `trapezoidBSpline k Δ`:
`∫ x in 0..Δ, g_{k, Δ}(x) * exp(-i ξ x) = trapezoidBSplineHat k Δ ξ`. -/
theorem fourier_trapezoidBSpline_eq {k : ℕ} (hk : 1 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) (ξ : ℝ) :
    ∫ x in (0 : ℝ)..Δ, ((trapezoidBSpline k Δ x : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ)) =
      trapezoidBSplineHat k Δ ξ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hbd, _, hmeas⟩ := renInv_bsplineKernel_props k
  let F : ℝ → ℝ → ℂ := fun x t =>
    ((bsplineMollifier k Δ (x - t) : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))
  have hmol_meas : Measurable (fun p : ℝ × ℝ => bsplineMollifier k Δ (p.1 - p.2)) := by
    unfold bsplineMollifier
    exact measurable_const.mul (hmeas.comp (((measurable_const.mul (measurable_fst.sub measurable_snd)).div_const Δ).add measurable_const))
  have hF_meas : Measurable (Function.uncurry F) :=
    (Complex.continuous_ofReal.measurable.comp hmol_meas).mul
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable.comp measurable_fst)
  have hF_int := renInv_prod_int_uncurry (a := 0) (b := Δ) (c := Δ / 4) (d := 3 * Δ / 4) (M := 4 * (k : ℝ) / Δ) hF_meas
    fun p => by
      dsimp [Function.uncurry, F]; unfold bsplineMollifier
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (hbd _).1),
        show -Complex.I * (ξ : ℂ) * (p.1 : ℂ) = ((-(ξ * p.1) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_of_le_one_right (by positivity) (hbd _).2
  set η : ℝ := ξ * Δ / (4 * (k : ℝ))
  calc ∫ x in (0 : ℝ)..Δ, ((trapezoidBSpline k Δ x : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * (x : ℂ))
      = ∫ x in Set.Ioc (0 : ℝ) Δ, ∫ t in Set.Ioc (Δ / 4) (3 * Δ / 4), F x t := by
        rw [intervalIntegral.integral_of_le hΔ.le]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        change ((∫ t in (Δ / 4)..(3 * Δ / 4), bsplineMollifier k Δ (x - t) : ℝ) : ℂ) * _ = _
        have hmi : MeasureTheory.IntegrableOn (fun t : ℝ => bsplineMollifier k Δ (x - t)) (Set.Ioc (Δ / 4) (3 * Δ / 4)) := by
          have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Ioc (Δ / 4) (3 * Δ / 4))) := ⟨by simp [Real.volume_Ioc]⟩
          exact (MeasureTheory.integrable_const (4 * (k : ℝ) / Δ)).mono'
            (by unfold bsplineMollifier; exact (measurable_const.mul (hmeas.comp (((measurable_const.mul (measurable_const.sub measurable_id)).div_const Δ).add measurable_const))).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun t => by
              change |bsplineMollifier k Δ (x - t)| ≤ 4 * (k : ℝ) / Δ; unfold bsplineMollifier
              rw [abs_of_nonneg (mul_nonneg (by positivity) (hbd _).1)]
              exact mul_le_of_le_one_right (by positivity) (hbd _).2)
        rw [intervalIntegral.integral_of_le (by linarith), ← Complex.ofRealCLM_apply,
          ← ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hmi, ← MeasureTheory.integral_mul_const]; rfl
    _ = ∫ t in Set.Ioc (Δ / 4) (3 * Δ / 4), ∫ x in Set.Ioc (0 : ℝ) Δ, F x t :=
        MeasureTheory.integral_integral_swap hF_int
    _ = ∫ t in (Δ / 4)..(3 * Δ / 4), ∫ x in (0 : ℝ)..Δ, F x t := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ =>
          (intervalIntegral.integral_of_le hΔ.le).symm)
    _ = ∫ t in (Δ / 4)..(3 * Δ / 4),
          Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) * (((sincR (ξ * Δ / (8 * (k : ℝ)))) ^ k : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith)] at ht
        set c : ℝ := 4 * (k : ℝ) / Δ; have hc_pos : 0 < c := by positivity
        set d : ℝ := -c * t + (k : ℝ) / 2
        have hrew : (fun x : ℝ => F x t) = fun x =>
            (((c : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * ((t - Δ / 8 : ℝ) : ℂ))) *
              (((bsplineKernel k (c * x + d) : ℝ) : ℂ) * Complex.exp (-Complex.I * (η : ℂ) * ((c * x + d : ℝ) : ℂ))) := by
          ext x; dsimp [F]; unfold bsplineMollifier
          have harg : c * x + d = 4 * (k : ℝ) * (x - t) / Δ + (k : ℝ) / 2 := by dsimp [c, d]; field_simp [hΔ.ne']; ring
          rw [← harg, Complex.ofReal_mul]; simp only [mul_assoc]; congr 1
          rw [mul_left_comm (Complex.exp _), ← Complex.exp_add]
          congr 2; dsimp [η, c, d]; push_cast
          have hk_c : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
          have hΔ_c : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
          field_simp [hΔ_c, hk_c]; ring
        rw [hrew, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_add (fun s => ((bsplineKernel k s : ℝ) : ℂ) * Complex.exp (-Complex.I * (η : ℂ) * (s : ℂ))) hc_pos.ne' d]
        have ha : c * 0 + d ≤ 0 := by
          dsimp [c, d]; linarith [show (k : ℝ) / 2 ≤ 4 * (k : ℝ) * t / Δ by rw [div_le_div_iff₀ (by norm_num) hΔ]; nlinarith [ht.1],
            show -(4 * (k : ℝ) / Δ) * t = -(4 * (k : ℝ) * t / Δ) by ring]
        have hb : (k : ℝ) ≤ c * Δ + d := by
          dsimp [c, d]; linarith [show 4 * (k : ℝ) * t / Δ ≤ 3 * (k : ℝ) by rw [div_le_iff₀ hΔ]; nlinarith [ht.2],
            show 4 * (k : ℝ) / Δ * Δ = 4 * (k : ℝ) by field_simp [hΔ.ne'],
            show -(4 * (k : ℝ) / Δ) * t = -(4 * (k : ℝ) * t / Δ) by ring]
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (renInv_kernel_complex_int k η (c * 0 + d) 0) (renInv_kernel_complex_int k η 0 (c * Δ + d))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (renInv_kernel_complex_int k η 0 (k : ℝ)) (renInv_kernel_complex_int k η (k : ℝ) (c * Δ + d))
        have hz1 := renInv_kernel_complex_zero (k := k) ha η (Or.inl le_rfl)
        have hz2 := renInv_kernel_complex_zero (k := k) hb η (Or.inr le_rfl)
        have hcov : ∫ s in (c * 0 + d)..(c * Δ + d), ((bsplineKernel k s : ℝ) : ℂ) * Complex.exp (-Complex.I * (η : ℂ) * (s : ℂ)) =
            Complex.exp (-Complex.I * (η : ℂ) * (((k : ℝ) / 2 : ℝ) : ℂ)) * ((sincR (η / 2) : ℝ) : ℂ) ^ k := by
          rw [← h1, ← h2, hz1, hz2, renInv_fourier_bsplineKernel hk η]; ring
        rw [hcov, Complex.real_smul, show ((c : ℝ) : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * ((t - Δ / 8 : ℝ) : ℂ)) *
            (((c⁻¹ : ℝ) : ℂ) * (Complex.exp (-Complex.I * (η : ℂ) * (((k : ℝ) / 2 : ℝ) : ℂ)) * ((sincR (η / 2) : ℝ) : ℂ) ^ k)) =
            ((((c * c⁻¹ : ℝ) : ℂ)) * (Complex.exp (-Complex.I * (ξ : ℂ) * ((t - Δ / 8 : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (η : ℂ) * (((k : ℝ) / 2 : ℝ) : ℂ)))) * ((sincR (η / 2) : ℝ) : ℂ) ^ k by push_cast; ring,
          mul_inv_cancel₀ hc_pos.ne', Complex.ofReal_one, one_mul, ← Complex.exp_add]
        have hexp_eq : -Complex.I * (ξ : ℂ) * ((t - Δ / 8 : ℝ) : ℂ) + -Complex.I * (η : ℂ) * (((k : ℝ) / 2 : ℝ) : ℂ) =
            -Complex.I * (ξ : ℂ) * (t : ℂ) := by
          dsimp [η]; push_cast
          have hk_c : (k : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
          field_simp [hk_c]; ring
        have hsinc_eq : η / 2 = ξ * Δ / (8 * (k : ℝ)) := by dsimp [η]; ring
        rw [hexp_eq, hsinc_eq, Complex.ofReal_pow]
    _ = trapezoidBSplineHat k Δ ξ := by
        rw [intervalIntegral.integral_mul_const, renInv_fourier_box_ab (a := Δ / 4) (b := 3 * Δ / 4) (by linarith) ξ]
        unfold trapezoidBSplineHat
        rw [show (Δ / 4 + 3 * Δ / 4) / 2 = Δ / 2 by ring, show 3 * Δ / 4 - Δ / 4 = Δ / 2 by ring,
          show ξ * (Δ / 2) / 2 = ξ * Δ / 4 by ring]
        push_cast; ring

/-! ## 2. Symmetry, Fejer Kernel, `L¹` Integrability & Full-Line Fourier Inversion -/

/-- Real Fejer kernel `K_R(u) = (R / (2π)) * sinc(R u / 2)^2` on `ℝ`. -/
def fejerKernel (R u : ℝ) : ℝ := (R / (2 * Real.pi)) * (sincR (R * u / 2)) ^ 2

lemma sincR_neg (t : ℝ) : sincR (-t) = sincR t := by
  unfold sincR; by_cases ht : t = 0
  · simp [ht]
  · rw [ite_eq_right (neg_ne_zero.mpr ht), ite_eq_right ht, Real.sin_neg, neg_div_neg_eq]

lemma fejerKernel_neg (R u : ℝ) : fejerKernel R (-u) = fejerKernel R u := by
  unfold fejerKernel; rw [show R * -u / 2 = -(R * u / 2) by ring, sincR_neg]

lemma norm_trapezoidBSplineHat_neg (k : ℕ) (Δ ξ : ℝ) :
    ‖trapezoidBSplineHat k Δ (-ξ)‖ = ‖trapezoidBSplineHat k Δ ξ‖ := by
  unfold trapezoidBSplineHat
  rw [norm_mul, norm_mul,
    show -Complex.I * ((-ξ : ℝ) : ℂ) * ((Δ / 2 : ℝ) : ℂ) = ((ξ * (Δ / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show -Complex.I * (ξ : ℂ) * ((Δ / 2 : ℝ) : ℂ) = ((-(ξ * (Δ / 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul, one_mul, Complex.norm_real, Complex.norm_real,
    show -ξ * Δ / 4 = -(ξ * Δ / 4) by ring, show -ξ * Δ / (8 * (k : ℝ)) = -(ξ * Δ / (8 * (k : ℝ))) by ring,
    sincR_neg, sincR_neg]

lemma continuous_sincR : Continuous sincR := by
  have hrep : sincR = fun x : ℝ => (∫ t in (-1 : ℝ)..1, Complex.exp (-Complex.I * (x : ℂ) * (t : ℂ))).re / 2 := by
    ext x
    have hb := renInv_fourier_box_ab (a := -1) (b := 1) (by norm_num) x
    rw [show (-1 + 1 : ℝ) / 2 = 0 by norm_num, show (1 - (-1) : ℝ) = 2 by norm_num,
      show x * 2 / 2 = x by ring] at hb
    rw [hb]; simp
  rw [hrep]
  have hc : Continuous (fun p : ℝ × ℝ => Complex.exp (-Complex.I * (p.1 : ℂ) * (p.2 : ℂ))) :=
    Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
      (Complex.continuous_ofReal.comp continuous_snd))
  exact (Complex.continuous_re.comp (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc (-1) 1)).div_const 2

lemma continuous_fejerKernel (R : ℝ) : Continuous (fejerKernel R) :=
  continuous_const.mul ((continuous_sincR.comp ((continuous_const.mul continuous_id).div_const 2)).pow 2)

lemma continuous_trapezoidBSplineHat (k : ℕ) (Δ : ℝ) : Continuous (trapezoidBSplineHat k Δ) := by
  unfold trapezoidBSplineHat
  exact (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul
    (Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_sincR.comp ((continuous_id.mul continuous_const).div_const 4))).mul
        ((continuous_sincR.comp ((continuous_id.mul continuous_const).div_const (8 * (k : ℝ)))).pow k)))

lemma norm_trapezoidBSplineHat_le_half_delta {k : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (ξ : ℝ) :
    ‖trapezoidBSplineHat k Δ ξ‖ ≤ Δ / 2 := by
  unfold trapezoidBSplineHat
  rw [norm_mul, show -Complex.I * (ξ : ℂ) * ((Δ / 2 : ℝ) : ℂ) = ((-(ξ * (Δ / 2)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (by positivity), abs_pow]
  calc (Δ / 2) * |sincR (ξ * Δ / 4)| * |sincR (ξ * Δ / (8 * (k : ℝ)))| ^ k
      ≤ (Δ / 2) * 1 * 1 ^ k := mul_le_mul (mul_le_mul_of_nonneg_left (abs_sincR_le_one _) (by positivity))
          (pow_le_pow_left₀ (abs_nonneg _) (abs_sincR_le_one _) k) (by positivity) (by positivity)
    _ = Δ / 2 := by simp

lemma fejerKernel_bounds {R : ℝ} (hR : 0 < R) (u : ℝ) :
    0 ≤ fejerKernel R u ∧ fejerKernel R u ≤ R / (2 * Real.pi) ∧
      (u ≠ 0 → fejerKernel R u ≤ 2 / (Real.pi * R * u ^ 2)) := by
  have hpi := Real.pi_pos
  refine ⟨by unfold fejerKernel; positivity,
    by unfold fejerKernel; exact mul_le_of_le_one_right (by positivity)
        (by nlinarith [abs_sincR_le_one (R * u / 2), sq_abs (sincR (R * u / 2)), abs_nonneg (sincR (R * u / 2))]),
    fun hu => ?_⟩
  have hne : R * u / 2 ≠ 0 := div_ne_zero (mul_ne_zero hR.ne' hu) (by norm_num)
  have hs := abs_sincR_le_inv_abs hne
  have hsq : (sincR (R * u / 2)) ^ 2 ≤ (1 / |R * u / 2|) ^ 2 := by
    rw [← sq_abs (sincR _)]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  unfold fejerKernel
  calc (R / (2 * Real.pi)) * (sincR (R * u / 2)) ^ 2
      ≤ (R / (2 * Real.pi)) * (1 / |R * u / 2|) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = 2 / (Real.pi * R * u ^ 2) := by
        rw [div_pow, one_pow, sq_abs, div_pow, mul_pow]; field_simp [hpi.ne', hR.ne', pow_ne_zero 2 hu]

lemma integrable_trapezoidBSplineHat {k : ℕ} (hk : 2 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) :
    MeasureTheory.Integrable (trapezoidBSplineHat k Δ) := by
  have hk1 : 1 ≤ k := by omega
  let dom : ℝ → ℝ := fun ξ => (Δ + 4 * (8 * (k : ℝ) / Δ) ^ k) * (1 + ξ ^ 2)⁻¹
  have hdom_int : MeasureTheory.Integrable dom := integrable_inv_one_add_sq.const_mul _
  refine hdom_int.mono' (continuous_trapezoidBSplineHat k Δ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp [dom]
  by_cases h1 : |ξ| ≤ 1
  · have hpos : 0 < 1 + ξ ^ 2 := by positivity
    have hinv : (1 / 2 : ℝ) ≤ (1 + ξ ^ 2)⁻¹ := by
      have hsq1 : ξ ^ 2 ≤ 1 := by nlinarith [sq_abs ξ, abs_nonneg ξ]
      rw [one_div]; exact inv_anti₀ hpos (by linarith)
    calc ‖trapezoidBSplineHat k Δ ξ‖ ≤ Δ / 2 := norm_trapezoidBSplineHat_le_half_delta hΔ ξ
      _ ≤ (Δ + 4 * (8 * (k : ℝ) / Δ) ^ k) * (1 / 2) := by
          have : 0 ≤ (8 * (k : ℝ) / Δ) ^ k := by positivity
          linarith
      _ ≤ (Δ + 4 * (8 * (k : ℝ) / Δ) ^ k) * (1 + ξ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
  · have hgt : 1 < |ξ| := lt_of_not_ge h1
    have hξ_pos : 0 < |ξ| := lt_trans zero_lt_one hgt
    have hbd := norm_trapezoidBSplineHat_le hk1 hΔ (abs_pos.mp hξ_pos)
    have hpow : (8 * (k : ℝ) / (|ξ| * Δ)) ^ k ≤ (8 * (k : ℝ) / Δ) ^ k * |ξ|⁻¹ := by
      rw [show 8 * (k : ℝ) / (|ξ| * Δ) = (8 * (k : ℝ) / Δ) * |ξ|⁻¹ by field_simp [hξ_pos.ne', hΔ.ne'], mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (|ξ|⁻¹) ^ k ≤ (|ξ|⁻¹) ^ 1 := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hgt.le) hk1
        _ = |ξ|⁻¹ := pow_one _
    have hinv2 : |ξ|⁻¹ ^ 2 ≤ 2 * (1 + ξ ^ 2)⁻¹ := by
      have hξ2 : 0 < ξ ^ 2 := by rw [← sq_abs]; positivity
      rw [inv_pow, sq_abs, show (2 : ℝ) * (1 + ξ ^ 2)⁻¹ = 2 / (1 + ξ ^ 2) by ring,
        inv_eq_one_div, div_le_div_iff₀ hξ2 (by positivity)]
      nlinarith [sq_abs ξ]
    calc ‖trapezoidBSplineHat k Δ ξ‖
        ≤ (2 / |ξ|) * (8 * (k : ℝ) / (|ξ| * Δ)) ^ k :=
          hbd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (min_le_right _ _) k) (by positivity))
      _ ≤ (2 / |ξ|) * ((8 * (k : ℝ) / Δ) ^ k * |ξ|⁻¹) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (2 * (8 * (k : ℝ) / Δ) ^ k) * (|ξ|⁻¹ ^ 2) := by ring
      _ ≤ (2 * (8 * (k : ℝ) / Δ) ^ k) * (2 * (1 + ξ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv2 (by positivity)
      _ = (4 * (8 * (k : ℝ) / Δ) ^ k) * (1 + ξ ^ 2)⁻¹ := by ring
      _ ≤ (Δ + 4 * (8 * (k : ℝ) / Δ) ^ k) * (1 + ξ ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Exact full-line Fourier inversion for `trapezoidBSpline k Δ` (`k ≥ 2`, `Δ > 0`),
derived directly from Mathlib's `Continuous.fourierInv_fourier_eq`. -/
theorem trapezoidBSpline_fourier_inversion_full {k : ℕ} (hk : 2 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) :
    (1 / (2 * Real.pi : ℂ)) * ∫ ξ : ℝ,
        trapezoidBSplineHat k Δ ξ * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ)) =
      ((trapezoidBSpline k Δ y : ℝ) : ℂ) := by
  have hk1 : 1 ≤ k := by omega
  have hpi := Real.pi_pos
  let f : ℝ → ℂ := fun x => ((trapezoidBSpline k Δ x : ℝ) : ℂ)
  have hf_cont : Continuous f := Complex.continuous_ofReal.comp (continuous_trapezoidBSpline hk1 hΔ)
  have hf_int : MeasureTheory.Integrable f :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (show Function.support f ⊆ Set.Icc 0 Δ from fun x hx => by
        by_contra hnot; rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
        exact hx (by
          dsimp [f]; rw [trapezoidBSpline_eq_zero_of_outside hk1 hΔ
            (hnot.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith)))]
          rfl)))
  have h𝓕_eq : ∀ w : ℝ, 𝓕 f w = trapezoidBSplineHat k Δ (2 * Real.pi * w) := fun w => by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hzero : ∫ x : ℝ, Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) • f x =
        ∫ x in (0 : ℝ)..Δ, Complex.exp (↑(-2 * Real.pi * x * w) * Complex.I) • f x := by
      rw [intervalIntegral.integral_of_le hΔ.le]
      exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        have hsup : trapezoidBSpline k Δ x = 0 := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
          exact trapezoidBSpline_eq_zero_of_outside hk1 hΔ
            (hx.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith)))
        simp [f, hsup]).symm
    rw [hzero, ← fourier_trapezoidBSpline_eq hk1 hΔ (2 * Real.pi * w)]
    exact intervalIntegral.integral_congr fun x _ => by
      dsimp [f]; rw [mul_comm]; congr 2; push_cast; ring
  have h𝓕_int : MeasureTheory.Integrable (𝓕 f) := by
    rw [show 𝓕 f = fun w => trapezoidBSplineHat k Δ (2 * Real.pi * w) from funext h𝓕_eq]
    exact (integrable_trapezoidBSplineHat hk hΔ).comp_mul_left' (by positivity)
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int h𝓕_int) y
  rw [Real.fourierInv_eq'] at hinv
  have hsub := MeasureTheory.Measure.integral_comp_mul_left
    (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))) (2 * Real.pi)
  rw [abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹), Complex.real_smul] at hsub
  calc (1 / (2 * Real.pi : ℂ)) * ∫ ξ : ℝ, trapezoidBSplineHat k Δ ξ * Complex.exp (Complex.I * (ξ : ℂ) * (y : ℂ))
      = ∫ w : ℝ, trapezoidBSplineHat k Δ (2 * Real.pi * w) * Complex.exp (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (y : ℂ)) := by
          rw [hsub]; push_cast; ring
    _ = ∫ w : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ w y) * Complex.I) • 𝓕 f w :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => by
            dsimp only; rw [h𝓕_eq w, smul_eq_mul, mul_comm, RCLike.inner_apply]; congr 2; simp only [conj_trivial]; push_cast; ring)
    _ = f y := hinv

end

end PostTaoBridge.OddCBSplineFourierFejerBase

/- APAF Bioinformatics | OddCBSplineFourierFejerBase.lean | Approved | 2026-12-30 -/
