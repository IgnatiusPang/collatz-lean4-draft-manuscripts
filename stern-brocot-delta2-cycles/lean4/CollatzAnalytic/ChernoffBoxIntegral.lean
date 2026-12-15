/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ChernoffDiscretePMF
import CollatzAnalytic.ChernoffExpTail
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# `CollatzAnalytic.ChernoffBoxIntegral`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology
noncomputable section
open Classical

theorem norm_boxIntegralC_le :
    ∀ (d : ℕ) {f : (Fin d → ℝ) → ℂ}, Continuous f →
      ‖boxIntegralC d f‖ ≤ boxIntegralReal d (fun t => ‖f t‖)
  | 0, f, _ => le_rfl
  | d + 1, f, hf => by
    dsimp [boxIntegralC, boxIntegralReal]
    have hbd : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
        ‖boxIntegralC d (fun v => f (Fin.cons t v))‖ ≤
          boxIntegralReal d (fun v => ‖f (Fin.cons t v)‖) := fun t _ =>
      norm_boxIntegralC_le d (hf.comp (continuous_finCons continuous_const continuous_id))
    have hcont : Continuous (fun t => boxIntegralReal d (fun v => ‖f (Fin.cons t v)‖)) :=
      boxIntegralReal_continuous_param (X := ℝ) d (hf.norm.comp (continuous_finCons continuous_fst continuous_snd))
    exact intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
      (ae_of_all _ fun t ht => hbd t (by
        have hIoc : t ∈ Set.Ioc (-Real.pi) Real.pi := by
          simpa [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] using ht
        exact ⟨hIoc.1.le, hIoc.2⟩))
      (hcont.intervalIntegrable _ _)

theorem boxIntegralReal_const_mul :
    ∀ (d : ℕ) (c : ℝ) (f : (Fin d → ℝ) → ℝ),
      boxIntegralReal d (fun t => c * f t) = c * boxIntegralReal d f
  | 0, _, _ => rfl
  | d + 1, c, f => by
    dsimp [boxIntegralReal]
    have hinner : (fun t => boxIntegralReal d (fun v => c * f (Fin.cons t v))) =
        fun t => c * boxIntegralReal d (fun v => f (Fin.cons t v)) := by
      ext t; exact boxIntegralReal_const_mul d c _
    rw [hinner, intervalIntegral.integral_const_mul]

theorem boxIntegralC_const_mul :
    ∀ (d : ℕ) (c : ℂ) (f : (Fin d → ℝ) → ℂ),
      boxIntegralC d (fun t => c * f t) = c * boxIntegralC d f
  | 0, _, _ => rfl
  | d + 1, c, f => by
    dsimp [boxIntegralC]
    have hinner : (fun t => boxIntegralC d (fun v => c * f (Fin.cons t v))) =
        fun t => c * boxIntegralC d (fun v => f (Fin.cons t v)) := by
      ext t; exact boxIntegralC_const_mul d c _
    rw [hinner, intervalIntegral.integral_const_mul]

theorem boxIntegralReal_prod :
    ∀ (d : ℕ) (g : Fin d → ℝ → ℝ), (∀ i, Continuous (g i)) →
      boxIntegralReal d (fun t => ∏ i : Fin d, g i (t i)) =
        ∏ i : Fin d, ∫ s in (-Real.pi)..Real.pi, g i s
  | 0, _, _ => by simp [boxIntegralReal]
  | d + 1, g, hg => by
    dsimp [boxIntegralReal]
    have hinner : (fun t : ℝ => boxIntegralReal d (fun v => ∏ i : Fin (d + 1), g i ((Fin.cons t v : Fin (d + 1) → ℝ) i))) =
        fun t : ℝ => g 0 t * boxIntegralReal d (fun v => ∏ j : Fin d, g j.succ (v j)) := by
      ext t
      have hfn : (fun v : Fin d → ℝ => ∏ i : Fin (d + 1), g i ((Fin.cons t v : Fin (d + 1) → ℝ) i)) =
          fun v => g 0 t * ∏ j : Fin d, g j.succ (v j) := by
        ext v; rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hfn, boxIntegralReal_const_mul]
    rw [hinner, intervalIntegral.integral_mul_const,
      boxIntegralReal_prod d (fun j => g j.succ) (fun j => hg j.succ),
      ← Fin.prod_univ_succ (fun i => ∫ s in (-Real.pi)..Real.pi, g i s)]

theorem boxIntegralC_prod :
    ∀ (d : ℕ) (g : Fin d → ℝ → ℂ), (∀ i, Continuous (g i)) →
      boxIntegralC d (fun t => ∏ i : Fin d, g i (t i)) =
        ∏ i : Fin d, ∫ s in (-Real.pi)..Real.pi, g i s
  | 0, _, _ => by simp [boxIntegralC]
  | d + 1, g, hg => by
    dsimp [boxIntegralC]
    have hinner : (fun t : ℝ => boxIntegralC d (fun v => ∏ i : Fin (d + 1), g i ((Fin.cons t v : Fin (d + 1) → ℝ) i))) =
        fun t : ℝ => g 0 t * boxIntegralC d (fun v => ∏ j : Fin d, g j.succ (v j)) := by
      ext t
      have hfn : (fun v : Fin d → ℝ => ∏ i : Fin (d + 1), g i ((Fin.cons t v : Fin (d + 1) → ℝ) i)) =
          fun v => g 0 t * ∏ j : Fin d, g j.succ (v j) := by
        ext v; rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hfn, boxIntegralC_const_mul]
    rw [hinner, intervalIntegral.integral_mul_const,
      boxIntegralC_prod d (fun j => g j.succ) (fun j => hg j.succ),
      ← Fin.prod_univ_succ (fun i => ∫ s in (-Real.pi)..Real.pi, g i s)]

/-- 1D Fourier orthogonality `∫_{-π}^{π} exp(i k t) dt = 2π` if `k = 0` else `0`. -/
theorem fourier_orthog_1d (k : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (k : ℝ) * t) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp [intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  · let c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c) (Complex.exp (c * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp.div_const c
      simpa [mul_div_cancel_right₀ (Complex.exp (c * (t : ℂ))) hc] using h2
    have hcont : Continuous fun t : ℝ => Complex.exp (c * (t : ℂ)) :=
      (continuous_const.mul Complex.continuous_ofReal).cexp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
    have hcast : (fun s : ℝ => Complex.exp (Complex.I * (k : ℝ) * s)) =
        fun s : ℝ => Complex.exp (c * (s : ℂ)) := by
      ext s; rfl
    rw [hcast, hftc]
    have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨k, ?_⟩
      dsimp [c]; push_cast; ring
    rw [hper, sub_self]

theorem boxIntegralC_fourier_orthog (d : ℕ) (v : Fin d → ℤ) :
    boxIntegralC d (fun t => Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))) =
      if v = 0 then ((2 * Real.pi) ^ d : ℂ) else 0 := by
  have hprod : (fun t : Fin d → ℝ => Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))) =
      fun t => ∏ i : Fin d, Complex.exp (Complex.I * (v i : ℝ) * t i) := by
    ext t
    unfold vecDot
    push_cast
    rw [Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ => by congr 1; ring
  have hcont_i : ∀ i : Fin d, Continuous fun s : ℝ => Complex.exp (Complex.I * (v i : ℝ) * s) := fun i =>
    ((continuous_const.mul continuous_const).mul Complex.continuous_ofReal).cexp
  rw [hprod, boxIntegralC_prod d _ hcont_i]
  simp_rw [fourier_orthog_1d]
  split_ifs with hv
  · subst hv; simp [Finset.prod_const]
  · have hex : ∃ i : Fin d, v i ≠ 0 := by
      by_contra h; apply hv; ext i; exact not_not.mp fun hi => h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem boxIntegralC_tsum {α : Type*} [Countable α] :
    ∀ (d : ℕ) {F : α → (Fin d → ℝ) → ℂ} {bound : α → ℝ},
      (∀ a, Continuous (F a)) →
      (∀ a, ∀ t ∈ boxSet d, ‖F a t‖ ≤ bound a) →
      Summable bound →
      boxIntegralC d (fun t => ∑' a, F a t) = ∑' a, boxIntegralC d (F a)
  | 0, F, _, _, _, _ => by simp [boxIntegralC]
  | d + 1, F, bound, hF_cont, hF_bd, hbound_sum => by
    dsimp [boxIntegralC]
    let G : α → ℝ → ℂ := fun a t => boxIntegralC d (fun v => F a (Fin.cons t v))
    have hG_cont : ∀ a, Continuous (G a) := fun a =>
      boxIntegralC_continuous_param (X := ℝ) d ((hF_cont a).comp (continuous_finCons continuous_fst continuous_snd))
    have hG_bd : ∀ a, ∀ t ∈ Set.Icc (-Real.pi) Real.pi, ‖G a t‖ ≤ (2 * Real.pi) ^ d * bound a := by
      intro a t ht
      have h1 := norm_boxIntegralC_le d
        ((hF_cont a).comp (continuous_finCons (continuous_const : Continuous fun _ : Fin d → ℝ => t) continuous_id))
      have h2 := boxIntegralReal_mono d
        ((hF_cont a).norm.comp (continuous_finCons (continuous_const : Continuous fun _ : Fin d → ℝ => t) continuous_id))
        continuous_const
        fun v hv => hF_bd a (Fin.cons t v) (boxSet_cons ht hv)
      rw [boxIntegralReal_const] at h2
      exact le_trans h1 h2
    have ih_pt : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
        boxIntegralC d (fun v => ∑' a, F a (Fin.cons t v)) = ∑' a, G a t := by
      intro t ht
      exact boxIntegralC_tsum d
        (fun a => (hF_cont a).comp (continuous_finCons (continuous_const : Continuous fun _ : Fin d → ℝ => t) continuous_id))
        (fun a v hv => hF_bd a (Fin.cons t v) (boxSet_cons ht hv))
        hbound_sum
    have htsum_pt : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
        HasSum (fun a => G a t) (boxIntegralC d (fun v => ∑' a, F a (Fin.cons t v))) := by
      intro t ht
      rw [ih_pt t ht]
      exact (Summable.of_norm_bounded (hbound_sum.mul_left ((2 * Real.pi) ^ d)) (fun a => hG_bd a t ht)).hasSum
    have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := volume) (a := -Real.pi) (b := Real.pi)
      (F := G) (f := fun t => boxIntegralC d (fun v => ∑' a, F a (Fin.cons t v)))
      (fun a _ => (2 * Real.pi) ^ d * bound a)
      (fun a => (hG_cont a).aestronglyMeasurable)
      (fun a => ae_of_all _ fun t ht => hG_bd a t (by
        have hIoc : t ∈ Set.Ioc (-Real.pi) Real.pi := by
          simpa [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] using ht
        exact ⟨hIoc.1.le, hIoc.2⟩))
      (ae_of_all _ fun _ _ => hbound_sum.mul_left _)
      intervalIntegrable_const
      (ae_of_all _ fun t ht => htsum_pt t (by
        have hIoc : t ∈ Set.Ioc (-Real.pi) Real.pi := by
          simpa [Set.uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] using ht
        exact ⟨hIoc.1.le, hIoc.2⟩))
    exact hdom.tsum_eq.symm

/-- Tilted Fourier transform `E[exp(λ · v + i t · v)]`. -/
def tiltedChar {d : ℕ} (p : (Fin d → ℤ) → ℝ) (lam t : Fin d → ℝ) : ℂ :=
  ∑' v : Fin d → ℤ,
    ((p v * Real.exp (vecDot lam (fun i => (v i : ℝ)))) : ℂ) *
      Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))

theorem vecDot_continuous_left {d : ℕ} (y : Fin d → ℝ) :
    Continuous (fun t : Fin d → ℝ => vecDot t y) := by
  unfold vecDot
  exact continuous_finSum Finset.univ fun i _ => (continuous_apply i).mul continuous_const

theorem norm_exp_I_mul_real (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem tiltedChar_continuous_t {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀)
    {lam : Fin d → ℝ} (hlam : vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ))) :
    Continuous fun t : Fin d → ℝ => tiltedChar p lam t := by
  refine continuous_tsum (fun v => continuous_const.mul
    ((Complex.continuous_ofReal.comp (vecDot_continuous_left _)).const_mul Complex.I |>.cexp))
    (tilted_term_summable hp htail hlam) fun v t => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_exp_I_mul_real, mul_one,
    Real.norm_of_nonneg (hp.nonneg v), Real.norm_of_nonneg (Real.exp_pos _ |>.le)]

private theorem tiltedChar_pow_step {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀)
    {lam : Fin d → ℝ} (hlam : vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ))) (t : Fin d → ℝ)
    (n : ℕ)
    (ih : (tiltedChar p lam t) ^ n =
      ∑' L : Fin d → ℤ,
        ((pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℂ) *
          Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ))))) :
    (tiltedChar p lam t) ^ (n + 1) =
      ∑' L : Fin d → ℤ,
        ((pmfConv p (n + 1) L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℂ) *
          Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) := by
  have hsum_real := pmfConv_tilted_summable_and_tsum hp.nonneg lam
    (tilted_term_summable hp htail hlam) n
  let a : (Fin d → ℤ) → ℂ := fun u =>
    ((p u * Real.exp (vecDot lam (fun i => (u i : ℝ)))) : ℂ) *
      Complex.exp (Complex.I * ↑(vecDot t (fun i => (u i : ℝ))))
  let b : (Fin d → ℤ) → ℂ := fun w =>
    ((pmfConv p n w * Real.exp (vecDot lam (fun i => (w i : ℝ)))) : ℂ) *
      Complex.exp (Complex.I * ↑(vecDot t (fun i => (w i : ℝ))))
  have ha_norm : ∀ u, ‖a u‖ = p u * Real.exp (vecDot lam (fun i => (u i : ℝ))) := fun u => by
    dsimp [a]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_exp_I_mul_real, mul_one,
      Real.norm_of_nonneg (hp.nonneg u), Real.norm_of_nonneg (Real.exp_pos _ |>.le)]
  have hb_norm : ∀ w, ‖b w‖ = pmfConv p n w * Real.exp (vecDot lam (fun i => (w i : ℝ))) := fun w => by
    dsimp [b]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_exp_I_mul_real, mul_one,
      Real.norm_of_nonneg (pmfConv_nonneg hp.nonneg n w), Real.norm_of_nonneg (Real.exp_pos _ |>.le)]
  have ha_norm_sum : Summable fun u => ‖a u‖ := by
    simp_rw [ha_norm]; exact tilted_term_summable hp htail hlam
  have hb_norm_sum : Summable fun w => ‖b w‖ := by
    simp_rw [hb_norm]; exact hsum_real.1
  have ha_sum : Summable a := Summable.of_norm_bounded ha_norm_sum fun _ => le_rfl
  have hb_sum : Summable b := Summable.of_norm_bounded hb_norm_sum fun _ => le_rfl
  have hL_hasSum := summable_conv_hasSum_C a b ha_norm_sum hb_norm_sum ha_sum hb_sum
  have hL_eq : ∀ L : Fin d → ℤ,
      ((pmfConv p (n + 1) L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℂ) *
        Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) = ∑' u, a u * b (L - u) := by
    intro L
    change (((∑' u, p u * pmfConv p n (L - u)) * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℂ) *
        Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) = _
    have hfib : Summable fun u => p u * pmfConv p n (L - u) :=
      Summable.of_nonneg_of_le (fun u => mul_nonneg (hp.nonneg u) (pmfConv_nonneg hp.nonneg n (L - u)))
        (fun u => mul_le_of_le_one_right (hp.nonneg u) (pmfConv_le_one hp n (L - u))) hp.summable
    have hc_sum : Summable fun u : Fin d → ℤ => Complex.ofRealCLM (p u * pmfConv p n (L - u)) :=
      Complex.ofRealCLM.summable hfib
    rw [Complex.ofReal_tsum]
    change (∑' u, Complex.ofRealCLM (p u * pmfConv p n (L - u))) *
        (Real.exp (vecDot lam (fun i => (L i : ℝ))) : ℂ) *
        Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) = _
    rw [← hc_sum.tsum_mul_right, ← (hc_sum.mul_right _).tsum_mul_right]
    refine tsum_congr fun u => ?_
    have hc_u : Complex.ofRealCLM (p u * pmfConv p n (L - u)) =
        (p u : ℂ) * (pmfConv p n (L - u) : ℂ) := by simp
    rw [hc_u]
    have hdot_lam : vecDot lam (fun i => (L i : ℝ)) =
        vecDot lam (fun i => (u i : ℝ)) + vecDot lam (fun i => ((L - u) i : ℝ)) := by
      unfold vecDot; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub]; ring
    have hdot_t : vecDot t (fun i => (L i : ℝ)) =
        vecDot t (fun i => (u i : ℝ)) + vecDot t (fun i => ((L - u) i : ℝ)) := by
      unfold vecDot; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub]; ring
    dsimp [a, b]
    rw [hdot_lam, Real.exp_add, hdot_t]
    push_cast
    rw [mul_add, Complex.exp_add]
    simp only [Pi.sub_apply, Int.cast_sub]
    ring
  have hpow_split : (tiltedChar p lam t) ^ (n + 1) = (tiltedChar p lam t) * (tiltedChar p lam t) ^ n :=
    pow_succ' _ _
  rw [hpow_split, ih]
  change (∑' u, a u) * (∑' w, b w) = _
  rw [← hL_hasSum.tsum_eq]
  exact tsum_congr fun L => (hL_eq L).symm

theorem tiltedChar_pow_eq {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀)
    {lam : Fin d → ℝ} (hlam : vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ))) (t : Fin d → ℝ) :
    ∀ n : ℕ, (tiltedChar p lam t) ^ n =
      ∑' L : Fin d → ℤ,
        ((pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℂ) *
          Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ))))
  | 0 => by
    have h0 : (fun L : Fin d → ℤ =>
        ((pmfConv p 0 L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℂ) *
          Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ))))) =
        fun L => if L = 0 then (1 : ℂ) else 0 := by
      ext L
      rcases eq_or_ne L 0 with rfl | hL
      · simp [pmfConv, vecDot]
      · simp [pmfConv, hL]
    rw [pow_zero, h0, tsum_ite_eq]
  | n + 1 => tiltedChar_pow_step hp htail hlam t n (tiltedChar_pow_eq hp htail hlam t n)

theorem tilted_fourier_inversion_bound {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀)
    {lam : Fin d → ℝ} (hlam : vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ)))
    (n : ℕ) (L : Fin d → ℤ) :
    pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ))) ≤
      (2 * Real.pi) ^ (-(d : ℝ)) * boxIntegralReal d (fun t => ‖tiltedChar p lam t‖ ^ n) := by
  have hsum_real := (pmfConv_tilted_summable_and_tsum hp.nonneg lam
    (tilted_term_summable hp htail hlam) n).1
  let F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun M t =>
    ((pmfConv p n M * Real.exp (vecDot lam (fun i => (M i : ℝ)))) : ℂ) *
      Complex.exp (Complex.I * ↑(vecDot t (fun i => ((M - L) i : ℝ))))
  have hF_cont : ∀ M, Continuous (F M) := fun M =>
    continuous_const.mul ((Complex.continuous_ofReal.comp (vecDot_continuous_left _)).const_mul Complex.I |>.cexp)
  have hF_bd : ∀ M t, t ∈ boxSet d →
      ‖F M t‖ ≤ pmfConv p n M * Real.exp (vecDot lam (fun i => (M i : ℝ))) := by
    intro M t _
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_exp_I_mul_real, mul_one,
      Real.norm_of_nonneg (pmfConv_nonneg hp.nonneg n M), Real.norm_of_nonneg (Real.exp_pos _ |>.le)]
  have hfn_eq : ∀ t : Fin d → ℝ,
      (tiltedChar p lam t) ^ n * Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) =
        ∑' M : Fin d → ℤ, F M t := by
    intro t
    rw [tiltedChar_pow_eq hp htail hlam t n]
    have hM_sum : Summable fun M : Fin d → ℤ =>
        ((pmfConv p n M * Real.exp (vecDot lam (fun i => (M i : ℝ)))) : ℂ) *
          Complex.exp (Complex.I * ↑(vecDot t (fun i => (M i : ℝ)))) :=
      Summable.of_norm_bounded hsum_real fun M => by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, norm_exp_I_mul_real, mul_one,
          Real.norm_of_nonneg (pmfConv_nonneg hp.nonneg n M), Real.norm_of_nonneg (Real.exp_pos _ |>.le)]
    rw [← hM_sum.tsum_mul_right]
    refine tsum_congr fun M => ?_
    dsimp [F]
    have hdiff : vecDot t (fun i => (M i : ℝ) - (L i : ℝ)) =
        vecDot t (fun i => (M i : ℝ)) - vecDot t (fun i => (L i : ℝ)) :=
      vecDot_sub t (fun i => (M i : ℝ)) (fun i => (L i : ℝ))
    simp only [Pi.sub_apply, Int.cast_sub]
    rw [hdiff]
    push_cast
    rw [mul_sub, Complex.exp_sub]
    have hexp_neg : Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) =
        (Complex.exp (Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    rw [hexp_neg]; ring
  have hint_eq : boxIntegralC d (fun t =>
      (tiltedChar p lam t) ^ n * Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ))))) =
      (((2 * Real.pi) ^ d * (pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℝ) : ℂ) := by
    simp_rw [hfn_eq]
    rw [boxIntegralC_tsum d hF_cont hF_bd hsum_real]
    have hterm : ∀ M : Fin d → ℤ, boxIntegralC d (F M) =
        if M = L then
          (((2 * Real.pi) ^ d * (pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) : ℝ) : ℂ)
        else 0 := by
      intro M
      dsimp [F]
      rw [boxIntegralC_const_mul, boxIntegralC_fourier_orthog]
      by_cases hML : M = L
      · subst hML
        have h0 : (fun i => M i - M i) = 0 := funext fun _ => sub_self _
        rw [h0, if_pos rfl, if_pos rfl]
        push_cast; ring
      · have hsub0 : (fun i => M i - L i) ≠ 0 := fun h => hML (funext fun i => sub_eq_zero.mp (congr_fun h i))
        rw [if_neg hsub0, if_neg hML, mul_zero]
    simp_rw [hterm]
    rw [tsum_ite_eq]
  have hnorm_lhs : ‖boxIntegralC d (fun t =>
      (tiltedChar p lam t) ^ n * Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))))‖ =
      (2 * Real.pi) ^ d * (pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) := by
    rw [hint_eq, Complex.norm_real, Real.norm_of_nonneg]
    exact mul_nonneg (by positivity) (mul_nonneg (pmfConv_nonneg hp.nonneg n L) (Real.exp_pos _ |>.le))
  have hcont_int : Continuous fun t : Fin d → ℝ =>
      (tiltedChar p lam t) ^ n * Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ)))) :=
    ((tiltedChar_continuous_t hp htail hlam).pow n).mul
      ((Complex.continuous_ofReal.comp (vecDot_continuous_left _)).const_mul (-Complex.I) |>.cexp)
  have hnorm_box := norm_boxIntegralC_le d hcont_int
  have hnorm_fn : (fun t : Fin d → ℝ => ‖(tiltedChar p lam t) ^ n *
      Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ))))‖) =
      fun t => ‖tiltedChar p lam t‖ ^ n := by
    ext t
    have hneg : ‖Complex.exp (-Complex.I * ↑(vecDot t (fun i => (L i : ℝ))))‖ = 1 := by
      rw [show -Complex.I * ↑(vecDot t (fun i => (L i : ℝ))) = Complex.I * ↑(-vecDot t (fun i => (L i : ℝ))) by
        push_cast; ring]
      exact norm_exp_I_mul_real _
    rw [norm_mul, norm_pow, hneg, mul_one]
  rw [hnorm_lhs, hnorm_fn] at hnorm_box
  have hpi_pos : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
  calc pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))
      = (2 * Real.pi) ^ (-(d : ℝ)) * ((2 * Real.pi) ^ d *
          (pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ))))) := by
          rw [← Real.rpow_natCast (2 * Real.pi) d, ← mul_assoc, ← Real.rpow_add (by positivity)]
          simp
    _ ≤ (2 * Real.pi) ^ (-(d : ℝ)) * boxIntegralReal d (fun t => ‖tiltedChar p lam t‖ ^ n) := by
          gcongr

/-- Generalized difference functional `diffD q t = ∑_{(v,w)} q(v) q(w) (1 - cos(t · (v - w)))`. -/
def diffD {d : ℕ} (q : (Fin d → ℤ) → ℝ) (t : Fin d → ℝ) : ℝ :=
  ∑' x : (Fin d → ℤ) × (Fin d → ℤ),
    q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))))

theorem char_norm_sq_eq {d : ℕ} {q : (Fin d → ℤ) → ℝ}
    (hq_nn : ∀ v, 0 ≤ q v) (hq_sum : Summable q) (t : Fin d → ℝ) :
    ‖∑' v : Fin d → ℤ, (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))‖ ^ 2 =
      (∑' v : Fin d → ℤ, q v) ^ 2 - diffD q t := by
  let a : (Fin d → ℤ) → ℂ := fun v =>
    (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))
  have ha_sum : Summable a := Summable.of_norm_bounded hq_sum fun v => by
    dsimp [a]
    rw [norm_mul, Complex.norm_real, norm_exp_I_mul_real, mul_one, Real.norm_of_nonneg (hq_nn v)]
  have hprod_real : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) => q x.1 * q x.2 :=
    summable_prod_mul_of_nonneg hq_nn hq_nn hq_sum hq_sum
  have hprod_c : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) => a x.1 * starRingEnd ℂ (a x.2) := by
    refine Summable.of_norm_bounded hprod_real fun x => ?_
    dsimp [a]
    rw [norm_mul, Complex.norm_conj, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      norm_exp_I_mul_real, norm_exp_I_mul_real, mul_one, mul_one,
      Real.norm_of_nonneg (hq_nn x.1), Real.norm_of_nonneg (hq_nn x.2)]
  have hmul_eq : (∑' v, a v) * starRingEnd ℂ (∑' w, a w) =
      ∑' x : (Fin d → ℤ) × (Fin d → ℤ), a x.1 * starRingEnd ℂ (a x.2) := by
    rw [show starRingEnd ℂ (∑' w, a w) = Complex.conjCLE (∑' w, a w) from rfl,
      Complex.conjCLE.map_tsum]
    simp_rw [show ∀ z : ℂ, Complex.conjCLE z = starRingEnd ℂ z from fun _ => rfl]
    have hconj_sum : Summable fun w => starRingEnd ℂ (a w) := Complex.conjCLE.summable.mpr ha_sum
    rw [← ha_sum.tsum_mul_right]
    have hinner : ∀ u, a u * (∑' w, starRingEnd ℂ (a w)) = ∑' w, a u * starRingEnd ℂ (a w) := fun u =>
      (hconj_sum.tsum_mul_left (a u)).symm
    simp_rw [hinner]
    exact (hprod_c.hasSum.prod_fiberwise fun u => (hconj_sum.mul_left (a u)).hasSum).tsum_eq
  have hterm_re : ∀ x : (Fin d → ℤ) × (Fin d → ℤ),
      (a x.1 * starRingEnd ℂ (a x.2)).re =
        q x.1 * q x.2 * Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) := by
    intro x
    dsimp [a]
    have hconj : starRingEnd ℂ ((q x.2 : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (x.2 i : ℝ))))) =
        (q x.2 : ℂ) * Complex.exp (-Complex.I * ↑(vecDot t (fun i => (x.2 i : ℝ)))) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [map_mul]
    rw [hconj]
    have hsub : vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
        vecDot t (fun i => (x.1 i : ℝ)) - vecDot t (fun i => (x.2 i : ℝ)) := vecDot_sub _ _ _
    have hexp : Complex.exp (Complex.I * ↑(vecDot t (fun i => (x.1 i : ℝ)))) *
        Complex.exp (-Complex.I * ↑(vecDot t (fun i => (x.2 i : ℝ)))) =
        Complex.exp (↑(vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) * Complex.I) := by
      rw [← Complex.exp_add, hsub]
      congr 1; push_cast; ring
    calc ((q x.1 : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (x.1 i : ℝ)))) *
          ((q x.2 : ℂ) * Complex.exp (-Complex.I * ↑(vecDot t (fun i => (x.2 i : ℝ)))))).re
        = ((q x.1 * q x.2 : ℂ) * (Complex.exp (Complex.I * ↑(vecDot t (fun i => (x.1 i : ℝ)))) *
            Complex.exp (-Complex.I * ↑(vecDot t (fun i => (x.2 i : ℝ)))))).re := by ring_nf
      _ = ((q x.1 * q x.2 : ℝ) * Complex.exp (↑(vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) * Complex.I)).re := by
            rw [hexp]; push_cast; rfl
      _ = q x.1 * q x.2 * Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) := by
            rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hnorm_sq : ‖∑' v, a v‖ ^ 2 = ((∑' v, a v) * starRingEnd ℂ (∑' w, a w)).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have htsum_re : (∑' x : (Fin d → ℤ) × (Fin d → ℤ), a x.1 * starRingEnd ℂ (a x.2)).re =
      ∑' x : (Fin d → ℤ) × (Fin d → ℤ), (a x.1 * starRingEnd ℂ (a x.2)).re :=
    Complex.reCLM.map_tsum hprod_c
  have hdiff_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
      q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) :=
    Summable.of_nonneg_of_le
      (fun x => mul_nonneg (mul_nonneg (hq_nn x.1) (hq_nn x.2)) (sub_nonneg.mpr (Real.cos_le_one _)))
      (fun x => by
        have hbd : 1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ≤ 2 := by
          linarith [Real.neg_one_le_cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))]
        have := mul_le_mul_of_nonneg_left hbd (mul_nonneg (hq_nn x.1) (hq_nn x.2))
        linarith)
      (hprod_real.mul_left 2)
  have hq_sq : (∑' v, q v) ^ 2 = ∑' x : (Fin d → ℤ) × (Fin d → ℤ), q x.1 * q x.2 := by
    rw [sq, ← hq_sum.tsum_mul_right]
    exact (hprod_real.hasSum.prod_fiberwise fun u => hq_sum.hasSum.mul_left (q u)).tsum_eq
  rw [hnorm_sq, hmul_eq, htsum_re]
  simp_rw [hterm_re]
  rw [hq_sq]
  unfold diffD
  rw [← hprod_real.tsum_sub hdiff_sum]
  exact tsum_congr fun x => by ring

/-- Elementary FTC cosine lower bound: `1 - cos θ ≥ θ² / 4` on `|θ| ≤ 1`. -/
theorem one_sub_cos_ge_sq_div_four {θ : ℝ} (hθ : |θ| ≤ 1) : θ ^ 2 / 4 ≤ 1 - Real.cos θ := by
  let x : ℝ := |θ|
  have hx0 : 0 ≤ x := abs_nonneg θ
  have hx1 : x ≤ 1 := hθ
  have hpi3 : (1 : ℝ) ≤ Real.pi / 3 := by linarith [Real.pi_gt_three]
  have hcos_lb : ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ Real.cos u := by
    intro u hu
    have hanti := Real.strictAntiOn_cos.antitoneOn
    have hu' : u ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hu.1, le_trans hu.2 (by linarith [Real.pi_gt_three])⟩
    have hpi' : Real.pi / 3 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
    simpa [Real.cos_pi_div_three] using hanti hu' hpi' (le_trans hu.2 hpi3)
  have hsin_lb : ∀ s ∈ Set.Icc (0 : ℝ) 1, s / 2 ≤ Real.sin s := by
    intro s hs
    have hftc : Real.sin s = ∫ u in (0 : ℝ)..s, Real.cos u := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) s, HasDerivAt Real.sin (Real.cos u) u := fun u _ =>
        Real.hasDerivAt_sin u
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Real.continuous_cos.intervalIntegrable 0 s)
      simpa [Real.sin_zero] using this.symm
    rw [hftc]
    have hmono := intervalIntegral.integral_mono_on hs.1
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) MeasureTheory.volume 0 s)
      (Real.continuous_cos.intervalIntegrable 0 s) fun u hu => hcos_lb u ⟨hu.1, le_trans hu.2 hs.2⟩
    simpa [intervalIntegral.integral_const, sub_zero, mul_comm, div_eq_mul_inv] using hmono
  have hcos_ftc : 1 - Real.cos x = ∫ s in (0 : ℝ)..x, Real.sin s := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t => 1 - Real.cos t) (Real.sin s) s := by
      intro s _
      convert (hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s) using 1
      ring
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Real.continuous_sin.intervalIntegrable 0 x)
    simpa [Real.cos_zero] using this.symm
  have hlin_int : ∫ s in (0 : ℝ)..x, (id s / 2) = x ^ 2 / 4 := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t => t ^ 2 / 4) (id s / 2) s := by
      intro s _; convert ((hasDerivAt_pow 2 s).div_const 4) using 1; dsimp; ring
    have hcont : Continuous fun s : ℝ => id s / 2 := continuous_id.div_const 2
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 x)
    simpa using this
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx0
    ((continuous_id.div_const 2).intervalIntegrable 0 x)
    (Real.continuous_sin.intervalIntegrable 0 x) fun s hs => hsin_lb s ⟨hs.1, le_trans hs.2 hx1⟩
  rw [hlin_int, ← hcos_ftc] at hmono
  have hcos_abs : Real.cos x = Real.cos θ := Real.cos_abs θ
  have hx_sq : x ^ 2 = θ ^ 2 := sq_abs θ
  linarith

/-- Elementary FTC cosine upper bound: `1 - cos θ ≤ θ² / 2` for all `θ : ℝ`. -/
theorem one_sub_cos_le_sq_div_two (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  let x : ℝ := |θ|
  have hx0 : 0 ≤ x := abs_nonneg θ
  have hsin_ub : ∀ s : ℝ, 0 ≤ s → Real.sin s ≤ s := by
    intro s hs
    have hftc : Real.sin s = ∫ u in (0 : ℝ)..s, Real.cos u := by
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) s, HasDerivAt Real.sin (Real.cos u) u := fun u _ =>
        Real.hasDerivAt_sin u
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Real.continuous_cos.intervalIntegrable 0 s)
      simpa [Real.sin_zero] using this.symm
    rw [hftc]
    have hmono := intervalIntegral.integral_mono_on hs
      (Real.continuous_cos.intervalIntegrable 0 s)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume 0 s)
      fun u _ => Real.cos_le_one u
    simpa [intervalIntegral.integral_const, sub_zero] using hmono
  have hcos_ftc : 1 - Real.cos x = ∫ s in (0 : ℝ)..x, Real.sin s := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t => 1 - Real.cos t) (Real.sin s) s := by
      intro s _
      convert (hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s) using 1
      ring
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Real.continuous_sin.intervalIntegrable 0 x)
    simpa [Real.cos_zero] using this.symm
  have hlin_int : ∫ s in (0 : ℝ)..x, id s = x ^ 2 / 2 := by
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) x, HasDerivAt (fun t => t ^ 2 / 2) (id s) s := by
      intro s _; convert ((hasDerivAt_pow 2 s).div_const 2) using 1; dsimp; ring
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable 0 x)
    simpa using this
  have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx0
    (Real.continuous_sin.intervalIntegrable 0 x) (continuous_id.intervalIntegrable 0 x)
    fun s hs => hsin_ub s hs.1
  rw [hlin_int, ← hcos_ftc] at hmono
  simpa [x, Real.cos_abs, sq_abs] using hmono

end
end CollatzAnalytic

/- APAF Bioinformatics | ChernoffBoxIntegral.lean | Approved | 2026-12-07 -/
