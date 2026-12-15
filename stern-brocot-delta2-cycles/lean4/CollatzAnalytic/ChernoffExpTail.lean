/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ChernoffDiscretePMF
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
# `CollatzAnalytic.ChernoffExpTail`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology
noncomputable section
open Classical

/-- Elementary FTC bound: `|exp y - 1 - y| ≤ y^2 * exp |y|`. -/
theorem abs_exp_sub_one_sub_le (y : ℝ) : |Real.exp y - 1 - y| ≤ y ^ 2 * Real.exp |y| := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => Real.exp (t * y) - 1 - t * y) (y * (Real.exp (s * y) - 1)) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => t * y) y s := by
      simpa using (hasDerivAt_id s).mul_const y
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * y) - 1 - t * y)
        (Real.exp (s * y) * y - y) s := ((h1.exp.sub_const 1).sub h1)
    convert h2 using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ => y * (Real.exp (s * y) - 1)) volume 0 1 :=
    (Continuous.mul continuous_const ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).sub continuous_const)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [one_mul, zero_mul, Real.exp_zero, sub_self, sub_zero] at hftc
  rw [← hftc]
  have hbd : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖y * (Real.exp (s * y) - 1)‖ ≤ y ^ 2 * Real.exp |y| := by
    intro s hs
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_exp_sub_one_le (s * y)
    have hsy : |s * y| ≤ |y| := by
      rw [abs_mul, abs_of_pos hs.1]
      exact mul_le_of_le_one_left (abs_nonneg y) hs.2
    have h2 : |Real.exp (s * y) - 1| ≤ |y| * Real.exp |y| :=
      le_trans h1 (mul_le_mul hsy (Real.exp_le_exp.mpr hsy) (Real.exp_pos _ |>.le) (abs_nonneg y))
    calc |y| * |Real.exp (s * y) - 1|
        ≤ |y| * (|y| * Real.exp |y|) := mul_le_mul_of_nonneg_left h2 (abs_nonneg y)
      _ = y ^ 2 * Real.exp |y| := by rw [← mul_assoc, ← sq, sq_abs]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := y ^ 2 * Real.exp |y|) fun s hs => hbd s (by simpa [Set.uIoc_of_le zero_le_one] using hs)

/-- Quadratic upper bound on the centered MGF `exp(-λ · μ) * E[exp(λ · v)] ≤ 1 + C_mgf * ‖λ‖²`. -/
theorem centered_mgf_quad_bound {d : ℕ} {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) :
    ∃ C_mgf : ℝ, 0 < C_mgf ∧ ∀ lam : Fin d → ℝ, vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ)) →
      Real.exp (-vecDot lam (pmfMean p)) * realMGF p lam ≤ 1 + C_mgf * vecL2Norm lam ^ 2 := by
  let lam0 : ℝ := c₀ / (4 * (max d 1 : ℝ))
  have hm_pos : (0 : ℝ) < (max d 1 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  have hlam0_pos : 0 < lam0 := div_pos htail.1 (by positivity)
  let Mμ : ℝ := vecL2Norm (pmfMean p)
  let B₀ : ℝ := Real.exp ((d : ℝ) * lam0 * Mμ)
  let I₂ : ℝ := ∑' v : Fin d → ℤ, (C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) *
      (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))
  have hI₂_sum : Summable fun v : Fin d → ℤ =>
      (C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2)) := by
    have h3 : (0 : ℝ) < 3 * c₀ / 4 := by linarith [htail.1]
    have hs0 := (latticeShell_summable (d := d) h3).mul_left (C₀ * (2 * (d : ℝ) ^ 2 * Mμ ^ 2))
    have hs2 := (summable_pow_mul_exp_neg (d := d) h3 2).mul_left (C₀ * (2 * (d : ℝ) ^ 2))
    convert hs2.add hs0 using 1
    ext v; ring
  refine ⟨max 1 (B₀ * I₂), by positivity, fun lam hlam => ?_⟩
  have hlam' : vecL2Norm lam ≤ c₀ / (4 * dimCeil d) := by
    have hcm : (max d 1 : ℝ) = dimCeil d := by
      unfold dimCeil; push_cast; rfl
    rwa [← hcm]
  have htilted_sum := tilted_term_summable hp htail hlam
  have hexp_pull : Real.exp (-vecDot lam (pmfMean p)) * realMGF p lam =
      ∑' v : Fin d → ℤ, p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) := by
    unfold realMGF
    rw [← tsum_mul_left]
    refine tsum_congr fun v => ?_
    rw [vecDot_sub, sub_eq_neg_add, Real.exp_add]; ring
  rw [hexp_pull]
  have hconst_sum : Summable fun v : Fin d → ℤ => p v * vecDot lam (pmfMean p) :=
    hp.summable.mul_right _
  have hv_sum : Summable fun v : Fin d → ℤ => p v * vecDot lam (fun i => (v i : ℝ)) := by
    have hfn : (fun v : Fin d → ℤ => p v * vecDot lam (fun i => (v i : ℝ))) =
        fun v => ∑ i ∈ (Finset.univ : Finset (Fin d)), lam i * (p v * (v i : ℝ)) := by
      ext v; unfold vecDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfn]
    exact summable_sum fun i _ => (pmfMean_summable hp htail i).mul_left (lam i)
  have hsplit_fn : (fun v : Fin d → ℤ => p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) =
      fun v => p v * vecDot lam (fun i => (v i : ℝ)) - p v * vecDot lam (pmfMean p) := by
    ext v; rw [vecDot_sub]; ring
  have hlin_sum : Summable fun v : Fin d → ℤ => p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i) := by
    rw [hsplit_fn]; exact hv_sum.sub hconst_sum
  have hlin_zero : ∑' v : Fin d → ℤ, p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i) = 0 := by
    have h1 : ∑' v : Fin d → ℤ, p v * vecDot lam (fun i => (v i : ℝ)) = vecDot lam (pmfMean p) := by
      have hfn : (fun v : Fin d → ℤ => p v * vecDot lam (fun i => (v i : ℝ))) =
          fun v => ∑ i ∈ (Finset.univ : Finset (Fin d)), lam i * (p v * (v i : ℝ)) := by
        ext v; unfold vecDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfn, tsum_finSum Finset.univ fun i _ => (pmfMean_summable hp htail i).mul_left (lam i)]
      unfold vecDot pmfMean
      refine Finset.sum_congr rfl fun i _ => (pmfMean_summable hp htail i).tsum_mul_left (lam i)
    have h2 : ∑' v : Fin d → ℤ, p v * vecDot lam (pmfMean p) = vecDot lam (pmfMean p) := by
      rw [hp.summable.tsum_mul_right _, hp.tsum_eq_one, one_mul]
    rw [hsplit_fn, hv_sum.tsum_sub hconst_sum, h1, h2, sub_self]
  have hp_sum : Summable p := hp.summable
  have hpt : ∀ v : Fin d → ℤ,
      p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) ≤
        p v + p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i) +
        (vecL2Norm lam ^ 2 * B₀) *
          ((C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))) := by
    intro v
    let y : ℝ := vecDot lam (fun i => (v i : ℝ) - pmfMean p i)
    have hy : Real.exp y ≤ 1 + y + y ^ 2 * Real.exp |y| := by
      have := (abs_le.mp (abs_exp_sub_one_sub_le y)).2
      linarith
    have hy_abs : |y| ≤ (d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v := by
      have h1 : y = vecDot lam (fun i => (v i : ℝ)) - vecDot lam (pmfMean p) := vecDot_sub _ _ _
      have h2 := vecDot_abs_le lam (fun i => (v i : ℝ))
      have h3 := vecDot_abs_le lam (pmfMean p)
      have h4 : (d : ℝ) * vecL2Norm lam * intVecL2Norm v ≤ (c₀ / 4) * intVecL2Norm v := by
        calc (d : ℝ) * vecL2Norm lam * intVecL2Norm v
            ≤ dimCeil d * (c₀ / (4 * dimCeil d)) * intVecL2Norm v := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul (d_le_dimCeil d) hlam' (vecL2Norm_nonneg _) (dimCeil_pos d).le)
                  (vecL2Norm_nonneg _)
          _ = (c₀ / 4) * intVecL2Norm v := by field_simp [(dimCeil_pos d).ne']
      have h5 : (d : ℝ) * vecL2Norm lam * Mμ ≤ (d : ℝ) * lam0 * Mμ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlam (Nat.cast_nonneg d)) (vecL2Norm_nonneg _)
      calc |y| ≤ |vecDot lam (fun i => (v i : ℝ))| + |vecDot lam (pmfMean p)| := by
              rw [h1]; exact abs_sub _ _
        _ ≤ (c₀ / 4) * intVecL2Norm v + (d : ℝ) * lam0 * Mμ := add_le_add (le_trans h2 h4) (le_trans h3 h5)
        _ = (d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v := by ring
    have hy_sq : y ^ 2 ≤ vecL2Norm lam ^ 2 * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2)) := by
      have h1 : y = vecDot lam (fun i => (v i : ℝ)) - vecDot lam (pmfMean p) := vecDot_sub _ _ _
      have h2 : |y| ≤ (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) := by
        calc |y| ≤ |vecDot lam (fun i => (v i : ℝ))| + |vecDot lam (pmfMean p)| := by
                rw [h1]; exact abs_sub _ _
          _ ≤ (d : ℝ) * vecL2Norm lam * intVecL2Norm v + (d : ℝ) * vecL2Norm lam * Mμ :=
                add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
          _ = (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) := by ring
      have hsq : y ^ 2 ≤ ((d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ)) ^ 2 := by
        rw [← sq_abs y]
        exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      have hsum_sq : (intVecL2Norm v + Mμ) ^ 2 ≤ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2) := by
        nlinarith [sq_nonneg (intVecL2Norm v - Mμ)]
      calc y ^ 2
          ≤ ((d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ)) ^ 2 := hsq
        _ = vecL2Norm lam ^ 2 * ((d : ℝ) ^ 2 * (intVecL2Norm v + Mμ) ^ 2) := by ring
        _ ≤ vecL2Norm lam ^ 2 * ((d : ℝ) ^ 2 * (2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg _)) (sq_nonneg _)
        _ = vecL2Norm lam ^ 2 * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2)) := by ring
    have hexp_bd : p v * (y ^ 2 * Real.exp |y|) ≤
        (vecL2Norm lam ^ 2 * B₀) *
          ((C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))) := by
      have hexp_le : p v * Real.exp |y| ≤ B₀ * (C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) := by
        calc p v * Real.exp |y|
            ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm v)) * Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v) :=
                mul_le_mul (htail.2.2 v) (Real.exp_le_exp.mpr hy_abs) (Real.exp_pos _ |>.le)
                  (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
          _ = Real.exp ((d : ℝ) * lam0 * Mμ) * (C₀ * Real.exp (-c₀ * intVecL2Norm v + (c₀ / 4) * intVecL2Norm v)) := by
                rw [Real.exp_add, Real.exp_add]; ring
          _ = B₀ * (C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) := by congr 3; ring
      calc p v * (y ^ 2 * Real.exp |y|)
          = y ^ 2 * (p v * Real.exp |y|) := by ring
        _ ≤ (vecL2Norm lam ^ 2 * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))) *
              (B₀ * (C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v))) :=
            mul_le_mul hy_sq hexp_le (mul_nonneg (hp.nonneg v) (Real.exp_pos _ |>.le))
              (mul_nonneg (sq_nonneg _) (by positivity))
        _ = (vecL2Norm lam ^ 2 * B₀) *
              ((C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))) := by
            ring
    have hmul := mul_le_mul_of_nonneg_left hy (hp.nonneg v)
    linarith
  have hsum_lhs : Summable fun v : Fin d → ℤ => p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) :=
    (htilted_sum.mul_left (Real.exp (-vecDot lam (pmfMean p)))).congr fun v => by
      rw [vecDot_sub, sub_eq_neg_add, Real.exp_add]; ring
  have hsum_rhs : Summable fun v : Fin d → ℤ =>
      p v + p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i) +
      (vecL2Norm lam ^ 2 * B₀) *
        ((C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2))) :=
    (hp_sum.add hlin_sum).add (hI₂_sum.mul_left _)
  calc ∑' v : Fin d → ℤ, p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i))
      ≤ ∑' v : Fin d → ℤ, (p v + p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i) +
          (vecL2Norm lam ^ 2 * B₀) *
            ((C₀ * Real.exp (-(3 * c₀ / 4) * intVecL2Norm v)) * (2 * (d : ℝ) ^ 2 * (intVecL2Norm v ^ 2 + Mμ ^ 2)))) :=
          hsum_lhs.tsum_le_tsum hpt hsum_rhs
    _ = (∑' v, p v) + (∑' v, p v * vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) +
          (vecL2Norm lam ^ 2 * B₀) * I₂ := by
          rw [(hp_sum.add hlin_sum).tsum_add (hI₂_sum.mul_left _), hp_sum.tsum_add hlin_sum,
            hI₂_sum.tsum_mul_left _]
    _ = 1 + (B₀ * I₂) * vecL2Norm lam ^ 2 := by rw [hp.tsum_eq_one, hlin_zero]; ring
    _ ≤ 1 + max 1 (B₀ * I₂) * vecL2Norm lam ^ 2 := by
          gcongr; exact le_max_right _ _

/-- **Tao (2022), Lemma 2.2 (ii) (`chern`)**: Exponential Chernoff tail bound on
    `ℙ(|L_n - n μ| ≥ λ) ≪ G_n(c₁ λ)`. -/
theorem tao_lemma_2_2_tail {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ (n : ℕ) (lam : ℝ), 0 ≤ lam →
      (∑' L : Fin d → ℤ,
        if lam ≤ vecL2Norm (fun i => (L i : ℝ) - (n : ℝ) * pmfMean p i) then pmfConv p n L else 0) ≤
        C₁ * taoG n (c₁ * lam) := by
  obtain ⟨C_mgf, hC_mgf, hmgf⟩ := centered_mgf_quad_bound hp htail
  have hm_pos : (0 : ℝ) < (max d 1 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  let lam0 : ℝ := c₀ / (4 * (max d 1 : ℝ))
  have hlam0 : 0 < lam0 := div_pos htail.1 (by positivity)
  let a_fac : ℝ := (1 : ℝ) / (max d 1 : ℝ)
  have ha_pos : 0 < a_fac := div_pos zero_lt_one hm_pos
  -- Choose `c₁` small so `min(lam0, a_fac * lam / (2 * C_mgf * max n 1))` gives the `G_n(c₁ λ)` bound.
  let c₁ : ℝ := min (lam0 * a_fac / 2) (a_fac / Real.sqrt (4 * C_mgf))
  have hc₁ : 0 < c₁ := lt_min (by positivity) (div_pos ha_pos (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨c₁, 2 * (d : ℝ), hc₁, by exact_mod_cast (by omega : 0 < 2 * d), fun n lam hlam_nn => ?_⟩
  rcases eq_or_lt_of_le hlam_nn with rfl | hlam_pos
  · have hpmf := pmfConv_isDiscretePMF hp n
    have h1 : (∑' L : Fin d → ℤ, if (0 : ℝ) ≤ vecL2Norm (fun i => (L i : ℝ) - (n : ℝ) * pmfMean p i)
        then pmfConv p n L else 0) = 1 := by
      simp only [vecL2Norm_nonneg, ↓reduceIte, hpmf.tsum_eq_one]
    have hg0 : 1 ≤ taoG n (c₁ * 0) := by
      unfold taoG; split_ifs <;> simp <;> positivity
    have hd1 : (1 : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * d)
    nlinarith [taoG_nonneg n (c₁ * 0)]
  · rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · -- For `n = 0`, `pmfConv p 0 L` is supported on `L = 0`, where `‖Δ 0‖₂ = 0 < lam`.
      have hzero : (fun L : Fin d → ℤ =>
          if lam ≤ vecL2Norm (fun i => (L i : ℝ) - (0 : ℕ) * pmfMean p i) then pmfConv p 0 L else 0) =
          fun _ => 0 := by
        ext L
        simp only [Nat.cast_zero, zero_mul, sub_zero]
        rcases eq_or_ne L 0 with rfl | hL0
        · have h0 : vecL2Norm (fun i : Fin d => ((0 : Fin d → ℤ) i : ℝ)) = 0 := by
            simp [vecL2Norm]
          rw [h0, if_neg (not_le_of_gt hlam_pos)]
        · simp [pmfConv, hL0]
      rw [hzero, tsum_zero]
      exact mul_nonneg (by positivity) (taoG_nonneg 0 _)
    · -- Union bound `lam ≤ ‖Δ‖₂` into `2d` signed coordinate events `±Δ_i ≥ a_fac * lam` for `n ≥ 1`.
      let Δ : (Fin d → ℤ) → Fin d → ℝ := fun L i => (L i : ℝ) - (n : ℝ) * pmfMean p i
      let signedTail : ℝ → Fin d → ℝ := fun sgn i =>
        ∑' L : Fin d → ℤ, if a_fac * lam ≤ sgn * Δ L i then pmfConv p n L else 0
      have hpmf := pmfConv_isDiscretePMF hp n
      have hsum_conv : Summable (pmfConv p n) := hpmf.summable
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hcoord_markov : ∀ (sgn : ℝ), |sgn| = 1 → ∀ i : Fin d,
          signedTail sgn i ≤ taoG n (c₁ * lam) := by
        intro sgn hsgn i
        let t : ℝ := min lam0 (a_fac * lam / (2 * C_mgf * (n : ℝ)))
        have ht_nn : 0 ≤ t := le_min hlam0.le (by positivity)
        have ht_le : t ≤ lam0 := min_le_left _ _
        let vvec : Fin d → ℝ := fun j => if j = i then sgn * t else 0
        have hv_norm : vecL2Norm vvec = t := by
          unfold vecL2Norm
          have hsq : ∑ j : Fin d, (vvec j) ^ 2 = t ^ 2 := by
            rw [Finset.sum_eq_single i]
            · simp [vvec]; rw [mul_pow, ← sq_abs sgn, hsgn, one_pow, one_mul]
            · intro j _ hji; simp [vvec, hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hsq, Real.sqrt_sq ht_nn]
        have hv_lam_le : vecL2Norm vvec ≤ c₀ / (4 * (max d 1 : ℝ)) := by rwa [hv_norm]
        have htilted := pmfConv_tilted_summable_and_tsum hp.nonneg vvec
          (tilted_term_summable hp htail hv_lam_le) n
        have hdot_eq : ∀ L : Fin d → ℤ, vecDot vvec (Δ L) = t * (sgn * Δ L i) := by
          intro L; unfold vecDot
          rw [Finset.sum_eq_single i]
          · simp [vvec]; ring
          · intro j _ hji; simp [vvec, hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hmarkov_pt : ∀ L : Fin d → ℤ,
            (if a_fac * lam ≤ sgn * Δ L i then pmfConv p n L else 0) ≤
              Real.exp (-t * (a_fac * lam)) * (pmfConv p n L * Real.exp (vecDot vvec (Δ L))) := by
          intro L
          split_ifs with hL
          · have hexp_ge : 1 ≤ Real.exp (-t * (a_fac * lam) + vecDot vvec (Δ L)) := by
              rw [hdot_eq, Real.one_le_exp_iff]
              have : 0 ≤ t * (sgn * Δ L i - a_fac * lam) := mul_nonneg ht_nn (by linarith)
              linarith
            calc pmfConv p n L
                ≤ pmfConv p n L * Real.exp (-t * (a_fac * lam) + vecDot vvec (Δ L)) :=
                    le_mul_of_one_le_right (hpmf.nonneg L) hexp_ge
              _ = Real.exp (-t * (a_fac * lam)) * (pmfConv p n L * Real.exp (vecDot vvec (Δ L))) := by
                    rw [Real.exp_add]; ring
          · exact mul_nonneg (Real.exp_pos _ |>.le)
              (mul_nonneg (hpmf.nonneg L) (Real.exp_pos _ |>.le))
        have hsum_L_Δ : Summable fun L : Fin d → ℤ => pmfConv p n L * Real.exp (vecDot vvec (Δ L)) := by
          have hpull : (fun L : Fin d → ℤ => pmfConv p n L * Real.exp (vecDot vvec (Δ L))) =
              fun L => Real.exp (-(n : ℝ) * vecDot vvec (pmfMean p)) *
                (pmfConv p n L * Real.exp (vecDot vvec (fun j => (L j : ℝ)))) := by
            ext L
            have hsub : vecDot vvec (Δ L) =
                -(n : ℝ) * vecDot vvec (pmfMean p) + vecDot vvec (fun j => (L j : ℝ)) := by
              unfold Δ
              rw [vecDot_sub, vecDot_smul_right]
              ring
            rw [hsub, Real.exp_add]; ring
          rw [hpull]
          exact htilted.1.mul_left _
        have htsum_L_Δ : ∑' L : Fin d → ℤ, pmfConv p n L * Real.exp (vecDot vvec (Δ L)) ≤
            Real.exp ((n : ℝ) * C_mgf * t ^ 2) := by
          have hpull : ∀ L : Fin d → ℤ, pmfConv p n L * Real.exp (vecDot vvec (Δ L)) =
              Real.exp (-(n : ℝ) * vecDot vvec (pmfMean p)) *
                (pmfConv p n L * Real.exp (vecDot vvec (fun j => (L j : ℝ)))) := by
            intro L
            have hsub : vecDot vvec (Δ L) =
                -(n : ℝ) * vecDot vvec (pmfMean p) + vecDot vvec (fun j => (L j : ℝ)) := by
              unfold Δ
              rw [vecDot_sub, vecDot_smul_right]
              ring
            rw [hsub, Real.exp_add]; ring
          rw [tsum_congr hpull, htilted.1.tsum_mul_left, htilted.2]
          have hmgf_bd := hmgf vvec hv_lam_le
          have hmgf_exp : Real.exp (-vecDot vvec (pmfMean p)) * realMGF p vvec ≤ Real.exp (C_mgf * t ^ 2) := by
            rw [hv_norm] at hmgf_bd
            exact le_trans hmgf_bd (by linarith [Real.add_one_le_exp (C_mgf * t ^ 2)])
          have hpow_eq : Real.exp (-(n : ℝ) * vecDot vvec (pmfMean p)) *
              (∑' v, p v * Real.exp (vecDot vvec (fun j => (v j : ℝ)))) ^ n =
              (Real.exp (-vecDot vvec (pmfMean p)) * realMGF p vvec) ^ n := by
            unfold realMGF
            rw [mul_pow, ← Real.exp_nat_mul]
            congr 2; ring
          rw [hpow_eq]
          calc (Real.exp (-vecDot vvec (pmfMean p)) * realMGF p vvec) ^ n
              ≤ (Real.exp (C_mgf * t ^ 2)) ^ n :=
                pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _ |>.le)
                  (tsum_nonneg fun v => mul_nonneg (hp.nonneg v) (Real.exp_pos _ |>.le))) hmgf_exp n
            _ = Real.exp ((n : ℝ) * C_mgf * t ^ 2) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
        have hite_sum : Summable fun L : Fin d → ℤ =>
            if a_fac * lam ≤ sgn * Δ L i then pmfConv p n L else 0 :=
          Summable.of_nonneg_of_le (fun L => by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
            (fun L => by split_ifs <;> [exact le_rfl; exact hpmf.nonneg L]) hsum_conv
        have hbound : signedTail sgn i ≤ Real.exp (-t * (a_fac * lam) + (n : ℝ) * C_mgf * t ^ 2) := by
          calc signedTail sgn i
              ≤ ∑' L, Real.exp (-t * (a_fac * lam)) * (pmfConv p n L * Real.exp (vecDot vvec (Δ L))) :=
                  hite_sum.tsum_le_tsum hmarkov_pt (hsum_L_Δ.mul_left _)
            _ = Real.exp (-t * (a_fac * lam)) *
                  (∑' L, pmfConv p n L * Real.exp (vecDot vvec (Δ L))) := hsum_L_Δ.tsum_mul_left _
            _ ≤ Real.exp (-t * (a_fac * lam)) * Real.exp ((n : ℝ) * C_mgf * t ^ 2) := by gcongr
            _ = Real.exp (-t * (a_fac * lam) + (n : ℝ) * C_mgf * t ^ 2) := (Real.exp_add _ _).symm
        refine le_trans hbound ?_
        have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
        have ht_branch : t ≤ a_fac * lam / (2 * C_mgf * (n : ℝ)) := min_le_right _ _
        have hquad_le : (n : ℝ) * C_mgf * t ^ 2 ≤ (1 / 2) * (t * (a_fac * lam)) := by
          have h1 : (n : ℝ) * C_mgf * t ≤ (n : ℝ) * C_mgf * (a_fac * lam / (2 * C_mgf * (n : ℝ))) := by
            gcongr
          have h2 : (n : ℝ) * C_mgf * (a_fac * lam / (2 * C_mgf * (n : ℝ))) = (1 / 2) * (a_fac * lam) := by
            field_simp [hn_pos_r.ne', hC_mgf.ne']
          have h3 : (n : ℝ) * C_mgf * t ^ 2 = t * ((n : ℝ) * C_mgf * t) := by ring
          nlinarith [ht_nn]
        have hexp_half : -t * (a_fac * lam) + (n : ℝ) * C_mgf * t ^ 2 ≤ -(t * (a_fac * lam) / 2) := by
          linarith
        rcases le_total lam0 (a_fac * lam / (2 * C_mgf * (n : ℝ))) with hcase | hcase
        · have ht_eq : t = lam0 := min_eq_left hcase
          have hc1_bd : c₁ * lam ≤ lam0 * (a_fac * lam) / 2 := by
            have h1 := mul_le_mul_of_nonneg_right (min_le_left _ _ : c₁ ≤ lam0 * a_fac / 2) hlam_nn
            exact h1.trans_eq (by ring)
          have hle_exp : Real.exp (-t * (a_fac * lam) + (n : ℝ) * C_mgf * t ^ 2) ≤ Real.exp (-(c₁ * lam)) := by
            rw [ht_eq] at hexp_half ⊢
            exact Real.exp_le_exp.mpr (by linarith)
          refine le_trans hle_exp ?_
          unfold taoG
          simp only [Nat.ne_of_gt hn_pos, ↓reduceIte, abs_of_nonneg (mul_nonneg hc₁.le hlam_nn)]
          linarith [Real.exp_pos (-((c₁ * lam) ^ 2 / (n : ℝ)))]
        · have ht_eq : t = a_fac * lam / (2 * C_mgf * (n : ℝ)) := min_eq_right hcase
          have hc1_bd : c₁ ≤ a_fac / Real.sqrt (4 * C_mgf) := min_le_right _ _
          have hc1_sq : (c₁ * lam) ^ 2 / (n : ℝ) ≤ (t * (a_fac * lam)) / 2 := by
            have hc1_sq' : c₁ ^ 2 ≤ a_fac ^ 2 / (4 * C_mgf) := by
              have := pow_le_pow_left₀ hc₁.le hc1_bd 2
              rw [div_pow, Real.sq_sqrt (by positivity)] at this
              exact this
            have h1 : (c₁ * lam) ^ 2 / (n : ℝ) ≤ (a_fac ^ 2 / (4 * C_mgf)) * lam ^ 2 / (n : ℝ) := by
              have : (c₁ * lam) ^ 2 = c₁ ^ 2 * lam ^ 2 := by ring
              rw [this]; gcongr
            have h2 : (a_fac ^ 2 / (4 * C_mgf)) * lam ^ 2 / (n : ℝ) = (t * (a_fac * lam)) / 2 := by
              rw [ht_eq]; field_simp [hn_pos_r.ne', hC_mgf.ne']; ring
            linarith
          have hle_exp : Real.exp (-t * (a_fac * lam) + (n : ℝ) * C_mgf * t ^ 2) ≤
              Real.exp (-((c₁ * lam) ^ 2 / (n : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
          refine le_trans hle_exp ?_
          unfold taoG
          simp only [Nat.ne_of_gt hn_pos, ↓reduceIte]
          linarith [Real.exp_pos (-|c₁ * lam|)]
      -- Assemble the `2d` coordinate union bound.
      have hle_pt : ∀ L : Fin d → ℤ,
          (if lam ≤ vecL2Norm (Δ L) then pmfConv p n L else 0) ≤
            ∑ i : Fin d, ((if a_fac * lam ≤ Δ L i then pmfConv p n L else 0) +
              (if a_fac * lam ≤ -(Δ L i) then pmfConv p n L else 0)) := by
        intro L
        split_ifs with hL
        · have hcoord : ∃ i : Fin d, a_fac * lam ≤ |Δ L i| := by
            by_contra hno
            push_neg at hno
            have hsum_abs : vecL2Norm (Δ L) ≤ ∑ i : Fin d, |Δ L i| := vecL2Norm_le_sum_abs _
            have hlt : ∑ i : Fin d, |Δ L i| < ∑ _i : Fin d, (a_fac * lam) := by
              refine Finset.sum_lt_sum (fun i _ => (hno i).le) ⟨⟨0, hd⟩, Finset.mem_univ _, hno ⟨0, hd⟩⟩
            have heq : ∑ _i : Fin d, (a_fac * lam) = ((d : ℝ) / (max d 1 : ℝ)) * lam := by
              simp [Finset.sum_const, nsmul_eq_mul, a_fac]; ring
            have hd_le : (d : ℝ) / (max d 1 : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast le_max_left d 1) hm_pos.le
            have hlam_lt : ((d : ℝ) / (max d 1 : ℝ)) * lam ≤ lam := by nlinarith [hlam_pos]
            linarith
          obtain ⟨i, hi⟩ := hcoord
          have hor : a_fac * lam ≤ Δ L i ∨ a_fac * lam ≤ -(Δ L i) := by
            rcases abs_cases (Δ L i) with ⟨hpos, _⟩ | ⟨hneg, _⟩ <;> [left; right] <;> linarith
          have hsingle : pmfConv p n L ≤ (if a_fac * lam ≤ Δ L i then pmfConv p n L else 0) +
              (if a_fac * lam ≤ -(Δ L i) then pmfConv p n L else 0) := by
            rcases hor with h1 | h2
            · simp only [h1, ↓reduceIte]
              split_ifs <;> linarith [hpmf.nonneg L]
            · simp only [h2, ↓reduceIte]
              split_ifs <;> linarith [hpmf.nonneg L]
          exact le_trans hsingle (Finset.single_le_sum (f := fun j =>
            (if a_fac * lam ≤ Δ L j then pmfConv p n L else 0) +
            (if a_fac * lam ≤ -(Δ L j) then pmfConv p n L else 0))
            (fun j _ => add_nonneg (by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
              (by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])) (Finset.mem_univ i))
        · exact Finset.sum_nonneg fun j _ => add_nonneg
            (by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
            (by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
      have hsum_lhs : Summable fun L : Fin d → ℤ => if lam ≤ vecL2Norm (Δ L) then pmfConv p n L else 0 :=
        Summable.of_nonneg_of_le (fun L => by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
          (fun L => by split_ifs <;> [exact le_rfl; exact hpmf.nonneg L]) hsum_conv
      have hsum_pos_i : ∀ i : Fin d, Summable fun L : Fin d → ℤ =>
          if a_fac * lam ≤ Δ L i then pmfConv p n L else 0 := fun i =>
        Summable.of_nonneg_of_le (fun L => by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
          (fun L => by split_ifs <;> [exact le_rfl; exact hpmf.nonneg L]) hsum_conv
      have hsum_neg_i : ∀ i : Fin d, Summable fun L : Fin d → ℤ =>
          if a_fac * lam ≤ -(Δ L i) then pmfConv p n L else 0 := fun i =>
        Summable.of_nonneg_of_le (fun L => by split_ifs <;> [exact hpmf.nonneg L; exact le_rfl])
          (fun L => by split_ifs <;> [exact le_rfl; exact hpmf.nonneg L]) hsum_conv
      have hsum_rhs : Summable fun L : Fin d → ℤ =>
          ∑ i : Fin d, ((if a_fac * lam ≤ Δ L i then pmfConv p n L else 0) +
            (if a_fac * lam ≤ -(Δ L i) then pmfConv p n L else 0)) :=
        summable_sum fun i _ => (hsum_pos_i i).add (hsum_neg_i i)
      calc ∑' L : Fin d → ℤ, (if lam ≤ vecL2Norm (Δ L) then pmfConv p n L else 0)
          ≤ ∑' L : Fin d → ℤ, ∑ i : Fin d, ((if a_fac * lam ≤ Δ L i then pmfConv p n L else 0) +
              (if a_fac * lam ≤ -(Δ L i) then pmfConv p n L else 0)) :=
              hsum_lhs.tsum_le_tsum hle_pt hsum_rhs
        _ = ∑ i ∈ Finset.univ, ∑' L : Fin d → ℤ, ((if a_fac * lam ≤ Δ L i then pmfConv p n L else 0) +
              (if a_fac * lam ≤ -(Δ L i) then pmfConv p n L else 0)) :=
              tsum_finSum Finset.univ fun i _ => (hsum_pos_i i).add (hsum_neg_i i)
        _ = ∑ i : Fin d, (signedTail 1 i + signedTail (-1) i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [(hsum_pos_i i).tsum_add (hsum_neg_i i)]
              simp [signedTail]
        _ ≤ ∑ _i : Fin d, (taoG n (c₁ * lam) + taoG n (c₁ * lam)) := by
              refine Finset.sum_le_sum fun i _ => add_le_add
                (hcoord_markov 1 (by norm_num) i) (hcoord_markov (-1) (by norm_num) i)
        _ = 2 * (d : ℝ) * taoG n (c₁ * lam) := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- `d`-dimensional cube `[-π, π]^d` in `Fin d → ℝ`. -/
def boxSet (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (-Real.pi) Real.pi

theorem isCompact_boxSet (d : ℕ) : IsCompact (boxSet d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

theorem boxSet_cons {d : ℕ} {t : ℝ} {v : Fin d → ℝ}
    (ht : t ∈ Set.Icc (-Real.pi) Real.pi) (hv : v ∈ boxSet d) :
    Fin.cons t v ∈ boxSet (d + 1) := by
  intro i _
  refine Fin.cases ht (fun j => hv j (Set.mem_univ j)) i

/-- Iterated `d`-dimensional real integral over `[-π, π]^d`. -/
def boxIntegralReal : ∀ (d : ℕ), ((Fin d → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | d + 1, f => ∫ t in (-Real.pi)..Real.pi, boxIntegralReal d (fun v => f (Fin.cons t v))

/-- Iterated `d`-dimensional complex integral over `[-π, π]^d`. -/
def boxIntegralC : ∀ (d : ℕ), ((Fin d → ℝ) → ℂ) → ℂ
  | 0, f => f Fin.elim0
  | d + 1, f => ∫ t in (-Real.pi)..Real.pi, boxIntegralC d (fun v => f (Fin.cons t v))

theorem boxIntegralReal_continuous_param {X : Type*} [TopologicalSpace X] :
    ∀ (d : ℕ) {F : X → (Fin d → ℝ) → ℝ},
      Continuous (fun p : X × (Fin d → ℝ) => F p.1 p.2) →
      Continuous (fun x => boxIntegralReal d (F x))
  | 0, F, hF => by
    have h0 : Continuous (fun x => F x Fin.elim0) := hF.comp (continuous_id.prodMk continuous_const)
    simpa [boxIntegralReal] using h0
  | d + 1, F, hF => by
    have hcons : Continuous (fun p : (X × ℝ) × (Fin d → ℝ) => F p.1.1 (Fin.cons p.1.2 p.2)) :=
      hF.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_finCons (continuous_snd.comp continuous_fst) continuous_snd))
    have ih := boxIntegralReal_continuous_param (X := X × ℝ) d
      (F := fun y v => F y.1 (Fin.cons y.2 v)) hcons
    have ih' : Continuous (Function.uncurry fun x t => boxIntegralReal d (fun v => F x (Fin.cons t v))) := ih
    simpa [boxIntegralReal] using
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x t => boxIntegralReal d (fun v => F x (Fin.cons t v))) ih' (-Real.pi) Real.pi

theorem boxIntegralC_continuous_param {X : Type*} [TopologicalSpace X] :
    ∀ (d : ℕ) {F : X → (Fin d → ℝ) → ℂ},
      Continuous (fun p : X × (Fin d → ℝ) => F p.1 p.2) →
      Continuous (fun x => boxIntegralC d (F x))
  | 0, F, hF => by
    have h0 : Continuous (fun x => F x Fin.elim0) := hF.comp (continuous_id.prodMk continuous_const)
    simpa [boxIntegralC] using h0
  | d + 1, F, hF => by
    have hcons : Continuous (fun p : (X × ℝ) × (Fin d → ℝ) => F p.1.1 (Fin.cons p.1.2 p.2)) :=
      hF.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_finCons (continuous_snd.comp continuous_fst) continuous_snd))
    have ih := boxIntegralC_continuous_param (X := X × ℝ) d
      (F := fun y v => F y.1 (Fin.cons y.2 v)) hcons
    have ih' : Continuous (Function.uncurry fun x t => boxIntegralC d (fun v => F x (Fin.cons t v))) := ih
    simpa [boxIntegralC] using
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x t => boxIntegralC d (fun v => F x (Fin.cons t v))) ih' (-Real.pi) Real.pi

theorem boxIntegralReal_mono :
    ∀ (d : ℕ) {f g : (Fin d → ℝ) → ℝ}, Continuous f → Continuous g →
      (∀ t ∈ boxSet d, f t ≤ g t) →
      boxIntegralReal d f ≤ boxIntegralReal d g
  | 0, f, g, _, _, hfg => by
    exact hfg Fin.elim0 (fun i _ => i.elim0)
  | d + 1, f, g, hf, hg, hfg => by
    dsimp [boxIntegralReal]
    have hF_cont : Continuous (fun t => boxIntegralReal d (fun v => f (Fin.cons t v))) :=
      boxIntegralReal_continuous_param (X := ℝ) d (hf.comp (continuous_finCons continuous_fst continuous_snd))
    have hG_cont : Continuous (fun t => boxIntegralReal d (fun v => g (Fin.cons t v))) :=
      boxIntegralReal_continuous_param (X := ℝ) d (hg.comp (continuous_finCons continuous_fst continuous_snd))
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hF_cont.intervalIntegrable _ _) (hG_cont.intervalIntegrable _ _) fun t ht => ?_
    exact boxIntegralReal_mono d (hf.comp (continuous_finCons continuous_const continuous_id))
      (hg.comp (continuous_finCons continuous_const continuous_id)) fun v hv => hfg (Fin.cons t v) (boxSet_cons ht hv)

theorem boxIntegralReal_add :
    ∀ (d : ℕ) {f g : (Fin d → ℝ) → ℝ}, Continuous f → Continuous g →
      boxIntegralReal d (fun t => f t + g t) = boxIntegralReal d f + boxIntegralReal d g
  | 0, f, g, _, _ => rfl
  | d + 1, f, g, hf, hg => by
    dsimp [boxIntegralReal]
    have hinner : (fun t => boxIntegralReal d (fun v => f (Fin.cons t v) + g (Fin.cons t v))) =
        fun t => boxIntegralReal d (fun v => f (Fin.cons t v)) + boxIntegralReal d (fun v => g (Fin.cons t v)) := by
      ext t
      exact boxIntegralReal_add d (hf.comp (continuous_finCons continuous_const continuous_id))
        (hg.comp (continuous_finCons continuous_const continuous_id))
    rw [hinner]
    have hF_cont : Continuous (fun t => boxIntegralReal d (fun v => f (Fin.cons t v))) :=
      boxIntegralReal_continuous_param (X := ℝ) d (hf.comp (continuous_finCons continuous_fst continuous_snd))
    have hG_cont : Continuous (fun t => boxIntegralReal d (fun v => g (Fin.cons t v))) :=
      boxIntegralReal_continuous_param (X := ℝ) d (hg.comp (continuous_finCons continuous_fst continuous_snd))
    exact intervalIntegral.integral_add (hF_cont.intervalIntegrable _ _) (hG_cont.intervalIntegrable _ _)

theorem boxIntegralReal_const :
    ∀ (d : ℕ) (c : ℝ), boxIntegralReal d (fun _ => c) = (2 * Real.pi) ^ d * c
  | 0, c => by simp [boxIntegralReal]
  | d + 1, c => by
    dsimp [boxIntegralReal]
    simp_rw [boxIntegralReal_const d c]
    rw [intervalIntegral.integral_const, sub_neg_eq_add]
    ring

end
end CollatzAnalytic

/- APAF Bioinformatics | ChernoffExpTail.lean | Approved | 2026-12-07 -/
