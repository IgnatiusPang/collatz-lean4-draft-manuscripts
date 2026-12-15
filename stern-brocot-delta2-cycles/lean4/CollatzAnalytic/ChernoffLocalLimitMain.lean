/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ChernoffDiscretePMF
import CollatzAnalytic.ChernoffExpTail
import CollatzAnalytic.ChernoffBoxIntegral
import CollatzAnalytic.ChernoffLocalLimit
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
# `CollatzAnalytic.ChernoffLocalLimitMain`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology
noncomputable section
open Classical

/-- **Tao (2022), Lemma 2.2 (i) (`chern`)**: Local pointwise Chernoff bound
    `ℙ(v₁ + ... + v_n = L) ≪ (max n 1)^(-d/2) G_n(c₁ |L - n μ|)` for every
    non-degenerate exponentially-tailed distribution `p` on `ℤ^d` (`d ≥ 1`). -/
theorem tao_lemma_2_2_pointwise {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (hnd : IsNonDegenerate p) :
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∀ (n : ℕ) (L : Fin d → ℤ),
      pmfConv p n L ≤
        C₁ * (max n 1 : ℝ) ^ (-(d : ℝ) / 2) *
          taoG n (c₁ * vecL2Norm (fun i => (L i : ℝ) - (n : ℝ) * pmfMean p i)) := by
  obtain ⟨lam1, C_mgf, c_quad, ε₀, δ₁, hlam1, hlam1₀, hC_mgf, hc_quad, hε₀, hδ₁, hunif⟩ :=
    tilted_uniform_bound hd hp htail hnd
  obtain ⟨C_tail, hC_tail, htail_rpow⟩ := exp_neg_le_rpow_neg_half hε₀ d
  let C_box : ℝ := ((2 * Real.exp 1) / Real.sqrt c_quad) ^ d + (2 * Real.pi) ^ d * C_tail
  let C₁ : ℝ := max 1 ((2 * Real.pi) ^ (-(d : ℝ)) * C_box)
  let c₁ : ℝ := min (lam1 / 2) (1 / (2 * Real.sqrt C_mgf))
  have hc₁ : 0 < c₁ := lt_min (half_pos hlam1) (div_pos zero_lt_one (by positivity))
  refine ⟨c₁, C₁, hc₁, by positivity, fun n L => ?_⟩
  let Δ : Fin d → ℝ := fun i => (L i : ℝ) - (n : ℝ) * pmfMean p i
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · -- Base case `n = 0`: `pmfConv p 0 L` is `1` at `0` and `0` elsewhere.
    rcases eq_or_ne L 0 with rfl | hL0
    · have hΔ0 : Δ = 0 := by ext i; simp [Δ]
      simp only [pmfConv, ↓reduceIte, Nat.cast_zero, Nat.max_eq_right (Nat.zero_le 1)]
      have hG0 : taoG 0 (c₁ * vecL2Norm Δ) = 1 := by simp [hΔ0, vecL2Norm, taoG]
      change 1 ≤ C₁ * (1 : ℝ) ^ (-(d : ℝ) / 2) * taoG 0 (c₁ * vecL2Norm Δ)
      rw [hG0, Real.one_rpow, mul_one, mul_one]
      exact le_max_left _ _
    · simp only [pmfConv, if_neg hL0]
      exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)) (taoG_nonneg 0 _)
  · -- Inductive/Fourier case `n ≥ 1`:
    have hn_eq : (max n 1 : ℝ) = (n : ℝ) := by exact_mod_cast max_eq_left hn_pos
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    -- Step A: For any `lam` with `vecL2Norm lam ≤ lam1`, bound `pmfConv p n L * exp(lam · Δ)` via `boxIntegralReal`.
    have hFourier_step : ∀ lam : Fin d → ℝ, vecL2Norm lam ≤ lam1 →
        pmfConv p n L * Real.exp (vecDot lam Δ) ≤
          ((2 * Real.pi) ^ (-(d : ℝ)) * C_box) * (n : ℝ) ^ (-(d : ℝ) / 2) *
            Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) := by
      intro lam hlam
      have hlam₀ : vecL2Norm lam ≤ c₀ / (4 * (max d 1 : ℝ)) := le_trans hlam hlam1₀
      have hinv := tilted_fourier_inversion_bound hp htail hlam₀ n L
      have hnorm_pull : pmfConv p n L * Real.exp (vecDot lam Δ) =
          Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) *
            (pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) := by
        have hsub : vecDot lam Δ = -(n : ℝ) * vecDot lam (pmfMean p) + vecDot lam (fun i => (L i : ℝ)) := by
          unfold Δ; rw [vecDot_sub, vecDot_smul_right]; ring
        rw [hsub, Real.exp_add]; ring
      have hbox_pt : ∀ t ∈ boxSet d,
          Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) * ‖tiltedChar p lam t‖ ^ n ≤
            Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) *
              (Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2) + Real.exp (-(n : ℝ) * ε₀)) := by
        intro t ht
        have hbase := hunif lam hlam t ht
        have hpow : Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) * ‖tiltedChar p lam t‖ ^ n ≤
            Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) *
              (if vecL2Norm t ≤ δ₁ then Real.exp (-c_quad * vecL2Norm t ^ 2) else Real.exp (-ε₀)) ^ n := by
          have hpow0 := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) hbase n
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul] at hpow0
          have h1 : (n : ℝ) * (-vecDot lam (pmfMean p)) = -(n : ℝ) * vecDot lam (pmfMean p) := by ring
          have h2 : (n : ℝ) * (C_mgf * vecL2Norm lam ^ 2) = (n : ℝ) * C_mgf * vecL2Norm lam ^ 2 := by ring
          rwa [h1, h2] at hpow0
        refine le_trans hpow (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
        split_ifs
        · rw [← Real.exp_nat_mul]
          have h1 : (n : ℝ) * (-c_quad * vecL2Norm t ^ 2) = -(n : ℝ) * c_quad * vecL2Norm t ^ 2 := by ring
          rw [h1]; exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [← Real.exp_nat_mul]
          have h1 : (n : ℝ) * (-ε₀) = -(n : ℝ) * ε₀ := by ring
          rw [h1]; exact le_add_of_nonneg_left (Real.exp_pos _).le
      -- Integrate the split bound over `boxSet d`.
      have hcont_lhs : Continuous fun t : Fin d → ℝ =>
          Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) * ‖tiltedChar p lam t‖ ^ n :=
        continuous_const.mul ((tiltedChar_continuous_t hp htail hlam₀).norm.pow n)
      have hnorm_cont : Continuous fun t : Fin d → ℝ => vecL2Norm t ^ 2 := by
        have hsq : (fun t : Fin d → ℝ => vecL2Norm t ^ 2) = fun t => ∑ i : Fin d, (t i) ^ 2 := by
          ext t; exact vecL2Norm_sq t
        rw [hsq]
        exact continuous_finSum Finset.univ fun i _ => (continuous_apply i).pow 2
      have hcont_g : Continuous fun t : Fin d → ℝ => Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2) :=
        Real.continuous_exp.comp (continuous_const.mul hnorm_cont)
      have hcont_sum : Continuous fun t : Fin d → ℝ =>
          Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) *
            (Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2) + Real.exp (-(n : ℝ) * ε₀)) :=
        continuous_const.mul (hcont_g.add continuous_const)
      have hbox_mono := boxIntegralReal_mono d hcont_lhs hcont_sum hbox_pt
      have hbox_g : boxIntegralReal d (fun t => Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2)) ≤
          ((2 * Real.exp 1) / Real.sqrt c_quad) ^ d * (n : ℝ) ^ (-(d : ℝ) / 2) := by
        have hprod_fn : (fun t : Fin d → ℝ => Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2)) =
            fun t => ∏ i : Fin d, Real.exp (-((n : ℝ) * c_quad) * (t i) ^ 2) := by
          ext t; rw [vecL2Norm_sq, Finset.mul_sum, Real.exp_sum]
          refine Finset.prod_congr rfl fun i _ => by congr 1; ring
        rw [hprod_fn, boxIntegralReal_prod d (fun _ s => Real.exp (-((n : ℝ) * c_quad) * s ^ 2))
          (fun _ => Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))]
        have h1d : ∫ s in (-Real.pi)..Real.pi, Real.exp (-((n : ℝ) * c_quad) * s ^ 2) ≤
            (2 * Real.exp 1) / Real.sqrt ((n : ℝ) * c_quad) :=
          gaussian_1d_integral_bound (mul_pos hn_pos_r hc_quad)
        have h1d_eq : (2 * Real.exp 1) / Real.sqrt ((n : ℝ) * c_quad) =
            ((2 * Real.exp 1) / Real.sqrt c_quad) * (n : ℝ) ^ (-(1 : ℝ) / 2) := by
          rw [Real.sqrt_mul hn_pos_r.le, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
            Real.rpow_neg hn_pos_r.le, ← Real.sqrt_eq_rpow]
          ring
        have hpow_r : (((2 * Real.exp 1) / Real.sqrt c_quad) * (n : ℝ) ^ (-(1 : ℝ) / 2)) ^ d =
            ((2 * Real.exp 1) / Real.sqrt c_quad) ^ d * (n : ℝ) ^ (-(d : ℝ) / 2) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 : ℝ) / 2)) d, ← Real.rpow_mul hn_pos_r.le]
          congr 2; ring
        rw [← hpow_r]
        calc ∏ _i : Fin d, ∫ s in (-Real.pi)..Real.pi, Real.exp (-((n : ℝ) * c_quad) * s ^ 2)
            ≤ ∏ _i : Fin d, (((2 * Real.exp 1) / Real.sqrt c_quad) * (n : ℝ) ^ (-(1 : ℝ) / 2)) :=
                Finset.prod_le_prod₀ (fun _ _ => intervalIntegral.integral_nonneg
                  (by linarith [Real.pi_pos]) fun _ _ => Real.exp_pos _ |>.le) fun _ _ =>
                  le_trans h1d (le_of_eq h1d_eq)
          _ = (((2 * Real.exp 1) / Real.sqrt c_quad) * (n : ℝ) ^ (-(1 : ℝ) / 2)) ^ d := by
                simp [Finset.prod_const]
      have hbox_tail : boxIntegralReal d (fun _ => Real.exp (-(n : ℝ) * ε₀)) ≤
          ((2 * Real.pi) ^ d * C_tail) * (n : ℝ) ^ (-(d : ℝ) / 2) := by
        rw [boxIntegralReal_const]
        have := htail_rpow n hn_pos
        calc (2 * Real.pi) ^ d * Real.exp (-(n : ℝ) * ε₀)
            ≤ (2 * Real.pi) ^ d * (C_tail * (n : ℝ) ^ (-(d : ℝ) / 2)) := by gcongr
          _ = ((2 * Real.pi) ^ d * C_tail) * (n : ℝ) ^ (-(d : ℝ) / 2) := by ring
      have hbox_rhs_eq : boxIntegralReal d (fun t =>
            Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) *
              (Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2) + Real.exp (-(n : ℝ) * ε₀))) =
          Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) *
            (boxIntegralReal d (fun t => Real.exp (-(n : ℝ) * c_quad * vecL2Norm t ^ 2)) +
              boxIntegralReal d (fun _ => Real.exp (-(n : ℝ) * ε₀))) := by
        rw [boxIntegralReal_const_mul, boxIntegralReal_add d hcont_g continuous_const]
      rw [hbox_rhs_eq] at hbox_mono
      have hnorm_box_le : boxIntegralReal d (fun t =>
            Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) * ‖tiltedChar p lam t‖ ^ n) ≤
          Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) * (C_box * (n : ℝ) ^ (-(d : ℝ) / 2)) := by
        refine le_trans hbox_mono ?_
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _ |>.le)
        dsimp [C_box]; linarith
      rw [boxIntegralReal_const_mul] at hnorm_box_le
      calc pmfConv p n L * Real.exp (vecDot lam Δ)
          = Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) *
              (pmfConv p n L * Real.exp (vecDot lam (fun i => (L i : ℝ)))) := hnorm_pull
        _ ≤ Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) *
              ((2 * Real.pi) ^ (-(d : ℝ)) * boxIntegralReal d (fun t => ‖tiltedChar p lam t‖ ^ n)) := by
              gcongr
        _ = (2 * Real.pi) ^ (-(d : ℝ)) *
              (Real.exp (-(n : ℝ) * vecDot lam (pmfMean p)) * boxIntegralReal d (fun t => ‖tiltedChar p lam t‖ ^ n)) := by
              ring
        _ ≤ (2 * Real.pi) ^ (-(d : ℝ)) * (Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) *
              (C_box * (n : ℝ) ^ (-(d : ℝ) / 2))) := by gcongr
        _ = ((2 * Real.pi) ^ (-(d : ℝ)) * C_box) * (n : ℝ) ^ (-(d : ℝ) / 2) *
              Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2) := by ring
    -- Step B: Optimize `lam := -s • Δ`!
    rw [hn_eq]
    rcases le_or_gt (vecL2Norm Δ) (2 * (n : ℝ) * C_mgf * lam1) with hsmall | hlarge
    · -- Small/moderate deviation: choose `lam = +(1 / (2 * n * C_mgf)) • Δ`.
      let s : ℝ := 1 / (2 * (n : ℝ) * C_mgf)
      have hs_pos : 0 < s := by positivity
      let lam : Fin d → ℝ := fun i => s * Δ i
      have hlam_norm : vecL2Norm lam ≤ lam1 := by
        rw [vecL2Norm_smul, abs_of_pos hs_pos]
        calc s * vecL2Norm Δ ≤ s * (2 * (n : ℝ) * C_mgf * lam1) := by gcongr
          _ = lam1 := by dsimp [s]; field_simp [hn_pos_r.ne', hC_mgf.ne']
      have hdot_lam : vecDot lam Δ = s * vecL2Norm Δ ^ 2 := by
        unfold lam vecDot
        have hsum : (∑ i : Fin d, s * Δ i * Δ i) = s * ∑ i : Fin d, Δ i ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum, ← vecL2Norm_sq Δ]
      have hlam_sq : vecL2Norm lam ^ 2 = s ^ 2 * vecL2Norm Δ ^ 2 := by
        rw [vecL2Norm_smul, abs_of_pos hs_pos, mul_pow]
      have hf := hFourier_step lam hlam_norm
      have hexp_shift : pmfConv p n L ≤ ((2 * Real.pi) ^ (-(d : ℝ)) * C_box) * (n : ℝ) ^ (-(d : ℝ) / 2) *
          Real.exp (-vecDot lam Δ + (n : ℝ) * C_mgf * vecL2Norm lam ^ 2) := by
        have hpos_exp : 0 < Real.exp (vecDot lam Δ) := Real.exp_pos _
        calc pmfConv p n L
            = (pmfConv p n L * Real.exp (vecDot lam Δ)) * Real.exp (-vecDot lam Δ) := by
                rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ (((2 * Real.pi) ^ (-(d : ℝ)) * C_box) * (n : ℝ) ^ (-(d : ℝ) / 2) *
                Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2)) * Real.exp (-vecDot lam Δ) := by gcongr
          _ = _ := by rw [mul_assoc _ _ (Real.exp (-vecDot lam Δ)), ← Real.exp_add]; ring_nf
      have hexp_val : -vecDot lam Δ + (n : ℝ) * C_mgf * vecL2Norm lam ^ 2 ≤
          -((c₁ * vecL2Norm Δ) ^ 2 / (n : ℝ)) := by
        rw [hdot_lam, hlam_sq]
        have hc1_sq : c₁ ^ 2 ≤ 1 / (4 * C_mgf) := by
          have : c₁ ≤ 1 / (2 * Real.sqrt C_mgf) := min_le_right _ _
          have := pow_le_pow_left₀ hc₁.le this 2
          rwa [div_pow, one_pow, mul_pow, Real.sq_sqrt hC_mgf.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
        have h_lhs_eq : -(s * vecL2Norm Δ ^ 2) + (n : ℝ) * C_mgf * (s ^ 2 * vecL2Norm Δ ^ 2) =
            -(1 / (4 * C_mgf)) * (vecL2Norm Δ ^ 2 / (n : ℝ)) := by
          dsimp [s]; field_simp [hn_pos_r.ne', hC_mgf.ne']; ring
        have h_rhs_le : (c₁ * vecL2Norm Δ) ^ 2 / (n : ℝ) ≤ (1 / (4 * C_mgf)) * (vecL2Norm Δ ^ 2 / (n : ℝ)) := by
          rw [mul_pow]
          have : c₁ ^ 2 * vecL2Norm Δ ^ 2 ≤ (1 / (4 * C_mgf)) * vecL2Norm Δ ^ 2 := by gcongr
          calc c₁ ^ 2 * vecL2Norm Δ ^ 2 / (n : ℝ) ≤ (1 / (4 * C_mgf)) * vecL2Norm Δ ^ 2 / (n : ℝ) := by gcongr
            _ = (1 / (4 * C_mgf)) * (vecL2Norm Δ ^ 2 / (n : ℝ)) := by ring
        linarith
      have hG_bd : Real.exp (-vecDot lam Δ + (n : ℝ) * C_mgf * vecL2Norm lam ^ 2) ≤
          taoG n (c₁ * vecL2Norm Δ) := by
        refine le_trans (Real.exp_le_exp.mpr hexp_val) ?_
        unfold taoG
        simp only [Nat.ne_of_gt hn_pos, ↓reduceIte]
        linarith [Real.exp_pos (-|c₁ * vecL2Norm Δ|)]
      exact le_trans hexp_shift (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        hG_bd (Real.exp_pos _).le
        (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    · -- Large deviation: choose `lam = +(lam1 / ‖Δ‖) • Δ`.
      have hΔ_pos : 0 < vecL2Norm Δ := by linarith [show 0 < 2 * (n : ℝ) * C_mgf * lam1 by positivity]
      let s : ℝ := lam1 / vecL2Norm Δ
      have hs_pos : 0 < s := div_pos hlam1 hΔ_pos
      let lam : Fin d → ℝ := fun i => s * Δ i
      have hlam_norm : vecL2Norm lam = lam1 := by
        rw [vecL2Norm_smul, abs_of_pos hs_pos]
        dsimp [s]; field_simp [hΔ_pos.ne']
      have hdot_lam : vecDot lam Δ = lam1 * vecL2Norm Δ := by
        unfold lam vecDot
        have hsum : (∑ i : Fin d, s * Δ i * Δ i) = s * ∑ i : Fin d, Δ i ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum, ← vecL2Norm_sq Δ]
        dsimp [s]; field_simp [hΔ_pos.ne']
      have hf := hFourier_step lam hlam_norm.le
      have hexp_shift : pmfConv p n L ≤ ((2 * Real.pi) ^ (-(d : ℝ)) * C_box) * (n : ℝ) ^ (-(d : ℝ) / 2) *
          Real.exp (-vecDot lam Δ + (n : ℝ) * C_mgf * vecL2Norm lam ^ 2) := by
        calc pmfConv p n L
            = (pmfConv p n L * Real.exp (vecDot lam Δ)) * Real.exp (-vecDot lam Δ) := by
                rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          _ ≤ (((2 * Real.pi) ^ (-(d : ℝ)) * C_box) * (n : ℝ) ^ (-(d : ℝ) / 2) *
                Real.exp ((n : ℝ) * C_mgf * vecL2Norm lam ^ 2)) * Real.exp (-vecDot lam Δ) := by gcongr
          _ = _ := by rw [mul_assoc _ _ (Real.exp (-vecDot lam Δ)), ← Real.exp_add]; ring_nf
      have hexp_val : -vecDot lam Δ + (n : ℝ) * C_mgf * vecL2Norm lam ^ 2 ≤ -(c₁ * vecL2Norm Δ) := by
        rw [hdot_lam, hlam_norm]
        have hlin : (n : ℝ) * C_mgf * lam1 ^ 2 ≤ (lam1 / 2) * vecL2Norm Δ := by nlinarith
        have hc1_le : c₁ ≤ lam1 / 2 := min_le_left _ _
        have hc1_lin : c₁ * vecL2Norm Δ ≤ (lam1 / 2) * vecL2Norm Δ := by gcongr
        linarith
      have hG_bd : Real.exp (-vecDot lam Δ + (n : ℝ) * C_mgf * vecL2Norm lam ^ 2) ≤
          taoG n (c₁ * vecL2Norm Δ) := by
        refine le_trans (Real.exp_le_exp.mpr hexp_val) ?_
        unfold taoG
        simp only [Nat.ne_of_gt hn_pos, ↓reduceIte, abs_of_nonneg (mul_nonneg hc₁.le hΔ_pos.le)]
        linarith [Real.exp_pos (-((c₁ * vecL2Norm Δ) ^ 2 / (n : ℝ)))]
      exact le_trans hexp_shift (mul_le_mul
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        hG_bd (Real.exp_pos _).le
        (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)))

end
end CollatzAnalytic

/- APAF Bioinformatics | ChernoffLocalLimitMain.lean | Approved | 2026-12-07 -/
