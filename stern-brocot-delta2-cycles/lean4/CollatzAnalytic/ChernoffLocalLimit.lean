/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ChernoffDiscretePMF
import CollatzAnalytic.ChernoffExpTail
import CollatzAnalytic.ChernoffBoxIntegral
import CollatzAnalytic.ChernoffTiltedFourier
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
# `CollatzAnalytic.ChernoffLocalLimit`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology
noncomputable section
open Classical

private theorem diffD_sub_tsum_le {d : ℕ} (p q : (Fin d → ℤ) → ℝ) (t : Fin d → ℝ) (B : ℝ)
    (hdiff_p_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
      p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))))
    (hdiff_q_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
      q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))))
    (hle : ∑' x : (Fin d → ℤ) × (Fin d → ℤ),
        (p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) -
         q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))))) ≤ B) :
    diffD p t - diffD q t ≤ B := by
  unfold diffD
  rwa [← hdiff_p_sum.tsum_sub hdiff_q_sum]

/-- Uniform normalized tilted characteristic bound across `‖λ‖ ≤ lam1` and `t ∈ [-π, π]^d`. -/
theorem tilted_uniform_bound {d : ℕ} (hd : 1 ≤ d) {p : (Fin d → ℤ) → ℝ} {c₀ C₀ : ℝ}
    (hp : IsDiscretePMF d p) (htail : HasExpTail p c₀ C₀) (hnd : IsNonDegenerate p) :
    ∃ lam1 C_mgf c_quad ε₀ δ₁ : ℝ,
      0 < lam1 ∧ lam1 ≤ c₀ / (4 * (max d 1 : ℝ)) ∧ 0 < C_mgf ∧ 0 < c_quad ∧ 0 < ε₀ ∧ 0 < δ₁ ∧
      ∀ lam : Fin d → ℝ, vecL2Norm lam ≤ lam1 → ∀ t : Fin d → ℝ, t ∈ boxSet d →
        Real.exp (-vecDot lam (pmfMean p)) * ‖tiltedChar p lam t‖ ≤
          Real.exp (C_mgf * vecL2Norm lam ^ 2) *
            (if vecL2Norm t ≤ δ₁ then Real.exp (-c_quad * vecL2Norm t ^ 2) else Real.exp (-ε₀)) := by
  obtain ⟨C_mgf, hC_mgf, hmgf⟩ := centered_mgf_quad_bound hp htail
  obtain ⟨δ₁, c_quad0, hδ₁, hc_quad0, hnear⟩ := diffD_quad_lower_near hd hp htail hnd
  obtain ⟨ε₀, hε₀_pos, _, haway⟩ := char_strict_lt_one_away hd hp htail hnd hδ₁
  let lam0 : ℝ := c₀ / (4 * (max d 1 : ℝ))
  have hm_pos : (0 : ℝ) < (max d 1 : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  have hlam0 : 0 < lam0 := div_pos htail.1 (by positivity)
  let Mμ : ℝ := vecL2Norm (pmfMean p)
  -- Linear perturbation bound `|q(λ,v) - p(v)| ≤ ‖λ‖ * K_lin(v)` and `|q(λ,v) q(λ,w) - p(v) p(w)|`.
  let K₁ : (Fin d → ℤ) → ℝ := fun v =>
    C₀ * Real.exp (-(c₀ / 2) * intVecL2Norm v) * ((d : ℝ) * (intVecL2Norm v + Mμ) * Real.exp ((d : ℝ) * lam0 * Mμ))
  let h34 : ℝ := 3 * c₀ / 4
  have hK₁_sum : Summable K₁ := by
    have hs0 := (latticeShell_summable (d := d) (half_pos htail.1)).mul_left (C₀ * (d : ℝ) * Mμ * Real.exp ((d : ℝ) * lam0 * Mμ))
    have hs1 := (summable_pow_mul_exp_neg (d := d) (half_pos htail.1) 1).mul_left (C₀ * (d : ℝ) * Real.exp ((d : ℝ) * lam0 * Mμ))
    convert hs1.add hs0 using 1
    ext v; dsimp [K₁]; ring
  let C_Z : ℝ := ∑' v : Fin d → ℤ, K₁ v
  have hC_Z_nn : 0 ≤ C_Z := tsum_nonneg fun v =>
    mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)))
        (Real.exp_pos _ |>.le))
  -- For `|D(λ,t) - D(0,t)| ≤ C_D * ‖λ‖ * ‖t‖²`:
  let g₂ : (Fin d → ℤ) → ℝ := fun v =>
    C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm v) * (intVecL2Norm v ^ 2 + 1) * (intVecL2Norm v + Mμ + 1) *
      Real.exp ((d : ℝ) * lam0 * Mμ)
  have hg₂_sum : Summable g₂ := by
    have hc4 : (0 : ℝ) < c₀ / 4 := by linarith [htail.1]
    have s0 := (latticeShell_summable (d := d) hc4).mul_left (C₀ * Real.exp ((d : ℝ) * lam0 * Mμ) * (Mμ + 1))
    have s1 := (summable_pow_mul_exp_neg (d := d) hc4 1).mul_left (C₀ * Real.exp ((d : ℝ) * lam0 * Mμ))
    have s2 := (summable_pow_mul_exp_neg (d := d) hc4 2).mul_left (C₀ * Real.exp ((d : ℝ) * lam0 * Mμ) * (Mμ + 1))
    have s3 := (summable_pow_mul_exp_neg (d := d) hc4 3).mul_left (C₀ * Real.exp ((d : ℝ) * lam0 * Mμ))
    convert ((s3.add s2).add (s1.add s0)) using 1
    ext v; dsimp [g₂]; ring
  have hg₂_nn : ∀ v, 0 ≤ g₂ v := fun v => by
    dsimp [g₂]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
      (add_nonneg (sq_nonneg _) zero_le_one)) (add_nonneg (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)) zero_le_one))
      (Real.exp_pos _ |>.le)
  let C_D : ℝ := (2 * (d : ℝ) ^ 3) * ∑' x : (Fin d → ℤ) × (Fin d → ℤ), g₂ x.1 * g₂ x.2
  have hC_D_nn : 0 ≤ C_D := mul_nonneg (by positivity) (tsum_nonneg fun x => mul_nonneg (hg₂_nn x.1) (hg₂_nn x.2))
  let lam1 : ℝ := min lam0 (min (1 / Real.sqrt (4 * C_mgf)) (min (c_quad0 / (2 * max C_D 1)) (ε₀ / (2 * max C_Z 1))))
  have hlam1_pos : 0 < lam1 := lt_min hlam0 (lt_min (div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos (by norm_num) hC_mgf)))
    (lt_min (div_pos hc_quad0 (mul_pos two_pos (lt_max_of_lt_right zero_lt_one)))
      (div_pos hε₀_pos (mul_pos two_pos (lt_max_of_lt_right zero_lt_one)))))
  have hlam1_le₀ : lam1 ≤ lam0 := min_le_left _ _
  refine ⟨lam1, C_mgf, c_quad0 / 8, ε₀ / 2, δ₁, hlam1_pos, hlam1_le₀, hC_mgf, div_pos hc_quad0 (by norm_num),
    half_pos hε₀_pos, hδ₁, fun lam hlam t ht => ?_⟩
  have hlam₀ : vecL2Norm lam ≤ lam0 := le_trans hlam hlam1_le₀
  let q : (Fin d → ℤ) → ℝ := fun v => p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i))
  have hq_nn : ∀ v, 0 ≤ q v := fun v => mul_nonneg (hp.nonneg v) (Real.exp_pos _ |>.le)
  have hq_sum : Summable q := ((tilted_term_summable hp htail hlam₀).mul_left (Real.exp (-vecDot lam (pmfMean p)))).congr fun v => by
    dsimp [q]
    rw [vecDot_sub, sub_eq_neg_add, Real.exp_add]; ring
  have hQ_eq : ∑' v, q v = Real.exp (-vecDot lam (pmfMean p)) * realMGF p lam := by
    unfold realMGF
    rw [← (tilted_term_summable hp htail hlam₀).tsum_mul_left]
    refine tsum_congr fun v => ?_
    dsimp [q]
    rw [vecDot_sub, sub_eq_neg_add, Real.exp_add]; ring
  have hz_eq : Real.exp (-vecDot lam (pmfMean p)) * ‖tiltedChar p lam t‖ =
      ‖∑' v : Fin d → ℤ, (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))‖ := by
    have hpull : tiltedChar p lam t =
        (Real.exp (vecDot lam (pmfMean p)) : ℂ) *
          ∑' v : Fin d → ℤ, (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) := by
      have hsum_c : Summable fun v : Fin d → ℤ =>
          (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) :=
        Summable.of_norm_bounded hq_sum fun v => by
          rw [norm_mul, Complex.norm_real, norm_exp_I_mul_real, mul_one, Real.norm_of_nonneg (hq_nn v)]
      rw [← hsum_c.tsum_mul_left]
      unfold tiltedChar
      refine tsum_congr fun v => ?_
      dsimp [q]
      have hadd : vecDot lam (pmfMean p) + vecDot lam (fun i => (v i : ℝ) - pmfMean p i) =
          vecDot lam (fun i => (v i : ℝ)) := by
        rw [vecDot_sub]; ring
      have h1 : (Real.exp (vecDot lam (pmfMean p)) : ℂ) *
          ((p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) : ℝ) : ℂ) =
          ((p v * Real.exp (vecDot lam (fun i => (v i : ℝ))) : ℝ) : ℂ) := by
        norm_cast
        rw [mul_left_comm, ← Real.exp_add, hadd]
      rw [← mul_assoc, h1, ← Complex.ofReal_mul]
    rw [hpull, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hQ_le : ∑' v, q v ≤ 1 + C_mgf * vecL2Norm lam ^ 2 := by
    rw [hQ_eq]; exact hmgf lam hlam₀
  have hQ_exp : ∑' v, q v ≤ Real.exp (C_mgf * vecL2Norm lam ^ 2) :=
    le_trans hQ_le (by linarith [Real.add_one_le_exp (C_mgf * vecL2Norm lam ^ 2)])
  have hq_diff_pt : ∀ v : Fin d → ℤ, |q v - p v| ≤ vecL2Norm lam * K₁ v := by
    intro v
    dsimp [q, K₁]
    have hfactor : p v * Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) - p v =
        p v * (Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) - 1) := by ring
    rw [hfactor, abs_mul, abs_of_nonneg (hp.nonneg v)]
    have hy := abs_exp_sub_one_le (vecDot lam (fun i => (v i : ℝ) - pmfMean p i))
    have hdot : |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)| ≤
        (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) := by
      have hsub : vecDot lam (fun i => (v i : ℝ) - pmfMean p i) =
          vecDot lam (fun i => (v i : ℝ)) - vecDot lam (pmfMean p) := vecDot_sub _ _ _
      calc |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)|
          ≤ |vecDot lam (fun i => (v i : ℝ))| + |vecDot lam (pmfMean p)| := by rw [hsub]; exact abs_sub _ _
        _ ≤ (d : ℝ) * vecL2Norm lam * intVecL2Norm v + (d : ℝ) * vecL2Norm lam * Mμ :=
              add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
        _ = (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) := by ring
    have hexp_abs : Real.exp |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)| ≤
        Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v) := by
      refine Real.exp_le_exp.mpr ?_
      have hsub : vecDot lam (fun i => (v i : ℝ) - pmfMean p i) =
          vecDot lam (fun i => (v i : ℝ)) - vecDot lam (pmfMean p) := vecDot_sub _ _ _
      have hd_le_m : (d : ℝ) ≤ (max d 1 : ℝ) := by exact_mod_cast le_max_left d 1
      have h1 : (d : ℝ) * vecL2Norm lam * intVecL2Norm v ≤ (c₀ / 4) * intVecL2Norm v := by
        calc (d : ℝ) * vecL2Norm lam * intVecL2Norm v
            ≤ (max d 1 : ℝ) * lam0 * intVecL2Norm v :=
              mul_le_mul_of_nonneg_right (mul_le_mul hd_le_m hlam₀ (vecL2Norm_nonneg _) hm_pos.le) (vecL2Norm_nonneg _)
          _ = (c₀ / 4) * intVecL2Norm v := by dsimp [lam0]; field_simp [hm_pos.ne']
      have h2 : (d : ℝ) * vecL2Norm lam * Mμ ≤ (d : ℝ) * lam0 * Mμ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam₀ (Nat.cast_nonneg _)) (vecL2Norm_nonneg _)
      calc |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)|
          ≤ |vecDot lam (fun i => (v i : ℝ))| + |vecDot lam (pmfMean p)| := by rw [hsub]; exact abs_sub _ _
        _ ≤ (c₀ / 4) * intVecL2Norm v + (d : ℝ) * lam0 * Mμ := add_le_add (le_trans (vecDot_abs_le _ _) h1)
              (le_trans (vecDot_abs_le _ _) h2)
        _ = (d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v := by ring
    have hdm_nn : 0 ≤ (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (vecL2Norm_nonneg _)) (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _))
    calc p v * |Real.exp (vecDot lam (fun i => (v i : ℝ) - pmfMean p i)) - 1|
        ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm v)) *
            (((d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ)) *
              Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v)) := by
            refine mul_le_mul (htail.2.2 v) (le_trans hy (mul_le_mul hdot hexp_abs (Real.exp_pos _ |>.le) hdm_nn))
              (abs_nonneg _) (mul_nonneg htail.2.1.le (Real.exp_pos _ |>.le))
      _ = vecL2Norm lam * (C₀ * (Real.exp (-c₀ * intVecL2Norm v) * Real.exp ((c₀ / 4) * intVecL2Norm v)) *
            ((d : ℝ) * (intVecL2Norm v + Mμ) * Real.exp ((d : ℝ) * lam0 * Mμ))) := by
            rw [Real.exp_add]; ring
      _ ≤ vecL2Norm lam * (C₀ * Real.exp (-(c₀ / 2) * intVecL2Norm v) *
            ((d : ℝ) * (intVecL2Norm v + Mμ) * Real.exp ((d : ℝ) * lam0 * Mμ))) := by
            rw [← Real.exp_add]
            have hex : -c₀ * intVecL2Norm v + (c₀ / 4) * intVecL2Norm v ≤ -(c₀ / 2) * intVecL2Norm v := by
              have hcv : 0 ≤ c₀ * intVecL2Norm v := mul_nonneg htail.1.le (vecL2Norm_nonneg _)
              linarith only [hcv]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) htail.2.1.le)
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)))
                  (Real.exp_pos _).le))
              (vecL2Norm_nonneg lam)
  rw [hz_eq]
  split_ifs with ht_near
  · -- Near origin: `‖z(λ, t)‖² = Q(λ)² - diffD(q, t)` and `|diffD(q,t) - diffD(p,t)| ≤ C_D * ‖λ‖ * ‖t‖²`.
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      char_norm_sq_eq hq_nn hq_sum t]
    have hdiff_near := hnear t ht_near
    -- Pointwise bound on `|q(v)q(w) - p(v)p(w)| * (1 - cos(t·(v-w)))`.
    let Δ₂ : (Fin d → ℤ) × (Fin d → ℤ) → ℝ := fun x =>
      vecDot lam (fun i => (x.1 i : ℝ) - pmfMean p i) + vecDot lam (fun i => (x.2 i : ℝ) - pmfMean p i)
    have hD_diff : diffD p t - diffD q t ≤ (c_quad0 / 2) * vecL2Norm t ^ 2 := by
      have hp_sum : Summable p := hp.summable
      have hdiff_p_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
          p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) :=
        Summable.of_nonneg_of_le (fun x => mul_nonneg (mul_nonneg (hp.nonneg _) (hp.nonneg _)) (sub_nonneg.mpr (Real.cos_le_one _)))
          (fun x => by
            have hle2 : 1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ≤ 2 := by
              linarith only [Real.neg_one_le_cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))]
            exact le_trans (mul_le_mul_of_nonneg_left hle2 (mul_nonneg (hp.nonneg _) (hp.nonneg _)))
              (le_of_eq (by ring)))
          ((summable_prod_mul_of_nonneg hp.nonneg hp.nonneg hp_sum hp_sum).mul_left 2)
      have hdiff_q_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
          q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) :=
        Summable.of_nonneg_of_le (fun x => mul_nonneg (mul_nonneg (hq_nn _) (hq_nn _)) (sub_nonneg.mpr (Real.cos_le_one _)))
          (fun x => by
            have hle2 : 1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ≤ 2 := by
              linarith only [Real.neg_one_le_cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))]
            exact le_trans (mul_le_mul_of_nonneg_left hle2 (mul_nonneg (hq_nn _) (hq_nn _)))
              (le_of_eq (by ring)))
          ((summable_prod_mul_of_nonneg hq_nn hq_nn hq_sum hq_sum).mul_left 2)
      have hdom_sum : Summable fun x : (Fin d → ℤ) × (Fin d → ℤ) =>
          (vecL2Norm lam * vecL2Norm t ^ 2 * (2 * (d : ℝ) ^ 3)) * (g₂ x.1 * g₂ x.2) :=
        (summable_prod_mul_of_nonneg hg₂_nn hg₂_nn hg₂_sum hg₂_sum).mul_left _
      have hpt : ∀ x : (Fin d → ℤ) × (Fin d → ℤ),
          p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) -
            q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) ≤
          (vecL2Norm lam * vecL2Norm t ^ 2 * (2 * (d : ℝ) ^ 3)) * (g₂ x.1 * g₂ x.2) := by
        intro x
        have hfac : p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) -
            q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) =
            p x.1 * p x.2 * (1 - Real.exp (Δ₂ x)) * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) := by
          dsimp [q, Δ₂]; rw [Real.exp_add]; ring
        rw [hfac]
        have hcos_nn : 0 ≤ 1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) :=
          sub_nonneg.mpr (Real.cos_le_one _)
        have hcos_ub : 1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ≤
            (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
          have h1 := one_sub_cos_le_sq_div_two (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))
          have hdot : |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))| ≤
              (d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2) := by
            have hsub : vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)) =
                vecDot t (fun i => (x.1 i : ℝ)) - vecDot t (fun i => (x.2 i : ℝ)) := vecDot_sub _ _ _
            calc |vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))|
                ≤ |vecDot t (fun i => (x.1 i : ℝ))| + |vecDot t (fun i => (x.2 i : ℝ))| := by
                    rw [hsub]; exact abs_sub _ _
              _ ≤ (d : ℝ) * vecL2Norm t * intVecL2Norm x.1 + (d : ℝ) * vecL2Norm t * intVecL2Norm x.2 :=
                    add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
              _ = (d : ℝ) * vecL2Norm t * (intVecL2Norm x.1 + intVecL2Norm x.2) := by ring
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hdot 2
          rw [sq_abs] at hsq
          have h2 : (intVecL2Norm x.1 + intVecL2Norm x.2) ^ 2 ≤ 2 * (intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2) := by
            nlinarith only [sq_nonneg (intVecL2Norm x.1 - intVecL2Norm x.2)]
          have h3 : intVecL2Norm x.1 ^ 2 + intVecL2Norm x.2 ^ 2 ≤
              (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1) := by
            nlinarith only [sq_nonneg (intVecL2Norm x.1), sq_nonneg (intVecL2Norm x.2)]
          have hd2t : 0 ≤ (d : ℝ) ^ 2 * vecL2Norm t ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
          have hsq' : (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))) ^ 2 ≤
              (d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (2 * ((intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1))) :=
            le_trans hsq (le_trans (le_of_eq (by ring))
              (mul_le_mul_of_nonneg_left (le_trans h2 (mul_le_mul_of_nonneg_left h3 two_pos.le)) hd2t))
          linarith only [h1, hsq']
        have hexp_diff' : |1 - Real.exp (Δ₂ x)| ≤ |Δ₂ x| * Real.exp |Δ₂ x| := by
          rw [abs_sub_comm]; exact abs_exp_sub_one_le (Δ₂ x)
        have hΔ₂_bd : |Δ₂ x| ≤ (d : ℝ) * vecL2Norm lam * (intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1) := by
          have hdot_v : ∀ v : Fin d → ℤ, |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)| ≤
              (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) := fun v => by
            have hsub : vecDot lam (fun i => (v i : ℝ) - pmfMean p i) =
                vecDot lam (fun i => (v i : ℝ)) - vecDot lam (pmfMean p) := vecDot_sub _ _ _
            calc |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)|
                ≤ |vecDot lam (fun i => (v i : ℝ))| + |vecDot lam (pmfMean p)| := by rw [hsub]; exact abs_sub _ _
              _ ≤ (d : ℝ) * vecL2Norm lam * intVecL2Norm v + (d : ℝ) * vecL2Norm lam * Mμ :=
                    add_le_add (vecDot_abs_le _ _) (vecDot_abs_le _ _)
              _ = (d : ℝ) * vecL2Norm lam * (intVecL2Norm v + Mμ) := by ring
          have h1 := hdot_v x.1
          have h2 := hdot_v x.2
          have hadd_sum : (intVecL2Norm x.1 + Mμ) + (intVecL2Norm x.2 + Mμ) ≤
              (intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1) := by
            have hMμ_nn : 0 ≤ Mμ := vecL2Norm_nonneg _
            have hx1_nn : 0 ≤ intVecL2Norm x.1 := vecL2Norm_nonneg _
            have hx2_nn : 0 ≤ intVecL2Norm x.2 := vecL2Norm_nonneg _
            nlinarith only [hMμ_nn, hx1_nn, hx2_nn]
          calc |Δ₂ x| ≤ |vecDot lam (fun i => (x.1 i : ℝ) - pmfMean p i)| +
                |vecDot lam (fun i => (x.2 i : ℝ) - pmfMean p i)| := abs_add_le _ _
            _ ≤ (d : ℝ) * vecL2Norm lam * ((intVecL2Norm x.1 + Mμ) + (intVecL2Norm x.2 + Mμ)) := by linarith only [h1, h2]
            _ ≤ (d : ℝ) * vecL2Norm lam * ((intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1)) :=
                mul_le_mul_of_nonneg_left hadd_sum (mul_nonneg (Nat.cast_nonneg _) (vecL2Norm_nonneg _))
            _ = (d : ℝ) * vecL2Norm lam * (intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1) := by ring
        have hexp_Δ₂ : Real.exp |Δ₂ x| ≤
            Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.1) *
            Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.2) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hterm : ∀ v : Fin d → ℤ, |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)| ≤
              (d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v := by
            intro v
            have hsub : vecDot lam (fun i => (v i : ℝ) - pmfMean p i) =
                vecDot lam (fun i => (v i : ℝ)) - vecDot lam (pmfMean p) := vecDot_sub _ _ _
            have hd_le_m : (d : ℝ) ≤ (max d 1 : ℝ) := by exact_mod_cast (le_max_left d 1 : d ≤ max d 1)
            have h1 : (d : ℝ) * vecL2Norm lam * intVecL2Norm v ≤ (c₀ / 4) * intVecL2Norm v := by
              calc (d : ℝ) * vecL2Norm lam * intVecL2Norm v
                  ≤ (max d 1 : ℝ) * lam0 * intVecL2Norm v :=
                    mul_le_mul_of_nonneg_right (mul_le_mul hd_le_m hlam₀ (vecL2Norm_nonneg _) hm_pos.le) (vecL2Norm_nonneg _)
                _ = (c₀ / 4) * intVecL2Norm v := by dsimp [lam0]; field_simp [hm_pos.ne']
            have h2 : (d : ℝ) * vecL2Norm lam * Mμ ≤ (d : ℝ) * lam0 * Mμ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam₀ (Nat.cast_nonneg _)) (vecL2Norm_nonneg _)
            calc |vecDot lam (fun i => (v i : ℝ) - pmfMean p i)|
                ≤ |vecDot lam (fun i => (v i : ℝ))| + |vecDot lam (pmfMean p)| := by rw [hsub]; exact abs_sub _ _
              _ ≤ (c₀ / 4) * intVecL2Norm v + (d : ℝ) * lam0 * Mμ :=
                    add_le_add (le_trans (vecDot_abs_le _ _) h1) (le_trans (vecDot_abs_le _ _) h2)
              _ = (d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v := by ring
          calc |Δ₂ x| ≤ |vecDot lam (fun i => (x.1 i : ℝ) - pmfMean p i)| +
                |vecDot lam (fun i => (x.2 i : ℝ) - pmfMean p i)| := abs_add_le _ _
            _ ≤ ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.1) +
                  ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.2) := add_le_add (hterm x.1) (hterm x.2)
            _ = _ := by ring
        have hp_prod : p x.1 * p x.2 * Real.exp |Δ₂ x| ≤
            (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.1) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
            (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.2) * Real.exp ((d : ℝ) * lam0 * Mμ)) := by
          have hv : ∀ v : Fin d → ℤ,
              p v * Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v) ≤
                C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm v) * Real.exp ((d : ℝ) * lam0 * Mμ) := fun v => by
            calc p v * Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm v)
                ≤ (C₀ * Real.exp (-c₀ * intVecL2Norm v)) *
                    (Real.exp ((d : ℝ) * lam0 * Mμ) * Real.exp ((c₀ / 4) * intVecL2Norm v)) := by
                    rw [← Real.exp_add]
                    exact mul_le_mul_of_nonneg_right (htail.2.2 v) (Real.exp_pos _).le
              _ = C₀ * (Real.exp (-c₀ * intVecL2Norm v + (c₀ / 4) * intVecL2Norm v)) * Real.exp ((d : ℝ) * lam0 * Mμ) := by
                    rw [Real.exp_add]; ring
              _ ≤ C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm v) * Real.exp ((d : ℝ) * lam0 * Mμ) := by
                    have hcv : 0 ≤ c₀ * intVecL2Norm v := mul_nonneg htail.1.le (vecL2Norm_nonneg _)
                    have hexp_le : Real.exp (-c₀ * intVecL2Norm v + (c₀ / 4) * intVecL2Norm v) ≤
                        Real.exp (-(c₀ / 4) * intVecL2Norm v) := Real.exp_le_exp.mpr (by linarith only [hcv])
                    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le htail.2.1.le) (Real.exp_pos _).le
          calc p x.1 * p x.2 * Real.exp |Δ₂ x|
              ≤ p x.1 * p x.2 * (Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.1) *
                  Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.2)) :=
                  mul_le_mul_of_nonneg_left hexp_Δ₂ (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2))
            _ = (p x.1 * Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.1)) *
                  (p x.2 * Real.exp ((d : ℝ) * lam0 * Mμ + (c₀ / 4) * intVecL2Norm x.2)) := by ring
            _ ≤ _ := mul_le_mul (hv x.1) (hv x.2)
                  (mul_nonneg (hp.nonneg x.2) (Real.exp_pos _).le)
                  (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _).le) (Real.exp_pos _).le)
        have h1_rhs_nn : 0 ≤ (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.1) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
            (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.2) * Real.exp ((d : ℝ) * lam0 * Mμ)) :=
          mul_nonneg (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _).le) (Real.exp_pos _).le)
            (mul_nonneg (mul_nonneg htail.2.1.le (Real.exp_pos _).le) (Real.exp_pos _).le)
        have hd3_nn : 0 ≤ (vecL2Norm lam * vecL2Norm t ^ 2 * (d : ℝ) ^ 3) * (g₂ x.1 * g₂ x.2) :=
          mul_nonneg (mul_nonneg (mul_nonneg (vecL2Norm_nonneg _) (sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _))
            (mul_nonneg (hg₂_nn x.1) (hg₂_nn x.2))
        have hd3_prod_nn : 0 ≤
            (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.1) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
            (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.2) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
            ((d : ℝ) * vecL2Norm lam * (intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1)) :=
          mul_nonneg h1_rhs_nn (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (vecL2Norm_nonneg _))
            (add_nonneg (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)) zero_le_one))
            (add_nonneg (add_nonneg (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)) zero_le_one))
        have heq_g2 : (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.1) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
            (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.2) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
            ((d : ℝ) * vecL2Norm lam * (intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1)) *
            ((d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1)) =
            (vecL2Norm lam * vecL2Norm t ^ 2 * (d : ℝ) ^ 3) * (g₂ x.1 * g₂ x.2) := by
          dsimp [g₂]; ring
        have hd3_le : (vecL2Norm lam * vecL2Norm t ^ 2 * (d : ℝ) ^ 3) * (g₂ x.1 * g₂ x.2) ≤
            (vecL2Norm lam * vecL2Norm t ^ 2 * (2 * (d : ℝ) ^ 3)) * (g₂ x.1 * g₂ x.2) := by
          have hd3_le2 : (d : ℝ) ^ 3 ≤ 2 * (d : ℝ) ^ 3 := by linarith only [pow_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) 3]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hd3_le2 (mul_nonneg (vecL2Norm_nonneg _) (sq_nonneg _)))
            (mul_nonneg (hg₂_nn x.1) (hg₂_nn x.2))
        calc p x.1 * p x.2 * (1 - Real.exp (Δ₂ x)) * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))))
            ≤ p x.1 * p x.2 * |1 - Real.exp (Δ₂ x)| * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2))) hcos_nn
          _ ≤ (p x.1 * p x.2 * Real.exp |Δ₂ x|) * |Δ₂ x| * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) := by
                have hA := mul_le_mul_of_nonneg_left hexp_diff' (mul_nonneg (hp.nonneg x.1) (hp.nonneg x.2))
                have hB := mul_le_mul_of_nonneg_right hA hcos_nn
                exact hB.trans_eq (by ring)
          _ ≤ ((C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.1) * Real.exp ((d : ℝ) * lam0 * Mμ)) *
                (C₀ * Real.exp (-(c₀ / 4) * intVecL2Norm x.2) * Real.exp ((d : ℝ) * lam0 * Mμ))) *
                ((d : ℝ) * vecL2Norm lam * (intVecL2Norm x.1 + Mμ + 1) * (intVecL2Norm x.2 + Mμ + 1)) *
                ((d : ℝ) ^ 2 * vecL2Norm t ^ 2 * (intVecL2Norm x.1 ^ 2 + 1) * (intVecL2Norm x.2 ^ 2 + 1)) :=
                mul_le_mul (mul_le_mul hp_prod hΔ₂_bd (abs_nonneg _) h1_rhs_nn) hcos_ub hcos_nn hd3_prod_nn
          _ = (vecL2Norm lam * vecL2Norm t ^ 2 * (d : ℝ) ^ 3) * (g₂ x.1 * g₂ x.2) := heq_g2
          _ ≤ (vecL2Norm lam * vecL2Norm t ^ 2 * (2 * (d : ℝ) ^ 3)) * (g₂ x.1 * g₂ x.2) := hd3_le
      have hsub_le : ∑' x : (Fin d → ℤ) × (Fin d → ℤ),
          (p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) -
           q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ))))) ≤
          (c_quad0 / 2) * vecL2Norm t ^ 2 := by
        calc ∑' x : (Fin d → ℤ) × (Fin d → ℤ),
              (p x.1 * p x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))) -
               q x.1 * q x.2 * (1 - Real.cos (vecDot t (fun i => (x.1 i : ℝ) - (x.2 i : ℝ)))))
            ≤ ∑' x : (Fin d → ℤ) × (Fin d → ℤ),
                (vecL2Norm lam * vecL2Norm t ^ 2 * (2 * (d : ℝ) ^ 3)) * (g₂ x.1 * g₂ x.2) :=
                (hdiff_p_sum.sub hdiff_q_sum).tsum_le_tsum hpt hdom_sum
          _ = vecL2Norm lam * vecL2Norm t ^ 2 * C_D := by
                rw [(summable_prod_mul_of_nonneg hg₂_nn hg₂_nn hg₂_sum hg₂_sum).tsum_mul_left]
                dsimp [C_D]; ring
          _ ≤ (c_quad0 / (2 * max C_D 1)) * vecL2Norm t ^ 2 * C_D := by
                have hlam_CD : vecL2Norm lam ≤ c_quad0 / (2 * max C_D 1) :=
                  le_trans hlam (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hlam_CD (sq_nonneg _)) hC_D_nn
          _ ≤ (c_quad0 / 2) * vecL2Norm t ^ 2 := by
                have hCD_le : C_D ≤ max C_D 1 := le_max_left _ _
                have hm1 : (0 : ℝ) < max C_D 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
                calc (c_quad0 / (2 * max C_D 1)) * vecL2Norm t ^ 2 * C_D
                    ≤ (c_quad0 / (2 * max C_D 1)) * vecL2Norm t ^ 2 * max C_D 1 :=
                        mul_le_mul_of_nonneg_left hCD_le (mul_nonneg (div_nonneg hc_quad0.le (mul_nonneg two_pos.le hm1.le)) (sq_nonneg _))
                  _ = (c_quad0 / 2) * vecL2Norm t ^ 2 := by field_simp [hm1.ne']
      exact diffD_sub_tsum_le p q t ((c_quad0 / 2) * vecL2Norm t ^ 2) hdiff_p_sum hdiff_q_sum hsub_le
    have hdiff_q_ge : (c_quad0 / 2) * vecL2Norm t ^ 2 ≤ diffD q t := by linarith only [hdiff_near, hD_diff]
    have hQ_le_54 : (∑' v, q v) ≤ 5 / 4 := by
      have hlam_mgf : vecL2Norm lam ≤ 1 / Real.sqrt (4 * C_mgf) :=
        le_trans hlam (le_trans (min_le_right _ _) (min_le_left _ _))
      have hsq : vecL2Norm lam ^ 2 ≤ 1 / (4 * C_mgf) := by
        have := pow_le_pow_left₀ (vecL2Norm_nonneg _) hlam_mgf 2
        rwa [div_pow, one_pow, Real.sq_sqrt (mul_pos (by norm_num) hC_mgf).le] at this
      have hCm_le : C_mgf * vecL2Norm lam ^ 2 ≤ 1 / 4 := by
        calc C_mgf * vecL2Norm lam ^ 2 ≤ C_mgf * (1 / (4 * C_mgf)) := mul_le_mul_of_nonneg_left hsq hC_mgf.le
          _ = 1 / 4 := by field_simp [hC_mgf.ne']
      linarith only [hQ_le, hCm_le]
    have hQ_sq_le_2 : (∑' v, q v) ^ 2 ≤ 2 := by
      have hnn : 0 ≤ ∑' v, q v := tsum_nonneg hq_nn
      nlinarith only [hnn, hQ_le_54]
    have hquad_exp : (∑' v, q v) ^ 2 - (c_quad0 / 2) * vecL2Norm t ^ 2 ≤
        (∑' v, q v) ^ 2 * Real.exp (-(c_quad0 / 4) * vecL2Norm t ^ 2) := by
      have h1 : 1 - (c_quad0 / 4) * vecL2Norm t ^ 2 ≤ Real.exp (-(c_quad0 / 4) * vecL2Norm t ^ 2) := by
        linarith only [Real.add_one_le_exp (-(c_quad0 / 4) * vecL2Norm t ^ 2)]
      have hcq_nn : 0 ≤ (c_quad0 / 4) * vecL2Norm t ^ 2 :=
        mul_nonneg (div_nonneg hc_quad0.le (by norm_num)) (sq_nonneg _)
      have h2' : (∑' v, q v) ^ 2 * ((c_quad0 / 4) * vecL2Norm t ^ 2) ≤ 2 * ((c_quad0 / 4) * vecL2Norm t ^ 2) :=
        mul_le_mul_of_nonneg_right hQ_sq_le_2 hcq_nn
      have h2 : (∑' v, q v) ^ 2 * (1 - (c_quad0 / 4) * vecL2Norm t ^ 2) =
          (∑' v, q v) ^ 2 - (∑' v, q v) ^ 2 * ((c_quad0 / 4) * vecL2Norm t ^ 2) := by ring
      calc (∑' v, q v) ^ 2 - (c_quad0 / 2) * vecL2Norm t ^ 2
          ≤ (∑' v, q v) ^ 2 * (1 - (c_quad0 / 4) * vecL2Norm t ^ 2) := by rw [h2]; linarith only [h2']
        _ ≤ (∑' v, q v) ^ 2 * Real.exp (-(c_quad0 / 4) * vecL2Norm t ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    have hRHS_sq : (Real.exp (C_mgf * vecL2Norm lam ^ 2) * Real.exp (-(c_quad0 / 8) * vecL2Norm t ^ 2)) ^ 2 =
        Real.exp (C_mgf * vecL2Norm lam ^ 2) ^ 2 * Real.exp (-(c_quad0 / 4) * vecL2Norm t ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul (-(c_quad0 / 8) * vecL2Norm t ^ 2) 2]
      congr 1; congr 1; ring
    rw [hRHS_sq]
    have hQ2_exp : (∑' v, q v) ^ 2 ≤ Real.exp (C_mgf * vecL2Norm lam ^ 2) ^ 2 :=
      pow_le_pow_left₀ (tsum_nonneg hq_nn) hQ_exp 2
    calc (∑' v, q v) ^ 2 - diffD q t
        ≤ (∑' v, q v) ^ 2 - (c_quad0 / 2) * vecL2Norm t ^ 2 := by linarith only [hdiff_q_ge]
      _ ≤ (∑' v, q v) ^ 2 * Real.exp (-(c_quad0 / 4) * vecL2Norm t ^ 2) := hquad_exp
      _ ≤ Real.exp (C_mgf * vecL2Norm lam ^ 2) ^ 2 * Real.exp (-(c_quad0 / 4) * vecL2Norm t ^ 2) :=
            mul_le_mul_of_nonneg_right hQ2_exp (Real.exp_pos _).le
  · -- Away from origin: `‖z(λ, t) - z(0, t)‖ ≤ C_Z * ‖λ‖ ≤ ε₀ / 2`.
    have ht_ge : δ₁ ≤ vecL2Norm t := le_of_not_ge ht_near
    have haway0 := haway t ht ht_ge
    let z0 : ℂ := tiltedChar p 0 t
    have hz0_eq : z0 = ∑' v : Fin d → ℤ, (p v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) := by
      unfold z0 tiltedChar; simp [vecDot]
    let zLam : ℂ := ∑' v : Fin d → ℤ, (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))
    have hp_sum : Summable p := hp.summable
    have hzLam_sum : Summable fun v : Fin d → ℤ => (q v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) :=
      Summable.of_norm_bounded hq_sum fun v => by
        rw [norm_mul, Complex.norm_real, norm_exp_I_mul_real, mul_one, Real.norm_of_nonneg (hq_nn v)]
    have hz0_sum : Summable fun v : Fin d → ℤ => (p v : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) :=
      Summable.of_norm_bounded hp_sum fun v => by
        rw [norm_mul, Complex.norm_real, norm_exp_I_mul_real, mul_one, Real.norm_of_nonneg (hp.nonneg v)]
    have hdiff_z : ‖zLam - z0‖ ≤ ε₀ / 2 := by
      have hsub_eq : zLam - z0 =
          ∑' v : Fin d → ℤ, ((q v - p v : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) := by
        dsimp [zLam]
        rw [hz0_eq, ← hzLam_sum.tsum_sub hz0_sum]
        refine tsum_congr fun v => by push_cast; ring
      rw [hsub_eq]
      have hterm_norm : ∀ v : Fin d → ℤ,
          ‖((q v - p v : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))‖ ≤ vecL2Norm lam * K₁ v := by
        intro v
        rw [norm_mul, Complex.norm_real, norm_exp_I_mul_real, mul_one, Real.norm_eq_abs]
        exact hq_diff_pt v
      have hsum_c : Summable fun v : Fin d → ℤ =>
          ((q v - p v : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ)))) :=
        Summable.of_norm_bounded (hK₁_sum.mul_left (vecL2Norm lam)) hterm_norm
      have hlam_CZ : vecL2Norm lam ≤ ε₀ / (2 * max C_Z 1) :=
        le_trans hlam (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      calc ‖∑' v, ((q v - p v : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))‖
          ≤ ∑' v, ‖((q v - p v : ℝ) : ℂ) * Complex.exp (Complex.I * ↑(vecDot t (fun i => (v i : ℝ))))‖ :=
              norm_tsum_le_tsum_norm hsum_c.norm
        _ ≤ ∑' v, vecL2Norm lam * K₁ v := hsum_c.norm.tsum_le_tsum hterm_norm (hK₁_sum.mul_left _)
        _ = vecL2Norm lam * C_Z := hK₁_sum.tsum_mul_left _
        _ ≤ (ε₀ / (2 * max C_Z 1)) * C_Z := by gcongr
        _ ≤ (ε₀ / (2 * max C_Z 1)) * max C_Z 1 := by gcongr; exact le_max_left _ _
        _ = ε₀ / 2 := by
              have hm1 : (0 : ℝ) < max C_Z 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
              field_simp [hm1.ne']
    have htri : ‖zLam‖ ≤ ‖z0‖ + ‖zLam - z0‖ := by
      calc ‖zLam‖ = ‖z0 + (zLam - z0)‖ := by ring_nf
        _ ≤ ‖z0‖ + ‖zLam - z0‖ := norm_add_le _ _
    have hzLam_exp : ‖zLam‖ ≤ Real.exp (-(ε₀ / 2)) := by
      calc ‖zLam‖ ≤ ‖z0‖ + ‖zLam - z0‖ := htri
        _ ≤ (1 - ε₀) + ε₀ / 2 := add_le_add haway0 hdiff_z
        _ = 1 - ε₀ / 2 := by ring
        _ ≤ Real.exp (-(ε₀ / 2)) := by linarith [Real.add_one_le_exp (-(ε₀ / 2))]
    have hone_le : 1 ≤ Real.exp (C_mgf * vecL2Norm lam ^ 2) :=
      Real.one_le_exp (mul_nonneg hC_mgf.le (sq_nonneg _))
    calc ‖zLam‖ ≤ 1 * Real.exp (-(ε₀ / 2)) := by linarith
      _ ≤ Real.exp (C_mgf * vecL2Norm lam ^ 2) * Real.exp (-(ε₀ / 2)) := by gcongr

/-- Elementary 1D Gaussian integral bound `∫_{-π}^{π} exp(-a t²) dt ≤ 2 e / √a` for `a > 0`. -/
theorem gaussian_1d_integral_bound {a : ℝ} (ha : 0 < a) :
    ∫ t in (-Real.pi)..Real.pi, Real.exp (-a * t ^ 2) ≤ (2 * Real.exp 1) / Real.sqrt a := by
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hdom : ∀ t : ℝ, Real.exp (-a * t ^ 2) ≤ Real.exp (1 - Real.sqrt a * |t|) := by
    intro t
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (Real.sqrt a * |t| - 1 / 2) ^ 2 := sq_nonneg _
    have hsqa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    have hmul : (Real.sqrt a * |t|) ^ 2 = a * t ^ 2 := by
      rw [mul_pow, hsqa2, sq_abs]
    nlinarith
  have hmono : ∫ t in (-Real.pi)..Real.pi, Real.exp (-a * t ^ 2) ≤
      ∫ t in (-Real.pi)..Real.pi, Real.exp (1 - Real.sqrt a * |t|) := by
    have hcont1 : Continuous fun t : ℝ => Real.exp (-a * t ^ 2) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))
    have hcont2 : Continuous fun t : ℝ => Real.exp (1 - Real.sqrt a * |t|) :=
      Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul continuous_abs))
    exact intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _) fun t _ => hdom t
  have hcont2 : Continuous fun t : ℝ => Real.exp (1 - Real.sqrt a * |t|) :=
    Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul continuous_abs))
  have hsplit : ∫ t in (-Real.pi)..Real.pi, Real.exp (1 - Real.sqrt a * |t|) =
      (∫ t in (-Real.pi)..0, Real.exp (1 - Real.sqrt a * |t|)) +
      (∫ t in (0 : ℝ)..Real.pi, Real.exp (1 - Real.sqrt a * |t|)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont2.intervalIntegrable (-Real.pi) 0)
      (hcont2.intervalIntegrable 0 Real.pi)).symm
  have hint_pos : ∫ t in (0 : ℝ)..Real.pi, Real.exp (1 - Real.sqrt a * |t|) ≤ Real.exp 1 / Real.sqrt a := by
    have hcongr : ∫ t in (0 : ℝ)..Real.pi, Real.exp (1 - Real.sqrt a * |t|) =
        ∫ t in (0 : ℝ)..Real.pi, Real.exp (1 - Real.sqrt a * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have h0 : 0 ≤ t := by
        rcases Set.mem_uIcc.mp ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith [Real.pi_pos]
      rw [abs_of_nonneg h0]
    rw [hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun s : ℝ => -(Real.exp (1 - Real.sqrt a * s) / Real.sqrt a))
          (Real.exp (1 - Real.sqrt a * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 - Real.sqrt a * s) (-Real.sqrt a) t := by
        convert (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul (Real.sqrt a)) using 1
        · ext s; simp
        · ring
      have h2 := (h1.exp.div_const (Real.sqrt a)).neg
      convert h2 using 1
      field_simp [hsqa.ne']
    have hc : Continuous fun t : ℝ => Real.exp (1 - Real.sqrt a * t) :=
      Real.continuous_exp.comp (continuous_const.sub (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable 0 Real.pi)]
    have hnn : 0 ≤ Real.exp (1 - Real.sqrt a * Real.pi) / Real.sqrt a := by positivity
    simp only [mul_zero, sub_zero]
    linarith
  have hint_neg : ∫ t in (-Real.pi)..0, Real.exp (1 - Real.sqrt a * |t|) ≤ Real.exp 1 / Real.sqrt a := by
    have hcongr : ∫ t in (-Real.pi)..0, Real.exp (1 - Real.sqrt a * |t|) =
        ∫ t in (-Real.pi)..0, Real.exp (1 + Real.sqrt a * t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have h0 : t ≤ 0 := by
        rcases Set.mem_uIcc.mp ht with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith [Real.pi_pos]
      rw [abs_of_nonpos h0]; ring_nf
    rw [hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) 0,
        HasDerivAt (fun s : ℝ => Real.exp (1 + Real.sqrt a * s) / Real.sqrt a)
          (Real.exp (1 + Real.sqrt a * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 + Real.sqrt a * s) (Real.sqrt a) t := by
        convert (hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id t).const_mul (Real.sqrt a)) using 1
        · ext s; simp
        · ring
      have h2 := h1.exp.div_const (Real.sqrt a)
      convert h2 using 1
      field_simp [hsqa.ne']
    have hc : Continuous fun t : ℝ => Real.exp (1 + Real.sqrt a * t) :=
      Real.continuous_exp.comp (continuous_const.add (continuous_const.mul continuous_id))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable (-Real.pi) 0)]
    have hnn : 0 ≤ Real.exp (1 + Real.sqrt a * (-Real.pi)) / Real.sqrt a := by positivity
    simp only [mul_zero, add_zero]
    linarith
  have hsum_bd : Real.exp 1 / Real.sqrt a + Real.exp 1 / Real.sqrt a = (2 * Real.exp 1) / Real.sqrt a := by ring
  linarith only [hmono, hsplit, hint_pos, hint_neg, hsum_bd]

/-- Exponential decay beats any polynomial `n^(d/2)`: `exp(-n * ε) ≤ C * n^(-d/2)` for `n ≥ 1`. -/
theorem exp_neg_le_rpow_neg_half {ε : ℝ} (hε : 0 < ε) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      Real.exp (-(n : ℝ) * ε) ≤ C * (n : ℝ) ^ (-(d : ℝ) / 2) := by
  let C : ℝ := (Nat.factorial d : ℝ) / ε ^ d
  have hC : 0 < C := div_pos (by exact_mod_cast Nat.factorial_pos d) (pow_pos hε d)
  refine ⟨max 1 C, by positivity, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ d * ε ^ d ≤ (Nat.factorial d : ℝ) * Real.exp ((n : ℝ) * ε) := by
    have := Real.pow_div_factorial_le_exp ((n : ℝ) * ε) (by positivity) d
    have hfac : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
    rw [div_le_iff₀ hfac] at this
    linarith [show (n : ℝ) ^ d * ε ^ d = ((n : ℝ) * ε) ^ d by rw [mul_pow]]
  have h2 : Real.exp (-(n : ℝ) * ε) ≤ C * (n : ℝ) ^ (-(d : ℝ)) := by
    have hinv : Real.exp (-(n : ℝ) * ε) = (Real.exp ((n : ℝ) * ε))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    have hnd_pos : 0 < (n : ℝ) ^ d := pow_pos hn_pos d
    have hpow_r : (n : ℝ) ^ (-(d : ℝ)) = ((n : ℝ) ^ d)⁻¹ := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast]
    rw [hinv, hpow_r]
    calc (Real.exp ((n : ℝ) * ε))⁻¹
        ≤ ((Nat.factorial d : ℝ) / ((n : ℝ) ^ d * ε ^ d)) := by
            rw [le_div_iff₀ (by positivity)]
            have hexp_pos : 0 < Real.exp ((n : ℝ) * ε) := Real.exp_pos _
            calc (Real.exp ((n : ℝ) * ε))⁻¹ * ((n : ℝ) ^ d * ε ^ d)
                ≤ (Real.exp ((n : ℝ) * ε))⁻¹ * ((Nat.factorial d : ℝ) * Real.exp ((n : ℝ) * ε)) := by gcongr
              _ = (Nat.factorial d : ℝ) := by field_simp [hexp_pos.ne']
      _ = C * ((n : ℝ) ^ d)⁻¹ := by dsimp [C]; ring
  have hrpow_le : (n : ℝ) ^ (-(d : ℝ)) ≤ (n : ℝ) ^ (-(d : ℝ) / 2) := by
    refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  calc Real.exp (-(n : ℝ) * ε)
      ≤ C * (n : ℝ) ^ (-(d : ℝ)) := h2
    _ ≤ max 1 C * (n : ℝ) ^ (-(d : ℝ) / 2) := by
          gcongr; exact le_max_right _ _

end
end CollatzAnalytic

/- APAF Bioinformatics | ChernoffLocalLimit.lean | Approved | 2026-12-07 -/
