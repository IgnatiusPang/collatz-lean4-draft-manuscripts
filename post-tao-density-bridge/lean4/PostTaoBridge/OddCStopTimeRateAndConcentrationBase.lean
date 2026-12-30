/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import PostTaoBridge.OddCTrajectoryTubeAndTerrasBase

/-!
# Stopping-Time Rate Functions & Quadratic KL Bounds (`PT #316` Base)

Foundational definitions and analytic lemmas for `OddCStopTimeConcentrationAndEscapeCore`
(`PT #316`):

1. Critical constants `gammaCritP p = 1 / |log_2 p - 2|` and `deltaMaxP p = |log_4 p - 1|`
   with exact product identity `deltaMaxP p * gammaCritP p = 1 / 2` for `p = 3` and all
   `p ≥ 5`.
2. Global quadratic and linear lower bounds on `kappaEverett (2 + u)` for all `u ≥ 0`:
   `u² / 12` on `[0, 1]` and `u / 6` on `[1, ∞)`.
3. Unified Everett-Terras stopping-time rate functions `psiStopDrop` (`p = 3`) and
   `psiStopEsc` (all odd `p ≥ 5`), exact closed-form derivative
   `(log_2 p - 1) ln(a - 1) - log_2 p ln(a / 2)`, unique zero at `δ * gammaCritP p`,
   strict antitonicity / monotonicity, and globally valid quadratic KL lower bounds
   reusing `PT #314` Base (`kl_lower_le_neg_sq_div_four`).

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCStopTimeRateAndConcentrationBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCKorecOptimalScalingBase
open PostTaoBridge.OddCTrajectoryTubeAndTerrasBase

/-! ## 1. Critical Constants & Unified Everett-Terras Rate Functions -/

/-- Critical stopping-time slope `γ_p = 1 / |log_2 p - 2|`. -/
noncomputable def gammaCritP (p : ℕ) : ℝ :=
  1 / |Real.logb 2 (p : ℝ) - 2|

/-- Maximal admissible power-change exponent `δ_max(p) = |log_4 p - 1|`. -/
noncomputable def deltaMaxP (p : ℕ) : ℝ :=
  |Real.logb 4 (p : ℝ) - 1|

/-- Stopping-time Everett-Terras rate function for `3x + c` drops (`T_{3,c}^t(x) < x^{1 - δ}`). -/
noncomputable def psiStopDrop (δ α : ℝ) : ℝ :=
  α * kappaEverett (Real.logb 2 3 + δ / α)

/-- Stopping-time Everett-Terras rate function for `px + c` escapes (`p ≥ 5`, `T_{p,c}^t(x) > x^{1 + δ}`). -/
noncomputable def psiStopEsc (p : ℕ) (δ α : ℝ) : ℝ :=
  α * kappaEverett (Real.logb 2 (p : ℝ) - δ / α)

private lemma logb_four_eq_half_logb_two (x : ℝ) :
    Real.logb 4 x = Real.logb 2 x / 2 := by
  rw [Real.logb, Real.logb,
    show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
  ring

lemma gammaCritP_three_eq : gammaCritP 3 = 1 / (2 - Real.logb 2 3) := by
  have hlt : Real.logb 2 3 < 2 := by rw [Real.logb]; linarith [p3_log2_bounds.2.1]
  unfold gammaCritP
  rw [Nat.cast_ofNat, abs_of_neg (by linarith : Real.logb 2 3 - 2 < 0)]
  ring

lemma gammaCritP_of_ge5 {p : ℕ} (hp5 : 5 ≤ p) :
    gammaCritP p = 1 / (Real.logb 2 (p : ℝ) - 2) := by
  have hgt : 2 < Real.logb 2 (p : ℝ) := by
    rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths hp5).1]
  unfold gammaCritP
  rw [abs_of_pos (by linarith : 0 < Real.logb 2 (p : ℝ) - 2)]

lemma deltaMaxP_three_eq : deltaMaxP 3 = 1 - Real.logb 4 3 := by
  have hlt : Real.logb 4 3 < 1 := by
    rw [logb_four_eq_half_logb_two, Real.logb]; linarith [p3_log2_bounds.2.1]
  unfold deltaMaxP
  rw [Nat.cast_ofNat, abs_of_neg (by linarith : Real.logb 4 3 - 1 < 0)]
  ring

lemma deltaMaxP_of_ge5 {p : ℕ} (hp5 : 5 ≤ p) :
    deltaMaxP p = Real.logb 4 (p : ℝ) - 1 := by
  have hgt : 1 < Real.logb 4 (p : ℝ) := by
    rw [logb_four_eq_half_logb_two, Real.logb]; linarith [(p5_log2_gt_nine_fourths hp5).1]
  unfold deltaMaxP
  rw [abs_of_pos (by linarith : 0 < Real.logb 4 (p : ℝ) - 1)]

lemma gammaCritP_pos {p : ℕ} (hp : p = 3 ∨ 5 ≤ p) : 0 < gammaCritP p := by
  rcases hp with rfl | hp5
  · rw [gammaCritP_three_eq]; refine div_pos one_pos ?_
    rw [Real.logb]; linarith [p3_log2_bounds.2.1]
  · rw [gammaCritP_of_ge5 hp5]; refine div_pos one_pos ?_
    rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths hp5).1]

lemma deltaMaxP_pos {p : ℕ} (hp : p = 3 ∨ 5 ≤ p) : 0 < deltaMaxP p := by
  rcases hp with rfl | hp5
  · rw [deltaMaxP_three_eq, logb_four_eq_half_logb_two, Real.logb]; linarith [p3_log2_bounds.2.1]
  · rw [deltaMaxP_of_ge5 hp5, logb_four_eq_half_logb_two, Real.logb]
    linarith [(p5_log2_gt_nine_fourths hp5).1]

/-- Exact identity `deltaMaxP p * gammaCritP p = 1 / 2` for `p = 3` and all `p ≥ 5`. -/
lemma deltaMaxP_mul_gammaCritP {p : ℕ} (hp : p = 3 ∨ 5 ≤ p) :
    deltaMaxP p * gammaCritP p = 1 / 2 := by
  rcases hp with rfl | hp5
  · rw [deltaMaxP_three_eq, gammaCritP_three_eq, logb_four_eq_half_logb_two]
    have hne : 2 - Real.logb 2 3 ≠ 0 := by rw [Real.logb]; linarith [p3_log2_bounds.2.1]
    field_simp [hne]
  · rw [deltaMaxP_of_ge5 hp5, gammaCritP_of_ge5 hp5, logb_four_eq_half_logb_two]
    have hne : Real.logb 2 (p : ℝ) - 2 ≠ 0 := by
      rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths hp5).1]
    field_simp [hne]

lemma p3_deltaMax_lt_quarter : deltaMaxP 3 < 1 / 4 := by
  rw [deltaMaxP_three_eq, logb_four_eq_half_logb_two, Real.logb]
  linarith [p3_log2_bounds.1]

lemma p3_two_sub_log2_gt_two_fifths : (2 : ℝ) / 5 < 2 - Real.logb 2 3 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ 5) (by norm_num : (3 : ℝ) ^ 5 < 2 ^ 8)
  rw [Real.log_pow, Real.log_pow] at h; norm_num at h
  rw [Real.logb]
  have : Real.log 3 / Real.log 2 < 8 / 5 := (div_lt_iff₀ hl2).mpr (by linarith)
  linarith

/-! ## 2. Elementary `kappaEverett (2 + u)` Lower Bounds & Rate Derivatives -/

private lemma log_one_add_ge_poly {t : ℝ} (ht0 : 0 ≤ t) :
    t - t ^ 2 / 2 ≤ Real.log (1 + t) := by
  have hd_f : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt (fun y : ℝ => y - y ^ 2 / 2 - Real.log (1 + y)) (1 - x - 1 / (1 + x)) x :=
    fun x hx => by
      have h1 : HasDerivAt (fun y : ℝ => y - y ^ 2 / 2) (1 - ((2 : ℕ) * x ^ 1) / 2) x :=
        (hasDerivAt_id x).sub ((hasDerivAt_pow 2 x).div_const 2)
      have h2 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
        simpa [one_div] using ((hasDerivAt_id x).const_add 1).log (by change 1 + x ≠ 0; linarith)
      convert h1.sub h2 using 1; norm_num
  have hanti : AntitoneOn (fun x : ℝ => x - x ^ 2 / 2 - Real.log (1 + x)) (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun x hx => (hd_f x hx.1).continuousAt.continuousWithinAt)
      (fun x hx => (hd_f x (interior_subset hx).1).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hxm := interior_subset hx
    rw [(hd_f x hxm.1).deriv]
    have hpos : 0 < 1 + x := by linarith [hxm.1]
    have hrew : 1 - x - 1 / (1 + x) = -(x ^ 2) / (1 + x) := by field_simp [hpos.ne']; ring
    rw [hrew]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg x]) hpos.le
  have h := hanti ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  norm_num at h; linarith

private lemma hasDerivAt_kappa_local {a : ℝ} (ha : 1 < a) :
    HasDerivAt kappaEverett (Real.log (2 * (a - 1) / a)) a := by
  have h1 : 0 < a - 1 := by linarith
  have h2 : 0 < a := by linarith
  have ha1 : HasDerivAt (fun x : ℝ => x - 1) 1 a := (hasDerivAt_id a).sub_const 1
  have hsub : HasDerivAt kappaEverett
      ((1 * Real.log (a - 1) + (a - 1) * (1 / (a - 1))) -
        (1 * Real.log (a / 2) + a * ((1 / 2) / (a / 2)))) a :=
    (ha1.mul (ha1.log h1.ne')).sub
      ((hasDerivAt_id a).mul (((hasDerivAt_id a).div_const 2).log (by linarith : a / 2 ≠ 0)))
  have heq : Real.log (2 * (a - 1) / a) =
      (1 * Real.log (a - 1) + (a - 1) * (1 / (a - 1))) -
        (1 * Real.log (a / 2) + a * ((1 / 2) / (a / 2))) := by
    rw [show 2 * (a - 1) / a = (a - 1) / (a / 2) by field_simp [h2.ne'],
      Real.log_div h1.ne' (by positivity)]
    have ha2 : a / 2 ≠ 0 := by linarith
    field_simp [h1.ne', h2.ne', ha2]; ring
  exact heq ▸ hsub

private lemma hasDerivAt_kappa_shift2 {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun x : ℝ => kappaEverett (2 + x)) (Real.log (2 * (1 + t) / (2 + t))) t := by
  have h := (hasDerivAt_kappa_local (by linarith : 1 < 2 + t)).comp t
    ((hasDerivAt_id t).const_add 2)
  have hfun : (kappaEverett ∘ fun x : ℝ => 2 + x) = fun x : ℝ => kappaEverett (2 + x) := rfl
  rw [hfun] at h
  have hval : Real.log (2 * (2 + t - 1) / (2 + t)) * 1 = Real.log (2 * (1 + t) / (2 + t)) := by
    rw [mul_one, show 2 + t - 1 = 1 + t by ring]
  exact hval ▸ h

private lemma hasDerivAt_log_shift2 {t : ℝ} (ht : -1 < t) :
    HasDerivAt (fun x : ℝ => Real.log (2 * (1 + x) / (2 + x))) (1 / ((1 + t) * (2 + t))) t := by
  have h1 : 0 < 1 + t := by linarith
  have h2 : 0 < 2 + t := by linarith
  have hnum : HasDerivAt (fun x : ℝ => 2 * (1 + x)) 2 t := by
    have := ((hasDerivAt_id t).const_add 1).const_mul 2
    rw [mul_one] at this; exact this
  have hden : HasDerivAt (fun x : ℝ => 2 + x) 1 t := (hasDerivAt_id t).const_add 2
  have hq : HasDerivAt (fun x : ℝ => 2 * (1 + x) / (2 + x))
      ((2 * (2 + t) - 2 * (1 + t) * 1) / (2 + t) ^ 2) t := hnum.div hden h2.ne'
  have hlog := hq.log (div_pos (by linarith) h2).ne'
  have hval : (2 * (2 + t) - 2 * (1 + t) * 1) / (2 + t) ^ 2 / (2 * (1 + t) / (2 + t)) =
      1 / ((1 + t) * (2 + t)) := by
    field_simp [h1.ne', h2.ne']; ring
  exact hval ▸ hlog

/-- Global quadratic and linear lower bounds on `kappaEverett (2 + u)` for all `u ≥ 0`:
`u² / 12` on `[0, 1]` and `u / 6` on `[1, ∞)`. -/
lemma kappa_two_add_quad_and_lin_lower :
    (∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ^ 2 / 12 ≤ kappaEverett (2 + u)) ∧
    (∀ u : ℝ, 1 ≤ u → u / 6 ≤ kappaEverett (2 + u)) := by
  have h01 : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ^ 2 / 12 ≤ kappaEverett (2 + u) := fun u hu0 hu1 => by
    let g' : ℝ → ℝ := fun x => Real.log (2 * (1 + x) / (2 + x))
    have hd1 : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun x : ℝ => g' x - x / 6) (1 / ((1 + t) * (2 + t)) - 1 / 6) t := fun t ht =>
      (hasDerivAt_log_shift2 (by linarith)).sub ((hasDerivAt_id t).div_const 6)
    have h1_mono : MonotoneOn (fun x => g' x - x / 6) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht => (hd1 t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (hd1 t (interior_subset ht).1).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have htm := interior_subset ht
      rw [(hd1 t htm.1).deriv]
      have hle : 1 / 6 ≤ 1 / ((1 + t) * (2 + t)) :=
        one_div_le_one_div_of_le (by nlinarith [htm.1]) (by nlinarith [htm.1, htm.2])
      linarith
    have hg'_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, t / 6 ≤ g' t := fun t ht => by
      have h0 := h1_mono ⟨le_rfl, by norm_num⟩ ht ht.1
      have : g' 0 = 0 := by show Real.log (2 * (1 + 0) / (2 + 0)) = 0; norm_num
      linarith
    have hd0 : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun x : ℝ => kappaEverett (2 + x) - x ^ 2 / 12) (g' t - t / 6) t := fun t ht => by
      have h := (hasDerivAt_kappa_shift2 (by linarith)).sub ((hasDerivAt_pow 2 t).div_const 12)
      have hv : g' t - ((2 : ℕ) * t ^ 1) / 12 = g' t - t / 6 := by norm_num; ring
      exact hv ▸ h
    have h0_mono : MonotoneOn (fun x => kappaEverett (2 + x) - x ^ 2 / 12) (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht => (hd0 t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (hd0 t (interior_subset ht).1).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have htm := interior_subset ht
      rw [(hd0 t htm.1).deriv]
      linarith [hg'_ge t htm]
    have hfinal := h0_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
    have hk0 : kappaEverett 2 = 0 := by unfold kappaEverett; norm_num
    change kappaEverett (2 + 0) - 0 ^ 2 / 12 ≤ kappaEverett (2 + u) - u ^ 2 / 12 at hfinal
    rw [add_zero, hk0] at hfinal; norm_num at hfinal; linarith
  have hk3 : (1 : ℝ) / 6 ≤ kappaEverett 3 := by
    have heq : kappaEverett 3 = Real.log (1 + 5 / 27) := by
      unfold kappaEverett
      rw [show (3 : ℝ) - 1 = 2 by norm_num, show (1 : ℝ) + 5 / 27 = 32 / 27 by norm_num,
        Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num),
        show (32 : ℝ) = 2 ^ 5 by norm_num, show (27 : ℝ) = 3 ^ 3 by norm_num,
        Real.log_pow, Real.log_pow]
      push_cast; ring
    rw [heq]; linarith [log_one_add_ge_poly (by norm_num : (0 : ℝ) ≤ 5 / 27)]
  have hln43 : (1 : ℝ) / 4 ≤ Real.log (4 / 3) := by
    rw [show (4 : ℝ) / 3 = 1 + 1 / 3 by norm_num]
    linarith [log_one_add_ge_poly (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have h1inf : ∀ u : ℝ, 1 ≤ u → u / 6 ≤ kappaEverett (2 + u) := fun u hu => by
    have hd : ∀ t : ℝ, 1 ≤ t →
        HasDerivAt (fun x : ℝ => kappaEverett (2 + x) - x / 4)
          (Real.log (2 * (1 + t) / (2 + t)) - 1 / 4) t := fun t ht =>
      (hasDerivAt_kappa_shift2 (by linarith)).sub ((hasDerivAt_id t).div_const 4)
    have hmono : MonotoneOn (fun x => kappaEverett (2 + x) - x / 4) (Set.Icc 1 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 u)
        (fun t ht => (hd t ht.1).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht).1).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have htm := interior_subset ht
      rw [(hd t htm.1).deriv]
      have hq : (4 : ℝ) / 3 ≤ 2 * (1 + t) / (2 + t) := by
        rw [div_le_div_iff₀ (by norm_num) (by linarith [htm.1])]; linarith [htm.1]
      linarith [Real.log_le_log (by norm_num) hq]
    have hfinal := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    change kappaEverett (2 + 1) - 1 / 4 ≤ kappaEverett (2 + u) - u / 4 at hfinal
    rw [show (2 : ℝ) + 1 = 3 by norm_num] at hfinal
    linarith
  exact ⟨h01, h1inf⟩

private lemma hasDerivAt_stop_rate {b δ s α : ℝ}
    (hα : 0 < α) (ha : 1 < b + s * (δ / α)) :
    HasDerivAt (fun x : ℝ => x * kappaEverett (b + s * (δ / x)))
      ((b - 1) * Real.log (b + s * (δ / α) - 1) - b * Real.log ((b + s * (δ / α)) / 2)) α := by
  set a := b + s * (δ / α)
  have hinner : HasDerivAt (fun x : ℝ => b + s * (δ / x)) (-(s * δ / α ^ 2)) α := by
    have hdiv : HasDerivAt (fun x : ℝ => δ / x) (-(δ / α ^ 2)) α := by
      have h := (hasDerivAt_inv hα.ne').const_mul δ
      have hfun : (fun x : ℝ => δ * x⁻¹) = fun x : ℝ => δ / x := by ext x; rw [div_eq_mul_inv]
      have hv : δ * -(α ^ 2)⁻¹ = -(δ / α ^ 2) := by rw [div_eq_mul_inv]; ring
      rwa [hfun, hv] at h
    have hmul := hdiv.const_mul s
    have hadd := hmul.const_add b
    have hv : s * -(δ / α ^ 2) = -(s * δ / α ^ 2) := by ring
    rwa [hv] at hadd
  have hk := (hasDerivAt_kappa_local ha).comp α hinner
  have hprod := (hasDerivAt_id α).mul hk
  have hfun : (id * (kappaEverett ∘ fun x : ℝ => b + s * (δ / x))) =
      fun x : ℝ => x * kappaEverett (b + s * (δ / x)) := rfl
  rw [hfun] at hprod
  have hlog : Real.log (2 * (a - 1) / a) = Real.log (a - 1) - Real.log (a / 2) := by
    rw [show 2 * (a - 1) / a = (a - 1) / (a / 2) by field_simp [(by linarith : a ≠ 0)],
      Real.log_div (by linarith) (by linarith)]
  have hval : 1 * (kappaEverett ∘ fun x : ℝ => b + s * (δ / x)) α +
      id α * (Real.log (2 * (a - 1) / a) * -(s * δ / α ^ 2)) =
      (b - 1) * Real.log (a - 1) - b * Real.log (a / 2) := by
    show 1 * kappaEverett a + α * (Real.log (2 * (a - 1) / a) * -(s * δ / α ^ 2)) = _
    rw [hlog]; unfold kappaEverett
    have hmul : α * (s * δ / α ^ 2) = a - b := by
      dsimp [a]; field_simp [hα.ne']; ring
    have hrew : α * ((Real.log (a - 1) - Real.log (a / 2)) * -(s * δ / α ^ 2)) =
        -(a - b) * (Real.log (a - 1) - Real.log (a / 2)) := by
      calc α * ((Real.log (a - 1) - Real.log (a / 2)) * -(s * δ / α ^ 2))
          = -(α * (s * δ / α ^ 2)) * (Real.log (a - 1) - Real.log (a / 2)) := by ring
        _ = -(a - b) * (Real.log (a - 1) - Real.log (a / 2)) := by rw [hmul]
    linarith [hrew]
  exact hval ▸ hprod

private lemma stop_deriv_sign {b a : ℝ} (hb1 : 1 < b) (ha1 : 1 < a) :
    let d := (b - 1) * Real.log (a - 1) - b * Real.log (a / 2)
    (b < a → a < 2 → 0 < d) ∧
    (b < 2 → b < a → 2 < a → d < 0) ∧
    (2 < b → a < b → a < 2 → d < 0) ∧
    (a < b → 2 < a → 0 < d) := by
  intro d
  let g : ℝ → ℝ := fun x => (b - 1) * Real.log (x - 1) - b * Real.log (x / 2)
  have hdg : ∀ x : ℝ, 1 < x → HasDerivAt g ((b - x) / (x * (x - 1))) x := fun x hx => by
    have h1 : 0 < x - 1 := by linarith
    have h2 : 0 < x := by linarith
    have ha := (((hasDerivAt_id x).sub_const 1).log h1.ne').const_mul (b - 1)
    have hb := (((hasDerivAt_id x).div_const 2).log (by linarith : x / 2 ≠ 0)).const_mul b
    have hsub := ha.sub hb
    have hfun : (fun y : ℝ => (b - 1) * Real.log (id y - 1)) -
        (fun y : ℝ => b * Real.log (id y / 2)) = g := rfl
    rw [hfun] at hsub
    have hval : (b - 1) * (1 / (id x - 1)) - b * ((1 / 2) / (id x / 2)) =
        (b - x) / (x * (x - 1)) := by
      show (b - 1) * (1 / (x - 1)) - b * ((1 / 2) / (x / 2)) = _
      have hx2 : x / 2 ≠ 0 := by linarith
      field_simp [h1.ne', h2.ne', hx2]; ring
    exact hval ▸ hsub
  have hg2 : g 2 = 0 := by show (b - 1) * Real.log (2 - 1) - b * Real.log (2 / 2) = 0; norm_num
  have hanti_gt : StrictAntiOn g (Set.Ici b) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici b)
      (fun x hx => (hdg x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt) ?_
    intro x hx; rw [interior_Ici] at hx
    rw [(hdg x (by linarith [Set.mem_Ioi.mp hx])).deriv]
    exact div_neg_of_neg_of_pos (by linarith [Set.mem_Ioi.mp hx])
      (mul_pos (by linarith [Set.mem_Ioi.mp hx]) (by linarith [Set.mem_Ioi.mp hx]))
  have hmono_lt : StrictMonoOn g (Set.Ioc 1 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 1 b)
      (fun x hx => (hdg x hx.1).continuousAt.continuousWithinAt) ?_
    intro x hx; rw [interior_Ioc] at hx
    rw [(hdg x hx.1).deriv]
    exact div_pos (by linarith [hx.2]) (mul_pos (by linarith [hx.1]) (by linarith [hx.1]))
  refine ⟨fun hba ha2 => by
      have : g 2 < g a := hanti_gt (Set.mem_Ici.mpr hba.le) (Set.mem_Ici.mpr (by linarith)) ha2
      exact hg2 ▸ this,
    fun hb2 hba ha2 => by
      have : g a < g 2 := hanti_gt (Set.mem_Ici.mpr hb2.le) (Set.mem_Ici.mpr hba.le) ha2
      exact hg2 ▸ this,
    fun hb2 hab ha2 => by
      have : g a < g 2 := hmono_lt ⟨ha1, hab.le⟩ ⟨by norm_num, hb2.le⟩ ha2
      exact hg2 ▸ this,
    fun hab ha2 => by
      have : g 2 < g a := hmono_lt ⟨by norm_num, by linarith⟩ ⟨ha1, hab.le⟩ ha2
      exact hg2 ▸ this⟩

/-! ## 3. Headline Rate-Function Theorems (`psiStopDrop`, `psiStopEsc`) -/

/-- Exact properties and global quadratic KL lower bound for `psiStopDrop δ` (`0 < δ < deltaMaxP 3`). -/
theorem psiStopDrop_properties_and_quad_lower {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < deltaMaxP 3) :
    psiStopDrop δ (δ * gammaCritP 3) = 0 ∧
    StrictAntiOn (psiStopDrop δ) (Set.Ioo 0 (δ * gammaCritP 3)) ∧
    StrictMonoOn (psiStopDrop δ) (Set.Ici (δ * gammaCritP 3)) ∧
    (∀ α ∈ Set.Ioc 0 (1 / 2 : ℝ),
      (α - δ * gammaCritP 3) ^ 2 / (6 * gammaCritP 3 ^ 2) ≤ psiStopDrop δ α) := by
  set b := Real.logb 2 3
  set g3 := gammaCritP 3
  have hb1 : 1 < b := by dsimp [b]; rw [Real.logb]; linarith [p3_log2_bounds.1]
  have hb2 : b < 2 := by dsimp [b]; rw [Real.logb]; linarith [p3_log2_bounds.2.1]
  have hg3_eq : g3 = 1 / (2 - b) := gammaCritP_three_eq
  have hg3_gt1 : 1 < g3 := by rw [hg3_eq, one_lt_div (by linarith)]; linarith
  have hdg3_lt : δ * g3 < 1 / 2 := by
    have := mul_lt_mul_of_pos_right hδ1 (gammaCritP_pos (p := 3) (Or.inl rfl))
    linarith [deltaMaxP_mul_gammaCritP (p := 3) (Or.inl rfl)]
  have hdg3_pos : 0 < δ * g3 := mul_pos hδ0 (by linarith)
  have hzero : psiStopDrop δ (δ * g3) = 0 := by
    have ha : b + δ / (δ * g3) = 2 := by
      rw [hg3_eq]; field_simp [hδ0.ne', (show 2 - b ≠ 0 by linarith)]; ring
    show (δ * g3) * kappaEverett (b + δ / (δ * g3)) = 0
    rw [ha, kappaEverett_eq_binary_entropy_and_phase_sign.1, mul_zero]
  have hd_eq : ∀ α : ℝ, 0 < α →
      HasDerivAt (psiStopDrop δ)
        ((b - 1) * Real.log (b + δ / α - 1) - b * Real.log ((b + δ / α) / 2)) α := fun α hα => by
    have h := hasDerivAt_stop_rate (b := b) (δ := δ) (s := 1) (α := α) hα
      (by linarith [div_pos hδ0 hα])
    have hfun : (fun x : ℝ => x * kappaEverett (b + 1 * (δ / x))) = psiStopDrop δ := by
      ext x; simp [psiStopDrop, b]
    rw [hfun] at h
    simpa [one_mul] using h
  have hanti : StrictAntiOn (psiStopDrop δ) (Set.Ioo 0 (δ * g3)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 (δ * g3))
      (fun α hα => (hd_eq α hα.1).continuousAt.continuousWithinAt) ?_
    intro α hα; rw [interior_Ioo] at hα
    rw [(hd_eq α hα.1).deriv]
    have ha2 : 2 < b + δ / α := by
      have h1 : 1 / g3 < δ / α := by rw [div_lt_div_iff₀ (by linarith) hα.1]; linarith [hα.2]
      have h2 : 1 / g3 = 2 - b := by rw [hg3_eq]; field_simp [(show 2 - b ≠ 0 by linarith)]
      linarith
    exact (stop_deriv_sign hb1 (by linarith)).2.1 hb2 (by linarith [div_pos hδ0 hα.1]) ha2
  have hmono : StrictMonoOn (psiStopDrop δ) (Set.Ici (δ * g3)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (δ * g3))
      (fun α hα => (hd_eq α (lt_of_lt_of_le hdg3_pos hα)).continuousAt.continuousWithinAt) ?_
    intro α hα; rw [interior_Ici] at hα
    have hα_pos : 0 < α := lt_trans hdg3_pos hα
    rw [(hd_eq α hα_pos).deriv]
    have ha2 : b + δ / α < 2 := by
      have h1 : δ / α < 1 / g3 := by rw [div_lt_div_iff₀ hα_pos (by linarith)]; linarith [Set.mem_Ioi.mp hα]
      have h2 : 1 / g3 = 2 - b := by rw [hg3_eq]; field_simp [(show 2 - b ≠ 0 by linarith)]
      linarith
    exact (stop_deriv_sign hb1 (by linarith [div_pos hδ0 hα_pos])).1
      (by linarith [div_pos hδ0 hα_pos]) ha2
  have hquad : ∀ α ∈ Set.Ioc 0 (1 / 2 : ℝ),
      (α - δ * g3) ^ 2 / (6 * g3 ^ 2) ≤ psiStopDrop δ α := by
    intro α ⟨hα0, hαh⟩
    set a := b + δ / α
    have hdiff : a - 2 = (δ * g3 - α) / (g3 * α) := by
      dsimp [a]; rw [hg3_eq]; field_simp [hα0.ne', (show 2 - b ≠ 0 by linarith)]; ring
    change (α - δ * g3) ^ 2 / (6 * g3 ^ 2) ≤ α * kappaEverett a
    rcases le_or_gt (δ * g3) α with hge | hlt
    · have hu_eq : 2 - a = (α - δ * g3) / (g3 * α) := by
        calc 2 - a = -(a - 2) := by ring
          _ = -((δ * g3 - α) / (g3 * α)) := by rw [hdiff]
          _ = (α - δ * g3) / (g3 * α) := by ring
      have hu0 : 0 ≤ 2 - a := by rw [hu_eq]; exact div_nonneg (by linarith) (by positivity)
      have hu1 : 2 - a < 1 := by dsimp [a]; linarith [div_pos hδ0 hα0]
      have hk := kl_lower_le_neg_sq_div_four hu0 hu1
      rw [← kappaEverett_sub_eq_kl_lower, show 2 - (2 - a) = a by ring] at hk
      have hsq : α * ((2 - a) ^ 2 / 4) = (α - δ * g3) ^ 2 / (4 * g3 ^ 2 * α) := by
        rw [hu_eq]; field_simp [hα0.ne', (show g3 ≠ 0 by linarith)]
      have hstep : (α - δ * g3) ^ 2 / (6 * g3 ^ 2) ≤ (α - δ * g3) ^ 2 / (4 * g3 ^ 2 * α) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg g3])
      exact (hsq ▸ hstep).trans (mul_le_mul_of_nonneg_left (by linarith) hα0.le)
    · have hu0 : 0 ≤ a - 2 := by rw [hdiff]; exact div_nonneg (by linarith) (by positivity)
      by_cases hu1 : a - 2 ≤ 1
      · have hku := kappa_two_add_quad_and_lin_lower.1 (a - 2) hu0 hu1
        rw [show 2 + (a - 2) = a by ring] at hku
        have hsq : α * ((a - 2) ^ 2 / 12) = (α - δ * g3) ^ 2 / (12 * g3 ^ 2 * α) := by
          rw [hdiff]; field_simp [hα0.ne', (show g3 ≠ 0 by linarith)]; ring
        have hstep : (α - δ * g3) ^ 2 / (6 * g3 ^ 2) ≤ (α - δ * g3) ^ 2 / (12 * g3 ^ 2 * α) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [sq_nonneg g3])
        exact (hsq ▸ hstep).trans (mul_le_mul_of_nonneg_left hku hα0.le)
      · have hku := kappa_two_add_quad_and_lin_lower.2 (a - 2) (by linarith)
        rw [show 2 + (a - 2) = a by ring] at hku
        have hlin : α * ((a - 2) / 6) = (δ * g3 - α) / (6 * g3) := by
          rw [hdiff]; field_simp [hα0.ne', (show g3 ≠ 0 by linarith)]
        have hstep : (α - δ * g3) ^ 2 / (6 * g3 ^ 2) ≤ (δ * g3 - α) / (6 * g3) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hd_le : δ * g3 - α ≤ g3 := by linarith
          have heq : (α - δ * g3) ^ 2 = (δ * g3 - α) ^ 2 := by ring
          rw [heq]; nlinarith [mul_le_mul_of_nonneg_left hd_le (show 0 ≤ (δ * g3 - α) * (6 * g3) by positivity)]
        exact (hlin ▸ hstep).trans (mul_le_mul_of_nonneg_left hku hα0.le)
  exact ⟨hzero, hanti, hmono, hquad⟩

/-- Exact properties and global quadratic KL lower bound for `psiStopEsc p δ` (`p ≥ 5`). -/
theorem psiStopEsc_properties_and_quad_lower {p : ℕ} {δ : ℝ}
    (hp5 : 5 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ < deltaMaxP p) :
    psiStopEsc p δ (δ * gammaCritP p) = 0 ∧
    StrictAntiOn (psiStopEsc p δ) (Set.Ioo (δ / (Real.logb 2 (p : ℝ) - 1)) (δ * gammaCritP p)) ∧
    StrictMonoOn (psiStopEsc p δ) (Set.Ici (δ * gammaCritP p)) ∧
    (∀ α ∈ Set.Ioc (δ / (Real.logb 2 (p : ℝ) - 1)) (1 / 2 : ℝ),
      (α - δ * gammaCritP p) ^ 2 / (6 * gammaCritP p * max (gammaCritP p) 1) ≤
        psiStopEsc p δ α) := by
  set b := Real.logb 2 (p : ℝ)
  set gp := gammaCritP p
  have hb2 : 2 < b := by dsimp [b]; rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths hp5).1]
  have hgp_eq : gp = 1 / (b - 2) := gammaCritP_of_ge5 hp5
  have hgp_pos : 0 < gp := gammaCritP_pos (Or.inr hp5)
  have hdgp_lt : δ * gp < 1 / 2 := by
    have := mul_lt_mul_of_pos_right hδ1 hgp_pos
    linarith [deltaMaxP_mul_gammaCritP (p := p) (Or.inr hp5)]
  have hdgp_pos : 0 < δ * gp := mul_pos hδ0 hgp_pos
  have hleft_pos : 0 < δ / (b - 1) := div_pos hδ0 (by linarith)
  have hzero : psiStopEsc p δ (δ * gp) = 0 := by
    have ha : b - δ / (δ * gp) = 2 := by
      rw [hgp_eq]; field_simp [hδ0.ne', (show b - 2 ≠ 0 by linarith)]; ring
    show (δ * gp) * kappaEverett (b - δ / (δ * gp)) = 0
    rw [ha, kappaEverett_eq_binary_entropy_and_phase_sign.1, mul_zero]
  have hd_eq : ∀ α : ℝ, δ / (b - 1) < α →
      HasDerivAt (psiStopEsc p δ)
        ((b - 1) * Real.log (b - δ / α - 1) - b * Real.log ((b - δ / α) / 2)) α := fun α hα => by
    have hα_pos : 0 < α := lt_trans hleft_pos hα
    have hda : δ / α < b - 1 := by
      rw [div_lt_iff₀ hα_pos]; linarith [(div_lt_iff₀ (by linarith : 0 < b - 1)).mp hα]
    have h := hasDerivAt_stop_rate (b := b) (δ := δ) (s := -1) (α := α) hα_pos (by linarith)
    have hfun : (fun x : ℝ => x * kappaEverett (b + (-1) * (δ / x))) = psiStopEsc p δ := by
      ext x; simp [psiStopEsc, b, sub_eq_add_neg]
    rw [hfun] at h
    simpa [sub_eq_add_neg, neg_mul, one_mul] using h
  have hanti : StrictAntiOn (psiStopEsc p δ) (Set.Ioo (δ / (b - 1)) (δ * gp)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo (δ / (b - 1)) (δ * gp))
      (fun α hα => (hd_eq α hα.1).continuousAt.continuousWithinAt) ?_
    intro α hα; rw [interior_Ioo] at hα
    have hα_pos : 0 < α := lt_trans hleft_pos hα.1
    rw [(hd_eq α hα.1).deriv]
    have hda : δ / α < b - 1 := by
      rw [div_lt_iff₀ hα_pos]; linarith [(div_lt_iff₀ (by linarith : 0 < b - 1)).mp hα.1]
    have ha2 : b - δ / α < 2 := by
      have h1 : 1 / gp < δ / α := by rw [div_lt_div_iff₀ hgp_pos hα_pos]; linarith [hα.2]
      have h2 : 1 / gp = b - 2 := by rw [hgp_eq]; field_simp [(show b - 2 ≠ 0 by linarith)]
      linarith
    exact (stop_deriv_sign (by linarith) (by linarith)).2.2.1 hb2
      (by linarith [div_pos hδ0 hα_pos]) ha2
  have hmono : StrictMonoOn (psiStopEsc p δ) (Set.Ici (δ * gp)) := by
    have hlt_l : δ / (b - 1) < δ * gp := by
      rw [hgp_eq, show δ * (1 / (b - 2)) = δ / (b - 2) by ring]
      exact div_lt_div_of_pos_left hδ0 (by linarith) (by linarith)
    refine strictMonoOn_of_deriv_pos (convex_Ici (δ * gp))
      (fun α hα => (hd_eq α (lt_of_lt_of_le hlt_l hα)).continuousAt.continuousWithinAt) ?_
    intro α hα; rw [interior_Ici] at hα
    have hα_pos : 0 < α := lt_trans hdgp_pos hα
    rw [(hd_eq α (lt_trans hlt_l hα)).deriv]
    have ha2 : 2 < b - δ / α := by
      have h1 : δ / α < 1 / gp := by rw [div_lt_div_iff₀ hα_pos hgp_pos]; linarith [Set.mem_Ioi.mp hα]
      have h2 : 1 / gp = b - 2 := by rw [hgp_eq]; field_simp [(show b - 2 ≠ 0 by linarith)]
      linarith
    exact (stop_deriv_sign (by linarith) (by linarith)).2.2.2
      (by linarith [div_pos hδ0 hα_pos]) ha2
  have hquad : ∀ α ∈ Set.Ioc (δ / (b - 1)) (1 / 2 : ℝ),
      (α - δ * gp) ^ 2 / (6 * gp * max gp 1) ≤ psiStopEsc p δ α := by
    intro α ⟨hαl, hαh⟩
    have hα0 : 0 < α := lt_trans hleft_pos hαl
    set a := b - δ / α
    have ha1 : 1 < a := by
      have hda : δ / α < b - 1 := by
        rw [div_lt_iff₀ hα0]; linarith [(div_lt_iff₀ (by linarith : 0 < b - 1)).mp hαl]
      dsimp [a]; linarith
    have hdiff : a - 2 = (α - δ * gp) / (gp * α) := by
      dsimp [a]; rw [hgp_eq]; field_simp [hα0.ne', (show b - 2 ≠ 0 by linarith)]; ring
    have hmax_ge_gp : gp ≤ max gp 1 := le_max_left _ _
    have hmax_ge_1 : 1 ≤ max gp 1 := le_max_right _ _
    change (α - δ * gp) ^ 2 / (6 * gp * max gp 1) ≤ α * kappaEverett a
    rcases le_or_gt α (δ * gp) with hle | hgt
    · have hu_eq : 2 - a = (δ * gp - α) / (gp * α) := by
        calc 2 - a = -(a - 2) := by ring
          _ = -((α - δ * gp) / (gp * α)) := by rw [hdiff]
          _ = (δ * gp - α) / (gp * α) := by ring
      have hu0 : 0 ≤ 2 - a := by rw [hu_eq]; exact div_nonneg (by linarith) (by positivity)
      have hu1 : 2 - a < 1 := by linarith
      have hk := kl_lower_le_neg_sq_div_four hu0 hu1
      rw [← kappaEverett_sub_eq_kl_lower, show 2 - (2 - a) = a by ring] at hk
      have hsq : α * ((2 - a) ^ 2 / 4) = (α - δ * gp) ^ 2 / (4 * gp ^ 2 * α) := by
        rw [hu_eq]; field_simp [hα0.ne', hgp_pos.ne']; ring
      have hstep : (α - δ * gp) ^ 2 / (6 * gp * max gp 1) ≤ (α - δ * gp) ^ 2 / (4 * gp ^ 2 * α) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by nlinarith [mul_le_mul_of_nonneg_left hmax_ge_gp hgp_pos.le])
      exact (hsq ▸ hstep).trans (mul_le_mul_of_nonneg_left (by linarith) hα0.le)
    · have hu0 : 0 ≤ a - 2 := by rw [hdiff]; exact div_nonneg (by linarith) (by positivity)
      by_cases hu1 : a - 2 ≤ 1
      · have hku := kappa_two_add_quad_and_lin_lower.1 (a - 2) hu0 hu1
        rw [show 2 + (a - 2) = a by ring] at hku
        have hsq : α * ((a - 2) ^ 2 / 12) = (α - δ * gp) ^ 2 / (12 * gp ^ 2 * α) := by
          rw [hdiff]; field_simp [hα0.ne', hgp_pos.ne']
        have hstep : (α - δ * gp) ^ 2 / (6 * gp * max gp 1) ≤
            (α - δ * gp) ^ 2 / (12 * gp ^ 2 * α) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (by nlinarith [mul_le_mul_of_nonneg_left hmax_ge_gp hgp_pos.le])
        exact (hsq ▸ hstep).trans (mul_le_mul_of_nonneg_left hku hα0.le)
      · have hku := kappa_two_add_quad_and_lin_lower.2 (a - 2) (by linarith)
        rw [show 2 + (a - 2) = a by ring] at hku
        have hlin : α * ((a - 2) / 6) = (α - δ * gp) / (6 * gp) := by
          rw [hdiff]; field_simp [hα0.ne', hgp_pos.ne']
        have hstep : (α - δ * gp) ^ 2 / (6 * gp * max gp 1) ≤ (α - δ * gp) / (6 * gp) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hd_le : α - δ * gp ≤ max gp 1 := by linarith
          nlinarith [mul_le_mul_of_nonneg_left hd_le (show 0 ≤ (α - δ * gp) * (6 * gp) by positivity)]
        exact (hlin ▸ hstep).trans (mul_le_mul_of_nonneg_left hku hα0.le)
  exact ⟨hzero, hanti, hmono, hquad⟩

end PostTaoBridge.OddCStopTimeRateAndConcentrationBase

/- APAF Bioinformatics | OddCStopTimeRateAndConcentrationBase.lean | Approved | 2026-12-28 -/
