/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCStopTimeShellAndStoppingDefs

/-!
# 2-Adic Cramér-Lundberg Characteristic Roots & Stopped Martingale Bounds (`PT #317` Base)

Foundational module for `OddCLundbergRuinAndExcursionDualityCore` (`PT #317`):

1. **Exact geometric characteristic functions** `phiUp p θ` and `phiDown p θ` together with
   strict-concavity proofs that:
   - `theta_+(3) = 1` is the unique positive root of `phiUp 3 θ = 1`;
   - for every odd `p ≥ 5`, there is a unique positive root `thetaMinusP p ∈ (0, 1)` of
     `phiDown p θ = 1` (equivalently `p^θ * (2^(1 - θ) - 1) = 1`), strictly increasing in `p`
     with limit `1` as `p → ∞`, and satisfying exact `p = 5` duality
     `5^(1 - s) * (2^s - 1) = 1` at `s = 1 - thetaMinusP 5`.
2. **Exact `2`-adic single-step valuation fiber partition** on `Finset.range (2^R)` for any
   odd affine progression `x_j = x0 + 2 * a * j` (`x0, a` odd).
3. **Pure finite-induction martingale maximal inequalities** (zero `MeasureTheory`, zero
   `tsum`, zero union-bound loss):
   - Upward (`p = 3`, `θ = 1`): `3^K ≤ β * 2^R` gives exact hit fraction `≤ 1 / β`.
   - Downward (all odd `p ≥ 5`, `θ = thetaMinusP p`): `p^K ≤ α * 2^R` gives exact hit fraction
     `≤ α ^ (thetaMinusP p)`.
   - Immediate `dyadicOddShell M` corollaries taking `x0 = 2^M + 1`, `a = 1`, `R = M - 1`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCLundbergRuinBase

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs

/-! ## 1. Characteristic Functions and Exact Lundberg Roots -/

/-- Upward `Geom(1/2)` Syracuse characteristic function `p^θ / (2^(θ + 1) - 1)`. -/
noncomputable def phiUp (p : ℕ) (θ : ℝ) : ℝ :=
  (p : ℝ) ^ θ / ((2 : ℝ) ^ (θ + 1) - 1)

/-- Downward `Geom(1/2)` Syracuse characteristic function `p^(-θ) / (2^(1 - θ) - 1)`. -/
noncomputable def phiDown (p : ℕ) (θ : ℝ) : ℝ :=
  (p : ℝ) ^ (-θ) / ((2 : ℝ) ^ (1 - θ) - 1)

/-- Strict-concavity helper for `p = 3` upward root: `2 - 2^(-θ) - (3/2)^θ`. -/
noncomputable def rUpThree (θ : ℝ) : ℝ :=
  2 - (2 : ℝ) ^ (-θ) - ((3 : ℝ) / 2) ^ θ

/-- Strict-concavity helper for `p ≥ 5` downward root: `2 - 2^θ - (2 / p)^θ`. -/
noncomputable def qDown (p : ℕ) (θ : ℝ) : ℝ :=
  2 - (2 : ℝ) ^ θ - (2 / (p : ℝ)) ^ θ

private lemma strictConcaveOn_two_sub_rpow_pair {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    StrictConcaveOn ℝ Set.univ (fun θ : ℝ => 2 - a ^ θ - b ^ θ) := by
  have h1 : StrictConvexOn ℝ Set.univ (fun θ : ℝ => a ^ θ) := by
    have hlog : Real.log a ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one ha ha1
    refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv => ?_⟩
    have hne : x * Real.log a ≠ y * Real.log a := fun heq => hxy (mul_right_cancel₀ hlog heq)
    have hstep := strictConvexOn_exp.2 (Set.mem_univ (x * Real.log a)) (Set.mem_univ (y * Real.log a))
      hne hu hv huv
    simp only [Real.rpow_def_of_pos ha, smul_eq_mul, mul_comm (Real.log a)] at hstep ⊢
    rw [show (u * x + v * y) * Real.log a = u * (x * Real.log a) + v * (y * Real.log a) by ring]
    exact hstep
  have h2 : StrictConvexOn ℝ Set.univ (fun θ : ℝ => b ^ θ) := by
    have hlog : Real.log b ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hb hb1
    refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv => ?_⟩
    have hne : x * Real.log b ≠ y * Real.log b := fun heq => hxy (mul_right_cancel₀ hlog heq)
    have hstep := strictConvexOn_exp.2 (Set.mem_univ (x * Real.log b)) (Set.mem_univ (y * Real.log b))
      hne hu hv huv
    simp only [Real.rpow_def_of_pos hb, smul_eq_mul, mul_comm (Real.log b)] at hstep ⊢
    rw [show (u * x + v * y) * Real.log b = u * (x * Real.log b) + v * (y * Real.log b) by ring]
    exact hstep
  have hsum : StrictConvexOn ℝ Set.univ (fun θ : ℝ => a ^ θ + b ^ θ) := h1.add h2
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv => ?_⟩
  have hs := hsum.2 (Set.mem_univ x) (Set.mem_univ y) hxy hu hv huv
  simp only [smul_eq_mul] at hs ⊢
  linarith

private lemma rUpThree_eq_pair (θ : ℝ) :
    rUpThree θ = 2 - ((1 : ℝ) / 2) ^ θ - ((3 : ℝ) / 2) ^ θ := by
  unfold rUpThree
  rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

lemma rUpThree_strictConcave : StrictConcaveOn ℝ Set.univ rUpThree := by
  have heq : rUpThree = fun θ : ℝ => 2 - ((1 : ℝ) / 2) ^ θ - ((3 : ℝ) / 2) ^ θ :=
    funext rUpThree_eq_pair
  rw [heq]
  exact strictConcaveOn_two_sub_rpow_pair (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma rUpThree_zero : rUpThree 0 = 0 := by unfold rUpThree; norm_num

lemma rUpThree_one : rUpThree 1 = 0 := by unfold rUpThree; norm_num

lemma rUpThree_sign :
    (∀ θ : ℝ, 0 < θ → θ < 1 → 0 < rUpThree θ) ∧
    (∀ θ : ℝ, 1 < θ → rUpThree θ < 0) ∧
    (∀ θ : ℝ, 0 < θ → (rUpThree θ = 0 ↔ θ = 1)) := by
  have hpos : ∀ θ : ℝ, 0 < θ → θ < 1 → 0 < rUpThree θ := fun θ h0 h1 => by
    have hs := rUpThree_strictConcave.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num) (by linarith : 0 < 1 - θ) h0 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, rUpThree_zero, rUpThree_one] at hs
    linarith
  have hneg : ∀ θ : ℝ, 1 < θ → rUpThree θ < 0 := fun θ h1 => by
    have hs := rUpThree_strictConcave.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ)
      (by linarith) (sub_pos.mpr ((div_lt_one (by linarith : 0 < θ)).mpr h1))
      (div_pos one_pos (by linarith)) (by ring)
    have heq1 : (1 - 1 / θ) * 0 + 1 / θ * θ = 1 := by field_simp [show θ ≠ 0 by linarith]; ring
    simp only [smul_eq_mul] at hs
    rw [heq1, rUpThree_zero, rUpThree_one] at hs
    have hinv : 0 < 1 / θ := div_pos one_pos (by linarith)
    nlinarith
  refine ⟨hpos, hneg, fun θ h0 => ⟨fun hz => ?_, fun heq => heq ▸ rUpThree_one⟩⟩
  rcases lt_trichotomy θ 1 with hlt | heq | hgt
  · linarith [hpos θ h0 hlt]
  · exact heq
  · linarith [hneg θ hgt]

/-- Exact upward Lundberg root theorem for `p = 3`: `theta_+(3) = 1` uniquely for `θ > 0`. -/
theorem phiUp_three_root_unique :
    phiUp 3 1 = 1 ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 → phiUp 3 θ < 1) ∧
    (∀ θ : ℝ, 1 < θ → 1 < phiUp 3 θ) ∧
    (∀ θ : ℝ, 0 < θ → (phiUp 3 θ = 1 ↔ θ = 1)) := by
  have hrel : ∀ θ : ℝ, (2 : ℝ) ^ θ * rUpThree θ = ((2 : ℝ) ^ (θ + 1) - 1) - (3 : ℝ) ^ θ := by
    intro θ; unfold rUpThree
    have h2 : (2 : ℝ) ^ θ * (2 : ℝ) ^ (-θ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have h3 : (2 : ℝ) ^ θ * ((3 : ℝ) / 2) ^ θ = (3 : ℝ) ^ θ := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
    have h21 : (2 : ℝ) ^ θ * 2 = (2 : ℝ) ^ (θ + 1) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    linarith
  have hden_pos : ∀ θ : ℝ, 0 < θ → 0 < (2 : ℝ) ^ (θ + 1) - 1 := fun θ h0 => by
    have : (1 : ℝ) < (2 : ℝ) ^ (θ + 1) := by
      simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : (0 : ℝ) < θ + 1)
    linarith
  have hlt : ∀ θ : ℝ, 0 < θ → θ < 1 → phiUp 3 θ < 1 := fun θ h0 h1 => by
    unfold phiUp; rw [div_lt_one (hden_pos θ h0)]
    have := mul_pos (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) θ) (rUpThree_sign.1 θ h0 h1)
    push_cast; linarith [hrel θ]
  have hgt : ∀ θ : ℝ, 1 < θ → 1 < phiUp 3 θ := fun θ h1 => by
    unfold phiUp; rw [one_lt_div (hden_pos θ (by linarith))]
    have := mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) θ)
      (rUpThree_sign.2.1 θ h1)
    push_cast; linarith [hrel θ]
  refine ⟨by unfold phiUp; norm_num, hlt, hgt, fun θ h0 => ⟨fun heq => ?_, fun h1 => by rw [h1]; unfold phiUp; norm_num⟩⟩
  rcases lt_trichotomy θ 1 with h1 | h1 | h1
  · linarith [hlt θ h0 h1]
  · exact h1
  · linarith [hgt θ h1]

lemma qDown_strictConcave {p : ℕ} (hp5 : 5 ≤ p) : StrictConcaveOn ℝ Set.univ (qDown p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2 < p)
  exact strictConcaveOn_two_sub_rpow_pair (by norm_num) (div_pos (by norm_num) hp_pos)
    (by norm_num) (ne_of_lt ((div_lt_one hp_pos).mpr hp_gt2))

lemma qDown_zero (p : ℕ) : qDown p 0 = 0 := by unfold qDown; norm_num

lemma qDown_one {p : ℕ} (hp5 : 5 ≤ p) : qDown p 1 < 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  unfold qDown; simp only [Real.rpow_one]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hp_pos]

private lemma hasDerivAt_const_rpow_zero {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun θ : ℝ => c ^ θ) (Real.log c) 0 := by
  have heq : (fun θ : ℝ => c ^ θ) = fun θ : ℝ => Real.exp (θ * Real.log c) := by
    funext θ; rw [Real.rpow_def_of_pos hc, mul_comm]
  rw [heq]
  have hlin : HasDerivAt (fun θ : ℝ => θ * Real.log c) (Real.log c) 0 := by
    simpa only [one_mul, id_eq] using (hasDerivAt_id' (0 : ℝ)).mul_const (Real.log c)
  simpa only [zero_mul, Real.exp_zero, one_mul] using hlin.exp

private lemma hasDerivAt_qDown_zero {p : ℕ} (hp5 : 5 ≤ p) :
    HasDerivAt (qDown p) (Real.log ((p : ℝ) / 4)) 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hsub := ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).sub
    (hasDerivAt_const_rpow_zero (by norm_num : (0 : ℝ) < 2))).sub
    (hasDerivAt_const_rpow_zero (div_pos (by norm_num : (0 : ℝ) < 2) hp_pos))
  have hlog_eq : 0 - Real.log 2 - Real.log (2 / (p : ℝ)) = Real.log ((p : ℝ) / 4) := by
    rw [Real.log_div (by norm_num) hp_pos.ne', Real.log_div hp_pos.ne' (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  rw [hlog_eq] at hsub
  exact hsub

private lemma qDown_exists_root {p : ℕ} (hp5 : 5 ≤ p) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ qDown p θ = 0 := by
  have hp_gt4 : (4 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 4 < p)
  have hd_pos : 0 < Real.log ((p : ℝ) / 4) := Real.log_pos (by rw [one_lt_div (by norm_num)]; linarith)
  have hslope := (hasDerivAt_qDown_zero hp5).tendsto_slope_zero_right
  have hev : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < (θ - 0)⁻¹ * (qDown p θ - qDown p 0) := by
    filter_upwards [hslope.eventually (lt_mem_nhds hd_pos)] with θ hθ
    simpa [slope_def_field, div_eq_inv_mul] using hθ
  have hev' : ∀ᶠ θ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < θ ∧ θ < 1 ∧ 0 < qDown p θ := by
    filter_upwards [hev, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with θ hq h0 h1
    rw [qDown_zero, sub_zero, sub_zero] at hq
    have h0' : 0 < θ := h0
    exact ⟨h0', h1, by nlinarith [inv_pos.mpr h0']⟩
  obtain ⟨ε, hε0, hε1, hqε⟩ := hev'.exists
  have hcont : ContinuousOn (qDown p) (Set.Icc ε 1) := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hc1 : Continuous (fun θ : ℝ => (2 : ℝ) ^ θ) := by
      have heq : (fun θ : ℝ => (2 : ℝ) ^ θ) = fun θ : ℝ => Real.exp (θ * Real.log 2) :=
        funext fun θ => by rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      rw [heq]; fun_prop
    have hc2 : Continuous (fun θ : ℝ => (2 / (p : ℝ)) ^ θ) := by
      have hbp : 0 < 2 / (p : ℝ) := div_pos (by norm_num) hp_pos
      have heq : (fun θ : ℝ => (2 / (p : ℝ)) ^ θ) = fun θ : ℝ => Real.exp (θ * Real.log (2 / (p : ℝ))) :=
        funext fun θ => by rw [Real.rpow_def_of_pos hbp, mul_comm]
      rw [heq]; fun_prop
    exact ((continuous_const.sub hc1).sub hc2).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (qDown p 1) (qDown p ε) := ⟨(qDown_one hp5).le, hqε.le⟩
  obtain ⟨θ, hθ_mem, hθ_eq⟩ := intermediate_value_Icc' hε1.le hcont hmem
  have hθ_lt1 : θ < 1 := lt_of_le_of_ne hθ_mem.2 fun heq => by linarith [heq ▸ hθ_eq, qDown_one hp5]
  exact ⟨θ, lt_of_lt_of_le hε0 hθ_mem.1, hθ_lt1, hθ_eq⟩

/-- Unique downward Cramér-Lundberg exponent `θ_-(p) ∈ (0, 1)` for all odd `p ≥ 5`
(defaults to `0` for `p < 5`). -/
noncomputable def thetaMinusP (p : ℕ) : ℝ :=
  if h : 5 ≤ p then Classical.choose (qDown_exists_root h) else 0

lemma qDown_sign_of_root {p : ℕ} (hp5 : 5 ≤ p) :
    0 < thetaMinusP p ∧ thetaMinusP p < 1 ∧ qDown p (thetaMinusP p) = 0 ∧
    (∀ θ : ℝ, 0 < θ → θ < thetaMinusP p → 0 < qDown p θ) ∧
    (∀ θ : ℝ, thetaMinusP p < θ → qDown p θ < 0) := by
  have hspec : 0 < thetaMinusP p ∧ thetaMinusP p < 1 ∧ qDown p (thetaMinusP p) = 0 := by
    unfold thetaMinusP; simp only [hp5, ↓reduceDIte]
    exact Classical.choose_spec (qDown_exists_root hp5)
  set th := thetaMinusP p
  have hpos : ∀ θ : ℝ, 0 < θ → θ < th → 0 < qDown p θ := fun θ h0 hlt => by
    have hs := (qDown_strictConcave hp5).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ th)
      (by linarith) (div_pos (by linarith : 0 < th - θ) hspec.1) (div_pos h0 hspec.1)
      (by field_simp [hspec.1.ne']; ring)
    have hpt : (th - θ) / th * 0 + θ / th * th = θ := by field_simp [hspec.1.ne']; ring
    simp only [smul_eq_mul] at hs
    rw [hpt, qDown_zero, hspec.2.2] at hs; linarith
  have hneg : ∀ θ : ℝ, th < θ → qDown p θ < 0 := fun θ hgt => by
    have hθ0 : 0 < θ := lt_trans hspec.1 hgt
    have hs := (qDown_strictConcave hp5).2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ θ)
      (by linarith) (div_pos (by linarith : 0 < θ - th) hθ0) (div_pos hspec.1 hθ0)
      (by field_simp [hθ0.ne']; ring)
    have hpt : (θ - th) / θ * 0 + th / θ * θ = th := by field_simp [hθ0.ne']; ring
    simp only [smul_eq_mul] at hs
    rw [hpt, qDown_zero, hspec.2.2] at hs
    have hcoeff : 0 < th / θ := div_pos hspec.1 hθ0
    nlinarith
  exact ⟨hspec.1, hspec.2.1, hspec.2.2, hpos, hneg⟩

/-- Complete characterisation of `thetaMinusP p`: exact defining equations, uniqueness,
strict monotonicity in `p`, limit `1` as `p → ∞`, and `p = 5` Wall 1-3 duality. -/
theorem thetaMinusP_char_mono_tendsto_and_duality :
    (∀ p : ℕ, 5 ≤ p →
      0 < thetaMinusP p ∧ thetaMinusP p < 1 ∧
      (p : ℝ) ^ (thetaMinusP p) * ((2 : ℝ) ^ (1 - thetaMinusP p) - 1) = 1 ∧
      phiDown p (thetaMinusP p) = 1 ∧
      (∀ θ : ℝ, 0 < θ → (phiDown p θ = 1 ↔ θ = thetaMinusP p))) ∧
    (∀ p₁ p₂ : ℕ, 5 ≤ p₁ → p₁ < p₂ → thetaMinusP p₁ < thetaMinusP p₂) ∧
    Tendsto thetaMinusP atTop (nhds 1) ∧
    (let s := 1 - thetaMinusP 5; 0 < s ∧ s < 1 ∧ (5 : ℝ) ^ (1 - s) * ((2 : ℝ) ^ s - 1) = 1) := by
  have heq_rel : ∀ (p : ℕ), 5 ≤ p → ∀ θ : ℝ,
      ((p : ℝ) / 2) ^ θ * qDown p θ = (p : ℝ) ^ θ * ((2 : ℝ) ^ (1 - θ) - 1) - 1 := by
    intro p hp5 θ
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    unfold qDown
    have h1 : ((p : ℝ) / 2) ^ θ * (2 / (p : ℝ)) ^ θ = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      field_simp [hp_pos.ne']; norm_num
    have h2 : ((p : ℝ) / 2) ^ θ * (2 : ℝ) ^ θ = (p : ℝ) ^ θ := by
      rw [← Real.mul_rpow (by positivity) (by norm_num)]; congr 1; ring
    have h3 : ((p : ℝ) / 2) ^ θ * 2 = (p : ℝ) ^ θ * (2 : ℝ) ^ (1 - θ) := by
      rw [Real.div_rpow hp_pos.le (by norm_num), Real.rpow_sub (by norm_num), Real.rpow_one]
      field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) θ).ne']
    linarith
  have hchar : ∀ p : ℕ, 5 ≤ p →
      0 < thetaMinusP p ∧ thetaMinusP p < 1 ∧
      (p : ℝ) ^ (thetaMinusP p) * ((2 : ℝ) ^ (1 - thetaMinusP p) - 1) = 1 ∧
      phiDown p (thetaMinusP p) = 1 ∧
      (∀ θ : ℝ, 0 < θ → (phiDown p θ = 1 ↔ θ = thetaMinusP p)) := by
    intro p hp5
    obtain ⟨h0, h1, hz, hpos, hneg⟩ := qDown_sign_of_root hp5
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hdef : (p : ℝ) ^ (thetaMinusP p) * ((2 : ℝ) ^ (1 - thetaMinusP p) - 1) = 1 := by
      have := heq_rel p hp5 (thetaMinusP p); rw [hz, mul_zero] at this; linarith
    have hphi_eq : ∀ θ : ℝ, phiDown p θ = 1 → qDown p θ = 0 := fun θ hph => by
      have hden : (2 : ℝ) ^ (1 - θ) - 1 ≠ 0 := by
        intro hd; unfold phiDown at hph; rw [hd, div_zero] at hph; norm_num at hph
      have hm : (p : ℝ) ^ (-θ) = (2 : ℝ) ^ (1 - θ) - 1 := by
        unfold phiDown at hph; exact (div_eq_one_iff_eq hden).mp hph
      have hprod : (p : ℝ) ^ θ * ((2 : ℝ) ^ (1 - θ) - 1) = 1 := by
        rw [← hm, ← Real.rpow_add hp_pos]; simp
      have hr := heq_rel p hp5 θ; rw [hprod, sub_self] at hr
      exact (mul_eq_zero.mp hr).resolve_left (Real.rpow_pos_of_pos (by positivity) θ).ne'
    have hphi1 : phiDown p (thetaMinusP p) = 1 := by
      unfold phiDown
      have hne : (2 : ℝ) ^ (1 - thetaMinusP p) - 1 ≠ 0 := by
        have : (1 : ℝ) < (2 : ℝ) ^ (1 - thetaMinusP p) := by
          simpa [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
            (by linarith [h1] : (0 : ℝ) < 1 - thetaMinusP p)
        linarith
      rw [div_eq_one_iff_eq hne, Real.rpow_neg hp_pos.le]
      exact (eq_inv_of_mul_eq_one_right hdef).symm
    refine ⟨h0, h1, hdef, hphi1, fun θ hθ0 => ⟨fun hph => ?_, fun heq => heq ▸ hphi1⟩⟩
    have hqz := hphi_eq θ hph
    rcases lt_trichotomy θ (thetaMinusP p) with hlt | heq | hgt
    · linarith [hpos θ hθ0 hlt]
    · exact heq
    · linarith [hneg θ hgt]
  have hmono : ∀ p₁ p₂ : ℕ, 5 ≤ p₁ → p₁ < p₂ → thetaMinusP p₁ < thetaMinusP p₂ := by
    intro p₁ p₂ hp1 hlt
    have hp2 : 5 ≤ p₂ := by omega
    obtain ⟨h10, _, h1z, _, _⟩ := qDown_sign_of_root hp1
    obtain ⟨_, _, _, _, h2neg⟩ := qDown_sign_of_root hp2
    have hp1_pos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast (by omega : 0 < p₁)
    have hp2_pos : (0 : ℝ) < (p₂ : ℝ) := by exact_mod_cast (by omega : 0 < p₂)
    have hfrac : 2 / (p₂ : ℝ) < 2 / (p₁ : ℝ) :=
      div_lt_div_of_pos_left (by norm_num) hp1_pos (by exact_mod_cast hlt)
    have hq_pos : 0 < qDown p₂ (thetaMinusP p₁) := by
      have hr : (2 / (p₂ : ℝ)) ^ (thetaMinusP p₁) < (2 / (p₁ : ℝ)) ^ (thetaMinusP p₁) :=
        Real.rpow_lt_rpow (by positivity) hfrac h10
      unfold qDown at h1z ⊢; linarith
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [← heq, (qDown_sign_of_root hp2).2.2.1] at hq_pos; linarith
    · linarith [h2neg (thetaMinusP p₁) hgt]
  have htend : Tendsto thetaMinusP atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ := min (ε / 2) (1 / 2)
    have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    set t := 1 - δ
    have ht0 : 0 < t := by linarith
    have ht1 : t < 1 := by linarith
    have hgap : 0 < 2 - (2 : ℝ) ^ t := by
      have : (2 : ℝ) ^ t < 2 := by
        simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) ht1
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / (2 - (2 : ℝ) ^ t) ^ (1 / t))
    refine ⟨max N 5, fun p hp => ?_⟩
    have hp5 : 5 ≤ p := le_trans (le_max_right _ _) hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    have hdist : (2 / (p : ℝ)) ^ t < 2 - (2 : ℝ) ^ t := by
      have hp_gt : 2 / (2 - (2 : ℝ) ^ t) ^ (1 / t) < (p : ℝ) :=
        lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left _ _) hp)
      have hdiv_lt : 2 / (p : ℝ) < (2 - (2 : ℝ) ^ t) ^ (1 / t) := by
        rw [div_lt_iff₀ hp_pos]
        have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hgap (1 / t))).mp hp_gt
        linarith
      calc (2 / (p : ℝ)) ^ t < ((2 - (2 : ℝ) ^ t) ^ (1 / t)) ^ t :=
            Real.rpow_lt_rpow (by positivity) hdiv_lt ht0
        _ = 2 - (2 : ℝ) ^ t := by rw [← Real.rpow_mul hgap.le, one_div_mul_cancel ht0.ne', Real.rpow_one]
    have hq_pos : 0 < qDown p t := by unfold qDown; linarith
    have ht_lt : t < thetaMinusP p := by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · rw [← heq, (qDown_sign_of_root hp5).2.2.1] at hq_pos; linarith
      · linarith [(qDown_sign_of_root hp5).2.2.2.2 t hgt]
    have hth1 := (qDown_sign_of_root hp5).2.1
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith [min_le_left (ε / 2) (1 / 2)]
  have h5 := hchar 5 (by decide)
  exact ⟨hchar, hmono, htend, by linarith [h5.2.1], by linarith [h5.1], by
    simpa [sub_sub_cancel] using h5.2.2.1⟩

/-! ## 2. Exact `2`-Adic Single-Step Valuation Fiber Partition -/

private lemma exists_unique_affine_sol {m a b : ℕ} (ha : a % 2 = 1) :
    ∃ j0 < 2 ^ m, (a * j0 + b) % 2 ^ m = 0 ∧
      ∀ j < 2 ^ m, (a * j + b) % 2 ^ m = 0 ↔ j = j0 := by
  have hcop : Nat.Coprime a (2 ^ m) :=
    Nat.Coprime.pow_right m (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have hu : IsUnit (a : ZMod (2 ^ m)) := (ZMod.isUnit_iff_coprime a (2 ^ m)).mpr hcop
  obtain ⟨u, hu_eq⟩ := hu
  set jz : ZMod (2 ^ m) := (u⁻¹ : (ZMod (2 ^ m))ˣ) * (-(b : ZMod (2 ^ m)))
  have hsol : (a : ZMod (2 ^ m)) * jz + b = 0 := by rw [← hu_eq]; dsimp [jz]; simp
  refine ⟨jz.val, ZMod.val_lt jz, ?_, fun j hj => ⟨fun hmod => ?_, fun heq => heq ▸ ?_⟩⟩
  · have hz : ((a * jz.val + b : ℕ) : ZMod (2 ^ m)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hsol
    exact (ZMod.natCast_eq_zero_iff (a * jz.val + b) (2 ^ m)).mp hz |> Nat.mod_eq_zero_of_dvd
  · have hzj : ((a * j + b : ℕ) : ZMod (2 ^ m)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hmod)
    push_cast at hzj
    have hmul : (a : ZMod (2 ^ m)) * (j : ZMod (2 ^ m)) = (a : ZMod (2 ^ m)) * jz := by
      linear_combination hzj - hsol
    have hjeq : (j : ZMod (2 ^ m)) = jz := by
      rw [← hu_eq] at hmul; exact (Units.mul_right_inj u).mp hmul
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hj] using congrArg ZMod.val hjeq
  · have hz : ((a * jz.val + b : ℕ) : ZMod (2 ^ m)) = 0 := by
      push_cast; rw [ZMod.natCast_zmod_val]; exact hsol
    exact (ZMod.natCast_eq_zero_iff (a * jz.val + b) (2 ^ m)).mp hz |> Nat.mod_eq_zero_of_dvd

/-- Exact `2`-adic single-step partition of `j ∈ [0, 2^R)` by `v = v_2(p * (x0 + 2*a*j) + c)`:
each fiber `v ∈ [1, R]` is in bijection with `q ∈ [0, 2^(R - v))` carrying
`syrOddStepP p c (x0 + 2*a*j) = y_v + 2 * (p * a) * q`, and the overflow fiber `v ≥ R + 1`
has cardinality at most `1`. -/
lemma two_adic_step_partition {p c x0 a R : ℕ}
    (hp : p % 2 = 1) (hc : c % 2 = 1) (hx0 : x0 % 2 = 1) (ha : a % 2 = 1) :
    (∀ v ∈ Finset.Icc 1 R, ∃ yv : ℕ, yv % 2 = 1 ∧
      ∃ f : ℕ → ℕ,
        (∀ q < 2 ^ (R - v), f q < 2 ^ R ∧
          padicValNat 2 (p * (x0 + 2 * a * f q) + c) = v ∧
          syrOddStepP p c (x0 + 2 * a * f q) = yv + 2 * (p * a) * q) ∧
        (∀ j < 2 ^ R, padicValNat 2 (p * (x0 + 2 * a * j) + c) = v →
          ∃ q < 2 ^ (R - v), f q = j)) ∧
    (((Finset.range (2 ^ R)).filter
      (fun j => R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c))).card ≤ 1) := by
  have hpa_odd : (p * a) % 2 = 1 := by rw [Nat.mul_mod, hp, ha]
  set b0 := (p * x0 + c) / 2
  have heven0 : 2 * b0 = p * x0 + c := by
    have : (p * x0) % 2 = 1 := by rw [Nat.mul_mod, hp, hx0]
    omega
  have hlin : ∀ j : ℕ, p * (x0 + 2 * a * j) + c = 2 * ((p * a) * j + b0) := fun j => by
    calc p * (x0 + 2 * a * j) + c = (p * x0 + c) + 2 * ((p * a) * j) := by ring
      _ = 2 * b0 + 2 * ((p * a) * j) := by rw [← heven0]
      _ = 2 * ((p * a) * j + b0) := by ring
  constructor
  · intro v hv
    obtain ⟨hv1, hvR⟩ := Finset.mem_Icc.mp hv
    obtain ⟨j0, hj0_lt, hj0_mod, hj0_uniq⟩ :=
      exists_unique_affine_sol (m := v) (a := p * a) (b := b0 + 2 ^ (v - 1)) hpa_odd
    have hfac_iff : ∀ j : ℕ,
        ((p * a) * j + b0) % 2 ^ v = 2 ^ (v - 1) ↔
          ((p * a) * j + (b0 + 2 ^ (v - 1))) % 2 ^ v = 0 := fun j => by
      have h2v : 2 ^ v = 2 ^ (v - 1) + 2 ^ (v - 1) := by
        conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
        omega
      have h2pos : 0 < 2 ^ (v - 1) := by positivity
      rw [show (p * a) * j + (b0 + 2 ^ (v - 1)) = ((p * a) * j + b0) + 2 ^ (v - 1) by ring]
      set u := (p * a) * j + b0
      set h := 2 ^ (v - 1)
      set m := 2 ^ v
      have hdiv := Nat.div_add_mod u m
      have hlt := Nat.mod_lt u (by omega : 0 < m)
      constructor
      · intro hrm
        have hlin_m : u + h = m * (u / m + 1) := by rw [mul_add, mul_one]; omega
        rw [hlin_m, Nat.mul_mod_right]
      · intro hz
        have hrm := Nat.add_mod u h m
        rw [hz, Nat.mod_eq_of_lt (by omega : h < m)] at hrm
        have : (u % m + h) = m := by
          by_contra hne
          have hlt2 : u % m + h < m ∨ m < u % m + h := by omega
          rcases hlt2 with h1 | h2
          · rw [Nat.mod_eq_of_lt h1] at hrm; omega
          · have hsub : (u % m + h) % m = u % m + h - m := by
              have hsplit : u % m + h = (u % m + h - m) + m := by omega
              calc (u % m + h) % m = ((u % m + h - m) + m) % m := congrArg (· % m) hsplit
                _ = (u % m + h - m) % m := Nat.add_mod_right _ _
                _ = u % m + h - m := Nat.mod_eq_of_lt (by omega)
            rw [hsub] at hrm; omega
        omega
    have hval_eq : ∀ j : ℕ,
        padicValNat 2 (p * (x0 + 2 * a * j) + c) = v ↔
          ((p * a) * j + b0) % 2 ^ v = 2 ^ (v - 1) := fun j => by
      rw [hlin j]
      have hpos : 0 < 2 * ((p * a) * j + b0) := by
        have : 0 < p * (x0 + 2 * a * j) + c := by omega
        linarith [hlin j]
      have hfin : FiniteMultiplicity 2 (2 * ((p * a) * j + b0)) :=
        Nat.finiteMultiplicity_iff.mpr ⟨by decide, hpos⟩
      have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by
        conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
      rw [Nat.padicValNat_def, hfin.multiplicity_eq_iff]
      constructor
      · rintro ⟨hd1, hnd2⟩
        rw [h2v] at hd1
        have hd1' : 2 ^ (v - 1) ∣ (p * a) * j + b0 :=
          (mul_dvd_mul_iff_left (by omega : (2 : ℕ) ≠ 0)).mp hd1
        rw [pow_succ, h2v] at hnd2
        have hnd2' : ¬ (2 ^ v ∣ (p * a) * j + b0) := fun h => hnd2 (by
          rw [show 2 * 2 ^ (v - 1) * 2 = 2 * (2 ^ v) by rw [h2v]; ring]
          exact mul_dvd_mul_left 2 h)
        obtain ⟨k, hk⟩ := hd1'
        have hk_odd : k % 2 = 1 := by
          by_contra hev
          have hke : k = 2 * (k / 2) := by omega
          exact hnd2' ⟨k / 2, by
            calc p * a * j + b0 = 2 ^ (v - 1) * k := hk
              _ = 2 ^ (v - 1) * (2 * (k / 2)) := congrArg (2 ^ (v - 1) * ·) hke
              _ = 2 * 2 ^ (v - 1) * (k / 2) := by ring
              _ = 2 ^ v * (k / 2) := by rw [← h2v]⟩
        rw [hk, show k = 2 * (k / 2) + 1 by omega, h2v]
        have hlt_2v : 2 ^ (v - 1) < 2 * 2 ^ (v - 1) := by
          have : 0 < 2 ^ (v - 1) := by positivity
          omega
        have : 2 * 2 ^ (v - 1) * (k / 2) + 2 ^ (v - 1) =
            2 ^ (v - 1) * (2 * (k / 2) + 1) := by ring
        rw [← this, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_2v]
      · intro hmod
        have h2pos : 0 < 2 ^ (v - 1) := by positivity
        have hq_odd : ((p * a) * j + b0) / 2 ^ (v - 1) % 2 = 1 := by
          have hd := Nat.div_add_mod ((p * a) * j + b0) (2 ^ v)
          rw [hmod, h2v] at hd
          have heq : (p * a) * j + b0 =
              2 ^ (v - 1) * (2 * (((p * a) * j + b0) / (2 * 2 ^ (v - 1))) + 1) := by linarith
          have hdiv := Nat.mul_div_right (2 * (((p * a) * j + b0) / (2 * 2 ^ (v - 1))) + 1) h2pos
          rw [← heq] at hdiv; rw [hdiv]; omega
        have hfac : 2 * ((p * a) * j + b0) = 2 ^ v * (((p * a) * j + b0) / 2 ^ (v - 1)) := by
          have hd : 2 ^ (v - 1) * (((p * a) * j + b0) / 2 ^ (v - 1)) = (p * a) * j + b0 := by
            have := Nat.div_add_mod ((p * a) * j + b0) (2 ^ v)
            rw [hmod, h2v] at this
            have hdvd : 2 ^ (v - 1) ∣ (p * a) * j + b0 :=
              ⟨2 * (((p * a) * j + b0) / (2 * 2 ^ (v - 1))) + 1, by linarith⟩
            exact Nat.mul_div_cancel' hdvd
          rw [h2v, mul_assoc, mul_assoc]
          exact congrArg (2 * ·) (by simpa only [mul_assoc] using hd.symm)
        refine ⟨⟨_, hfac⟩, fun hd2 => ?_⟩
        rw [hfac, pow_succ] at hd2
        have : 2 ∣ ((p * a) * j + b0) / 2 ^ (v - 1) :=
          (mul_dvd_mul_iff_left (by positivity : (2 : ℕ) ^ v ≠ 0)).mp hd2
        omega
    set yv := syrOddStepP p c (x0 + 2 * a * j0)
    have hspec0 := syrOddStepP_spec hp hc (show (x0 + 2 * a * j0) % 2 = 1 by
      rw [Nat.add_mod, show 2 * a * j0 = 2 * (a * j0) by ring, Nat.mul_mod_right, hx0])
    have hv0 : padicValNat 2 (p * (x0 + 2 * a * j0) + c) = v :=
      (hval_eq j0).mpr ((hfac_iff j0).mpr hj0_mod)
    refine ⟨yv, hspec0.2.2, fun q => j0 + 2 ^ v * q, ?_, ?_⟩
    · intro q hq
      have hpow : 2 ^ v * 2 ^ (R - v) = 2 ^ R := by rw [← pow_add, Nat.add_sub_of_le hvR]
      have hf_lt : j0 + 2 ^ v * q < 2 ^ R := by
        have h1 : 2 ^ v * (q + 1) ≤ 2 ^ v * 2 ^ (R - v) := Nat.mul_le_mul_left _ hq
        rw [mul_add, mul_one, hpow] at h1; omega
      have hmod_f : ((p * a) * (j0 + 2 ^ v * q) + b0) % 2 ^ v = 2 ^ (v - 1) := by
        have hmod0 : ((p * a) * j0 + b0) % 2 ^ v = 2 ^ (v - 1) := (hfac_iff j0).mpr hj0_mod
        rw [show (p * a) * (j0 + 2 ^ v * q) + b0 = ((p * a) * j0 + b0) + 2 ^ v * ((p * a) * q) by ring,
          Nat.add_mul_mod_self_left, hmod0]
      have hmul_f : 2 ^ v * (yv + 2 * (p * a) * q) = p * (x0 + 2 * a * (j0 + 2 ^ v * q)) + c := by
        have hy0 := hspec0.2.1; rw [hv0] at hy0
        calc 2 ^ v * (yv + 2 * (p * a) * q)
            = 2 ^ v * yv + p * (2 * a * (2 ^ v * q)) := by ring
          _ = (p * (x0 + 2 * a * j0) + c) + p * (2 * a * (2 ^ v * q)) := by rw [hy0]
          _ = p * (x0 + 2 * a * (j0 + 2 ^ v * q)) + c := by ring
      have hy_odd : (yv + 2 * (p * a) * q) % 2 = 1 := by
        rw [Nat.add_mod, show 2 * (p * a) * q = 2 * (p * a * q) by ring, Nat.mul_mod_right, hspec0.2.2]
      exact ⟨hf_lt, (hval_eq _).mpr hmod_f, syrOddStepP_eq_of_factor hy_odd hmul_f⟩
    · intro j hj hvj
      have hmod_j : ((p * a) * j + (b0 + 2 ^ (v - 1))) % 2 ^ v = 0 :=
        (hfac_iff j).mp ((hval_eq j).mp hvj)
      have hj_rem : j % 2 ^ v = j0 := by
        have hrm : ((p * a) * (j % 2 ^ v) + (b0 + 2 ^ (v - 1))) % 2 ^ v = 0 := by
          have hd := Nat.div_add_mod j (2 ^ v)
          have : (p * a) * j + (b0 + 2 ^ (v - 1)) =
              ((p * a) * (j % 2 ^ v) + (b0 + 2 ^ (v - 1))) + 2 ^ v * ((p * a) * (j / 2 ^ v)) := by
            conv_lhs => rw [← hd]
            ring
          rw [this, Nat.add_mul_mod_self_left] at hmod_j; exact hmod_j
        exact (hj0_uniq (j % 2 ^ v) (Nat.mod_lt _ (by positivity))).mp hrm
      refine ⟨j / 2 ^ v, ?_, ?_⟩
      · have hpow : 2 ^ v * 2 ^ (R - v) = 2 ^ R := by rw [← pow_add, Nat.add_sub_of_le hvR]
        have hd := Nat.div_add_mod j (2 ^ v)
        exact Nat.lt_of_mul_lt_mul_left (a := 2 ^ v) (by rw [hpow]; omega)
      · have hd := Nat.div_add_mod j (2 ^ v); rw [hj_rem] at hd; dsimp only; omega
  · by_cases hR0 : R = 0
    · subst hR0
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    · obtain ⟨j_ov, _, _, hj_uniq⟩ :=
        exists_unique_affine_sol (m := R) (a := p * a) (b := b0) hpa_odd
      refine Finset.card_le_one.mpr fun j1 h1 j2 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
      have hdvd_of : ∀ j : ℕ, R + 1 ≤ padicValNat 2 (p * (x0 + 2 * a * j) + c) →
          ((p * a) * j + b0) % 2 ^ R = 0 := fun j hj => by
        have hd : 2 ^ (R + 1) ∣ p * (x0 + 2 * a * j) + c :=
          dvd_trans (Nat.pow_dvd_pow 2 hj) (by rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 2 _)
        rw [hlin j, pow_succ'] at hd
        exact Nat.mod_eq_zero_of_dvd ((mul_dvd_mul_iff_left (by omega : (2 : ℕ) ≠ 0)).mp hd)
      rw [(hj_uniq j1 h1.1).mp (hdvd_of j1 h1.2), (hj_uniq j2 h2.1).mp (hdvd_of j2 h2.2)]

lemma oddShell_card_eq_range_filter {M : ℕ} (hM : 1 ≤ M) (P : ℕ → Prop)
    [DecidablePred P] :
    ((dyadicOddShell M).filter P).card =
      ((Finset.range (2 ^ (M - 1))).filter (fun j => P (2 ^ M + 1 + 2 * 1 * j))).card := by
  have h1 : 2 ^ M = 2 * 2 ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
  have h2 : 2 ^ (M + 1) = 2 * (2 * 2 ^ (M - 1)) := by rw [pow_succ', h1]
  refine Finset.card_bij (fun x _ => (x - 2 ^ M) / 2) ?_ ?_ ?_
  · intro x hx
    simp only [dyadicOddShell, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hx ⊢
    have heq : 2 ^ M + 1 + 2 * 1 * ((x - 2 ^ M) / 2) = x := by omega
    exact ⟨by omega, heq.symm ▸ hx.2⟩
  · intro x1 h1' x2 h2' heq
    simp only [dyadicOddShell, Finset.mem_filter, Finset.mem_Ico] at h1' h2'
    omega
  · intro j hj
    simp only [dyadicOddShell, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hj ⊢
    exact ⟨2 ^ M + 1 + 2 * 1 * j, ⟨⟨⟨by omega, by omega⟩, by omega⟩, hj.2⟩, by omega⟩

/-! ## 3. Exact Rational Brackets for `thetaMinusP p` (`p ∈ {5, 7, 11, 13}`) -/

private lemma log_ratio_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (m : ℕ) :
    let S := ∑ k ∈ Finset.range m, 2 * t ^ (2 * k + 1) / (2 * k + 1 : ℝ)
    S ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤ S + 2 * t ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - t ^ 2)) := by
  intro S
  have hder : ∀ x : ℝ, 0 ≤ x → x ≤ t →
      HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u)) -
        ∑ k ∈ Finset.range m, 2 * u ^ (2 * k + 1) / (2 * k + 1 : ℝ))
        (2 * x ^ (2 * m) / (1 - x ^ 2)) x := by
    intro x hx0 hxt
    have h1x : 0 < 1 - x := by linarith
    have h1px : 0 < 1 + x := by linarith
    have hlog : HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u))) (2 / (1 - x ^ 2)) x := by
      have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + x)) x := by simpa using ((hasDerivAt_id' x).const_add 1).log h1px.ne'
      have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - x)) x := by simpa using ((hasDerivAt_id' x).const_sub 1).log h1x.ne'
      have heq_f : ∀ᶠ u in nhds x, Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) := by
        filter_upwards [Ioo_mem_nhds (by linarith : -1 < x) (by linarith : x < 1)] with u hu; exact Real.log_div (by linarith [hu.1]) (by linarith [hu.2])
      exact ((show 1 / (1 + x) - -1 / (1 - x) = 2 / (1 - x ^ 2) by field_simp [h1px.ne', h1x.ne', (show 1 - x ^ 2 ≠ 0 by nlinarith)]; ring) ▸ (hd1.sub hd2)).congr_of_eventuallyEq heq_f
    have hpoly : HasDerivAt (fun u : ℝ => ∑ k ∈ Finset.range m, 2 * u ^ (2 * k + 1) / (2 * k + 1 : ℝ))
        (∑ k ∈ Finset.range m, 2 * x ^ (2 * k)) x := by
      have hs := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range m) =>
        (hasDerivAt_pow (2 * k + 1) x).const_mul (2 : ℝ) |>.div_const (2 * k + 1 : ℝ)
      convert hs using 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.add_sub_cancel]; push_cast
      field_simp [(show (2 * k + 1 : ℝ) ≠ 0 by positivity)]
    have hgeom : 2 / (1 - x ^ 2) - ∑ k ∈ Finset.range m, 2 * x ^ (2 * k) =
        2 * x ^ (2 * m) / (1 - x ^ 2) := by
      have hs : ∑ k ∈ Finset.range m, 2 * x ^ (2 * k) = 2 * ∑ k ∈ Finset.range m, (x ^ 2) ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [← pow_mul]
      rw [hs, geom_sum_eq (by nlinarith : x ^ 2 ≠ 1)]
      field_simp [(show 1 - x ^ 2 ≠ 0 by nlinarith), (show x ^ 2 - 1 ≠ 0 by nlinarith)]; ring
    exact hgeom ▸ (hlog.sub hpoly)
  set f := fun u : ℝ => Real.log ((1 + u) / (1 - u)) -
    ∑ k ∈ Finset.range m, 2 * u ^ (2 * k + 1) / (2 * k + 1 : ℝ)
  have hf0 : f 0 = 0 := by simp [f]
  have hlo : 0 ≤ f t := by
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun x hx => (hder x hx.1 hx.2).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx).1 (interior_subset hx).2).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hder x (interior_subset hx).1 (interior_subset hx).2).deriv]
        exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (interior_subset hx).1 (2 * m)))
          (by have h1 := (interior_subset hx).1; have h2 := (interior_subset hx).2; nlinarith))
    simpa [hf0] using hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  have hhi : f t ≤ 2 * t ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - t ^ 2)) := by
    set g := fun u : ℝ => 2 * u ^ (2 * m + 1) / ((2 * m + 1 : ℝ) * (1 - t ^ 2)) - f u
    have hdg : ∀ x : ℝ, 0 ≤ x → x ≤ t → HasDerivAt g
        (2 * x ^ (2 * m) / (1 - t ^ 2) - 2 * x ^ (2 * m) / (1 - x ^ 2)) x := fun x hx0 hxt => by
      have h := ((hasDerivAt_pow (2 * m + 1) x).const_mul 2 |>.div_const
        ((2 * m + 1 : ℝ) * (1 - t ^ 2))).sub (hder x hx0 hxt)
      convert h using 1; push_cast
      field_simp [(show (2 * m + 1 : ℝ) ≠ 0 by positivity), (show 1 - t ^ 2 ≠ 0 by nlinarith)]
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun x hx => (hdg x hx.1 hx.2).continuousAt.continuousWithinAt)
      (fun x hx => (hdg x (interior_subset hx).1 (interior_subset hx).2).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx' := interior_subset hx; rw [(hdg x hx'.1 hx'.2).deriv]
        have h1 : 0 ≤ 2 * x ^ (2 * m) := mul_nonneg (by norm_num) (pow_nonneg hx'.1 (2 * m))
        exact sub_nonneg.mpr (div_le_div_of_nonneg_left h1 (by nlinarith [hx'.1, hx'.2])
          (by nlinarith [hx'.1, hx'.2])))
    have := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    simp only [g, hf0, zero_pow (by omega : 2 * m + 1 ≠ 0), mul_zero, zero_div, sub_zero] at this
    linarith
  exact ⟨by linarith, by linarith⟩

private lemma exp_t10_bounds {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.exp x - ∑ k ∈ Finset.range 10, x ^ k / (Nat.factorial k : ℝ)| ≤ 1 / 3000000000 := by
  have hb := Real.exp_bound (show |x| ≤ 1 by linarith) (show 0 < 10 by decide)
  have herr : |x| ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℝ))) ≤ 1 / 3000000000 := by
    have hpow : |x| ^ 10 ≤ (1 / 2 : ℝ) ^ 10 := pow_le_pow_left₀ (abs_nonneg x) hx 10
    calc _ ≤ (1 / 2 : ℝ) ^ 10 * ((Nat.succ 10 : ℝ) / ((Nat.factorial 10 : ℝ) * (10 : ℝ))) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ 1 / 3000000000 := by norm_num [Nat.factorial]
  exact le_trans hb herr

private lemma qDown_bracket_cert {p : ℕ} {lo hi hi1 hi2 lo1 lo2 : ℝ}
    (hp5 : 5 ≤ p) (hhi0 : 0 < hi)
    (hh1 : lo * Real.log 2 / 2 ≤ hi1) (hh2 : lo * (Real.log 2 - Real.log (p : ℝ)) / 4 ≤ hi2)
    (hl1 : lo1 ≤ hi * Real.log 2 / 2) (hl2 : lo2 ≤ hi * (Real.log 2 - Real.log (p : ℝ)) / 4)
    (ha1 : |hi1| ≤ 1 / 2) (ha2 : |hi2| ≤ 1 / 2) (hb1 : |lo1| ≤ 1 / 2) (hb2 : |lo2| ≤ 1 / 2)
    (hpos1 : 0 ≤ (∑ k ∈ Finset.range 10, lo1 ^ k / (Nat.factorial k : ℝ)) - 1 / 3000000000)
    (hpos2 : 0 ≤ (∑ k ∈ Finset.range 10, lo2 ^ k / (Nat.factorial k : ℝ)) - 1 / 3000000000)
    (hcup : ((∑ k ∈ Finset.range 10, hi1 ^ k / (Nat.factorial k : ℝ)) + 1 / 3000000000) ^ 2 +
      ((∑ k ∈ Finset.range 10, hi2 ^ k / (Nat.factorial k : ℝ)) + 1 / 3000000000) ^ 4 < 2)
    (hclow : 2 < ((∑ k ∈ Finset.range 10, lo1 ^ k / (Nat.factorial k : ℝ)) - 1 / 3000000000) ^ 2 +
      ((∑ k ∈ Finset.range 10, lo2 ^ k / (Nat.factorial k : ℝ)) - 1 / 3000000000) ^ 4) :
    lo < thetaMinusP p ∧ thetaMinusP p < hi := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_eq : ∀ th : ℝ, qDown p th = 2 - Real.exp (th * Real.log 2) -
      Real.exp (th * (Real.log 2 - Real.log (p : ℝ))) := fun th => by
    unfold qDown; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_def_of_pos (div_pos (by norm_num) hp_pos),
      Real.log_div (by norm_num) hp_pos.ne', mul_comm (Real.log 2) th,
      mul_comm (Real.log 2 - Real.log (p : ℝ)) th]
  have hq_lo : 0 < qDown p lo := by
    rw [hq_eq]
    have e1 := pow_le_pow_left₀ (Real.exp_pos _).le (le_trans (Real.exp_le_exp.mpr hh1) (by have h := (abs_le.mp (exp_t10_bounds ha1)).2; linarith) : Real.exp (lo * Real.log 2 / 2) ≤ (∑ k ∈ Finset.range 10, hi1 ^ k / (Nat.factorial k : ℝ)) + 1 / 3000000000) 2
    have e2 := pow_le_pow_left₀ (Real.exp_pos _).le (le_trans (Real.exp_le_exp.mpr hh2) (by have h := (abs_le.mp (exp_t10_bounds ha2)).2; linarith) : Real.exp (lo * (Real.log 2 - Real.log (p : ℝ)) / 4) ≤ (∑ k ∈ Finset.range 10, hi2 ^ k / (Nat.factorial k : ℝ)) + 1 / 3000000000) 4
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (lo * Real.log 2 / 2) = lo * Real.log 2 by push_cast; ring] at e1
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (lo * (Real.log 2 - Real.log (p : ℝ)) / 4) = lo * (Real.log 2 - Real.log (p : ℝ)) by push_cast; ring] at e2; linarith
  have hq_hi : qDown p hi < 0 := by
    rw [hq_eq]
    have e1 := pow_le_pow_left₀ hpos1 (le_trans (by have h := (abs_le.mp (exp_t10_bounds hb1)).1; linarith) (Real.exp_le_exp.mpr hl1) : (∑ k ∈ Finset.range 10, lo1 ^ k / (Nat.factorial k : ℝ)) - 1 / 3000000000 ≤ Real.exp (hi * Real.log 2 / 2)) 2
    have e2 := pow_le_pow_left₀ hpos2 (le_trans (by have h := (abs_le.mp (exp_t10_bounds hb2)).1; linarith) (Real.exp_le_exp.mpr hl2) : (∑ k ∈ Finset.range 10, lo2 ^ k / (Nat.factorial k : ℝ)) - 1 / 3000000000 ≤ Real.exp (hi * (Real.log 2 - Real.log (p : ℝ)) / 4)) 4
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (hi * Real.log 2 / 2) = hi * Real.log 2 by push_cast; ring] at e1
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (hi * (Real.log 2 - Real.log (p : ℝ)) / 4) = hi * (Real.log 2 - Real.log (p : ℝ)) by push_cast; ring] at e2; linarith
  obtain ⟨_, _, hz, hpos, hneg⟩ := qDown_sign_of_root hp5
  exact ⟨by by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with heq | hgt; exact absurd (by rw [← heq, hz] at hq_lo; exact hq_lo) (lt_irrefl (0 : ℝ)); linarith [hneg lo hgt],
    by by_contra hge; push Not at hge; rcases eq_or_lt_of_le hge with heq | hgt; exact absurd (by rw [heq, hz] at hq_hi; exact hq_hi) (lt_irrefl (0 : ℝ)); linarith [hpos hi hhi0 hgt]⟩

/-- Exact rational brackets for `thetaMinusP p` at `p ∈ {5, 7, 11, 13}`. -/
theorem pt317_theta_minus_brackets :
    (3490 / 10000 < thetaMinusP 5 ∧ thetaMinusP 5 < 3491 / 10000) ∧
    (6264 / 10000 < thetaMinusP 7 ∧ thetaMinusP 7 < 6265 / 10000) ∧
    (8041 / 10000 < thetaMinusP 11 ∧ thetaMinusP 11 < 8042 / 10000) ∧
    (8427 / 10000 < thetaMinusP 13 ∧ thetaMinusP 13 < 8428 / 10000) := by
  have hl2_lo : (0.69314718 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < (0.69314719 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hl5 := log_ratio_bounds (t := 1 / 9) (by norm_num) (by norm_num) 4
  rw [show (1 + (1 : ℝ) / 9) / (1 - 1 / 9) = 5 / 4 by norm_num, Real.log_div (by norm_num) (by norm_num),
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hl5; push_cast at hl5; norm_num [Finset.sum_range_succ] at hl5
  have hl7 := log_ratio_bounds (t := 1 / 15) (by norm_num) (by norm_num) 4
  rw [show (1 + (1 : ℝ) / 15) / (1 - 1 / 15) = 8 / 7 by norm_num, Real.log_div (by norm_num) (by norm_num),
    show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at hl7; push_cast at hl7; norm_num [Finset.sum_range_succ] at hl7
  have hl11 := log_ratio_bounds (t := 3 / 19) (by norm_num) (by norm_num) 5
  rw [show (1 + (3 : ℝ) / 19) / (1 - 3 / 19) = 11 / 8 by norm_num, Real.log_div (by norm_num) (by norm_num),
    show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at hl11; push_cast at hl11; norm_num [Finset.sum_range_succ] at hl11
  have hl13 := log_ratio_bounds (t := 3 / 29) (by norm_num) (by norm_num) 4
  rw [show (1 + (3 : ℝ) / 29) / (1 - 3 / 29) = 16 / 13 by norm_num, Real.log_div (by norm_num) (by norm_num),
    show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at hl13; push_cast at hl13; norm_num [Finset.sum_range_succ] at hl13
  exact ⟨qDown_bracket_cert (by decide) (by norm_num) (hi1 := 0.1209542) (hi2 := -0.0799463) (lo1 := 0.1209888) (lo2 := -0.0799693)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    qDown_bracket_cert (by decide) (by norm_num) (hi1 := 0.2170937) (hi2 := -0.1961826) (lo1 := 0.2171283) (lo2 := -0.1962141)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    qDown_bracket_cert (by decide) (by norm_num) (hi1 := 0.2786799) (hi2 := -0.3426969) (lo1 := 0.2787144) (lo2 := -0.3427397)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial]),
    qDown_bracket_cert (by decide) (by norm_num) (hi1 := 0.2920576) (hi2 := -0.3943419) (lo1 := 0.2920922) (lo2 := -0.3943888)
      (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num [Finset.sum_range_succ, Nat.factorial])⟩

end PostTaoBridge.OddCLundbergRuinBase

/- APAF Bioinformatics | OddCLundbergRuinBase.lean | Approved | 2026-12-28 -/
