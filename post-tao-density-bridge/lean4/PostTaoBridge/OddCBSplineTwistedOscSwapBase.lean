/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCBSplineRenewalInversionBase
import PostTaoBridge.OddCBSplineScaledTailCore
import PostTaoBridge.OddCBSplineCoarseBackwardBase
import PostTaoBridge.OddCBSplineAbelRemainderBase
import PostTaoBridge.OddCTwistedProposition117Core

/-!
# Twisted `L¹` Lift-Difference Decay & Compact-Window B-Spline Fourier Swap

Split from `OddCBSplineFourierDecouplingBase.lean` (Wave 108, keeping both modules `< 600` lines).
Proves:
1. `interval_integral_finset_sum` and `geomRealTupleExpect_zero`: finite-sum integral swap and
   zero expectation helpers.
2. `syrTwistedDist_fine_scale_osc_decay`: uniform-in-`θ` `L¹` lift-difference decay across
   scales `k₀ ≤ k₁`, telescoping `twisted_liftDiffC_l1_inv_pow_decay`.
3. `fineBSplineWeight`, `coarseBSplineWeight`, and `geom_bspline_compact_swap`: fine and coarse
   B-spline residue weights and compact-window (`R = 1`) `boundedLists` Fourier swap.

Zero `MeasureTheory` in exported theorem statements, zero `ENNReal`, zero `maxHeartbeats`,
zero `sorry`, zero `native_decide`.
-/

namespace PostTaoBridge.OddCBSplineTwistedOscSwapBase

open scoped BigOperators
open Real
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.TwistedSyracuseCharacteristic
open PostTaoBridge.TwistedSection6StepDecay
open PostTaoBridge.SuperOrliczStepDecay
open PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
open PostTaoBridge.OddCFirstPassageNoneTailCore
open PostTaoBridge.OddCFirstPassageCoarseCouplingCore
open PostTaoBridge.OddCFirstPassageStabilizationMainCore
open PostTaoBridge.OddCTwistedProposition117Core
open PostTaoBridge.OddCBSplineCharFuncBase
open PostTaoBridge.OddCBSplineFourierFejerBase
open PostTaoBridge.OddCBSplineRenewalInversionBase
open PostTaoBridge.OddCBSplineScaledChernoffAndCoverBase
open PostTaoBridge.OddCBSplineScaledTailCore
open PostTaoBridge.OddCBSplineCoarseBackwardBase
open PostTaoBridge.OddCBSplineAbelRemainderBase
open PostTaoBridge.OddCLogAveragingPassOptBase
open PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
open PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore
open PostTaoBridge.OddCUnconditionalOneStepRecursionCore

noncomputable section

/-! ## 1. Twisted `L¹` Lift-Difference Decay & `boundedLists` Fourier Decoupling -/

lemma interval_integral_finset_sum {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {a b : ℝ} (f : ι → ℝ → E)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ ξ in a..b, ∑ i ∈ s, f i ξ = ∑ i ∈ s, ∫ ξ in a..b, f i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    simp_rw [Finset.sum_insert hx]
    have hfx := hf x (Finset.mem_insert_self x s)
    have hfs : IntervalIntegrable (fun ξ => ∑ i ∈ s, f i ξ) MeasureTheory.volume a b := by
      have h0 : IntervalIntegrable (∑ i ∈ s, f i) MeasureTheory.volume a b :=
        IntervalIntegrable.sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)
      exact (show (∑ i ∈ s, f i) = (fun ξ => ∑ i ∈ s, f i ξ) from funext fun ξ => Finset.sum_apply ξ s f) ▸ h0
    rw [intervalIntegral.integral_add hfx hfs, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma geomRealTupleExpect_zero (r : ℕ) : geomRealTupleExpect r (fun _ => 0) = 0 := by
  simpa using geomRealTupleExpect_mul_left r 0 (fun _ => 1)

lemma cont_twistedStepChar : Continuous twistedStepChar := by
  have heq : twistedStepChar = fun θ : ℝ =>
      ∑' j : ℕ, ((1 / 2 : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) ^ (j + 1) :=
    funext fun θ => (twisted_geometric_characteristic_modulus_and_gaussian_decay.1 θ).symm
  rw [heq]
  refine continuous_tsum (fun j => by
    have hc : Continuous (fun θ : ℝ => (1 / 2 : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    exact hc.pow (j + 1))
    ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)) fun j θ => ?_
  rw [norm_pow, norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Complex.norm_exp_ofReal_mul_I, mul_one, pow_succ']

private lemma norm_twistedStepChar_le_one (θ : ℝ) : ‖twistedStepChar θ‖ ≤ 1 := by
  rw [← (twisted_geometric_characteristic_modulus_and_gaussian_decay.1 θ)]
  have hpt : ∀ j : ℕ, ‖((1 / 2 : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I)) ^ (j + 1)‖ = (1 / 2 : ℝ) ^ (j + 1) :=
    fun j => by
      rw [norm_pow, norm_mul, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Complex.norm_exp_ofReal_mul_I, mul_one]
  refine (norm_tsum_le_tsum_norm (((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)).congr
    fun j => by rw [← pow_succ', hpt])).trans_eq ?_
  have hts : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := by
    rw [← tsum_mul_left]; exact tsum_congr fun j => pow_succ' _ _
  simp_rw [hpt]; rw [hts, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

lemma sum_proj_fibre_real {a b : ℕ} (hab : a ≤ b) (f : ZMod (3 ^ a) → ℝ) :
    have := neZero_three_pow b; have := neZero_three_pow a
    ∑ w : ZMod (3 ^ b), f (projMod3Pow b a hab w) = (3 : ℝ) ^ (b - a) * ∑ u : ZMod (3 ^ a), f u := by
  have := neZero_three_pow b; have := neZero_three_pow a
  induction b with
  | zero => have : a = 0 := Nat.eq_zero_of_le_zero hab; subst this; simp [projMod3Pow]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt; · simp [projMod3Pow]
    · have hak : a ≤ k := Nat.lt_succ_iff.mp hlt; have : NeZero (3 ^ k) := neZero_three_pow k
      have hcomp : ∀ w : ZMod (3 ^ (k + 1)),
          projMod3Pow (k + 1) a hab w = projMod3Pow k a hak (projMod3Pow (k + 1) k (Nat.le_succ k) w) :=
        fun w => (RingHom.congr_fun (ZMod.castHom_comp (Nat.pow_dvd_pow 3 hak) (Nat.pow_dvd_pow 3 (Nat.le_succ k))) w).symm
      simp_rw [hcomp]
      have hstep : ∑ w : ZMod (3 ^ (k + 1)), f (projMod3Pow k a hak (projMod3Pow (k + 1) k (Nat.le_succ k) w)) =
          (3 : ℝ) * ∑ v : ZMod (3 ^ k), f (projMod3Pow k a hak v) := by
        rw [PostTaoBridge.ThreeAdicEntropyCalculusBase.sum_zmod_succ_eq_tritLift3 k _, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        have hpl : ∀ t : Fin 3, projMod3Pow (k + 1) k (Nat.le_succ k)
            (PostTaoBridge.ThreeAdicEntropyCalculusBase.tritLift3 k u t) = u := fun t => by
          unfold projMod3Pow; apply ZMod.val_injective; simp only [ZMod.castHom_apply, ZMod.cast_eq_val,
            ZMod.val_natCast, PostTaoBridge.ThreeAdicEntropyCalculusBase.tritLift3_val,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt u)]
        rw [hpl 0, hpl 1, hpl 2]; ring
      rw [hstep, ih hak (neZero_three_pow k), show k + 1 - a = (k - a) + 1 by omega, pow_succ']; ring

/-- Uniform-in-`θ` `L¹` twisted lift-difference decay (`twisted_liftDiffC_l1_inv_pow_decay`). -/
theorem syrTwistedDist_fine_scale_osc_decay (hdec_all : AllLevelTwistedFourierDecay) (p_deg : ℕ) :
    ∃ C_osc : ℝ, 0 < C_osc ∧ ∀ (θ : ℝ) (k₀ k₁ : ℕ), 1 ≤ k₀ → ∀ (hk01 : k₀ ≤ k₁),
      (have := neZero_three_pow k₁; have := neZero_three_pow k₀
       ∑ w : ZMod (3 ^ k₁),
         ‖syrTwistedDist k₁ θ w -
           ((1 / 3 : ℂ) * twistedStepChar θ) ^ (k₁ - k₀) *
             syrTwistedDist k₀ θ (projMod3Pow k₁ k₀ hk01 w)‖ ≤
         C_osc * (k₀ : ℝ) ^ (-(p_deg : ℝ))) := by
  obtain ⟨C_step, hC_pos, hstep⟩ := twisted_liftDiffC_l1_inv_pow_decay hdec_all (p_deg + 2)
  refine ⟨C_step, hC_pos, fun θ k₀ k₁ hk0 hk01 => ?_⟩
  have htel : ∀ r : ℕ, (have := neZero_three_pow (k₀ + r); have := neZero_three_pow k₀
      ∑ w : ZMod (3 ^ (k₀ + r)), ‖syrTwistedDist (k₀ + r) θ w -
        ((1 / 3 : ℂ) * twistedStepChar θ) ^ r *
          syrTwistedDist k₀ θ (projMod3Pow (k₀ + r) k₀ (Nat.le_add_right _ _) w)‖ ≤
      ∑ j ∈ Finset.Ico k₀ (k₀ + r), C_step / (((j + 1 : ℕ) : ℝ) ^ (p_deg + 2))) := fun r => by
    induction r with
    | zero => simp [projMod3Pow]
    | succ r ih =>
      have : NeZero (3 ^ (k₀ + r + 1)) := neZero_three_pow (k₀ + r + 1)
      have : NeZero (3 ^ (k₀ + r)) := neZero_three_pow (k₀ + r)
      have : NeZero (3 ^ k₀) := neZero_three_pow k₀
      let α : ℂ := (1 / 3 : ℂ) * twistedStepChar θ
      have hα_n : ‖α‖ ≤ 1 / 3 := by
        rw [norm_mul, show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith [norm_twistedStepChar_le_one θ]
      have hcomp : ∀ w : ZMod (3 ^ (k₀ + r + 1)),
          projMod3Pow (k₀ + r + 1) k₀ (by omega) w =
            projMod3Pow (k₀ + r) k₀ (Nat.le_add_right _ _) (projMod3Pow (k₀ + r + 1) (k₀ + r) (Nat.le_succ _) w) :=
        fun w => (RingHom.congr_fun (ZMod.castHom_comp (Nat.pow_dvd_pow 3 (Nat.le_add_right _ _)) (Nat.pow_dvd_pow 3 (Nat.le_succ _))) w).symm
      have hfib := sum_proj_fibre_real (Nat.le_succ (k₀ + r)) (fun u =>
        ‖syrTwistedDist (k₀ + r) θ u - α ^ r * syrTwistedDist k₀ θ (projMod3Pow (k₀ + r) k₀ (Nat.le_add_right _ _) u)‖)
      rw [show k₀ + r + 1 - (k₀ + r) = 1 by omega, pow_one] at hfib
      have hstep_eq : k₀ + (r + 1) = k₀ + r + 1 := by omega
      have hcast : ∑ w : ZMod (3 ^ (k₀ + (r + 1))), ‖syrTwistedDist (k₀ + (r + 1)) θ w -
          α ^ (r + 1) * syrTwistedDist k₀ θ (projMod3Pow (k₀ + (r + 1)) k₀ (Nat.le_add_right _ _) w)‖ =
        ∑ w : ZMod (3 ^ (k₀ + r + 1)), ‖syrTwistedDist (k₀ + r + 1) θ w -
          α ^ (r + 1) * syrTwistedDist k₀ θ (projMod3Pow (k₀ + r + 1) k₀ (by omega) w)‖ := by
        cases hstep_eq; rfl
      refine (hcast.le).trans ?_
      rw [show k₀ + (r + 1) = (k₀ + r) + 1 by omega, Finset.sum_Ico_succ_top (by omega : k₀ ≤ k₀ + r)]
      refine le_trans (Finset.sum_le_sum (g := fun w =>
        ‖syrTwistedDist (k₀ + r + 1) θ w - α * syrTwistedDist (k₀ + r) θ (projMod3Pow (k₀ + r + 1) (k₀ + r) (Nat.le_succ _) w)‖ +
        (1 / 3 : ℝ) * ‖syrTwistedDist (k₀ + r) θ (projMod3Pow (k₀ + r + 1) (k₀ + r) (Nat.le_succ _) w) -
          α ^ r * syrTwistedDist k₀ θ (projMod3Pow (k₀ + r) k₀ (Nat.le_add_right _ _) (projMod3Pow (k₀ + r + 1) (k₀ + r) (Nat.le_succ _) w))‖)
        fun w _ => ?_) ?_
      · rw [hcomp w, pow_succ', mul_assoc]
        exact (norm_sub_le_norm_sub_add_norm_sub _ (α * syrTwistedDist (k₀ + r) θ _) _).trans
          (by rw [← mul_sub, norm_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hα_n (norm_nonneg _)))
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hfib, ← mul_assoc, show (1 / 3 : ℝ) * 3 = 1 by norm_num, one_mul, add_comm]
        exact add_le_add ih (hstep θ (k₀ + r))
  have h1 := htel (k₁ - k₀)
  have h1' : (have := neZero_three_pow k₁; have := neZero_three_pow k₀
      ∑ w : ZMod (3 ^ k₁), ‖syrTwistedDist k₁ θ w -
        ((1 / 3 : ℂ) * twistedStepChar θ) ^ (k₁ - k₀) *
          syrTwistedDist k₀ θ (projMod3Pow k₁ k₀ hk01 w)‖ ≤
      ∑ j ∈ Finset.Ico k₀ k₁, C_step / (((j + 1 : ℕ) : ℝ) ^ (p_deg + 2))) := by
    have hk_eq : k₀ + (k₁ - k₀) = k₁ := Nat.add_sub_cancel' hk01
    generalize k₁ - k₀ = r at hk_eq h1
    subst hk_eq; exact h1
  have hk0_pos : (0 : ℝ) < (k₀ : ℝ) := Nat.cast_pos.mpr hk0
  refine h1'.trans <| (Finset.sum_le_sum (g := fun j => (C_step * (k₀ : ℝ) ^ (-(p_deg : ℝ))) * (1 / (((j + 1 : ℕ) : ℝ) ^ 2))) fun j hj => by
    have hj1 : (k₀ : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by have := (Finset.mem_Ico.mp hj).1; omega : k₀ ≤ j + 1)
    have hjp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := lt_of_lt_of_le hk0_pos hj1
    rw [show C_step / (((j + 1 : ℕ) : ℝ) ^ (p_deg + 2)) = (C_step * (1 / ((j + 1 : ℕ) : ℝ) ^ p_deg)) * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) by
      rw [pow_add]; field_simp [hjp.ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by
      rw [Real.rpow_neg hk0_pos.le, Real.rpow_natCast, ← one_div]
      exact one_div_le_one_div_of_le (pow_pos hk0_pos p_deg) (pow_le_pow_left₀ hk0_pos.le hj1 p_deg)) hC_pos.le) (by positivity)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (?_ : ∑ j ∈ Finset.Ico k₀ k₁, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1) (by positivity)).trans_eq (mul_one _)
  have hterm : ∀ j ∈ Finset.Ico k₀ k₁, (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := fun j hj => by
    have hj1 : 1 ≤ j := le_trans hk0 (Finset.mem_Ico.mp hj).1
    have hp : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1; have hq : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
    rw [show (1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) = 1 / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) by field_simp [hp.ne', hq.ne']; push_cast; ring]
    exact one_div_le_one_div_of_le (mul_pos hp hq) (by rw [sq]; exact mul_le_mul_of_nonneg_right (by push_cast; linarith) hq.le)
  have htp : ∀ n : ℕ, ∑ j ∈ Finset.Ico k₀ (k₀ + n), ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) = 1 / (k₀ : ℝ) - 1 / ((k₀ + n : ℕ) : ℝ) := fun n => by
    induction n with | zero => simp | succ n ih => rw [show k₀ + (n + 1) = (k₀ + n) + 1 by omega, Finset.sum_Ico_succ_top (by omega), ih]; ring
  calc _ ≤ ∑ j ∈ Finset.Ico k₀ k₁, ((1 : ℝ) / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := Finset.sum_le_sum hterm
    _ = 1 / (k₀ : ℝ) - 1 / (k₁ : ℝ) := by simpa [Nat.add_sub_cancel' hk01] using htp (k₁ - k₀)
    _ ≤ 1 := (sub_le_self _ (by positivity)).trans (div_le_one_of_le₀ (by exact_mod_cast hk0) hk0_pos.le)

def fineBSplineWeight (k : ℕ) (Δ A_u : ℝ) (m' : ℕ) (w : ZMod (3 ^ m')) : ℝ :=
  have := neZero_three_pow m'
  geomRealTupleExpect m' (fun l => if syracIterOffset (halfMod3Pow m') l = w then
    trapezoidBSpline k Δ ((l.sum : ℝ) - (m' : ℝ) * log2R 3 - A_u) else 0)

def coarseBSplineWeight (k : ℕ) (Δ A_u : ℝ) (k_c m' : ℕ) (v : ZMod (3 ^ k_c)) : ℝ :=
  have := neZero_three_pow k_c
  geomRealTupleExpect k_c (fun l₀ => if syracIterOffset (halfMod3Pow k_c) l₀ = v then
    geomRealTupleExpect (m' - k_c) (fun l₁ =>
      trapezoidBSpline k Δ ((l₀.sum : ℝ) + (l₁.sum : ℝ) - (m' : ℝ) * log2R 3 - A_u)) else 0)

private lemma cont_geomTupleExpect_ind (r : ℕ) (p : List ℕ → Prop) [DecidablePred p] :
    Continuous (fun ξ : ℝ => geomTupleExpect r (fun l => if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ))) := by
  induction r generalizing p with
  | zero =>
    simp only [geomTupleExpect]
    by_cases h : p []
    · simp only [h, ↓reduceIte, List.sum_nil, Nat.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      exact continuous_const
    · simp only [h, ↓reduceIte]; exact (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
  | succ r ih =>
    have hterm : ∀ j : ℕ, Continuous (fun ξ : ℝ => ((1 / 2 : ℂ) ^ (j + 1)) * geomTupleExpect r (fun l =>
        if p ((j + 1) :: l) then Complex.exp (((ξ * (((j + 1) :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ))) := fun j => by
      have heq : (fun ξ : ℝ => geomTupleExpect r (fun l => if p ((j + 1) :: l) then Complex.exp (((ξ * (((j + 1) :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ))) =
          fun ξ => Complex.exp (((ξ * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
            geomTupleExpect r (fun l => if p ((j + 1) :: l) then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ)) :=
        funext fun ξ => by
          rw [← geomTupleExpect_mul_left]
          refine geomTupleExpect_congr_len r _ _ fun l _ _ => ?_
          by_cases hpl : p ((j + 1) :: l)
          · simp only [hpl, ↓reduceIte, ← Complex.exp_add, List.sum_cons]; congr 1; push_cast; ring
          · simp only [hpl, ↓reduceIte, mul_zero]
      have hc_exp : Continuous (fun ξ : ℝ => Complex.exp (((ξ * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const)
      exact (continuous_const : Continuous fun _ : ℝ => ((1 / 2 : ℂ) ^ (j + 1))).mul
        (heq.symm ▸ (hc_exp.mul (ih (fun l => p ((j + 1) :: l)))))
    have hbound : ∀ (j : ℕ) (ξ : ℝ), ‖((1 / 2 : ℂ) ^ (j + 1)) * geomTupleExpect r (fun l =>
        if p ((j + 1) :: l) then Complex.exp (((ξ * (((j + 1) :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ))‖ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j := fun j ξ => by
      rw [norm_mul, norm_pow, norm_div, norm_one, show ‖(2 : ℂ)‖ = 2 by norm_num, pow_succ']
      conv_rhs => rw [← mul_one ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      let G : List ℕ → ℂ := fun l => if p ((j + 1) :: l) then Complex.exp (((ξ * (((j + 1) :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0
      have hG : ∀ l, l.length = r → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ (1 : ℝ) := fun l _ _ => by
        dsimp [G]
        by_cases hpl : p ((j + 1) :: l)
        · simp only [hpl, ↓reduceIte]; exact (Complex.norm_exp_ofReal_mul_I _).le
        · simp only [hpl, ↓reduceIte, norm_zero, zero_le_one]
      exact (norm_geomTupleExpect_le_real r 1 (by norm_num) G hG).trans
        ((geomRealTupleExpect_mono_of_bd r 1 (by norm_num) (fun l => ‖G l‖) (fun _ => 1)
          (fun l hl ha => ⟨norm_nonneg _, hG l hl ha⟩) (fun _ _ _ => ⟨by norm_num, le_rfl⟩) hG).trans_eq
          (geomRealTupleExpect_const_one r))
    have hsum_c : Summable (fun j : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
    exact continuous_tsum hterm hsum_c hbound

lemma cont_syrTwistedDist (m : ℕ) (w : ZMod (3 ^ m)) : Continuous (fun ξ : ℝ => syrTwistedDist m ξ w) := by
  have : NeZero (3 ^ m) := neZero_three_pow m
  exact cont_geomTupleExpect_ind m (fun l => syracIterOffset (halfMod3Pow m) l = w)

private lemma norm_geomTupleExpect_sub_boundedLists (m K : ℕ) (G : List ℕ → ℂ)
    (hG : ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G l‖ ≤ 1) :
    ‖geomTupleExpect m G - ∑ l ∈ boundedLists m K, ((1 / 2 : ℝ) ^ l.sum : ℂ) * G l‖ ≤
      (m : ℝ) * (1 / 2 : ℝ) ^ K := by
  induction m generalizing G with
  | zero => simp [boundedLists, geomTupleExpect]
  | succ m ih =>
    have hsum_eq : ∑ l ∈ boundedLists (m + 1) K, ((1 / 2 : ℝ) ^ l.sum : ℂ) * G l =
        ∑ k ∈ Finset.range K, ((1 / 2 : ℂ) ^ (k + 1)) *
          ∑ l ∈ boundedLists m K, ((1 / 2 : ℝ) ^ l.sum : ℂ) * G ((k + 1) :: l) := by
      have hdisj : (Finset.Icc 1 K : Set ℕ).PairwiseDisjoint
          (fun a => (boundedLists m K).image (fun t => a :: t)) := fun a _ b _ hne =>
        Finset.disjoint_left.mpr fun _ h1 h2 => by
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
          exact hne (List.cons.inj h).1.symm
      rw [boundedLists, Finset.sum_biUnion hdisj]
      refine Finset.sum_bij (fun a _ => a - 1)
        (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp ha; omega))
        (fun a ha b hb h => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
        (fun k hk => ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun a ha => by
          have ha1 : a - 1 + 1 = a := by have := (Finset.mem_Icc.mp ha).1; omega
          rw [ha1, Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2), Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [List.sum_cons, pow_add]; push_cast; ring)
    have hGk : ∀ k : ℕ, ∀ l, l.length = m → (∀ a ∈ l, 1 ≤ a) → ‖G ((k + 1) :: l)‖ ≤ 1 :=
      fun k l hl hp => hG ((k + 1) :: l) (by simp [hl]) fun x hx => by
        rcases List.mem_cons.mp hx with rfl | h <;> [omega; exact hp x h]
    let seq : ℕ → ℂ := fun k => ((1 / 2 : ℂ) ^ (k + 1)) * geomTupleExpect m (fun l => G ((k + 1) :: l))
    have hsum_n : Summable (fun k : ℕ => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k) :=
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 2 : ℝ)
    have hseq_bd : ∀ k : ℕ, ‖seq k‖ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := fun k => by
      dsimp [seq]; rw [norm_mul, norm_pow, norm_div, norm_one, show ‖(2 : ℂ)‖ = 2 by norm_num, pow_succ']
      conv_rhs => rw [← mul_one ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (norm_geomTupleExpect_le_real m 1 (by norm_num) _ (hGk k)).trans
        ((geomRealTupleExpect_mono_of_bd m 1 (by norm_num) _ (fun _ => 1)
          (fun l hl ha => ⟨norm_nonneg _, hGk k l hl ha⟩) (fun _ _ _ => ⟨by norm_num, le_rfl⟩) (hGk k)).trans_eq
          (geomRealTupleExpect_const_one m))
    have hsum : Summable seq := hsum_n.of_norm_bounded hseq_bd
    rw [hsum_eq]; change ‖(∑' k : ℕ, seq k) - _‖ ≤ _
    rw [(hsum.sum_add_tsum_nat_add K).symm, show (∑ k ∈ Finset.range K, seq k) + (∑' k : ℕ, seq (k + K)) - _ =
      ((∑ k ∈ Finset.range K, seq k) - ∑ k ∈ Finset.range K, ((1 / 2 : ℂ) ^ (k + 1)) *
        ∑ l ∈ boundedLists m K, ((1 / 2 : ℝ) ^ l.sum : ℂ) * G ((k + 1) :: l)) + ∑' k : ℕ, seq (k + K) by ring]
    refine (norm_add_le _ _).trans ?_
    have hhead : ‖(∑ k ∈ Finset.range K, seq k) - ∑ k ∈ Finset.range K, ((1 / 2 : ℂ) ^ (k + 1)) *
        ∑ l ∈ boundedLists m K, ((1 / 2 : ℝ) ^ l.sum : ℂ) * G ((k + 1) :: l)‖ ≤ (m : ℝ) * (1 / 2 : ℝ) ^ K := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun k => (1 / 2 : ℝ) ^ (k + 1) * ((m : ℝ) * (1 / 2 : ℝ) ^ K)) fun k _ => by
        dsimp [seq]; rw [← mul_sub, norm_mul, norm_pow, norm_div, norm_one, show ‖(2 : ℂ)‖ = 2 by norm_num]
        exact mul_le_mul_of_nonneg_left (ih _ (hGk k)) (by positivity)).trans ?_)
      rw [← Finset.sum_mul]
      have hgeo : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
        have hle := hsum_n.sum_le_tsum (Finset.range K) (fun _ _ => by positivity)
        have hts : ∑' k : ℕ, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k = 1 := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        rw [hts] at hle
        exact (Finset.sum_congr rfl fun k _ => pow_succ' _ _).le.trans hle
      exact (mul_le_mul_of_nonneg_right hgeo (by positivity)).trans_eq (one_mul _)
    have htail : ‖∑' k : ℕ, seq (k + K)‖ ≤ (1 / 2 : ℝ) ^ K := by
      have hsn_sh : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ K * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)) := hsum_n.mul_left _
      refine (norm_tsum_le_tsum_norm (hsum.comp_injective (add_left_injective K)).norm).trans ?_
      refine (Summable.tsum_le_tsum (fun k => (hseq_bd (k + K)).trans_eq (by rw [pow_add]; ring)) (hsum.comp_injective (add_left_injective K)).norm hsn_sh).trans_eq ?_
      rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    rw [Nat.cast_add, Nat.cast_one]; linarith

lemma geom_bspline_compact_swap {k : ℕ} (hk : 2 ≤ k) {Δ : ℝ} (hΔ : 0 < Δ)
    (r : ℕ) (p : List ℕ → Prop) [DecidablePred p] (off : ℝ) :
    ‖((geomRealTupleExpect r (fun l => if p l then trapezoidBSpline k Δ ((l.sum : ℝ) - off) else 0) : ℝ) : ℂ) -
      (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-1 : ℝ)..1,
        trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
          geomTupleExpect r (fun l => if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)‖ ≤
      (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / Δ) ^ k * geomRealTupleExpect r (fun l => if p l then 1 else 0) := by
  set E := (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / Δ) ^ k
  have hpi : 0 < Real.pi := Real.pi_pos
  have hbd_g : ∀ l : List ℕ, ‖((if p l then trapezoidBSpline k Δ ((l.sum : ℝ) - off) else 0 : ℝ) : ℂ)‖ ≤ 1 := fun l => by
    rw [Complex.norm_real, Real.norm_eq_abs]; split_ifs; rw [abs_of_nonneg (trapezoidBSpline_mem_Icc (by omega) hΔ _).1]; exact (trapezoidBSpline_mem_Icc (by omega) hΔ _).2; simp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos_coef : 0 < (r : ℝ) * (1 + Δ / Real.pi) + 1 := by positivity
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (div_pos hε hpos_coef) (by norm_num : (1 / 2 : ℝ) < 1)
  have hbl_r := abs_geomRealTupleExpect_sub_boundedLists r K (fun l => if p l then trapezoidBSpline k Δ ((l.sum : ℝ) - off) else 0)
    (fun l _ _ => ⟨by split_ifs; exact (trapezoidBSpline_mem_Icc (by omega) hΔ _).1; norm_num, by split_ifs; exact (trapezoidBSpline_mem_Icc (by omega) hΔ _).2; norm_num⟩)
  let hsum_g : ℂ := ∑ l ∈ boundedLists r K, ((1 / 2 : ℝ) ^ l.sum : ℂ) *
    (if p l then ((trapezoidBSpline k Δ ((l.sum : ℝ) - off) : ℝ) : ℂ) else 0)
  let hsum_I : ℂ := (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-1 : ℝ)..1,
    trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
      ∑ l ∈ boundedLists r K, ((1 / 2 : ℝ) ^ l.sum : ℂ) * (if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
  have hswap_fin : hsum_I = ∑ l ∈ boundedLists r K, ((1 / 2 : ℝ) ^ l.sum : ℂ) *
      (if p l then (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-1 : ℝ)..1,
        trapezoidBSplineHat k Δ ξ * Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - off : ℝ) : ℂ)) else 0) := by
    dsimp [hsum_I]
    simp_rw [Finset.mul_sum]
    rw [interval_integral_finset_sum (boundedLists r K) (fun l ξ =>
      trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
        (((1 / 2 : ℝ) ^ l.sum : ℂ) * (if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)))
      fun l _ => by
        have hc1 : Continuous (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ))) :=
          (continuous_trapezoidBSplineHat k Δ).mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
        have hc2 : Continuous (fun ξ : ℝ => ((1 / 2 : ℝ) ^ l.sum : ℂ) * (if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)) := by
          by_cases hpl : p l
          · simp only [hpl, ↓reduceIte]
            exact continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const))
          · simp only [hpl, ↓reduceIte, mul_zero]; exact continuous_const
        exact (hc1.mul hc2).intervalIntegrable _ _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hpl : p l
    · simp only [hpl, ↓reduceIte]
      have hfn : (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
          (((1 / 2 : ℝ) ^ l.sum : ℂ) * Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I))) =
        fun ξ => ((1 / 2 : ℝ) ^ l.sum : ℂ) * (trapezoidBSplineHat k Δ ξ * Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - off : ℝ) : ℂ))) :=
        funext fun ξ => by
          have hexp : Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) * Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) =
              Complex.exp (Complex.I * (ξ : ℂ) * (((l.sum : ℝ) - off : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
                (((1 / 2 : ℝ) ^ l.sum : ℂ) * Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I))
              = ((1 / 2 : ℝ) ^ l.sum : ℂ) * (trapezoidBSplineHat k Δ ξ * (Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
                  Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I))) := by ring
            _ = _ := by rw [hexp]
      rw [hfn, intervalIntegral.integral_const_mul]; ring
    · simp [hpl]
  have hmid : ‖hsum_g - hsum_I‖ ≤ E * geomRealTupleExpect r (fun l => if p l then 1 else 0) := by
    rw [hswap_fin]; dsimp [hsum_g]; rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum (g := fun l => (1 / 2 : ℝ) ^ l.sum * (if p l then E else 0)) fun l _ => ?_).trans ?_
    · rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases hpl : p l
      · simp only [hpl, ↓reduceIte]; simpa [E] using trapezoidBSpline_compact_fourier_inversion hk hΔ one_pos ((l.sum : ℝ) - off)
      · simp [hpl]
    · rw [show ∑ l ∈ boundedLists r K, (1 / 2 : ℝ) ^ l.sum * (if p l then E else 0) =
        E * ∑ l ∈ boundedLists r K, (1 / 2 : ℝ) ^ l.sum * (if p l then 1 else 0) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring]
      exact mul_le_mul_of_nonneg_left (sum_boundedLists_le_geomRealTupleExpect r K _ fun _ _ _ => ind01_bd _) (by dsimp [E]; positivity)
  have htail1 : ‖((geomRealTupleExpect r (fun l => if p l then trapezoidBSpline k Δ ((l.sum : ℝ) - off) else 0) : ℝ) : ℂ) - hsum_g‖ ≤
      (r : ℝ) * (1 / 2 : ℝ) ^ K := by
    have heq : hsum_g = ((∑ l ∈ boundedLists r K, (1 / 2 : ℝ) ^ l.sum *
        (if p l then trapezoidBSpline k Δ ((l.sum : ℝ) - off) else 0) : ℝ) : ℂ) := by
      dsimp [hsum_g]; push_cast; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [heq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact hbl_r
  have htail2 : ‖(1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-1 : ℝ)..1,
      trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
        geomTupleExpect r (fun l => if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)) - hsum_I‖ ≤
      (r : ℝ) * (Δ / Real.pi) * (1 / 2 : ℝ) ^ K := by
    dsimp [hsum_I]; rw [← mul_sub, norm_mul, show ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
      rw [norm_div, norm_one, norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num), abs_of_pos hpi]]
    have hcont_w : Continuous (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ))) :=
      (continuous_trapezoidBSplineHat k Δ).mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    have hcont_g : Continuous (fun ξ : ℝ => geomTupleExpect r (fun l => if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ))) :=
      cont_geomTupleExpect_ind r p
    have hcont_s : Continuous (fun ξ : ℝ => ∑ l ∈ boundedLists r K, ((1 / 2 : ℝ) ^ l.sum : ℂ) * (if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ))) := by
      have hs : ∀ s : Finset (List ℕ), Continuous (fun ξ : ℝ => ∑ l ∈ s, ((1 / 2 : ℝ) ^ l.sum : ℂ) * (if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ))) := fun s => by
        induction s using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℂ))
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hca : Continuous (fun ξ : ℝ => ((1 / 2 : ℝ) ^ a.sum : ℂ) * (if p a then Complex.exp (((ξ * (a.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ))) := by
            by_cases hpa : p a
            · simp only [hpa, ↓reduceIte]
              exact continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul continuous_const))
            · simp only [hpa, ↓reduceIte, mul_zero]; exact continuous_const
          exact hca.add ih
      exact hs (boundedLists r K)
    have hi1 : IntervalIntegrable (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
        geomTupleExpect r (fun l => if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ))) MeasureTheory.volume (-1) 1 :=
      (hcont_w.mul hcont_g).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
        ∑ l ∈ boundedLists r K, ((1 / 2 : ℝ) ^ l.sum : ℂ) * (if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ))) MeasureTheory.volume (-1) 1 :=
      (hcont_w.mul hcont_s).intervalIntegrable _ _
    have hsub_I : (∫ ξ in (-1 : ℝ)..1, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
          geomTupleExpect r (fun l => if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ))) -
        (∫ ξ in (-1 : ℝ)..1, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
          ∑ l ∈ boundedLists r K, ((1 / 2 : ℝ) ^ l.sum : ℂ) * (if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ))) =
        ∫ ξ in (-1 : ℝ)..1, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
          (geomTupleExpect r (fun l => if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ)) -
           ∑ l ∈ boundedLists r K, ((1 / 2 : ℝ) ^ l.sum : ℂ) * (if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ))) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    have hbd_ξ : ∀ ξ ∈ Set.Icc (-1 : ℝ) 1, ‖trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
        (geomTupleExpect r (fun l => if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ)) -
         ∑ l ∈ boundedLists r K, ((1 / 2 : ℝ) ^ l.sum : ℂ) * (if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ)))‖ ≤
        (Δ / 2) * ((r : ℝ) * (1 / 2 : ℝ) ^ K) := fun ξ _ => by
      rw [norm_mul, norm_mul, show -Complex.I * (ξ : ℂ) * (off : ℂ) = ((-(ξ * off) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      refine mul_le_mul (norm_trapezoidBSplineHat_le_half_delta hΔ ξ) ?_ (norm_nonneg _) (by positivity)
      exact norm_geomTupleExpect_sub_boundedLists r K _ fun l _ _ => by
        by_cases hpl : p l
        · simp only [hpl, ↓reduceIte]; exact (Complex.norm_exp_ofReal_mul_I _).le
        · simp only [hpl, ↓reduceIte, norm_zero, zero_le_one]
    rw [hsub_I]
    have hi_le : ‖∫ ξ in (-1 : ℝ)..1, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
        (geomTupleExpect r (fun l => if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ)) -
         ∑ l ∈ boundedLists r K, ((1 / 2 : ℝ) ^ l.sum : ℂ) * (if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else (0 : ℂ)))‖ ≤
        Δ * ((r : ℝ) * (1 / 2 : ℝ) ^ K) :=
      (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (-1 : ℝ) ≤ 1)).trans
        ((intervalIntegral.integral_mono_on (by norm_num) ((hcont_w.mul (hcont_g.sub hcont_s)).norm.intervalIntegrable _ _) intervalIntegrable_const hbd_ξ).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring))
    exact (mul_le_mul_of_nonneg_left hi_le (by positivity)).trans (by
      have hpos_r : 0 ≤ (r : ℝ) * (Δ / Real.pi) * (1 / 2 : ℝ) ^ K := by positivity
      have heq : 1 / (2 * Real.pi) * (Δ * ((r : ℝ) * (1 / 2 : ℝ) ^ K)) = (1 / 2 : ℝ) * ((r : ℝ) * (Δ / Real.pi) * (1 / 2 : ℝ) ^ K) := by
        field_simp [hpi.ne']
      linarith)
  have hε_bd : (r : ℝ) * (1 / 2 : ℝ) ^ K + (r : ℝ) * (Δ / Real.pi) * (1 / 2 : ℝ) ^ K ≤ ε := by
    calc _ = ((r : ℝ) * (1 + Δ / Real.pi)) * (1 / 2 : ℝ) ^ K := by ring
      _ ≤ ((r : ℝ) * (1 + Δ / Real.pi) + 1) * (ε / ((r : ℝ) * (1 + Δ / Real.pi) + 1)) :=
          mul_le_mul (by linarith) hK.le (by positivity) (by positivity)
      _ = ε := mul_div_cancel₀ _ hpos_coef.ne'
  have htri := norm_sub_le_norm_sub_add_norm_sub
    ((geomRealTupleExpect r (fun l => if p l then trapezoidBSpline k Δ ((l.sum : ℝ) - off) else 0) : ℝ) : ℂ) hsum_g
    ((1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-1 : ℝ)..1,
      trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
        geomTupleExpect r (fun l => if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0))
  have htri2 := norm_sub_le_norm_sub_add_norm_sub hsum_g hsum_I
    ((1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-1 : ℝ)..1,
      trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
        geomTupleExpect r (fun l => if p l then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0))
  rw [norm_sub_rev hsum_I] at htri2; linarith

end
end PostTaoBridge.OddCBSplineTwistedOscSwapBase
/- APAF Bioinformatics | OddCBSplineTwistedOscSwapBase.lean | Approved | 2026-12-30 -/
