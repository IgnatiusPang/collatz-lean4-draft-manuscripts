/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCBSplineTwistedOscSwapBase

/-!
# Compact-Window `L¹` B-Spline Fourier Decoupling (`R = 1`) & Parameter Bounds

Split from the original `959`-line file in Wave 108; Section 1 now resides in
`PostTaoBridge.OddCBSplineTwistedOscSwapBase` and its public symbols are re-exported below in
`PostTaoBridge.OddCBSplineFourierDecouplingBase` so downstream callers remain unchanged.
Proves:
1. `bspline_fourier_decoupling_pt` and `bspline_fourier_decoupling_l1`: compact-window
   (`R = 1`) `boundedLists` Fourier swap decoupling `fineBSplineWeight` from
   `coarseBSplineWeight` with RHS independent of `A_u` and zero `3^m'` blowup.
2. `kBSplineOfA`, `two_pow_tD_jump_A_le`, `inv_L_pow_le_log_pow_neg`,
   `bspline_shell_delta_bounds`, and `au_prime_window_bounds`: `A`-scaled parameter bounds.

Zero `MeasureTheory` in exported theorem statements, zero `ENNReal`, zero `maxHeartbeats`,
zero `sorry`, zero `native_decide`.
-/

namespace PostTaoBridge.OddCBSplineFourierDecouplingBase

export PostTaoBridge.OddCBSplineTwistedOscSwapBase (
  interval_integral_finset_sum
  geomRealTupleExpect_zero
  syrTwistedDist_fine_scale_osc_decay
  fineBSplineWeight
  coarseBSplineWeight
  geom_bspline_compact_swap
  cont_twistedStepChar
  sum_proj_fibre_real
  cont_syrTwistedDist
)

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
private lemma coarseBSplineWeight_eq_prod_char {k_c m' : ℕ}
    (ξ : ℝ) (v : ZMod (3 ^ k_c)) :
    have := neZero_three_pow k_c
    geomTupleExpect k_c (fun l₀ => if syracIterOffset (halfMod3Pow k_c) l₀ = v then
      geomTupleExpect (m' - k_c) (fun l₁ =>
        Complex.exp (((ξ * ((l₀.sum : ℝ) + (l₁.sum : ℝ)) : ℝ) : ℂ) * Complex.I)) else 0) =
      (twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v := by
  have : NeZero (3 ^ k_c) := neZero_three_pow k_c
  have hexp_pow : ∀ r : ℕ, geomTupleExpect r (fun l => Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I)) = (twistedStepChar ξ) ^ r := fun r => by
    induction r with
    | zero => simp [geomTupleExpect]
    | succ r ih =>
      change (∑' j : ℕ, (1 / 2 : ℂ) ^ (j + 1) * geomTupleExpect r (fun l =>
        Complex.exp (((ξ * (((j + 1) :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I))) = (twistedStepChar ξ) ^ (r + 1)
      have hsp : ∀ j : ℕ, geomTupleExpect r (fun l => Complex.exp (((ξ * (((j + 1) :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I)) =
          Complex.exp (((ξ * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * (twistedStepChar ξ) ^ r := fun j => by
        rw [show (fun l : List ℕ => Complex.exp (((ξ * (((j + 1) :: l).sum : ℝ) : ℝ) : ℂ) * Complex.I)) =
            fun l => Complex.exp (((ξ * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) * Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) from
          funext fun _ => by rw [← Complex.exp_add]; congr 1; simp [List.sum_cons]; ring, geomTupleExpect_mul_left, ih]
      simp_rw [hsp, ← mul_assoc]; rw [tsum_mul_right, pow_succ']; congr 1
      rw [← (twisted_geometric_characteristic_modulus_and_gaussian_decay.1 ξ)]
      exact tsum_congr fun j => by rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; push_cast; ring
  unfold syrTwistedDist; rw [← geomTupleExpect_mul_left]
  refine geomTupleExpect_congr_len k_c _ _ fun l₀ _ _ => ?_
  split_ifs; · rw [show (fun l₁ : List ℕ => Complex.exp (((ξ * ((l₀.sum : ℝ) + (l₁.sum : ℝ)) : ℝ) : ℂ) * Complex.I)) =
      fun l₁ => Complex.exp (((ξ * (l₀.sum : ℝ) : ℝ) : ℂ) * Complex.I) * Complex.exp (((ξ * (l₁.sum : ℝ) : ℝ) : ℂ) * Complex.I) from
      funext fun _ => by rw [← Complex.exp_add]; congr 1; push_cast; ring, geomTupleExpect_mul_left, hexp_pow]; ring
  · ring

private lemma geomRealTupleExpect_split {a b : ℕ} (F : List ℕ → ℝ) :
    geomRealTupleExpect (a + b) F =
      geomRealTupleExpect a (fun l₀ => geomRealTupleExpect b (fun l₁ => F (l₀ ++ l₁))) := by
  induction a generalizing F with
  | zero => simp [geomRealTupleExpect]
  | succ a ih =>
    rw [Nat.succ_add]; simp only [geomRealTupleExpect, geomRealExpect]
    congr 1; funext j; simpa [List.cons_append] using ih (fun l => F ((j + 1) :: l))

private lemma geomTupleExpect_split {a b : ℕ} (F : List ℕ → ℂ) :
    geomTupleExpect (a + b) F =
      geomTupleExpect a (fun l₀ => geomTupleExpect b (fun l₁ => F (l₀ ++ l₁))) := by
  induction a generalizing F with
  | zero => simp [geomTupleExpect]
  | succ a ih =>
    rw [Nat.succ_add]; simp only [geomTupleExpect, geomExpect]
    congr 1; funext j; simpa [List.cons_append] using ih (fun l => F ((j + 1) :: l))

private lemma coarseBSpline_flat_eq (k : ℕ) (Δ A_u : ℝ) {k_c m' : ℕ} (hkm : k_c ≤ m')
    (v : ZMod (3 ^ k_c)) :
    have := neZero_three_pow k_c
    let off : ℝ := (m' : ℝ) * log2R 3 + A_u
    coarseBSplineWeight k Δ A_u k_c m' v =
      geomRealTupleExpect m' (fun l =>
        if syracIterOffset (halfMod3Pow k_c) (l.take k_c) = v
        then trapezoidBSpline k Δ ((l.sum : ℝ) - off) else 0) := by
  have : NeZero (3 ^ k_c) := neZero_three_pow k_c
  dsimp only
  rw [show m' = k_c + (m' - k_c) by omega, geomRealTupleExpect_split]
  unfold coarseBSplineWeight
  refine geomRealTupleExpect_congr_len k_c _ _ fun l₀ hl₀ _ => ?_
  have htk : ∀ l₁, (l₀ ++ l₁).take k_c = l₀ := fun l₁ => by
    rw [List.take_append_of_le_length hl₀.ge, List.take_of_length_le hl₀.le]
  simp_rw [htk]
  by_cases hv : syracIterOffset (halfMod3Pow k_c) l₀ = v
  · simp only [hv, ↓reduceIte, Nat.add_sub_cancel_left]
    refine geomRealTupleExpect_congr_len (m' - k_c) _ _ fun l₁ _ _ => ?_
    rw [List.sum_append, Nat.cast_add]; congr 1; push_cast; ring
  · simp only [hv, ↓reduceIte, geomRealTupleExpect_zero]

private lemma coarseBSpline_dist_eq {k_c m' : ℕ} (hkm : k_c ≤ m') (v : ZMod (3 ^ k_c)) :
    have := neZero_three_pow k_c
    geomRealTupleExpect m' (fun l =>
      if syracIterOffset (halfMod3Pow k_c) (l.take k_c) = v then (1 : ℝ) else 0) =
      syracIterDist k_c k_c v := by
  have : NeZero (3 ^ k_c) := neZero_three_pow k_c
  rw [show m' = k_c + (m' - k_c) by omega, geomRealTupleExpect_split]
  unfold syracIterDist
  refine geomRealTupleExpect_congr_len k_c _ _ fun l₀ hl₀ _ => ?_
  have htk : ∀ l₁, (l₀ ++ l₁).take k_c = l₀ := fun l₁ => by
    rw [List.take_append_of_le_length hl₀.ge, List.take_of_length_le hl₀.le]
  simp_rw [htk]
  by_cases hv : syracIterOffset (halfMod3Pow k_c) l₀ = v
  · simp only [hv, ↓reduceIte, geomRealTupleExpect_const_one]
  · simp only [hv, ↓reduceIte, geomRealTupleExpect_zero]

private lemma coarseBSpline_char_eq {k_c m' : ℕ} (hkm : k_c ≤ m') (ξ : ℝ) (v : ZMod (3 ^ k_c)) :
    have := neZero_three_pow k_c
    geomTupleExpect m' (fun l =>
      if syracIterOffset (halfMod3Pow k_c) (l.take k_c) = v
      then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) =
      (twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v := by
  have : NeZero (3 ^ k_c) := neZero_three_pow k_c
  have h1 : geomTupleExpect m' (fun l =>
      if syracIterOffset (halfMod3Pow k_c) (l.take k_c) = v
      then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) =
    geomTupleExpect k_c (fun l₀ => geomTupleExpect (m' - k_c) (fun l₁ =>
      if syracIterOffset (halfMod3Pow k_c) ((l₀ ++ l₁).take k_c) = v
      then Complex.exp (((ξ * ((l₀ ++ l₁).sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)) := by
    simpa [Nat.add_sub_cancel' hkm] using geomTupleExpect_split (a := k_c) (b := m' - k_c) (fun l =>
      if syracIterOffset (halfMod3Pow k_c) (l.take k_c) = v
      then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)
  rw [h1, ← coarseBSplineWeight_eq_prod_char (m' := m') ξ v]
  refine geomTupleExpect_congr_len k_c _ _ fun l₀ hl₀ _ => ?_
  have htk : ∀ l₁, (l₀ ++ l₁).take k_c = l₀ := fun l₁ => by
    rw [List.take_append_of_le_length hl₀.ge, List.take_of_length_le hl₀.le]
  simp_rw [htk]
  by_cases hv : syracIterOffset (halfMod3Pow k_c) l₀ = v
  · simp only [hv, ↓reduceIte]
    exact geomTupleExpect_congr_len (m' - k_c) _ _ fun l₁ _ _ => by simp [List.sum_append]
  · simp only [hv, ↓reduceIte]
    simpa using geomTupleExpect_mul_left (m' - k_c) 0 (fun _ => (1 : ℂ))

/-- **Pointwise-in-`w` Fourier Decoupling (RHS completely independent of `A_u`!).** -/
theorem bspline_fourier_decoupling_pt {k : ℕ} (hk : 2 ≤ k) {Δ A_u : ℝ} (hΔ : 0 < Δ)
    {k_c m' : ℕ} (hkm : k_c ≤ m') (w : ZMod (3 ^ m')) :
    have := neZero_three_pow m'; have := neZero_three_pow k_c
    |fineBSplineWeight k Δ A_u m' w -
      (1 / (3 : ℝ) ^ (m' - k_c)) * coarseBSplineWeight k Δ A_u k_c m' (projMod3Pow m' k_c hkm w)| ≤
      (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / Δ) ^ k *
        (syracIterDist m' m' w + (1 / (3 : ℝ) ^ (m' - k_c)) * syracIterDist k_c k_c (projMod3Pow m' k_c hkm w)) +
      (1 / (2 * Real.pi)) * ∫ ξ in (-1 : ℝ)..1, (Δ / 2) *
        ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ (projMod3Pow m' k_c hkm w)‖ := by
  have : NeZero (3 ^ m') := neZero_three_pow m'; have : NeZero (3 ^ k_c) := neZero_three_pow k_c
  set E := (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / Δ) ^ k
  set off : ℝ := (m' : ℝ) * log2R 3 + A_u
  have hpi : 0 < Real.pi := Real.pi_pos
  let v := projMod3Pow m' k_c hkm w
  have hL := geom_bspline_compact_swap hk hΔ m' (fun l => syracIterOffset (halfMod3Pow m') l = w) off
  have hR_raw := geom_bspline_compact_swap hk hΔ m' (fun l => syracIterOffset (halfMod3Pow k_c) (l.take k_c) = v) off
  have hR_eq := coarseBSpline_flat_eq k Δ A_u hkm v
  have hR_dist := coarseBSpline_dist_eq hkm v
  have hR_char : ∀ ξ : ℝ, _ = _ := fun ξ => coarseBSpline_char_eq hkm ξ v
  rw [← hR_eq, hR_dist] at hR_raw
  have hR_raw' : ‖((coarseBSplineWeight k Δ A_u k_c m' v : ℝ) : ℂ) -
      (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-1 : ℝ)..1,
        trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
          ((twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v)‖ ≤ E * syracIterDist k_c k_c v := by
    have heq_I : (∫ ξ in (-1 : ℝ)..1,
        trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
          geomTupleExpect m' (fun l => if syracIterOffset (halfMod3Pow k_c) (l.take k_c) = v
            then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0)) =
      ∫ ξ in (-1 : ℝ)..1,
        trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
          ((twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v) :=
      intervalIntegral.integral_congr fun ξ _ => by rw [coarseBSpline_char_eq hkm ξ v]
    rwa [heq_I] at hR_raw
  have hL' : ‖((fineBSplineWeight k Δ A_u m' w : ℝ) : ℂ) -
      (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-1 : ℝ)..1,
        trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
          syrTwistedDist m' ξ w‖ ≤ E * syracIterDist m' m' w := by
    have heq_f : fineBSplineWeight k Δ A_u m' w =
        geomRealTupleExpect m' (fun l => if syracIterOffset (halfMod3Pow m') l = w
          then trapezoidBSpline k Δ ((l.sum : ℝ) - off) else 0) := by
      unfold fineBSplineWeight; refine geomRealTupleExpect_congr_len m' _ _ fun l _ _ => ?_
      by_cases hw : syracIterOffset (halfMod3Pow m') l = w
      · simp only [hw, ↓reduceIte]; congr 1; dsimp [off]; ring
      · simp [hw]
    have heq_d : geomRealTupleExpect m' (fun l => if syracIterOffset (halfMod3Pow m') l = w then (1 : ℝ) else 0) =
        syracIterDist m' m' w := rfl
    have heq_c : ∀ ξ : ℝ, geomTupleExpect m' (fun l => if syracIterOffset (halfMod3Pow m') l = w
        then Complex.exp (((ξ * (l.sum : ℝ) : ℝ) : ℂ) * Complex.I) else 0) = syrTwistedDist m' ξ w :=
      fun _ => rfl
    rw [heq_f, ← heq_d]
    simpa only [heq_c] using hL
  have hmid : ‖(1 / (2 * Real.pi : ℂ)) * (∫ ξ in (-1 : ℝ)..1,
      trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) * syrTwistedDist m' ξ w) -
      ((1 / (3 : ℝ) ^ (m' - k_c) : ℝ) : ℂ) * ((1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-1 : ℝ)..1,
        trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) * ((twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v))‖ ≤
      (1 / (2 * Real.pi)) * ∫ ξ in (-1 : ℝ)..1, (Δ / 2) *
        ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v‖ := by
    have hrew_rhs : ((1 / (3 : ℝ) ^ (m' - k_c) : ℝ) : ℂ) * ((1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-1 : ℝ)..1,
        trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) * ((twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v)) =
      (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-1 : ℝ)..1,
        trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) * (((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v) := by
      rw [← mul_assoc, mul_comm ((1 / (3 : ℝ) ^ (m' - k_c) : ℝ) : ℂ), mul_assoc, ← intervalIntegral.integral_const_mul]
      congr 1; exact intervalIntegral.integral_congr fun _ _ => by rw [mul_pow, one_div_pow]; push_cast; ring
    rw [hrew_rhs, ← mul_sub, norm_mul, show ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) by
      rw [norm_div, norm_one, norm_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hpi]]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcont_t : Continuous (fun ξ : ℝ => ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v) :=
      ((continuous_const.mul cont_twistedStepChar).pow _).mul (cont_syrTwistedDist k_c v)
    have hcont_w : Continuous (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ))) :=
      (continuous_trapezoidBSplineHat k Δ).mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    have hcont_d : Continuous (fun ξ : ℝ => syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v) :=
      (cont_syrTwistedDist m' w).sub hcont_t
    have hi1 : IntervalIntegrable (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) * syrTwistedDist m' ξ w) MeasureTheory.volume (-1) 1 :=
      (hcont_w.mul (cont_syrTwistedDist m' w)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun ξ : ℝ => trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) * (((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v)) MeasureTheory.volume (-1) 1 :=
      (hcont_w.mul hcont_t).intervalIntegrable _ _
    have hsub_i : (∫ ξ in (-1 : ℝ)..1, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) * syrTwistedDist m' ξ w) -
        (∫ ξ in (-1 : ℝ)..1, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) * (((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v)) =
      ∫ ξ in (-1 : ℝ)..1, trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) *
        (syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun _ _ => by ring
    rw [hsub_i]
    refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num)).trans
      (intervalIntegral.integral_mono_on (by norm_num) ((hcont_w.mul hcont_d).norm.intervalIntegrable _ _)
        ((continuous_const.mul hcont_d.norm).intervalIntegrable _ _) fun ξ _ => ?_)
    rw [norm_mul, norm_mul, show -Complex.I * (ξ : ℂ) * (off : ℂ) = ((-(ξ * off) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact mul_le_mul_of_nonneg_right (norm_trapezoidBSplineHat_le_half_delta hΔ ξ) (norm_nonneg _)
  have habs : |fineBSplineWeight k Δ A_u m' w - (1 / (3 : ℝ) ^ (m' - k_c)) * coarseBSplineWeight k Δ A_u k_c m' v| =
      ‖((fineBSplineWeight k Δ A_u m' w : ℝ) : ℂ) - ((1 / (3 : ℝ) ^ (m' - k_c) : ℝ) : ℂ) * ((coarseBSplineWeight k Δ A_u k_c m' v : ℝ) : ℂ)‖ := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  set I_m : ℂ := (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-1 : ℝ)..1,
    trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) * syrTwistedDist m' ξ w
  set I_c : ℂ := (1 / (2 * Real.pi : ℂ)) * ∫ ξ in (-1 : ℝ)..1,
    trapezoidBSplineHat k Δ ξ * Complex.exp (-Complex.I * (ξ : ℂ) * (off : ℂ)) * ((twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v)
  set fC : ℂ := ((fineBSplineWeight k Δ A_u m' w : ℝ) : ℂ)
  set cC : ℂ := ((1 / (3 : ℝ) ^ (m' - k_c) : ℝ) : ℂ)
  set coC : ℂ := ((coarseBSplineWeight k Δ A_u k_c m' v : ℝ) : ℂ)
  have h1 := norm_sub_le_norm_sub_add_norm_sub fC I_m (cC * coC)
  have h2 := norm_sub_le_norm_sub_add_norm_sub I_m (cC * I_c) (cC * coC)
  have hR' : ‖cC * I_c - cC * coC‖ ≤ E * ((1 / (3 : ℝ) ^ (m' - k_c)) * syracIterDist k_c k_c v) := by
    rw [← mul_sub, norm_mul, norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (mul_le_mul_of_nonneg_left hR_raw' (by positivity)).trans_eq (by ring)
  calc ‖fC - cC * coC‖ ≤ ‖fC - I_m‖ + (‖I_m - cC * I_c‖ + ‖cC * I_c - cC * coC‖) := h1.trans (add_le_add le_rfl h2)
    _ ≤ E * syracIterDist m' m' w +
        ((1 / (2 * Real.pi)) * (∫ ξ in (-1 : ℝ)..1, (Δ / 2) *
          ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v‖) +
        E * ((1 / (3 : ℝ) ^ (m' - k_c)) * syracIterDist k_c k_c v)) :=
      add_le_add hL' (add_le_add hmid hR')
    _ = E * (syracIterDist m' m' w + (1 / (3 : ℝ) ^ (m' - k_c)) * syracIterDist k_c k_c v) +
        (1 / (2 * Real.pi)) * ∫ ξ in (-1 : ℝ)..1, (Δ / 2) *
          ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ v‖ := by
      ring

/-- **Compact-Window `L¹` B-Spline Fourier Decoupling (`R = 1`, zero `3^m'` blowup).** -/
theorem bspline_fourier_decoupling_l1 {k : ℕ} (hk : 2 ≤ k) {Δ A_u : ℝ} (hΔ : 0 < Δ)
    {C_osc : ℝ} (hC_osc : 0 < C_osc) {p_deg k_c m' : ℕ} (hkm : k_c ≤ m')
    (hosc : ∀ (θ : ℝ), (have := neZero_three_pow m'; have := neZero_three_pow k_c
      ∑ w : ZMod (3 ^ m'), ‖syrTwistedDist m' θ w -
        ((1 / 3 : ℂ) * twistedStepChar θ) ^ (m' - k_c) * syrTwistedDist k_c θ (projMod3Pow m' k_c hkm w)‖ ≤
      C_osc * (k_c : ℝ) ^ (-(p_deg : ℝ)))) :
    have := neZero_three_pow m'; have := neZero_three_pow k_c
    ∑ w : ZMod (3 ^ m'), |fineBSplineWeight k Δ A_u m' w -
      (1 / (3 : ℝ) ^ (m' - k_c)) * coarseBSplineWeight k Δ A_u k_c m' (projMod3Pow m' k_c hkm w)| ≤
      2 * (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / Δ) ^ k +
        (Δ / (2 * Real.pi)) * C_osc * (k_c : ℝ) ^ (-(p_deg : ℝ)) := by
  have : NeZero (3 ^ m') := neZero_three_pow m'; have : NeZero (3 ^ k_c) := neZero_three_pow k_c
  refine (Finset.sum_le_sum fun w _ => bspline_fourier_decoupling_pt hk hΔ hkm w).trans ?_
  have hcont_sum : Continuous (fun ξ : ℝ => ∑ w : ZMod (3 ^ m'), (Δ / 2) *
      ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ (projMod3Pow m' k_c hkm w)‖) := by
    have : Continuous (fun ξ : ℝ => ∑ w : ZMod (3 ^ m'), (fun w ξ => (Δ / 2) *
        ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ (projMod3Pow m' k_c hkm w)‖) w ξ) := by
      classical
      have hs : ∀ s : Finset (ZMod (3 ^ m')), Continuous (fun ξ : ℝ => ∑ w ∈ s, (Δ / 2) *
          ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ (projMod3Pow m' k_c hkm w)‖) := fun s => by
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          exact (continuous_const.mul (((cont_syrTwistedDist m' a).sub
            (((continuous_const.mul cont_twistedStepChar).pow _).mul (cont_syrTwistedDist k_c _))).norm)).add ih
      exact hs Finset.univ
    exact this
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    syracIterDist_sum_eq_one m' m', sum_proj_fibre_real hkm (syracIterDist k_c k_c),
    syracIterDist_sum_eq_one k_c k_c, mul_one, show (1 / (3 : ℝ) ^ (m' - k_c)) * (3 : ℝ) ^ (m' - k_c) = 1 by field_simp,
    ← interval_integral_finset_sum Finset.univ (fun w ξ => (Δ / 2) *
      ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ (projMod3Pow m' k_c hkm w)‖)
      fun w _ => (continuous_const.mul (((cont_syrTwistedDist m' w).sub (((continuous_const.mul cont_twistedStepChar).pow _).mul (cont_syrTwistedDist k_c _))).norm)).intervalIntegrable _ _]
  have hint_bd : ∫ ξ in (-1 : ℝ)..1, ∑ w : ZMod (3 ^ m'), (Δ / 2) *
      ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ (projMod3Pow m' k_c hkm w)‖ ≤
      Δ * (C_osc * (k_c : ℝ) ^ (-(p_deg : ℝ))) :=
    (intervalIntegral.integral_mono_on (by norm_num) (hcont_sum.intervalIntegrable _ _) intervalIntegrable_const fun ξ _ => by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hosc ξ) (by positivity)).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
  have hbd_int : (1 / (2 * Real.pi)) * ∫ ξ in (-1 : ℝ)..1, ∑ w : ZMod (3 ^ m'), (Δ / 2) *
      ‖syrTwistedDist m' ξ w - ((1 / 3 : ℂ) * twistedStepChar ξ) ^ (m' - k_c) * syrTwistedDist k_c ξ (projMod3Pow m' k_c hkm w)‖ ≤
      (Δ / (2 * Real.pi)) * C_osc * (k_c : ℝ) ^ (-(p_deg : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hint_bd (show 0 ≤ 1 / (2 * Real.pi) by positivity)
    exact h1.trans_eq (by ring)
  have hE_eq : (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / Δ) ^ k * (1 + 1) = 2 * (2 / (Real.pi * (k : ℝ))) * (8 * (k : ℝ) / Δ) ^ k := by ring
  linarith

/-! ## 3. `A`-Scaled B-Spline Shell & Renewal-Window Parameter Bounds -/

def kBSplineOfA (A : ℕ) : ℕ := 2 * A + 60

lemma two_pow_tD_jump_A_le {A L : ℕ} (hL32 : 2 ^ 32 ≤ L) :
    (2 : ℝ) ^ tD_jump_A A L ≤ (8 : ℝ) ^ (A + 20) * (L : ℝ) ^ (A + 20) := by
  have h2tt : (2 : ℝ) ^ tt_log L ≤ 8 * (L : ℝ) := by
    have h1 := Nat.pow_log_le_self 2 (by omega : L + 2 ≠ 0)
    have h2 : 2 ^ tt_log L = 4 * 2 ^ Nat.log 2 (L + 2) := by dsimp [tt_log]; rw [pow_add]; ring
    exact_mod_cast (by omega : 2 ^ tt_log L ≤ 8 * L)
  dsimp [tD_jump_A]; rw [mul_comm (A + 20), pow_mul]
  exact (pow_le_pow_left₀ (by positivity) h2tt _).trans_eq (mul_pow _ _ _)

lemma inv_L_pow_le_log_pow_neg {c A : ℕ} {x : ℝ} (hx : X0_stab_cA c A ≤ x) :
    (Nat.log 2 ⌊x⌋₊ : ℝ) ^ (-(A : ℝ)) ≤ (4 : ℝ) ^ A * (Real.log x) ^ (-(A : ℝ)) := by
  set L := Nat.log 2 ⌊x⌋₊; obtain ⟨hL_A, _⟩ := L_ge_L0_A_of_x hx; have hL32 := (A_scale_param_facts hL_A).1
  have hx4 : (4 : ℝ) ≤ x := ((by norm_num : (4 : ℝ) = 2 ^ (2 : ℝ)).trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))).trans
    (((X₀_stab_le_X₀_stab_c c).trans (X0_stab_c_le_X0_stab_cA c A)).trans hx)
  have hlogx : Real.log x ≤ 4 * (L : ℝ) := by
    have h1 := Nat.lt_floor_add_one x; have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two ⌊x⌋₊
    have h3 := Real.log_lt_log (by linarith) (by linarith : x < (2 : ℝ) ^ (L + 1))
    rw [Real.log_pow] at h3; push_cast at h3; have hLr : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL32
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (L : ℝ)⁻¹ ≤ 4 * (Real.log x)⁻¹ := by
    rw [show 4 * (Real.log x)⁻¹ = 4 / Real.log x by ring, ← one_div, div_le_div_iff₀ hL_pos (Real.log_pos (by linarith))]; linarith
  calc (L : ℝ) ^ (-(A : ℝ)) = ((L : ℝ)⁻¹) ^ A := by rw [Real.rpow_neg hL_pos.le, Real.rpow_natCast, inv_pow]
    _ ≤ (4 * (Real.log x)⁻¹) ^ A := pow_le_pow_left₀ (by positivity) h1 A
    _ = (4 : ℝ) ^ A * (Real.log x) ^ (-(A : ℝ)) := by rw [mul_pow, Real.rpow_neg (Real.log_pos (by linarith)).le, Real.rpow_natCast, inv_pow]

lemma bspline_shell_delta_bounds {c A : ℕ} {x Y : ℝ}
    (hx : X0_stab_cA c A ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2)) :
    let L := Nat.log 2 ⌊x⌋₊; let Δ := (α_stab - 1) * log2R Y; let k := kBSplineOfA A
    2 ≤ k ∧ (k : ℝ) ≤ Y / 1000 ∧ (L : ℝ) / 50 ≤ Δ ∧ Δ ≤ (L : ℝ) / 40 ∧
    1 ≤ bsplineShellWeight k Y α_stab ∧ oddShellWeight Y α_stab ≤ 4 * bsplineShellWeight k Y α_stab ∧
    (L : ℝ) / 1600 ≤ bsplineShellWeight k Y α_stab := by
  set L := Nat.log 2 ⌊x⌋₊; set Δ := (α_stab - 1) * log2R Y; set k := kBSplineOfA A
  obtain ⟨hx4, hxy, hY200⟩ := x_ge_four_and_Y200 hx hY_lo
  obtain ⟨hL_A, _⟩ := L_ge_L0_A_of_x hx; have hL32 := (A_scale_param_facts hL_A).1
  have hLr : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL32
  have hkY : (k : ℝ) ≤ Y / 1000 := by
    have h1 : 1000 * k ≤ L0_A A :=
      (by dsimp [k, kBSplineOfA]; omega : 1000 * k ≤ 4 * (1000 * (A + 25) + 5)).trans (le_of_lt Nat.lt_two_pow_self)
    have h2 : (L0_A A : ℝ) ≤ (2 : ℝ) ^ (L : ℝ) := (by exact_mod_cast le_of_lt Nat.lt_two_pow_self : (L0_A A : ℝ) ≤ (2 : ℝ) ^ L0_A A).trans
      ((Real.rpow_natCast 2 _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast hL_A)))
    have hB_ne : ⌊x⌋₊ ≠ 0 := by
      intro h0; rw [h0, Nat.log_zero_right] at hL32; norm_num at hL32
    have h3 : (2 : ℝ) ^ (L : ℝ) ≤ Y := (Real.rpow_natCast 2 L).le.trans ((by exact_mod_cast Nat.pow_log_le_self 2 hB_ne : (2 : ℝ) ^ L ≤ ⌊x⌋₊).trans ((Nat.floor_le (by linarith)).trans hxy))
    have : (1000 * k : ℝ) ≤ Y := (by exact_mod_cast h1 : (1000 * k : ℝ) ≤ L0_A A).trans (h2.trans h3)
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2Y_lo : (L : ℝ) ≤ log2R Y := by
    have hB_ne : ⌊x⌋₊ ≠ 0 := by
      intro h0; rw [h0, Nat.log_zero_right] at hL32; norm_num at hL32
    have h1 := Real.log_le_log (by positivity) ((by exact_mod_cast Nat.pow_log_le_self 2 hB_ne : (2 : ℝ) ^ L ≤ ⌊x⌋₊).trans ((Nat.floor_le (by linarith)).trans hxy))
    rw [Real.log_pow] at h1; exact (le_div_iff₀ hl2).mpr h1
  have hlog2Y_hi : log2R Y ≤ (5 / 4 : ℝ) * (L : ℝ) := by
    have h1f := Nat.lt_floor_add_one x; have h2f : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two ⌊x⌋₊
    have hY_ub : Y ≤ (2 : ℝ) ^ (((L : ℝ) + 1) * α_stab ^ 2) := hY_hi.trans ((Real.rpow_le_rpow (by linarith) (by linarith : x ≤ (2 : ℝ) ^ (L + 1)) (by norm_num [α_stab])).trans_eq
      (by rw [← Real.rpow_natCast 2 (L + 1), ← Real.rpow_mul (by norm_num)]; push_cast; rfl))
    have h1 := Real.log_le_log (by linarith) hY_ub; rw [Real.log_rpow (by norm_num)] at h1
    have h2 : Real.log Y ≤ (5 / 4 : ℝ) * (L : ℝ) * Real.log 2 := by
      have ha : α_stab ^ 2 = (2601 : ℝ) / 2500 := by norm_num [α_stab]
      rw [ha] at h1
      have hcoef : ((L : ℝ) + 1) * (2601 / 2500 : ℝ) ≤ (5 / 4 : ℝ) * (L : ℝ) := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_right hcoef hl2.le)
    exact (div_le_iff₀ hl2).mpr h2
  have hΔ_lo : (L : ℝ) / 50 ≤ Δ := by
    have hα : α_stab - 1 = 1 / 50 := by norm_num [α_stab]
    dsimp [Δ]; rw [hα]; linarith
  have hΔ_hi : Δ ≤ (L : ℝ) / 40 := by
    have hα : α_stab - 1 = 1 / 50 := by norm_num [α_stab]
    dsimp [Δ]; rw [hα]; linarith
  have hq := bsplineShellWeight_ge_quarter_oddShellWeight (k := k) (by dsimp [k, kBSplineOfA]; omega) hY200 hkY
  have hx0 : X₀_stab ≤ x := ((X₀_stab_le_X₀_stab_c c).trans (X0_stab_c_le_X0_stab_cA c A)).trans hx
  have ho_lo : (1 / 400 : ℝ) * (L : ℝ) ≤ oddShellWeight Y α_stab := (oddShellWeight_shell_ge hx0 hY_lo hY_hi).1
  exact ⟨by dsimp [k, kBSplineOfA]; omega, hkY, hΔ_lo, hΔ_hi, by linarith, by linarith, by linarith⟩

lemma au_prime_window_bounds {c A B z : ℕ} {l₁ l₀ : List ℕ} {x Y : ℝ}
    (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (hx : X0_stab_cA c A ≤ x) (hY_lo : x ^ α_stab ≤ Y) (hY_hi : Y ≤ x ^ (α_stab ^ 2))
    (hB_eq : B = ⌊x⌋₊) (hcv : CoarseValidC_A c A B z hc3 l₁)
    (hl0_lo : 2 * tk_coarse (Nat.log 2 B) ≤ l₀.sum + tDelta_1_A A (Nat.log 2 B))
    (hl0_hi : l₀.sum ≤ 2 * tk_coarse (Nat.log 2 B) + tDelta_1_A A (Nat.log 2 B)) :
    let L := Nat.log 2 B; let k_c := tk_coarse L; let z_mid := zMidOfC c L z l₁
    let A_u' := log2R (Y / (z_mid : ℝ)) + (k_c : ℝ) * log2R 3 - (l₀.sum : ℝ)
    let Δ := (α_stab - 1) * log2R Y; let M_ren := tM_max L - 2 * k_c
    (L : ℝ) / 200 ≤ A_u' ∧ A_u' ≤ (L : ℝ) / 4 ∧ (L : ℝ) / 200 ≤ Δ ∧ Δ ≤ (L : ℝ) / 4 ∧
    (L : ℝ) / 40 ≤ (M_ren : ℝ) * (2 - Real.log 3 / Real.log 2) - (A_u' + Δ) ∧ (M_ren : ℝ) ≤ (L : ℝ) := by
  subst hB_eq; set L := Nat.log 2 ⌊x⌋₊; set k_c := tk_coarse L; set z_mid := zMidOfC c L z l₁
  set A_u' := log2R (Y / (z_mid : ℝ)) + (k_c : ℝ) * log2R 3 - (l₀.sum : ℝ)
  set Δ := (α_stab - 1) * log2R Y; set M_ren := tM_max L - 2 * k_c
  obtain ⟨hL_A, hc_L⟩ := L_ge_L0_A_of_x hx; have hpar := A_scale_extra_facts hL_A
  have hL32 : 2 ^ 32 ≤ L := hpar.2.2.2.2.2; have hLr : (2 ^ 32 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL32
  have hsb := bspline_shell_delta_bounds hx hY_lo hY_hi
  have hzp := coarseValidC_A_zMid_props hc_odd hc3 hL_A hc_L hcv
  have hB_ne : ⌊x⌋₊ ≠ 0 := by
    intro h0; have hL0 : L = 0 := by dsimp [L]; rw [h0, Nat.log_zero_right]
    rw [hL0] at hL32; norm_num at hL32
  have h2L : (2 : ℝ) ^ L ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hB_ne
  have hB_lt : (⌊x⌋₊ : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two ⌊x⌋₊).le
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hzm_gt_B : (⌊x⌋₊ : ℝ) < (z_mid : ℝ) := by exact_mod_cast (by simpa using hcv.2.2.2.2.2.2 0 (by dsimp [k_c, tk_coarse]; omega))
  have hzm_pos : (0 : ℝ) < (z_mid : ℝ) := Nat.cast_pos.mpr hzp.1
  have hY_pos : 0 < Y := by linarith [(x_ge_four_and_Y200 hx hY_lo).2.2]
  have hmu_lo : (2 / 5 : ℝ) < muS := muS_gt_two_fifths
  have hmu_hi : muS < (5 / 12 : ℝ) := muS_lt_five_twelfths
  have hkc_hi : (k_c : ℝ) ≤ (L : ℝ) / 200 := by
    have h1 : (200 : ℝ) * (k_c : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.mul_div_le L 200
    linarith
  have hΔ1_hi : (tDelta_1_A A L : ℝ) ≤ (L : ℝ) / 800 := by
    have h1 : (800 : ℝ) * (tDelta_1_A A L : ℝ) ≤ (L : ℝ) := by exact_mod_cast hpar.2.2.1
    linarith
  have hl0_r_lo : 2 * (k_c : ℝ) - (tDelta_1_A A L : ℝ) ≤ (l₀.sum : ℝ) := by
    have h1 : (2 * k_c : ℝ) ≤ (l₀.sum : ℝ) + (tDelta_1_A A L : ℝ) := by exact_mod_cast hl0_lo
    linarith
  have hl0_r_hi : (l₀.sum : ℝ) ≤ 2 * (k_c : ℝ) + (tDelta_1_A A L : ℝ) := by exact_mod_cast hl0_hi
  have hAu_lo : (L : ℝ) / 60 - 1 ≤ log2R (Y / (z_mid : ℝ)) := by
    have hzm_ub : (z_mid : ℝ) ≤ (2 : ℝ) ^ (2 * k_c + tDelta_1_A A L) / (3 : ℝ) ^ k_c * (⌊x⌋₊ : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h1 : 3 ^ k_c * z_mid ≤ 2 ^ l₁.sum * ⌊x⌋₊ :=
        (by rw [← hzp.2.2.2.2.1]; exact Nat.le_add_right _ _ : 3 ^ k_c * z_mid ≤ 2 ^ l₁.sum * z).trans (Nat.mul_le_mul_left _ hcv.2.1)
      have h2 := h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two hcv.2.2.2.2.1.2.2.2.2.2))
      have h3 : z_mid * 3 ^ k_c ≤ 2 ^ (2 * k_c + tDelta_1_A A L) * ⌊x⌋₊ := by rwa [mul_comm (z_mid)]
      exact_mod_cast h3
    have hlog_zm : log2R ((z_mid : ℝ) / (⌊x⌋₊ : ℝ)) ≤ (k_c : ℝ) * muS + (tDelta_1_A A L : ℝ) := by
      have h1 := Real.log_le_log (by positivity) ((div_le_iff₀ (by positivity)).mpr hzm_ub)
      rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at h1
      have h1' : Real.log ((z_mid : ℝ) / (⌊x⌋₊ : ℝ)) ≤ (2 * (k_c : ℝ) + (tDelta_1_A A L : ℝ)) * Real.log 2 - (k_c : ℝ) * Real.log 3 := by
        rw [Real.log_div hzm_pos.ne' (by positivity)]; push_cast at h1; linarith
      dsimp [log2R, muS]; rw [div_le_iff₀ hl2]
      have hr : ((k_c : ℝ) * (2 - Real.log 3 / Real.log 2) + (tDelta_1_A A L : ℝ)) * Real.log 2 =
          (2 * (k_c : ℝ) + (tDelta_1_A A L : ℝ)) * Real.log 2 - (k_c : ℝ) * Real.log 3 := by
        field_simp [hl2.ne']; ring
      linarith
    have hlog_Y : (1 / 50 : ℝ) * (L : ℝ) - 1 ≤ log2R (Y / (⌊x⌋₊ : ℝ)) := by
      have hY_ge_2 : (2 : ℝ) ^ ((L : ℝ) * (51 / 50)) ≤ Y := by
        have h1 := Real.rpow_le_rpow (by positivity) (h2L.trans (Nat.floor_le (by linarith [(x_ge_four_and_Y200 hx hY_lo).1]))) (by norm_num [α_stab] : (0 : ℝ) ≤ α_stab)
        rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num)] at h1
        have he : (L : ℝ) * (51 / 50) = (L : ℝ) * α_stab := by norm_num [α_stab]
        rw [he]; exact h1.trans hY_lo
      have h1 := Real.log_le_log (by positivity) hY_ge_2; rw [Real.log_rpow (by norm_num)] at h1
      have h2 := Real.log_le_log (by positivity) hB_lt; rw [Real.log_pow] at h2; push_cast at h2
      dsimp [log2R]; rw [Real.log_div hY_pos.ne' (by positivity), le_div_iff₀ hl2]
      have : ((1 / 50 : ℝ) * (L : ℝ) - 1) * Real.log 2 = (L : ℝ) * (51 / 50) * Real.log 2 - ((L : ℝ) + 1) * Real.log 2 := by ring
      linarith
    have hsub : log2R (Y / (z_mid : ℝ)) = log2R (Y / (⌊x⌋₊ : ℝ)) - log2R ((z_mid : ℝ) / (⌊x⌋₊ : ℝ)) := by
      dsimp [log2R]; rw [← sub_div, ← Real.log_div (by positivity) (by positivity)]
      congr 2; field_simp [hzm_pos.ne', (by positivity : (⌊x⌋₊ : ℝ) ≠ 0)]
    have hkm : (k_c : ℝ) * muS ≤ (L : ℝ) / 200 * (5 / 12) := mul_le_mul hkc_hi hmu_hi.le (by linarith) (by positivity)
    linarith
  have hAu_hi : log2R (Y / (z_mid : ℝ)) ≤ (41 / 1000 : ℝ) * (L : ℝ) := by
    have h1f := Nat.lt_floor_add_one x
    have h2f : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self Nat.one_lt_two ⌊x⌋₊
    have hY_ub : Y ≤ (2 : ℝ) ^ (((L : ℝ) + 1) * α_stab ^ 2) := hY_hi.trans ((Real.rpow_le_rpow (by linarith [(x_ge_four_and_Y200 hx hY_lo).1]) (by linarith : x ≤ (2 : ℝ) ^ (L + 1)) (by norm_num [α_stab])).trans_eq
      (by rw [← Real.rpow_natCast 2 (L + 1), ← Real.rpow_mul (by norm_num)]; push_cast; rfl))
    have h1 := Real.log_le_log (by positivity) (div_le_div₀ (by positivity) hY_ub (by positivity) (h2L.trans hzm_gt_B.le))
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_rpow (by norm_num), Real.log_pow] at h1
    have ha2 : α_stab ^ 2 = (2601 : ℝ) / 2500 := by norm_num [α_stab]
    rw [ha2] at h1
    have hcoef : ((L : ℝ) + 1) * (2601 / 2500 : ℝ) - (L : ℝ) ≤ (41 / 1000 : ℝ) * (L : ℝ) := by linarith
    dsimp [log2R]; rw [div_le_iff₀ hl2]
    have h1' : Real.log (Y / (z_mid : ℝ)) ≤ (((L : ℝ) + 1) * (2601 / 2500 : ℝ) - (L : ℝ)) * Real.log 2 := by
      have : Real.log (Y / (z_mid : ℝ)) = Real.log Y - Real.log (z_mid : ℝ) := Real.log_div hY_pos.ne' hzm_pos.ne'
      rw [this]; linarith
    exact h1'.trans (mul_le_mul_of_nonneg_right hcoef hl2.le)
  have hAu'_lo : (L : ℝ) / 200 ≤ A_u' := by
    have hrew : (k_c : ℝ) * log2R 3 - (l₀.sum : ℝ) = -(k_c : ℝ) * muS + (2 * (k_c : ℝ) - (l₀.sum : ℝ)) := by dsimp [muS, log2R]; ring
    have hkm : (k_c : ℝ) * muS ≤ (L : ℝ) / 200 * (5 / 12) := mul_le_mul hkc_hi hmu_hi.le (by linarith) (by positivity)
    dsimp [A_u']; linarith
  have hAu'_hi : A_u' ≤ (L : ℝ) / 4 := by
    have hrew : (k_c : ℝ) * log2R 3 - (l₀.sum : ℝ) = -(k_c : ℝ) * muS + (2 * (k_c : ℝ) - (l₀.sum : ℝ)) := by dsimp [muS, log2R]; ring
    have hkm : 0 ≤ (k_c : ℝ) * muS := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    dsimp [A_u']; linarith
  have hM_lo : (29 / 100 : ℝ) * (L : ℝ) ≤ (M_ren : ℝ) := by
    have h1 := Nat.lt_div_mul_add (by norm_num : 0 < 33) (a := L)
    have h2 : 100 * (29 * L) ≤ 100 * (100 * M_ren) := by
      have hk := Nat.mul_div_le L 200; dsimp [M_ren, tM_max, k_c, tk_coarse] at *; omega
    have h3 : (29 : ℝ) * L ≤ 100 * M_ren := by exact_mod_cast Nat.le_of_mul_le_mul_left h2 (by norm_num)
    linarith
  have hM_hi : (M_ren : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by dsimp [M_ren, tM_max]; have := Nat.mul_div_le L 33; omega : M_ren ≤ L)
  have hgap : (L : ℝ) / 40 ≤ (M_ren : ℝ) * (2 - Real.log 3 / Real.log 2) - (A_u' + Δ) := by
    change (L : ℝ) / 40 ≤ (M_ren : ℝ) * muS - (A_u' + Δ)
    have hrew : (k_c : ℝ) * log2R 3 - (l₀.sum : ℝ) = -(k_c : ℝ) * muS + (2 * (k_c : ℝ) - (l₀.sum : ℝ)) := by dsimp [muS, log2R]; ring
    have hkm : 0 ≤ (k_c : ℝ) * muS := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hAu'_tight : A_u' ≤ (43 / 1000 : ℝ) * (L : ℝ) := by dsimp [A_u']; linarith
    have hm1 : (29 / 100 : ℝ) * (L : ℝ) * (2 / 5) ≤ (M_ren : ℝ) * muS := mul_le_mul hM_lo hmu_lo.le (by norm_num) (Nat.cast_nonneg _)
    linarith [hsb.2.2.2.1, hAu'_tight]
  exact ⟨hAu'_lo, hAu'_hi, by linarith [hsb.2.2.1], by linarith [hsb.2.2.2.1], hgap, hM_hi⟩


end
end PostTaoBridge.OddCBSplineFourierDecouplingBase
/- APAF Bioinformatics | OddCBSplineFourierDecouplingBase.lean | Approved | 2026-12-30 -/
