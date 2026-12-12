/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FractionalCheckpointBridge1ClosureCore

/-!
# Universal Non-Stubborn `3`-Step Contraction & `corridorQ` Lyapunov Block Potential

Proves the deterministic Cramér Lyapunov block contraction underlying Campaign 35's `DE-0103`
Bridge 1 repair:

1. **`boundaryStrip_three_step_cramer_contraction` & `nonStubborn_three_step_cramer_contraction_universal`:**
   Every boundary-strip state `¬ IsThreeStepCushioned r a` (`a ≤ 3 * r`) fails
   `blockValid3 (r + 2) a false false false`, contracting `tiltedThreeStepMat` by `≤ 1 - 1 / 19683`.
   Combining with `classC_three_step_cramer_contraction`, **every** non-stubborn state contracts
   by `≤ 1 - 1 / 101250`, yielding `tiltedSliceMass_three_step_dissipation`.
2. **`corridorQ_lyapunov_block_contraction`:**
   Pairs `3`-step non-stubborn dissipation with `1`-step decay of the log-potential `corridorTau`
   (`classS_potential_shrink_eight`) to prove `(1 - 1 / 303753)` slice-mass contraction across any
   `(2 * K + 5)`-slice block bounded by `corridorQ ≤ 20 * 8^K`.
-/

namespace CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.StubbornBlockGapAndShortBlockBinomCore

/-! ## 1. Universal `3`-Step Contraction on Both Boundary Strip & Class C Interior -/

private lemma tiltedStepMat_row_sum_le_one_sub_q0_cube {L S r a : ℕ} (ξ : ZMod (2 ^ L))
    (hfail : blockValid3 r a false false false = false) :
    ∑ a' ∈ Finset.range S, tiltedStepMat L ξ r a a' ≤ 1 - cramerQ0 ^ 3 := by
  have h1 : ∑ a' ∈ Finset.range S, tiltedStepMat L ξ r a a' ≤
      ∑ t : Bool × Bool × Bool,
        if t = (false, false, false) then (0 : ℝ) else tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 := by
    unfold tiltedStepMat
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases h0 : t = (false, false, false)
    · subst h0
      simp only [↓reduceIte, hfail, Bool.false_eq_true, false_and, Finset.sum_const_zero, le_refl]
    · simp only [h0, ↓reduceIte]
      have hw := tiltedBlockWeight_nonneg L ξ r a t.1 t.2.1 t.2.2
      by_cases hm : a + bitWeight3 t.1 t.2.1 t.2.2 ∈ Finset.range S
      · have hsplit : ∀ a' ∈ Finset.range S,
            (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
              then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) ≤
            if a + bitWeight3 t.1 t.2.1 t.2.2 = a' then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0 := by
          intro a' _
          by_cases h2 : a + bitWeight3 t.1 t.2.1 t.2.2 = a'
          · by_cases h1v : blockValid3 r a t.1 t.2.1 t.2.2 = true
            · simp [h1v, h2]
            · simp [h1v, h2, hw]
          · simp [h2]
        refine le_trans (Finset.sum_le_sum hsplit) ?_
        rw [Finset.sum_eq_single (a + bitWeight3 t.1 t.2.1 t.2.2)]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd hm h
      · have hzero : ∑ a' ∈ Finset.range S,
            (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
              then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) = 0 :=
          Finset.sum_eq_zero fun a' ha' => by
            have hne : ¬ (a + bitWeight3 t.1 t.2.1 t.2.2 = a') := fun h => hm (h ▸ ha')
            simp [hne]
        rw [hzero]; exact hw
  have h2 : ∑ t : Bool × Bool × Bool,
        (if t = (false, false, false) then (0 : ℝ) else tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2) ≤
      ∑ t : Bool × Bool × Bool,
        (if t = (false, false, false) then (0 : ℝ)
         else cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2)) := by
    refine Finset.sum_le_sum fun t _ => ?_
    by_cases h0 : t = (false, false, false)
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      unfold tiltedBlockWeight
      have hnn : 0 ≤ cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) :=
        mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _)
      exact (mul_le_mul_of_nonneg_left (blockWeight_le_one L ξ r a t.1 t.2.1 t.2.2) hnn).trans_eq (mul_one _)
  have hsum_id : ∑ t : Bool × Bool × Bool,
        (if t = (false, false, false) then (0 : ℝ)
         else cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2)) =
      1 - cramerQ0 ^ 3 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight3]
    norm_num
    have hpq := cramerP0_add_cramerQ0
    linear_combination (cramerP0 ^ 2 + 2 * cramerP0 * cramerQ0 + cramerQ0 ^ 2 + cramerP0 + cramerQ0 + 1) * hpq
  exact (h1.trans h2).trans_eq hsum_id

private lemma tiltedStepMat_diag_eq_of_valid {L r a : ℕ} (ξ : ZMod (2 ^ L))
    (hvalid : blockValid3 r a false false false = true) :
    tiltedStepMat L ξ r a a = cramerQ0 ^ 3 := by
  unfold tiltedStepMat
  rw [Finset.sum_eq_single (false, false, false)]
  · simp [hvalid, bitWeight3, tiltedBlockWeight, blockWeight]
  · intro t _ hne
    have hpos : bitWeight3 t.1 t.2.1 t.2.2 ≠ 0 := by
      rcases t with ⟨b0, b1, b2⟩
      cases b0 <;> cases b1 <;> cases b2 <;> simp [bitWeight3] at hne ⊢
    have hfalse : ¬ (blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a) :=
      fun ⟨_, h⟩ => hpos (by omega)
    simp only [hfalse, ↓reduceIte]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma lyap_weighted_drop_le {I : Finset ℕ} {i₀ : ℕ} (hi₀ : i₀ ∈ I)
    {w f : ℕ → ℝ} (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : ∑ i ∈ I, w i ≤ 1)
    (hf_le : ∀ i, f i ≤ 1) {δ : ℝ} (hdrop : f i₀ ≤ 1 - δ) :
    ∑ i ∈ I, w i * f i ≤ 1 - δ * w i₀ := by
  have hle : ∀ i ∈ I, w i * f i ≤ w i - if i = i₀ then δ * w i₀ else 0 := fun i _ => by
    by_cases heq : i = i₀
    · subst heq; simp only [↓reduceIte]; nlinarith [hw_nn i]
    · simp only [heq, ↓reduceIte, sub_zero]; exact mul_le_of_le_one_right (hw_nn i) (hf_le i)
  calc ∑ i ∈ I, w i * f i
      ≤ ∑ i ∈ I, (w i - if i = i₀ then δ * w i₀ else 0) := Finset.sum_le_sum hle
    _ = (∑ i ∈ I, w i) - ∑ i ∈ I, (if i = i₀ then δ * w i₀ else 0) := Finset.sum_sub_distrib _ _
    _ = (∑ i ∈ I, w i) - δ * w i₀ := by congr 1; rw [Finset.sum_eq_single i₀] <;> simp_all
    _ ≤ 1 - δ * w i₀ := by linarith

/-- **Unconditional Boundary-Strip `3`-Step Contraction:**
Every strip state `¬ IsThreeStepCushioned r a` (`a ≤ 3 * r`) fails `blockValid3 (r + 2) a false false false`
and therefore contracts its `3`-step Cramér row sum by at least `cramerQ0 ^ 9 > 1 / 19683`. -/
theorem boundaryStrip_three_step_cramer_contraction {L r a S : ℕ} (ξ : ZMod (2 ^ L))
    (ha : a ≤ 3 * r) (hnstrip : ¬ IsThreeStepCushioned r a) :
    ∑ a₃ ∈ Finset.range S, tiltedThreeStepMat L ξ r a a₃ ≤ 1 - 1 / 19683 := by
  let R₂ : ℕ → ℝ := fun a₂ => ∑ a₃ ∈ Finset.range S, tiltedStepMat L ξ (r + 2) a₂ a₃
  let R₁ : ℕ → ℝ := fun a₁ => ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), tiltedStepMat L ξ (r + 1) a₁ a₂ * R₂ a₂
  have hR₂_le : ∀ a₂, R₂ a₂ ≤ 1 := fun a₂ => tiltedStepMat_row_sum_le_one L S ξ (r + 2) a₂
  have hR₁_le : ∀ a₁, R₁ a₁ ≤ 1 := fun a₁ => by
    calc R₁ a₁ ≤ ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), tiltedStepMat L ξ (r + 1) a₁ a₂ * 1 :=
          Finset.sum_le_sum fun a₂ _ => mul_le_mul_of_nonneg_left (hR₂_le a₂) (tiltedStepMat_nonneg L ξ (r + 1) a₁ a₂)
      _ ≤ 1 := by simp_rw [mul_one]; exact tiltedStepMat_row_sum_le_one L (3 * (r + 2) + 1) ξ (r + 1) a₁
  have hsum_eq : ∑ a₃ ∈ Finset.range S, tiltedThreeStepMat L ξ r a a₃ =
      ∑ a₁ ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a₁ * R₁ a₁ := by
    unfold tiltedThreeStepMat; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
    dsimp [R₂]; simp_rw [mul_assoc, Finset.mul_sum]
  rw [hsum_eq]
  have hq3_gt : (1 / 27 : ℝ) < cramerQ0 ^ 3 := by
    have : (1 / 3 : ℝ) ^ 3 < cramerQ0 ^ 3 := pow_lt_pow_left₀ cramerQ0_bounds.1 (by norm_num) (by decide)
    linarith
  have hq3_pos : 0 ≤ cramerQ0 ^ 3 := pow_nonneg cramerQ0_pos.le 3
  have hfail2 : blockValid3 (r + 2) a false false false = false := by
    unfold IsThreeStepCushioned at hnstrip
    have hle : 3 ^ a ≤ 2 ^ (3 * (r + 2) + 3) :=
      le_trans (Nat.le_of_not_lt hnstrip) (Nat.pow_le_pow_right (by decide) (by omega))
    unfold blockValid3
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.and_eq_false_iff,
      decide_eq_false_iff_not, not_lt]
    right; exact hle
  by_cases hv0 : blockValid3 r a false false false = false
  · have hrow0 := tiltedStepMat_row_sum_le_one_sub_q0_cube (S := 3 * (r + 1) + 1) ξ hv0
    calc ∑ a₁ ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a₁ * R₁ a₁
        ≤ ∑ a₁ ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a₁ * 1 :=
          Finset.sum_le_sum fun a₁ _ => mul_le_mul_of_nonneg_left (hR₁_le a₁) (tiltedStepMat_nonneg _ _ _ _ _)
      _ ≤ 1 - cramerQ0 ^ 3 := by simpa only [mul_one] using hrow0
      _ ≤ 1 - 1 / 19683 := by linarith
  · have hv0t : blockValid3 r a false false false = true := Bool.eq_true_of_not_eq_false hv0
    have hw0 : tiltedStepMat L ξ r a a = cramerQ0 ^ 3 := tiltedStepMat_diag_eq_of_valid ξ hv0t
    have ha_mem1 : a ∈ Finset.range (3 * (r + 1) + 1) := Finset.mem_range.mpr (by omega)
    by_cases hv1 : blockValid3 (r + 1) a false false false = false
    · have hrow1 := tiltedStepMat_row_sum_le_one_sub_q0_cube (S := 3 * (r + 2) + 1) ξ hv1
      have hR1_drop : R₁ a ≤ 1 - cramerQ0 ^ 3 := by
        calc R₁ a ≤ ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), tiltedStepMat L ξ (r + 1) a a₂ * 1 :=
              Finset.sum_le_sum fun a₂ _ => mul_le_mul_of_nonneg_left (hR₂_le a₂) (tiltedStepMat_nonneg _ _ _ _ _)
          _ ≤ 1 - cramerQ0 ^ 3 := by simpa only [mul_one] using hrow1
      have hdrop0 := lyap_weighted_drop_le ha_mem1 (tiltedStepMat_nonneg L ξ r a)
        (tiltedStepMat_row_sum_le_one L _ ξ r a) hR₁_le hR1_drop
      rw [hw0] at hdrop0
      have hq6_gt : (1 / 729 : ℝ) ≤ cramerQ0 ^ 3 * cramerQ0 ^ 3 := by nlinarith
      linarith
    · have hv1t : blockValid3 (r + 1) a false false false = true := Bool.eq_true_of_not_eq_false hv1
      have hw1 : tiltedStepMat L ξ (r + 1) a a = cramerQ0 ^ 3 := tiltedStepMat_diag_eq_of_valid ξ hv1t
      have ha_mem2 : a ∈ Finset.range (3 * (r + 2) + 1) := Finset.mem_range.mpr (by omega)
      have hR2_drop : R₂ a ≤ 1 - cramerQ0 ^ 3 := tiltedStepMat_row_sum_le_one_sub_q0_cube (S := S) ξ hfail2
      have hR1_drop := lyap_weighted_drop_le ha_mem2 (tiltedStepMat_nonneg L ξ (r + 1) a)
        (tiltedStepMat_row_sum_le_one L _ ξ (r + 1) a) hR₂_le hR2_drop
      rw [hw1] at hR1_drop
      have hdrop0 := lyap_weighted_drop_le ha_mem1 (tiltedStepMat_nonneg L ξ r a)
        (tiltedStepMat_row_sum_le_one L _ ξ r a) hR₁_le hR1_drop
      rw [hw0] at hdrop0
      have hq9_gt : (1 / 19683 : ℝ) ≤ cramerQ0 ^ 3 * (cramerQ0 ^ 3 * cramerQ0 ^ 3) := by nlinarith
      linarith

/-- **Universal Non-Stubborn `3`-Step Contraction:**
Every state `(r, a)` (`a ≤ 3 * r`, `3 * (r + 2) < L`) outside `IsStubbornState` contracts its
`3`-step Cramér sum strictly below `1 - 1 / 101250`, uniformly across interior and boundary strip. -/
theorem nonStubborn_three_step_cramer_contraction_universal {L r a S : ℕ} (ξ : ZMod (2 ^ L))
    (hrL2 : 3 * (r + 2) < L) (ha : a ≤ 3 * r) (hnstub : ¬ IsStubbornState L ξ r a) :
    ∑ a₃ ∈ Finset.range S, tiltedThreeStepMat L ξ r a a₃ ≤ 1 - 1 / 101250 := by
  by_cases hcush : IsThreeStepCushioned r a
  · exact classC_three_step_cramer_contraction ξ hrL2 ha hcush hnstub
  · exact (boundaryStrip_three_step_cramer_contraction ξ ha hcush).trans (by norm_num)

/-- Total Cramér-tilted DP mass on non-stubborn states `¬ IsStubbornState L ξ r` at slice `r`. -/
noncomputable def tiltedNonStubbornMass (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range (3 * r + 1)).filter (fun a => ¬ IsStubbornState L ξ r a), tiltedDPBlock L ξ r a

lemma tiltedNonStubbornMass_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) :
    0 ≤ tiltedNonStubbornMass L ξ r :=
  Finset.sum_nonneg fun a _ => tiltedDPBlock_nonneg L ξ r a

lemma tiltedNonStubborn_add_stubborn_eq_sliceMass (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) :
    tiltedNonStubbornMass L ξ r + tiltedStubbornMass L ξ r = tiltedSliceMass L ξ r := by
  unfold tiltedNonStubbornMass tiltedStubbornMass tiltedSliceMass
  rw [add_comm]
  exact Finset.sum_filter_add_sum_filter_not (Finset.range (3 * r + 1))
    (IsStubbornState L ξ r) (tiltedDPBlock L ξ r)

/-- **Global `3`-Step Non-Stubborn Dissipation:**
`tiltedSliceMass L ξ (r + 3) ≤ tiltedSliceMass L ξ r - (1 / 101250) * tiltedNonStubbornMass L ξ r`. -/
theorem tiltedSliceMass_three_step_dissipation {L r : ℕ} (ξ : ZMod (2 ^ L))
    (hrL2 : 3 * (r + 2) < L) :
    tiltedSliceMass L ξ (r + 3) ≤
      tiltedSliceMass L ξ r - (1 / 101250 : ℝ) * tiltedNonStubbornMass L ξ r := by
  let α : ℝ := 1 / 101250
  have hstep3 : tiltedSliceMass L ξ (r + 3) =
      ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a *
        ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃ := by
    unfold tiltedSliceMass; simp_rw [tiltedDPBlock_add_three]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hpt : ∀ a ∈ Finset.range (3 * r + 1),
      ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃ ≤
        1 - (if ¬ IsStubbornState L ξ r a then α else 0) := fun a ha => by
    by_cases hstub : IsStubbornState L ξ r a
    · simp only [hstub, not_true_eq_false, ↓reduceIte, sub_zero]
      exact tiltedThreeStepMat_row_sum_le_one L ξ r a _
    · simp only [hstub, not_false_eq_true, ↓reduceIte]
      exact nonStubborn_three_step_cramer_contraction_universal ξ hrL2
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hstub
  have hexp : ∀ a ∈ Finset.range (3 * r + 1),
      tiltedDPBlock L ξ r a * (1 - if ¬ IsStubbornState L ξ r a then α else 0) =
        tiltedDPBlock L ξ r a - α * (if ¬ IsStubbornState L ξ r a then tiltedDPBlock L ξ r a else 0) :=
    fun a _ => by
      by_cases h : IsStubbornState L ξ r a
      · simp [h]
      · simp [h]; ring
  calc tiltedSliceMass L ξ (r + 3)
      ≤ ∑ a ∈ Finset.range (3 * r + 1),
          tiltedDPBlock L ξ r a * (1 - if ¬ IsStubbornState L ξ r a then α else 0) := by
          rw [hstep3]
          exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hpt a ha) (tiltedDPBlock_nonneg _ _ _ _)
    _ = tiltedSliceMass L ξ r - α * tiltedNonStubbornMass L ξ r := by
          rw [Finset.sum_congr rfl hexp, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
          rfl

/-! ## 2. `corridorQ` Lyapunov Potential & `(2 * K + 5)`-Slice Block Contraction -/

/-- Slice `r` has all stubborn states capped by `corridorQ L r s₀ ≤ 20 * 8^K`. -/
def IsCorridorBoundedSlice (L : ℕ) (ξ : ZMod (2 ^ L)) (K r : ℕ) : Prop :=
  ∀ a : ℕ, a ≤ 3 * r → IsStubbornState L ξ r a →
    corridorQ L r (srem (L - 3 * r) (proj3Residue L ξ r a)) ≤ 20 * (8 : ℝ) ^ K

/-- Exact logarithmic corridor potential `τ(r, a) = log₈(corridorQ / 20)` on `IsStubbornState`. -/
noncomputable def corridorTau (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) : ℝ :=
  if IsStubbornState L ξ r a then
    Real.log (corridorQ L r (srem (L - 3 * r) (proj3Residue L ξ r a)) / 20) / Real.log 8
  else 0

/-- Active Cramér-weighted Lyapunov potential `Ψ(r) = ∑_a tiltedDPBlock(r, a) * τ(r, a)`. -/
noncomputable def lyapunovPsi (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * corridorTau L ξ r a

private lemma corridorQ_ge_160_of_stubborn {L r a : ℕ} (ξ : ZMod (2 ^ L))
    (hstub : IsStubbornState L ξ r a)
    (hne : srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0) :
    (160 : ℝ) ≤ corridorQ L r (srem (L - 3 * r) (proj3Residue L ξ r a)) := by
  let s := srem (L - 3 * r) (proj3Residue L ξ r a)
  unfold corridorQ
  have hsn_pos : (0 : ℝ) < (s.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hne
  have h9ge : (1 : ℝ) ≤ (9 : ℝ) ^ padicValNat 3 s.natAbs := one_le_pow₀ (by norm_num)
  have h160Z : 160 * (s.natAbs : ℤ) ≤ (2 : ℤ) ^ (L - 3 * r) := by
    rw [Int.natCast_natAbs s]; exact hstub.2.1
  have h160R : 160 * (s.natAbs : ℝ) ≤ (2 : ℝ) ^ (L - 3 * r) := by exact_mod_cast h160Z
  rw [le_div_iff₀ hsn_pos]; nlinarith

private lemma corridorTau_bounds {L K r a : ℕ} (ξ : ZMod (2 ^ L)) (ha : a ≤ 3 * r)
    (hne : srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0)
    (hbdd : IsCorridorBoundedSlice L ξ K r) :
    0 ≤ corridorTau L ξ r a ∧ corridorTau L ξ r a ≤ (K : ℝ) ∧
      (IsStubbornState L ξ r a → 1 ≤ corridorTau L ξ r a) := by
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  by_cases hstub : IsStubbornState L ξ r a
  · have hq160 := corridorQ_ge_160_of_stubborn ξ hstub hne
    have hq_ub := hbdd a ha hstub
    have hdiv_ge8 : (8 : ℝ) ≤ corridorQ L r (srem (L - 3 * r) (proj3Residue L ξ r a)) / 20 := by linarith
    have hdiv_le : corridorQ L r (srem (L - 3 * r) (proj3Residue L ξ r a)) / 20 ≤ (8 : ℝ) ^ K := by linarith
    have hlog_ge : Real.log 8 ≤ Real.log (corridorQ L r (srem (L - 3 * r) (proj3Residue L ξ r a)) / 20) :=
      Real.log_le_log (by norm_num) hdiv_ge8
    have hlog_le : Real.log (corridorQ L r (srem (L - 3 * r) (proj3Residue L ξ r a)) / 20) ≤
        (K : ℝ) * Real.log 8 := by
      have h1 := Real.log_le_log (by linarith) hdiv_le
      rwa [Real.log_pow] at h1
    have htau_eq : corridorTau L ξ r a =
        Real.log (corridorQ L r (srem (L - 3 * r) (proj3Residue L ξ r a)) / 20) / Real.log 8 := by
      unfold corridorTau; simp [hstub]
    have hge1 : 1 ≤ corridorTau L ξ r a := by rw [htau_eq, le_div_iff₀ hlog8]; linarith
    have hleK : corridorTau L ξ r a ≤ (K : ℝ) := by rw [htau_eq, div_le_iff₀ hlog8]; exact hlog_le
    exact ⟨le_trans (by norm_num) hge1, hleK, fun _ => hge1⟩
  · unfold corridorTau; simp only [hstub, ↓reduceIte]
    exact ⟨le_rfl, Nat.cast_nonneg K, fun h => False.elim h⟩

private lemma lyapunovPsi_bounds {L K r : ℕ} (ξ : ZMod (2 ^ L)) (hrL : 3 * r ≤ L)
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L - 3 * r))
    (hbdd : IsCorridorBoundedSlice L ξ K r) :
    0 ≤ lyapunovPsi L ξ r ∧ lyapunovPsi L ξ r ≤ (K : ℝ) * tiltedSliceMass L ξ r := by
  unfold lyapunovPsi tiltedSliceMass
  have hterm : ∀ a ∈ Finset.range (3 * r + 1),
      0 ≤ tiltedDPBlock L ξ r a * corridorTau L ξ r a ∧
        tiltedDPBlock L ξ r a * corridorTau L ξ r a ≤ (K : ℝ) * tiltedDPBlock L ξ r a := fun a ha => by
    have hne := srem_proj3Residue_ne_zero_of_circDist_lt hrL ξ hξ hdist (a := a)
    have hb := corridorTau_bounds ξ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) hne hbdd
    have hdp := tiltedDPBlock_nonneg L ξ r a
    exact ⟨mul_nonneg hdp hb.1, by nlinarith [hb.2.1]⟩
  refine ⟨Finset.sum_nonneg fun a ha => (hterm a ha).1, ?_⟩
  calc ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * corridorTau L ξ r a
      ≤ ∑ a ∈ Finset.range (3 * r + 1), (K : ℝ) * tiltedDPBlock L ξ r a :=
        Finset.sum_le_sum fun a ha => (hterm a ha).2
    _ = (K : ℝ) * ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a := (Finset.mul_sum _ _ _).symm

private lemma lyapunovPsi_step_le {L K r : ℕ} (ξ : ZMod (2 ^ L)) (hrL1 : 3 * (r + 1) ≤ L)
    (hξ : ξ ≠ 0) (hdist1 : circDist L ξ < 2 ^ (L - 3 * (r + 1)))
    (hbdd0 : IsCorridorBoundedSlice L ξ K r) (hbdd1 : IsCorridorBoundedSlice L ξ K (r + 1)) :
    lyapunovPsi L ξ (r + 1) ≤
      lyapunovPsi L ξ r - tiltedStubbornMass L ξ r + (K : ℝ) * tiltedNonStubbornMass L ξ r := by
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hdist0 : circDist L ξ < 2 ^ (L - 3 * r) :=
    lt_of_lt_of_le hdist1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hstep_psi : lyapunovPsi L ξ (r + 1) =
      ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a *
        ∑ a' ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a' * corridorTau L ξ (r + 1) a' := by
    unfold lyapunovPsi
    have hexp : ∀ a' ∈ Finset.range (3 * (r + 1) + 1),
        tiltedDPBlock L ξ (r + 1) a' * corridorTau L ξ (r + 1) a' =
          ∑ a ∈ Finset.range (3 * r + 1),
            tiltedDPBlock L ξ r a * (tiltedStepMat L ξ r a a' * corridorTau L ξ (r + 1) a') := fun a' _ => by
      change (∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * tiltedStepMat L ξ r a a') *
          corridorTau L ξ (r + 1) a' = _
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  have hpt : ∀ a ∈ Finset.range (3 * r + 1),
      ∑ a' ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a' * corridorTau L ξ (r + 1) a' ≤
        corridorTau L ξ r a - (if IsStubbornState L ξ r a then (1 : ℝ) else -(K : ℝ)) := fun a ha => by
    have ha_le : a ≤ 3 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hne0 := srem_proj3Residue_ne_zero_of_circDist_lt (by omega : 3 * r ≤ L) ξ hξ hdist0 (a := a)
    have htau0 := corridorTau_bounds ξ ha_le hne0 hbdd0
    by_cases hstub : IsStubbornState L ξ r a
    · simp only [hstub, ↓reduceIte]
      have htau_ge1 : 1 ≤ corridorTau L ξ r a := htau0.2.2 hstub
      have hchild : ∀ a' ∈ Finset.range (3 * (r + 1) + 1),
          tiltedStepMat L ξ r a a' * corridorTau L ξ (r + 1) a' ≤
            tiltedStepMat L ξ r a a' * (corridorTau L ξ r a - 1) := fun a' _ => by
        by_cases hout : a' < a ∨ a + 3 < a'
        · rw [tiltedStepMat_eq_zero_of_out ξ hout, zero_mul, zero_mul]
        · have hb : a' - a ≤ 3 := by omega
          have ha'_eq : a' = a + (a' - a) := by omega
          apply mul_le_mul_of_nonneg_left _ (tiltedStepMat_nonneg _ _ _ _ _)
          by_cases hstub' : IsStubbornState L ξ (r + 1) a'
          · have hsh := classS_potential_shrink_eight ξ hrL1 hb hstub hne0
            have hq_div : corridorQ L (r + 1) (srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) a')) / 20 ≤
                (corridorQ L r (srem (L - 3 * r) (proj3Residue L ξ r a)) / 20) / 8 := by
              rw [ha'_eq]; linarith [hsh.2.2.2]
            have hne1 := srem_proj3Residue_ne_zero_of_circDist_lt hrL1 ξ hξ hdist1 (a := a')
            have hq1_pos : 0 < corridorQ L (r + 1) (srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) a')) / 20 := by
              linarith [corridorQ_ge_160_of_stubborn ξ hstub' hne1]
            have hq0_pos : 0 < corridorQ L r (srem (L - 3 * r) (proj3Residue L ξ r a)) / 20 := by
              linarith [corridorQ_ge_160_of_stubborn ξ hstub hne0]
            have hlog_le := Real.log_le_log hq1_pos hq_div
            rw [Real.log_div hq0_pos.ne' (by norm_num)] at hlog_le
            have htau_eq1 : corridorTau L ξ (r + 1) a' =
                Real.log (corridorQ L (r + 1) (srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) a')) / 20) / Real.log 8 := by
              unfold corridorTau; simp [hstub']
            have htau_eq0 : corridorTau L ξ r a =
                Real.log (corridorQ L r (srem (L - 3 * r) (proj3Residue L ξ r a)) / 20) / Real.log 8 := by
              unfold corridorTau; simp [hstub]
            rw [htau_eq1, htau_eq0, le_sub_iff_add_le, div_add_one hlog8.ne',
              div_le_div_iff_of_pos_right hlog8]
            linarith
          · unfold corridorTau; simp only [hstub', ↓reduceIte]; exact sub_nonneg.mpr htau_ge1
      calc ∑ a' ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a' * corridorTau L ξ (r + 1) a'
          ≤ ∑ a' ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a' * (corridorTau L ξ r a - 1) :=
            Finset.sum_le_sum hchild
        _ = (∑ a' ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a') * (corridorTau L ξ r a - 1) :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (corridorTau L ξ r a - 1) :=
            mul_le_mul_of_nonneg_right (tiltedStepMat_row_sum_le_one L _ ξ r a) (by linarith)
        _ = corridorTau L ξ r a - 1 := one_mul _
    · have htau_zero : corridorTau L ξ r a = 0 := by unfold corridorTau; simp [hstub]
      simp only [hstub, ↓reduceIte, htau_zero, sub_neg_eq_add, zero_add]
      calc ∑ a' ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a' * corridorTau L ξ (r + 1) a'
          ≤ ∑ a' ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a' * (K : ℝ) :=
            Finset.sum_le_sum fun a' ha' => mul_le_mul_of_nonneg_left
              (corridorTau_bounds ξ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha'))
                (srem_proj3Residue_ne_zero_of_circDist_lt hrL1 ξ hξ hdist1) hbdd1).2.1
              (tiltedStepMat_nonneg _ _ _ _ _)
        _ = (∑ a' ∈ Finset.range (3 * (r + 1) + 1), tiltedStepMat L ξ r a a') * (K : ℝ) := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * (K : ℝ) := mul_le_mul_of_nonneg_right (tiltedStepMat_row_sum_le_one L _ ξ r a) (Nat.cast_nonneg K)
        _ = (K : ℝ) := one_mul _
  have hexp_sum : ∑ a ∈ Finset.range (3 * r + 1),
        tiltedDPBlock L ξ r a * (corridorTau L ξ r a - if IsStubbornState L ξ r a then (1 : ℝ) else -(K : ℝ)) =
      lyapunovPsi L ξ r - tiltedStubbornMass L ξ r + (K : ℝ) * tiltedNonStubbornMass L ξ r := by
    have hsplit : ∀ a ∈ Finset.range (3 * r + 1),
        tiltedDPBlock L ξ r a * (corridorTau L ξ r a - if IsStubbornState L ξ r a then (1 : ℝ) else -(K : ℝ)) =
          tiltedDPBlock L ξ r a * corridorTau L ξ r a -
            (if IsStubbornState L ξ r a then tiltedDPBlock L ξ r a else 0) +
            (K : ℝ) * (if ¬ IsStubbornState L ξ r a then tiltedDPBlock L ξ r a else 0) := fun a _ => by
      by_cases h : IsStubbornState L ξ r a
      · simp [h]; ring
      · simp [h]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_filter, ← Finset.sum_filter]
    rfl
  calc lyapunovPsi L ξ (r + 1)
      ≤ ∑ a ∈ Finset.range (3 * r + 1),
          tiltedDPBlock L ξ r a * (corridorTau L ξ r a - if IsStubbornState L ξ r a then (1 : ℝ) else -(K : ℝ)) := by
          rw [hstep_psi]
          exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hpt a ha) (tiltedDPBlock_nonneg _ _ _ _)
    _ = lyapunovPsi L ξ r - tiltedStubbornMass L ξ r + (K : ℝ) * tiltedNonStubbornMass L ξ r := hexp_sum

private lemma sum_diff_add_three_eq (f : ℕ → ℝ) :
    ∀ N : ℕ, ∑ i ∈ Finset.range N, (f i - f (i + 3)) =
      (f 0 + f 1 + f 2) - (f N + f (N + 1) + f (N + 2))
  | 0 => by simp
  | n + 1 => by
      rw [Finset.sum_range_succ, sum_diff_add_three_eq f n]
      ring

private lemma lyap_block_arith_step {K : ℕ} {M₀ M₁ : ℝ} (hM1_nn : 0 ≤ M₁)
    (hle : (2 * (K : ℝ) + 3) * M₁ ≤ (K : ℝ) * M₀ + 303750 * ((K : ℝ) + 1) * (M₀ - M₁)) :
    M₁ ≤ (303752 / 303753 : ℝ) * M₀ := by
  have hKr : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hden : (0 : ℝ) < 303752 * (K : ℝ) + 303753 := by nlinarith
  have hre : (303752 * (K : ℝ) + 303753) * M₁ ≤ (303751 * (K : ℝ) + 303750) * M₀ := by linarith
  have hcmp : 303753 * (303751 * (K : ℝ) + 303750) ≤ 303752 * (303752 * (K : ℝ) + 303753) := by nlinarith
  have hM0_nn : 0 ≤ M₀ := by nlinarith
  have hmul : 303753 * ((303752 * (K : ℝ) + 303753) * M₁) ≤
      303752 * ((303752 * (K : ℝ) + 303753) * M₀) := by
    calc 303753 * ((303752 * (K : ℝ) + 303753) * M₁)
        ≤ 303753 * ((303751 * (K : ℝ) + 303750) * M₀) := by nlinarith
      _ = (303753 * (303751 * (K : ℝ) + 303750)) * M₀ := by ring
      _ ≤ (303752 * (303752 * (K : ℝ) + 303753)) * M₀ := mul_le_mul_of_nonneg_right hcmp hM0_nn
      _ = 303752 * ((303752 * (K : ℝ) + 303753) * M₀) := by ring
  nlinarith

/-- **`corridorQ` Lyapunov Block Contraction:**
If every slice in `[r₀, r₀ + 2 * K + 3]` keeps `corridorQ ≤ 20 * 8^K`, then the `(2 * K + 5)`-slice
block contracts `tiltedSliceMass` unconditionally by `(1 - 1 / 303753)`. -/
theorem corridorQ_lyapunov_block_contraction {L K r₀ : ℕ} (ξ : ZMod (2 ^ L))
    (hrL : 3 * (r₀ + 2 * K + 5) ≤ L) (hξ : ξ ≠ 0)
    (hdist : circDist L ξ < 2 ^ (L - 3 * (r₀ + 2 * K + 3)))
    (hbdd : ∀ i ≤ 2 * K + 3, IsCorridorBoundedSlice L ξ K (r₀ + i)) :
    tiltedSliceMass L ξ (r₀ + 2 * K + 5) ≤ (1 - 1 / 303753 : ℝ) * tiltedSliceMass L ξ r₀ := by
  let N := 2 * K + 3
  have hpsi_sum : ∑ i ∈ Finset.range N, (lyapunovPsi L ξ (r₀ + i) - lyapunovPsi L ξ (r₀ + i + 1)) =
      lyapunovPsi L ξ r₀ - lyapunovPsi L ξ (r₀ + N) := by
    have h := Finset.sum_range_sub' (fun i => lyapunovPsi L ξ (r₀ + i)) N
    simpa [Nat.add_assoc] using h
  have hpsi_bd0 := lyapunovPsi_bounds ξ (by omega : 3 * r₀ ≤ L) hξ
    (lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (by omega))) (hbdd 0 (by omega))
  have hpsi_bdN := lyapunovPsi_bounds ξ (by omega : 3 * (r₀ + N) ≤ L) hξ hdist (hbdd N le_rfl)
  have hstep_sum : ∑ i ∈ Finset.range N, tiltedSliceMass L ξ (r₀ + i) ≤
      (K : ℝ) * tiltedSliceMass L ξ r₀ +
        ((K : ℝ) + 1) * ∑ i ∈ Finset.range N, tiltedNonStubbornMass L ξ (r₀ + i) := by
    have hpt : ∀ i ∈ Finset.range N,
        tiltedSliceMass L ξ (r₀ + i) ≤
          (lyapunovPsi L ξ (r₀ + i) - lyapunovPsi L ξ (r₀ + i + 1)) +
            ((K : ℝ) + 1) * tiltedNonStubbornMass L ξ (r₀ + i) := fun i hi => by
      have hiN : i < 2 * K + 3 := Finset.mem_range.mp hi
      have hdist_i1 : circDist L ξ < 2 ^ (L - 3 * (r₀ + i + 1)) :=
        lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) (by omega))
      have hly := lyapunovPsi_step_le ξ (by omega : 3 * (r₀ + i + 1) ≤ L) hξ hdist_i1
        (hbdd i (by omega)) (hbdd (i + 1) (by omega))
      have hsplit := tiltedNonStubborn_add_stubborn_eq_sliceMass L ξ (r₀ + i)
      linarith
    calc ∑ i ∈ Finset.range N, tiltedSliceMass L ξ (r₀ + i)
        ≤ ∑ i ∈ Finset.range N,
            ((lyapunovPsi L ξ (r₀ + i) - lyapunovPsi L ξ (r₀ + i + 1)) +
              ((K : ℝ) + 1) * tiltedNonStubbornMass L ξ (r₀ + i)) := Finset.sum_le_sum hpt
      _ = (lyapunovPsi L ξ r₀ - lyapunovPsi L ξ (r₀ + N)) +
            ((K : ℝ) + 1) * ∑ i ∈ Finset.range N, tiltedNonStubbornMass L ξ (r₀ + i) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpsi_sum]
      _ ≤ (K : ℝ) * tiltedSliceMass L ξ r₀ +
            ((K : ℝ) + 1) * ∑ i ∈ Finset.range N, tiltedNonStubbornMass L ξ (r₀ + i) := by linarith [hpsi_bd0.2, hpsi_bdN.1]
  have hdiss_sum : ∑ i ∈ Finset.range N, tiltedNonStubbornMass L ξ (r₀ + i) ≤
      303750 * (tiltedSliceMass L ξ r₀ - tiltedSliceMass L ξ (r₀ + 2 * K + 5)) := by
    let f : ℕ → ℝ := fun j => tiltedSliceMass L ξ (r₀ + j)
    have hpt : ∀ i ∈ Finset.range N, tiltedNonStubbornMass L ξ (r₀ + i) ≤ 101250 * (f i - f (i + 3)) := fun i hi => by
      have hiN : i < 2 * K + 3 := Finset.mem_range.mp hi
      have hd := tiltedSliceMass_three_step_dissipation ξ (L := L) (r := r₀ + i) (by omega)
      dsimp [f]; rw [show r₀ + (i + 3) = r₀ + i + 3 by omega]; linarith
    have hsum_f := sum_diff_add_three_eq f N
    have hmono01 : f 1 ≤ f 0 := tiltedSliceMass_mono ξ (by omega)
    have hmono02 : f 2 ≤ f 0 := tiltedSliceMass_mono ξ (by omega)
    have hmonoN0 : f (2 * K + 5) ≤ f N := tiltedSliceMass_mono ξ (by dsimp [N]; omega)
    have hmonoN1 : f (2 * K + 5) ≤ f (N + 1) := tiltedSliceMass_mono ξ (by dsimp [N]; omega)
    have hmonoN2 : f (2 * K + 5) ≤ f (N + 2) := tiltedSliceMass_mono ξ (by dsimp [N]; omega)
    calc ∑ i ∈ Finset.range N, tiltedNonStubbornMass L ξ (r₀ + i)
        ≤ ∑ i ∈ Finset.range N, 101250 * (f i - f (i + 3)) := Finset.sum_le_sum hpt
      _ = 101250 * ((f 0 + f 1 + f 2) - (f N + f (N + 1) + f (N + 2))) := by rw [← Finset.mul_sum, hsum_f]
      _ ≤ 101250 * (3 * f 0 - 3 * f (2 * K + 5)) := by linarith
      _ = 303750 * (tiltedSliceMass L ξ r₀ - tiltedSliceMass L ξ (r₀ + 2 * K + 5)) := by
          dsimp [f]; rw [show r₀ + (2 * K + 5) = r₀ + 2 * K + 5 by omega]; ring
  have hlower : (2 * (K : ℝ) + 3) * tiltedSliceMass L ξ (r₀ + 2 * K + 5) ≤
      ∑ i ∈ Finset.range N, tiltedSliceMass L ξ (r₀ + i) := by
    calc (2 * (K : ℝ) + 3) * tiltedSliceMass L ξ (r₀ + 2 * K + 5)
        = ∑ _i ∈ Finset.range N, tiltedSliceMass L ξ (r₀ + 2 * K + 5) := by
          simp [N, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range N, tiltedSliceMass L ξ (r₀ + i) :=
          Finset.sum_le_sum fun i hi =>
            tiltedSliceMass_mono ξ (by have := Finset.mem_range.mp hi; dsimp [N] at this; omega)
  have hcomb : (2 * (K : ℝ) + 3) * tiltedSliceMass L ξ (r₀ + 2 * K + 5) ≤
      (K : ℝ) * tiltedSliceMass L ξ r₀ +
        303750 * ((K : ℝ) + 1) * (tiltedSliceMass L ξ r₀ - tiltedSliceMass L ξ (r₀ + 2 * K + 5)) := by
    have hk1_nn : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hdiss_sum hk1_nn]
  have hres := lyap_block_arith_step (tiltedSliceMass_nonneg L ξ (r₀ + 2 * K + 5)) hcomb
  linarith

end CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore

-- APAF Bioinformatics | UniversalNonStubbornAndLyapunovBlockCore.lean | Approved | 2026-12-12
