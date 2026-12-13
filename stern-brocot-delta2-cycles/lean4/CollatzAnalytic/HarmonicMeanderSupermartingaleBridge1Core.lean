/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PositiveBallotUpperAndShiftedSurvivalBase
import CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore

/-!
# Doob Harmonic Meander Supermartingale & Zero-Loss `O(1)` Bridge 1 Reduction (`Track 48A` Part 2)

Constructs the shifted Doob harmonic potential `harmonicPot r a := a - 3 * p₀ * r + 2` and
supermartingale `harmonicSliceMass L ξ r`, proving:

1. **`harmonicSliceMass_zero` & `harmonicSliceMass_antitone`:**
   `0 ≤ harmonicSliceMass L ξ (r + 1) ≤ harmonicSliceMass L ξ r ≤ 2`.
2. **`non_stubborn_three_step_harmonic_contraction` & `horizon_harmonicNonStubbornMass_sum_le`:**
   Every non-stubborn state `(r, a)` contracts its `3`-step harmonic weight by at least
   `c_ns := 1 / 12150000`, bounding `∑ r < L / 6 - 3, harmonicNonStubbornMass L ξ r ≤ 6 / c_ns`.
3. **`swap3Avg_le_const_mul_harmonicSliceMass` & `poly_band_harmonic_slice_decay_closes_bridge1`:**
   Zero-polynomial-loss `O(1)` master bound `swap3Avg L ξ ≤ C_H * harmonicSliceMass L ξ R_*`
   for any `R_* ≤ L / 12`, closing `cellTV`, `w1Dist`, and Post-Meander `K^(-3/2 - η)` under
   `PolyBandHarmonicSliceDecay δ` (`O(L^(-5δ))`).
-/

namespace CollatzAnalytic.HarmonicMeanderSupermartingaleBridge1Core

open scoped BigOperators Classical
open Real
open CollatzAnalytic.LowPassFourierCore CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore CollatzAnalytic.SwapHypercubeCellTransportContraction
open CollatzAnalytic.ThreeBlockSwapFourierCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.SpitzerBallotCore CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore
open CollatzAnalytic.DampedBallotSuffixAndQRepulsionBridge1Core
open CollatzAnalytic.QuarterSplitMeanderAndSublinearBridge1Core
open CollatzAnalytic.PositiveBallotUpperAndShiftedSurvivalBase
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise

/-! ## 1. Doob Harmonic Potential, Cramér Martingale Identity, & Monotonicity -/

/-- Shifted Doob harmonic height potential `V(r, a) = a - 3 * p₀ * r + 2`. -/
noncomputable def harmonicPot (r a : ℕ) : ℝ :=
  (a : ℝ) - 3 * cramerP0 * (r : ℝ) + 2

lemma two_sub_three_cramerP0_gt_one_tenth : (1 / 10 : ℝ) < 2 - 3 * cramerP0 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hl : Real.log ((2 : ℝ) ^ 30) < Real.log ((3 : ℝ) ^ 19) :=
    Real.log_lt_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hl
  have hc : cramerP0 * Real.log 3 = Real.log 2 := by unfold cramerP0; field_simp [hlog3.ne']
  rw [← hc] at hl; push_cast at hl
  have h3p : 3 * cramerP0 * Real.log 3 < (19 / 10 : ℝ) * Real.log 3 := by linarith only [hl]
  have hlt : 3 * cramerP0 < 19 / 10 := (mul_lt_mul_iff_left₀ hlog3).mp (by linarith only [h3p])
  linarith only [hlt]

lemma harmonicPot_valid_bounds {r a w : ℕ} (hval : (r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a) :
    0 ≤ (a : ℝ) - 3 * cramerP0 * (r : ℝ) ∧
    (1 / 10 : ℝ) < harmonicPot (r + 1) (a + w) ∧
    0 < harmonicPot r a := by
  have hdiff : 0 ≤ (a : ℝ) - 3 * cramerP0 * (r : ℝ) := by
    rcases hval with ⟨rfl, rfl⟩ | hpow
    · simp
    · have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hc : cramerP0 * Real.log 3 = Real.log 2 := by unfold cramerP0; field_simp [hlog3.ne']
      have hl := Real.log_lt_log (by positivity) (by exact_mod_cast hpow : (2 : ℝ) ^ (3 * r) < (3 : ℝ) ^ a)
      rw [Real.log_pow, Real.log_pow] at hl; push_cast at hl
      have h1 : (3 * cramerP0 * (r : ℝ)) * Real.log 3 < (a : ℝ) * Real.log 3 := by
        calc (3 * cramerP0 * (r : ℝ)) * Real.log 3 = 3 * (r : ℝ) * (cramerP0 * Real.log 3) := by ring
          _ = 3 * (r : ℝ) * Real.log 2 := by rw [hc]
          _ < (a : ℝ) * Real.log 3 := hl
      have hlt : 3 * cramerP0 * (r : ℝ) < (a : ℝ) := (mul_lt_mul_iff_left₀ hlog3).mp h1
      linarith only [hlt]
  have hgap := two_sub_three_cramerP0_gt_one_tenth
  have hnext : (1 / 10 : ℝ) < harmonicPot (r + 1) (a + w) := by
    unfold harmonicPot; push_cast
    have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    linarith only [hdiff, hgap, hw_nn]
  have hcur : 0 < harmonicPot r a := by unfold harmonicPot; linarith only [hdiff]
  exact ⟨hdiff, hnext, hcur⟩

/-- Exact 3-bit unconstrained Cramér harmonic martingale identity. -/
lemma cramer_cube_harmonic_martingale (r a : ℕ) :
    ∑ t : Bool × Bool × Bool,
      cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) *
        harmonicPot (r + 1) (a + bitWeight3 t.1 t.2.1 t.2.2) = harmonicPot r a := by
  unfold harmonicPot bitWeight3
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  push_cast
  have hq : cramerQ0 = 1 - cramerP0 := by linarith only [cramerP0_add_cramerQ0]
  rw [hq]; ring

private lemma tiltedDPBlock_valid_of_ne_zero {L r a : ℕ} (ξ : ZMod (2 ^ L))
    (hne : tiltedDPBlock L ξ r a ≠ 0) : (r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a := by
  rcases r with _ | r'
  · left; refine ⟨rfl, ?_⟩
    by_contra ha0
    have hz : tiltedDPBlock L ξ 0 a = 0 := by unfold tiltedDPBlock; simp [ha0]
    exact hne hz
  · right; by_contra hnot
    exact hne (tiltedDPBlock_support_ballot (Nat.succ_pos r') ξ hnot)

private lemma tiltedStepMat_upper_bound_on_range {L r a S : ℕ} (ξ : ZMod (2 ^ L)) (hS : a + 3 < S)
    {B : ℝ} (_hB_nn : 0 ≤ B)
    (_hvalid : (r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a)
    (hB_le : ∀ t : Bool × Bool × Bool, B ≤ harmonicPot (r + 1) (a + bitWeight3 t.1 t.2.1 t.2.2))
    {f R : ℕ → ℝ} (_hR_nn : ∀ x, 0 ≤ R x) (_hR_le : ∀ x, R x ≤ 1)
    (hf : ∀ x ∈ Finset.range S, tiltedStepMat L ξ r a x ≠ 0 →
      f x ≤ harmonicPot (r + 1) x - B * (1 - R x)) :
    ∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x * f x ≤
      harmonicPot r a - B * (1 - ∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x * R x) := by
  let wC : Bool × Bool × Bool → ℝ := fun t =>
    cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2)
  let act : Bool × Bool × Bool → ℝ := fun t =>
    if blockValid3 r a t.1 t.2.1 t.2.2 = true then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0
  have hact_le : ∀ t, act t ≤ wC t := fun t => by
    dsimp [act, wC]; split_ifs
    · unfold tiltedBlockWeight
      have hbw1 : blockWeight L ξ r a t.1 t.2.1 t.2.2 ≤ 1 := by
        unfold blockWeight; dsimp only
        by_cases h1 : (if t.1 = true then 1 else 0) + (if t.2.1 = true then 1 else 0) +
            (if t.2.2 = true then 1 else 0) = 1 ∧ 2 ^ (3 * r + 2) < 3 ^ a
        · simp only [h1, and_self, ↓reduceIte]; exact threeStep_norm_stateFactor1_le_one L ξ r a
        · by_cases h2 : (if t.1 = true then 1 else 0) + (if t.2.1 = true then 1 else 0) +
              (if t.2.2 = true then 1 else 0) = 2 ∧ 2 ^ (3 * r + 1) < 3 ^ a
          · simp only [h2, and_self, ↓reduceIte]; exact norm_stateFactor2_le_one L ξ r a
          · simp [h1, h2]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hbw1
        (mul_nonneg (pow_nonneg cramerP0_pos.le (bitWeight3 t.1 t.2.1 t.2.2))
          (pow_nonneg cramerQ0_pos.le (3 - bitWeight3 t.1 t.2.1 t.2.2)))
    · exact mul_nonneg (pow_nonneg cramerP0_pos.le (bitWeight3 t.1 t.2.1 t.2.2))
        (pow_nonneg cramerQ0_pos.le (3 - bitWeight3 t.1 t.2.1 t.2.2))
  have hact_nn : ∀ t, 0 ≤ act t := fun t => by
    dsimp [act]; split_ifs <;> [exact tiltedBlockWeight_nonneg _ _ _ _ _ _ _; exact le_rfl]
  have hsum_wC : ∑ t : Bool × Bool × Bool, wC t = 1 := by
    dsimp [wC, bitWeight3]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    have hq : cramerQ0 = 1 - cramerP0 := by linarith only [cramerP0_add_cramerQ0]
    rw [hq]; ring
  have h1 : ∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x * f x ≤
      ∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x * (harmonicPot (r + 1) x - B * (1 - R x)) :=
    Finset.sum_le_sum fun x hx => by
      by_cases hz : tiltedStepMat L ξ r a x = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_left (hf x hx hz) (tiltedStepMat_nonneg L ξ r a x)
  have hsplit_sum : ∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x * (harmonicPot (r + 1) x - B * (1 - R x)) =
      (∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x * harmonicPot (r + 1) x) -
        B * ((∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x) - ∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x * R x) := by
    calc ∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x * (harmonicPot (r + 1) x - B * (1 - R x))
        = ∑ x ∈ Finset.range S, (tiltedStepMat L ξ r a x * harmonicPot (r + 1) x -
            (B * tiltedStepMat L ξ r a x - B * (tiltedStepMat L ξ r a x * R x))) :=
          Finset.sum_congr rfl fun x _ => by ring
      _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  have hbw_le_range : ∀ t : Bool × Bool × Bool, a + bitWeight3 t.1 t.2.1 t.2.2 ∈ Finset.range S := fun t => by
    have : bitWeight3 t.1 t.2.1 t.2.2 ≤ 3 := by dsimp [bitWeight3]; cases t.1 <;> cases t.2.1 <;> cases t.2.2 <;> decide
    exact Finset.mem_range.mpr (by omega)
  have hM_harm : ∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x * harmonicPot (r + 1) x =
      ∑ t : Bool × Bool × Bool, act t * harmonicPot (r + 1) (a + bitWeight3 t.1 t.2.1 t.2.2) := by
    unfold tiltedStepMat; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (a + bitWeight3 t.1 t.2.1 t.2.2)]
    · dsimp [act]; by_cases hv : blockValid3 r a t.1 t.2.1 t.2.2 = true <;> simp [hv]
    · intro x _ hx; simp [hx.symm]
    · intro hnot; exact absurd (hbw_le_range t) hnot
  have hM_sum : ∑ x ∈ Finset.range S, tiltedStepMat L ξ r a x = ∑ t : Bool × Bool × Bool, act t := by
    unfold tiltedStepMat; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_eq_single (a + bitWeight3 t.1 t.2.1 t.2.2)]
    · dsimp [act]; by_cases hv : blockValid3 r a t.1 t.2.1 t.2.2 = true <;> simp [hv]
    · intro x _ hx; simp [hx.symm]
    · intro hnot; exact absurd (hbw_le_range t) hnot
  have hdiff_harm : ∑ t : Bool × Bool × Bool, act t * harmonicPot (r + 1) (a + bitWeight3 t.1 t.2.1 t.2.2) ≤
      harmonicPot r a - B * (1 - ∑ t : Bool × Bool × Bool, act t) := by
    have hgap : B * ∑ t : Bool × Bool × Bool, (wC t - act t) ≤
        ∑ t : Bool × Bool × Bool, (wC t - act t) * harmonicPot (r + 1) (a + bitWeight3 t.1 t.2.1 t.2.2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun t _ => calc
        B * (wC t - act t) = (wC t - act t) * B := mul_comm _ _
        _ ≤ (wC t - act t) * harmonicPot (r + 1) (a + bitWeight3 t.1 t.2.1 t.2.2) :=
          mul_le_mul_of_nonneg_left (hB_le t) (sub_nonneg.mpr (hact_le t))
    have hsum_sub1 : ∑ t : Bool × Bool × Bool, (wC t - act t) = 1 - ∑ t, act t := by
      rw [Finset.sum_sub_distrib, hsum_wC]
    have hsum_sub2 : ∑ t : Bool × Bool × Bool, (wC t - act t) * harmonicPot (r + 1) (a + bitWeight3 t.1 t.2.1 t.2.2) =
        harmonicPot r a - ∑ t, act t * harmonicPot (r + 1) (a + bitWeight3 t.1 t.2.1 t.2.2) := by
      dsimp [wC]; simp only [sub_mul, Finset.sum_sub_distrib, cramer_cube_harmonic_martingale]
    rw [hsum_sub1] at hgap
    linarith only [hgap, hsum_sub2]
  rw [hM_harm, hM_sum] at hsplit_sum
  linarith only [h1, hsplit_sum, hdiff_harm]

/-- Total Doob harmonic slice potential `harmonicSliceMass L ξ r`. -/
noncomputable def harmonicSliceMass (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) : ℝ :=
  ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * harmonicPot r a

lemma harmonicSliceMass_zero (L : ℕ) (ξ : ZMod (2 ^ L)) : harmonicSliceMass L ξ 0 = 2 := by
  unfold harmonicSliceMass tiltedDPBlock harmonicPot; simp

lemma harmonicSliceMass_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) :
    0 ≤ harmonicSliceMass L ξ r := by
  unfold harmonicSliceMass
  refine Finset.sum_nonneg fun a _ => ?_
  by_cases hz : tiltedDPBlock L ξ r a = 0
  · simp [hz]
  · exact mul_nonneg (tiltedDPBlock_nonneg L ξ r a)
      (harmonicPot_valid_bounds (w := 0) (tiltedDPBlock_valid_of_ne_zero ξ hz)).2.2.le

lemma harmonicSliceMass_succ_le (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) :
    harmonicSliceMass L ξ (r + 1) ≤ harmonicSliceMass L ξ r := by
  unfold harmonicSliceMass
  have hstep : ∀ a' : ℕ, tiltedDPBlock L ξ (r + 1) a' =
      ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * tiltedStepMat L ξ r a a' := fun _ => rfl
  simp_rw [hstep, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha_le : a ≤ 3 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  simp_rw [mul_assoc, ← Finset.mul_sum]
  by_cases hz : tiltedDPBlock L ξ r a = 0
  · simp [hz]
  · refine mul_le_mul_of_nonneg_left ?_ (tiltedDPBlock_nonneg L ξ r a)
    have hval := tiltedDPBlock_valid_of_ne_zero ξ hz
    have hle := tiltedStepMat_upper_bound_on_range (S := 3 * (r + 1) + 1)
      (f := harmonicPot (r + 1)) (R := fun _ => 0) ξ (by omega)
      le_rfl hval (fun t => le_trans (by norm_num)
        (harmonicPot_valid_bounds (w := bitWeight3 t.1 t.2.1 t.2.2) hval).2.1.le)
      (fun _ => le_rfl) (fun _ => zero_le_one) (fun x _ _ => by simp)
    simpa using hle

lemma harmonicSliceMass_antitone {L r₁ r₂ : ℕ} (ξ : ZMod (2 ^ L)) (h : r₁ ≤ r₂) :
    harmonicSliceMass L ξ r₂ ≤ harmonicSliceMass L ξ r₁ := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih => exact (harmonicSliceMass_succ_le L ξ k).trans ih

lemma harmonicSliceMass_le_two (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) :
    harmonicSliceMass L ξ r ≤ 2 :=
  (harmonicSliceMass_antitone ξ (Nat.zero_le r)).trans_eq (harmonicSliceMass_zero L ξ)

/-! ## 2. 3-Step Non-Stubborn Harmonic Contraction & Horizon Summability -/

private lemma tiltedThreeStepMat_valid_step {L r a a' : ℕ} (ξ : ZMod (2 ^ L))
    (hne : tiltedStepMat L ξ r a a' ≠ 0) :
    2 ^ (3 * (r + 1)) < 3 ^ a' ∧ a ≤ a' := by
  unfold tiltedStepMat at hne
  by_contra hnot
  apply hne; refine Finset.sum_eq_zero fun t _ => ?_
  by_cases hc : blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
  · rcases hc with ⟨hv, rfl⟩
    unfold blockValid3 at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    have hpow : 2 ^ (3 * (r + 1)) < 3 ^ (a + bitWeight3 t.1 t.2.1 t.2.2) := by
      unfold bitWeight3; simpa only [Nat.mul_add, Nat.mul_one, Nat.add_assoc] using hv.2
    exact False.elim (hnot ⟨hpow, Nat.le_add_right _ _⟩)
  · simp [hc]

private lemma harmonicPot_add_lower_of_ge {r₀ a₀ r a w : ℕ} (_hr : r₀ ≤ r) (ha : a₀ ≤ a)
    (h12 : 12 ≤ harmonicPot r₀ a₀) (hr3 : r + 1 ≤ r₀ + 3) :
    (1 / 2 : ℝ) * harmonicPot r₀ a₀ ≤ harmonicPot (r + 1) (a + w) := by
  unfold harmonicPot at h12 ⊢
  have hp_lt : cramerP0 < 2 / 3 := cramerP0_bounds.2
  have ha_le : (a₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
  have hr_le : (r + 1 : ℝ) ≤ (r₀ : ℝ) + 3 := by exact_mod_cast hr3
  have hr_diff : (r + 1 : ℝ) - (r₀ : ℝ) ≤ 3 := by linarith only [hr_le]
  have hmul : 3 * cramerP0 * ((r + 1 : ℝ) - (r₀ : ℝ)) ≤ 6 := by nlinarith only [cramerP0_pos, hp_lt, hr_diff]
  push_cast at h12 ⊢
  linarith only [h12, ha_le, hw_nn, hmul]

private lemma tiltedThreeStepMat_harmonic_contraction_aux {L r a : ℕ} (ξ : ZMod (2 ^ L))
    (ha : a ≤ 3 * r) (hval : (r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a) {B : ℝ} (hB_nn : 0 ≤ B)
    (hB0 : ∀ w : ℕ, B ≤ harmonicPot (r + 1) (a + w))
    (hB1 : ∀ a₁ w : ℕ, a ≤ a₁ → 2 ^ (3 * (r + 1)) < 3 ^ a₁ → B ≤ harmonicPot (r + 2) (a₁ + w))
    (hB2 : ∀ a₂ w : ℕ, a ≤ a₂ → 2 ^ (3 * (r + 2)) < 3 ^ a₂ → B ≤ harmonicPot (r + 3) (a₂ + w)) :
    ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃ * harmonicPot (r + 3) a₃ ≤
      harmonicPot r a - B * (1 - ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃) := by
  let S₁ := 3 * (r + 1) + 1; let S₂ := 3 * (r + 2) + 1; let S₃ := 3 * (r + 3) + 1
  let R₂ : ℕ → ℝ := fun a₂ => ∑ a₃ ∈ Finset.range S₃, tiltedStepMat L ξ (r + 2) a₂ a₃
  let R₁ : ℕ → ℝ := fun a₁ => ∑ a₂ ∈ Finset.range S₂, tiltedStepMat L ξ (r + 1) a₁ a₂ * R₂ a₂
  let R₀ : ℝ := ∑ a₁ ∈ Finset.range S₁, tiltedStepMat L ξ r a a₁ * R₁ a₁
  have hR₂_nn : ∀ a₂, 0 ≤ R₂ a₂ := fun a₂ => Finset.sum_nonneg fun _ _ => tiltedStepMat_nonneg _ _ _ _ _
  have hR₂_le : ∀ a₂, R₂ a₂ ≤ 1 := fun a₂ => tiltedStepMat_row_sum_le_one L S₃ ξ (r + 2) a₂
  have hR₁_nn : ∀ a₁, 0 ≤ R₁ a₁ := fun a₁ =>
    Finset.sum_nonneg fun a₂ _ => mul_nonneg (tiltedStepMat_nonneg _ _ _ _ _) (hR₂_nn a₂)
  have hR₁_le : ∀ a₁, R₁ a₁ ≤ 1 := fun a₁ => calc
    R₁ a₁ ≤ ∑ a₂ ∈ Finset.range S₂, tiltedStepMat L ξ (r + 1) a₁ a₂ * 1 :=
      Finset.sum_le_sum fun a₂ _ => mul_le_mul_of_nonneg_left (hR₂_le a₂) (tiltedStepMat_nonneg L ξ (r + 1) a₁ a₂)
    _ = ∑ a₂ ∈ Finset.range S₂, tiltedStepMat L ξ (r + 1) a₁ a₂ := by simp only [mul_one]
    _ ≤ 1 := tiltedStepMat_row_sum_le_one L S₂ ξ (r + 1) a₁
  have hR₀_eq : R₀ = ∑ a₃ ∈ Finset.range S₃, tiltedThreeStepMat L ξ r a a₃ := by
    unfold tiltedThreeStepMat; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
    dsimp [R₂]; simp_rw [mul_assoc, Finset.mul_sum]
  let f₂ : ℕ → ℝ := fun a₂ => ∑ a₃ ∈ Finset.range S₃, tiltedStepMat L ξ (r + 2) a₂ a₃ * harmonicPot (r + 3) a₃
  let f₁ : ℕ → ℝ := fun a₁ => ∑ a₂ ∈ Finset.range S₂, tiltedStepMat L ξ (r + 1) a₁ a₂ * f₂ a₂
  have hsum_eq : ∑ a₃ ∈ Finset.range S₃, tiltedThreeStepMat L ξ r a a₃ * harmonicPot (r + 3) a₃ =
      ∑ a₁ ∈ Finset.range S₁, tiltedStepMat L ξ r a a₁ * f₁ a₁ := by
    unfold tiltedThreeStepMat; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
    dsimp [f₂]; simp_rw [Finset.mul_sum, mul_assoc]
  have hf₂ : ∀ a₂ ∈ Finset.range S₂, a ≤ a₂ → 2 ^ (3 * (r + 2)) < 3 ^ a₂ →
      f₂ a₂ ≤ harmonicPot (r + 2) a₂ - B * (1 - R₂ a₂) := fun a₂ ha₂ ha_a2 hpow2 => by
    simpa [f₂, R₂] using tiltedStepMat_upper_bound_on_range (S := S₃) (f := harmonicPot (r + 3)) (R := fun _ => 1) ξ
      (by have : a₂ ≤ 3 * (r + 2) := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂); dsimp [S₃]; omega)
      hB_nn (Or.inr hpow2) (fun t => hB2 a₂ (bitWeight3 t.1 t.2.1 t.2.2) ha_a2 hpow2)
      (fun _ => zero_le_one) (fun _ => le_rfl) (fun x _ _ => by simp)
  have hf₁ : ∀ a₁ ∈ Finset.range S₁, tiltedStepMat L ξ r a a₁ ≠ 0 →
      f₁ a₁ ≤ harmonicPot (r + 1) a₁ - B * (1 - R₁ a₁) := fun a₁ ha₁ hne1 => by
    obtain ⟨hpow1, ha_a1⟩ := tiltedThreeStepMat_valid_step ξ hne1
    exact tiltedStepMat_upper_bound_on_range (S := S₂) (f := f₂) (R := R₂) ξ
      (by have : a₁ ≤ 3 * (r + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁); dsimp [S₂]; omega)
      hB_nn (Or.inr hpow1) (fun t => hB1 a₁ (bitWeight3 t.1 t.2.1 t.2.2) ha_a1 hpow1)
      hR₂_nn hR₂_le (fun a₂ ha₂ hne2 => by
        obtain ⟨hpow2, ha1_a2⟩ := tiltedThreeStepMat_valid_step ξ hne2
        exact hf₂ a₂ ha₂ (ha_a1.trans ha1_a2) hpow2)
  have hmain := tiltedStepMat_upper_bound_on_range (S := S₁) (f := f₁) (R := R₁) ξ
    (by dsimp [S₁]; omega) hB_nn hval
    (fun t => hB0 (bitWeight3 t.1 t.2.1 t.2.2)) hR₁_nn hR₁_le hf₁
  rw [hsum_eq, ← hR₀_eq]; exact hmain

/-- **3-Step Non-Stubborn Harmonic Contraction (`Track 48A`):**
Every non-stubborn state `(r, a)` (`3 * (r + 2) < L`, `a ≤ 3 * r`, valid ballot start) contracts
its `3`-step harmonic weight strictly below `1 - 1 / 12150000`. -/
theorem non_stubborn_three_step_harmonic_contraction {L r a : ℕ} (ξ : ZMod (2 ^ L))
    (hrL2 : 3 * (r + 2) < L) (ha : a ≤ 3 * r)
    (hval : (r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a) (hnstub : ¬ IsStubbornState L ξ r a) :
    ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃ * harmonicPot (r + 3) a₃ ≤
      (1 - 1 / 12150000) * harmonicPot r a := by
  have hR₀_ub : ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃ ≤ 1 - 1 / 101250 :=
    nonStubborn_three_step_cramer_contraction_universal ξ hrL2 ha hnstub
  have hH_pos : 0 < harmonicPot r a := (harmonicPot_valid_bounds (w := 0) hval).2.2
  by_cases h12 : 12 ≤ harmonicPot r a
  · have hB := tiltedThreeStepMat_harmonic_contraction_aux ξ ha hval (B := (1 / 2 : ℝ) * harmonicPot r a)
      (by linarith)
      (fun w => harmonicPot_add_lower_of_ge le_rfl le_rfl h12 (by omega))
      (fun a₁ w ha1 _ => harmonicPot_add_lower_of_ge (by omega) ha1 h12 (by omega))
      (fun a₂ w ha2 _ => harmonicPot_add_lower_of_ge (by omega) ha2 h12 (by omega))
    have hgap : (1 / 202500 : ℝ) * harmonicPot r a ≤
        (1 / 2 : ℝ) * harmonicPot r a * (1 - ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃) := by
      rw [show (1 / 202500 : ℝ) * harmonicPot r a = (1 / 2 : ℝ) * harmonicPot r a * (1 / 101250) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith only [hR₀_ub]) (by linarith only [hH_pos])
    linarith only [hB, hgap, hH_pos]
  · have h12_lt : harmonicPot r a < 12 := not_le.mp h12
    have hB := tiltedThreeStepMat_harmonic_contraction_aux ξ ha hval (B := (1 / 10 : ℝ))
      (by norm_num)
      (fun w => (harmonicPot_valid_bounds hval).2.1.le)
      (fun a₁ w _ hp => (harmonicPot_valid_bounds (Or.inr hp)).2.1.le)
      (fun a₂ w _ hp => (harmonicPot_valid_bounds (Or.inr hp)).2.1.le)
    have hgap : (1 / 1012500 : ℝ) ≤
        (1 / 10 : ℝ) * (1 - ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃) := by
      linarith only [hR₀_ub]
    linarith only [hB, hgap, h12_lt, hH_pos]

/-- Non-stubborn Doob harmonic slice weight at slice `r`. -/
noncomputable def harmonicNonStubbornMass (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) : ℝ :=
  ∑ a ∈ (Finset.range (3 * r + 1)).filter (fun a => ¬ IsStubbornState L ξ r a),
    tiltedDPBlock L ξ r a * harmonicPot r a

lemma harmonicNonStubbornMass_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ) :
    0 ≤ harmonicNonStubbornMass L ξ r := by
  unfold harmonicNonStubbornMass
  refine Finset.sum_nonneg fun a _ => ?_
  by_cases hz : tiltedDPBlock L ξ r a = 0
  · simp [hz]
  · exact mul_nonneg (tiltedDPBlock_nonneg L ξ r a)
      (harmonicPot_valid_bounds (w := 0) (tiltedDPBlock_valid_of_ne_zero ξ hz)).2.2.le

private lemma tiltedDPBlock_add_three_eq {L r a₃ : ℕ} (ξ : ZMod (2 ^ L)) :
    tiltedDPBlock L ξ (r + 3) a₃ =
      ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * tiltedThreeStepMat L ξ r a a₃ := by
  have h1 : tiltedDPBlock L ξ (r + 3) a₃ =
      ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1),
        (∑ a₁ ∈ Finset.range (3 * (r + 1) + 1),
          (∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * tiltedStepMat L ξ r a a₁) *
            tiltedStepMat L ξ (r + 1) a₁ a₂) *
          tiltedStepMat L ξ (r + 2) a₂ a₃ := rfl
  rw [h1]; simp only [Finset.sum_mul]
  calc ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), ∑ a₁ ∈ Finset.range (3 * (r + 1) + 1),
        ∑ a ∈ Finset.range (3 * r + 1), _
      = ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1), ∑ a ∈ Finset.range (3 * r + 1),
          ∑ a₁ ∈ Finset.range (3 * (r + 1) + 1), _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ Finset.range (3 * r + 1), ∑ a₂ ∈ Finset.range (3 * (r + 2) + 1),
          ∑ a₁ ∈ Finset.range (3 * (r + 1) + 1), _ := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]; unfold tiltedThreeStepMat; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a₂ _ => by ring

private lemma tiltedThreeStepMat_harmonic_le {L r a : ℕ} (ξ : ZMod (2 ^ L))
    (ha : a ≤ 3 * r) (hval : (r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a) :
    ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃ * harmonicPot (r + 3) a₃ ≤
      harmonicPot r a := by
  let S₁ := 3 * (r + 1) + 1; let S₂ := 3 * (r + 2) + 1; let S₃ := 3 * (r + 3) + 1
  have hf₂ : ∀ a₂, a₂ ≤ 3 * (r + 2) → 2 ^ (3 * (r + 2)) < 3 ^ a₂ →
      ∑ a₃ ∈ Finset.range S₃, tiltedStepMat L ξ (r + 2) a₂ a₃ * harmonicPot (r + 3) a₃ ≤ harmonicPot (r + 2) a₂ :=
    fun a₂ ha2 hp => by
      simpa using tiltedStepMat_upper_bound_on_range (S := S₃)
        (f := harmonicPot (r + 3)) (R := fun _ => 0) ξ (by dsimp [S₃]; omega) le_rfl (Or.inr hp)
        (fun t => le_trans (by norm_num)
          (harmonicPot_valid_bounds (w := bitWeight3 t.1 t.2.1 t.2.2) (Or.inr hp)).2.1.le)
        (fun _ => le_rfl) (fun _ => zero_le_one) (fun _ _ _ => by simp)
  have hf₁ : ∀ a₁, a₁ ≤ 3 * (r + 1) → 2 ^ (3 * (r + 1)) < 3 ^ a₁ →
      ∑ a₂ ∈ Finset.range S₂, tiltedStepMat L ξ (r + 1) a₁ a₂ *
        (∑ a₃ ∈ Finset.range S₃, tiltedStepMat L ξ (r + 2) a₂ a₃ * harmonicPot (r + 3) a₃) ≤ harmonicPot (r + 1) a₁ :=
    fun a₁ ha1 hp => by
      have h := tiltedStepMat_upper_bound_on_range (S := S₂)
        (f := fun a₂ => ∑ a₃ ∈ Finset.range S₃, tiltedStepMat L ξ (r + 2) a₂ a₃ * harmonicPot (r + 3) a₃)
        (R := fun _ => 0) ξ (by dsimp [S₂]; omega) le_rfl (Or.inr hp)
        (fun t => le_trans (by norm_num)
          (harmonicPot_valid_bounds (w := bitWeight3 t.1 t.2.1 t.2.2) (Or.inr hp)).2.1.le)
        (fun _ => le_rfl) (fun _ => zero_le_one)
        (fun a₂ ha₂ hne => by
          simpa using hf₂ a₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₂)) (tiltedThreeStepMat_valid_step ξ hne).1)
      simpa using h
  have hsum_eq : ∑ a₃ ∈ Finset.range S₃, tiltedThreeStepMat L ξ r a a₃ * harmonicPot (r + 3) a₃ =
      ∑ a₁ ∈ Finset.range S₁, tiltedStepMat L ξ r a a₁ *
        (∑ a₂ ∈ Finset.range S₂, tiltedStepMat L ξ (r + 1) a₁ a₂ *
          (∑ a₃ ∈ Finset.range S₃, tiltedStepMat L ξ (r + 2) a₂ a₃ * harmonicPot (r + 3) a₃)) := by
    unfold tiltedThreeStepMat; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp_rw [Finset.mul_sum, mul_assoc]
  rw [hsum_eq]
  simpa using tiltedStepMat_upper_bound_on_range (S := S₁)
    (f := fun a₁ => ∑ a₂ ∈ Finset.range S₂, tiltedStepMat L ξ (r + 1) a₁ a₂ *
      (∑ a₃ ∈ Finset.range S₃, tiltedStepMat L ξ (r + 2) a₂ a₃ * harmonicPot (r + 3) a₃))
    (R := fun _ => 0) ξ (by dsimp [S₁]; omega) le_rfl hval
    (fun t => le_trans (by norm_num)
      (harmonicPot_valid_bounds (w := bitWeight3 t.1 t.2.1 t.2.2) hval).2.1.le)
    (fun _ => le_rfl) (fun _ => zero_le_one)
    (fun a₁ ha₁ hne => by
      simpa using hf₁ a₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha₁)) (tiltedThreeStepMat_valid_step ξ hne).1)

lemma harmonicSliceMass_three_step_defect {L r : ℕ} (ξ : ZMod (2 ^ L)) (hrL2 : 3 * (r + 2) < L) :
    (1 / 12150000 : ℝ) * harmonicNonStubbornMass L ξ r ≤
      harmonicSliceMass L ξ r - harmonicSliceMass L ξ (r + 3) := by
  have h3_eq : harmonicSliceMass L ξ (r + 3) =
      ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a *
        ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃ * harmonicPot (r + 3) a₃ := by
    unfold harmonicSliceMass; simp_rw [tiltedDPBlock_add_three_eq, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a₃ _ => by ring
  rw [h3_eq]; unfold harmonicSliceMass harmonicNonStubbornMass
  have hsplit : ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a * harmonicPot r a -
      ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a *
        ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1), tiltedThreeStepMat L ξ r a a₃ * harmonicPot (r + 3) a₃ =
      ∑ a ∈ Finset.range (3 * r + 1), tiltedDPBlock L ξ r a *
        (harmonicPot r a - ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1),
          tiltedThreeStepMat L ξ r a a₃ * harmonicPot (r + 3) a₃) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
  rw [hsplit, Finset.mul_sum]
  have hpt : ∀ a ∈ Finset.range (3 * r + 1),
      (if ¬ IsStubbornState L ξ r a then (1 / 12150000 : ℝ) * (tiltedDPBlock L ξ r a * harmonicPot r a) else 0) ≤
        tiltedDPBlock L ξ r a *
          (harmonicPot r a - ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1),
            tiltedThreeStepMat L ξ r a a₃ * harmonicPot (r + 3) a₃) := fun a ha => by
    by_cases hz : tiltedDPBlock L ξ r a = 0
    · simp [hz]
    · have hval := tiltedDPBlock_valid_of_ne_zero ξ hz
      have hha : a ≤ 3 * r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases hnst : ¬ IsStubbornState L ξ r a
      · simp only [hnst]
        have hc := non_stubborn_three_step_harmonic_contraction ξ hrL2 hha hval hnst
        have hdiff : (1 / 12150000 : ℝ) * harmonicPot r a ≤
            harmonicPot r a - ∑ a₃ ∈ Finset.range (3 * (r + 3) + 1),
              tiltedThreeStepMat L ξ r a a₃ * harmonicPot (r + 3) a₃ := by linarith only [hc]
        calc (1 / 12150000 : ℝ) * (tiltedDPBlock L ξ r a * harmonicPot r a)
            = tiltedDPBlock L ξ r a * ((1 / 12150000 : ℝ) * harmonicPot r a) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hdiff (tiltedDPBlock_nonneg L ξ r a)
      · simp only [hnst]
        have h0 := tiltedThreeStepMat_harmonic_le ξ hha hval
        exact mul_nonneg (tiltedDPBlock_nonneg L ξ r a) (by linarith only [h0])
  calc ∑ a ∈ (Finset.range (3 * r + 1)).filter (fun a => ¬ IsStubbornState L ξ r a),
          (1 / 12150000 : ℝ) * (tiltedDPBlock L ξ r a * harmonicPot r a)
      = ∑ a ∈ Finset.range (3 * r + 1),
          if ¬ IsStubbornState L ξ r a then (1 / 12150000 : ℝ) * (tiltedDPBlock L ξ r a * harmonicPot r a) else 0 := by
          rw [Finset.sum_filter]
    _ ≤ _ := Finset.sum_le_sum hpt

private lemma mod3_stride_tele (f : ℕ → ℝ) (hf_nn : ∀ r, 0 ≤ f r) (hf_ant : ∀ r, f (r + 1) ≤ f r)
    (N : ℕ) :
    ∑ r ∈ Finset.range N, (f r - f (r + 3)) ≤ 3 * f 0 := by
  have h_id : ∀ M : ℕ, ∑ r ∈ Finset.range M, (f r - f (r + 3)) + (f M + f (M + 1) + f (M + 2)) =
      f 0 + f 1 + f 2 := by
    intro M; induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ]; linarith [ih]
  have hN := h_id N
  have h1 : f 1 ≤ f 0 := hf_ant 0
  have h2 : f 2 ≤ f 0 := (hf_ant 1).trans h1
  linarith [hf_nn N, hf_nn (N + 1), hf_nn (N + 2), hN, h1, h2]

/-- **Universal Non-Stubborn Horizon Harmonic Bound (`Track 48A`):**
Across the entire first half `r < L / 6 - 3`, the total non-stubborn Doob harmonic slice
weight is `O(1)` (`≤ 6 * 12150000`), independent of `L` and `ξ`. -/
theorem horizon_harmonicNonStubbornMass_sum_le {L : ℕ} (ξ : ZMod (2 ^ L)) :
    ∑ r ∈ Finset.range (L / 6 - 3), harmonicNonStubbornMass L ξ r ≤ 6 * 12150000 := by
  have h1 : ∑ r ∈ Finset.range (L / 6 - 3), harmonicNonStubbornMass L ξ r ≤
      ∑ r ∈ Finset.range (L / 6 - 3),
        12150000 * (harmonicSliceMass L ξ r - harmonicSliceMass L ξ (r + 3)) := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr_lt : r < L / 6 - 3 := Finset.mem_range.mp hr
    have hrL2 : 3 * (r + 2) < L := by omega
    have hd := harmonicSliceMass_three_step_defect ξ hrL2
    linarith only [hd]
  rw [← Finset.mul_sum] at h1
  have htele := mod3_stride_tele (harmonicSliceMass L ξ) (harmonicSliceMass_nonneg L ξ)
    (harmonicSliceMass_succ_le L ξ) (L / 6 - 3)
  rw [harmonicSliceMass_zero] at htele
  linarith only [h1, htele]

/-! ## 3. Zero-Loss `O(1)` Bridge 1 Reduction via Shifted Ballot Harmonic Survival -/

/-- **Slice-Mass to Earlier Harmonic Potential (`Track 48A`):**
For every `L ≥ 64`, `ξ : ZMod (2 ^ L)`, and checkpoint slice `R_star ≤ L / 12`,
`tiltedSliceMass L ξ (L / 6) ≤ (49152 / Real.sqrt L) * harmonicSliceMass L ξ R_star`. -/
theorem tiltedSliceMass_le_harmonic_div_sqrt {L R_star : ℕ} (hL : 64 ≤ L) (hR : R_star ≤ L / 12)
    (ξ : ZMod (2 ^ L)) :
    tiltedSliceMass L ξ (L / 6) ≤ (49152 / Real.sqrt (L : ℝ)) * harmonicSliceMass L ξ R_star := by
  let N : ℕ := L / 6 - R_star
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hRN : R_star + N = L / 6 := by dsimp [N]; omega
  have h3N_pos : (0 : ℝ) < ((3 * N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 3 * N)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLN : L ≤ 9 * (3 * N) := by dsimp [N]; omega
  have hsqrt_le : Real.sqrt (L : ℝ) ≤ 3 * Real.sqrt ((3 * N : ℕ) : ℝ) := by
    have h9 : Real.sqrt (L : ℝ) ≤ Real.sqrt ((9 : ℝ) * ((3 * N : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hLN)
    rw [Real.sqrt_mul (by norm_num), show Real.sqrt 9 = 3 by norm_num] at h9
    exact h9
  have hsqrtN_pos : 0 < Real.sqrt ((3 * N : ℕ) : ℝ) := Real.sqrt_pos.mpr h3N_pos
  have hsqrtL_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  have hrow_step : ∀ a₀ ∈ Finset.range (3 * R_star + 1), tiltedDPBlock L ξ R_star a₀ ≠ 0 →
      ∑ a' ∈ Finset.range (3 * (R_star + N) + 1), tiltedNSliceMat L ξ R_star N a₀ a' ≤
        (49152 / Real.sqrt (L : ℝ)) * harmonicPot R_star a₀ := fun a₀ _ hne => by
    have h1 : ∑ a' ∈ Finset.range (3 * (R_star + N) + 1), tiltedNSliceMat L ξ R_star N a₀ a' ≤
        ∑ a' ∈ Finset.range (3 * (R_star + N) + 1), ballotColDP (3 * R_star) a₀ (3 * N) a' :=
      Finset.sum_le_sum fun a' _ => tiltedNSliceMat_le_ballotColDP L ξ R_star a₀ N a'
    have h2 : ∑ a' ∈ Finset.range (3 * (R_star + N) + 1), ballotColDP (3 * R_star) a₀ (3 * N) a' ≤
        shiftedBallotMass (3 * R_star) a₀ (3 * N) :=
      ballotColDP_row_sum_le_shifted (3 * R_star) a₀ (3 * N) (3 * (R_star + N) + 1)
    have h3 := shifted_ballot_harmonic_survival_le (3 * R_star) a₀ (3 * N) (by omega)
    have hval := tiltedDPBlock_valid_of_ne_zero ξ hne
    have hdiff_nn : 0 ≤ (a₀ : ℝ) - 3 * cramerP0 * (R_star : ℝ) := (harmonicPot_valid_bounds (w := 0) hval).1
    have hmax_eq : max 0 ((a₀ : ℝ) - cramerP0 * ((3 * R_star : ℕ) : ℝ)) + 2 = harmonicPot R_star a₀ := by
      have heq : (a₀ : ℝ) - cramerP0 * ((3 * R_star : ℕ) : ℝ) = (a₀ : ℝ) - 3 * cramerP0 * (R_star : ℝ) := by
        push_cast; ring
      rw [heq, max_eq_right hdiff_nn]; rfl
    rw [hmax_eq] at h3
    have hH_nn : 0 ≤ harmonicPot R_star a₀ := (harmonicPot_valid_bounds (w := 0) hval).2.2.le
    have hdiv_le : 16384 * harmonicPot R_star a₀ / Real.sqrt ((3 * N : ℕ) : ℝ) ≤
        (49152 / Real.sqrt (L : ℝ)) * harmonicPot R_star a₀ := by
      have h49 : 16384 / Real.sqrt ((3 * N : ℕ) : ℝ) ≤ 49152 / Real.sqrt (L : ℝ) := by
        rw [div_le_div_iff₀ hsqrtN_pos hsqrtL_pos]
        calc 16384 * Real.sqrt (L : ℝ) ≤ 16384 * (3 * Real.sqrt ((3 * N : ℕ) : ℝ)) := by linarith only [hsqrt_le]
          _ = 49152 * Real.sqrt ((3 * N : ℕ) : ℝ) := by ring
      calc 16384 * harmonicPot R_star a₀ / Real.sqrt ((3 * N : ℕ) : ℝ)
          = (16384 / Real.sqrt ((3 * N : ℕ) : ℝ)) * harmonicPot R_star a₀ := by ring
        _ ≤ (49152 / Real.sqrt (L : ℝ)) * harmonicPot R_star a₀ :=
          mul_le_mul_of_nonneg_right h49 hH_nn
    exact h1.trans (h2.trans (h3.trans hdiv_le))
  have hts_eq : tiltedSliceMass L ξ (L / 6) =
      ∑ a₀ ∈ Finset.range (3 * R_star + 1), tiltedDPBlock L ξ R_star a₀ *
        ∑ a' ∈ Finset.range (3 * (R_star + N) + 1), tiltedNSliceMat L ξ R_star N a₀ a' := by
    unfold tiltedSliceMass; rw [← hRN]
    simp_rw [tiltedDPBlock_add_nslice L ξ R_star N]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₀ _ => (Finset.mul_sum _ _ _).symm
  rw [hts_eq]; unfold harmonicSliceMass; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a₀ ha₀ => ?_
  by_cases hne : tiltedDPBlock L ξ R_star a₀ = 0
  · simp [hne]
  · calc tiltedDPBlock L ξ R_star a₀ *
          ∑ a' ∈ Finset.range (3 * (R_star + N) + 1), tiltedNSliceMat L ξ R_star N a₀ a'
        ≤ tiltedDPBlock L ξ R_star a₀ * ((49152 / Real.sqrt (L : ℝ)) * harmonicPot R_star a₀) :=
          mul_le_mul_of_nonneg_left (hrow_step a₀ ha₀ hne) (tiltedDPBlock_nonneg L ξ R_star a₀)
      _ = (49152 / Real.sqrt (L : ℝ)) * (tiltedDPBlock L ξ R_star a₀ * harmonicPot R_star a₀) := by ring

/-- **Zero-Loss `O(1)` Harmonic Bridge 1 Master Reduction (`Track 48A`):**
The `√L` Raney loss cancels completely against `1 / √(3 * (L / 6 - R_star))`: for every
`L ≥ 64`, `R_star ≤ L / 12`, and `ξ`, `swap3Avg L ξ ≤ C_H * harmonicSliceMass L ξ R_star`. -/
theorem swap3Avg_le_const_mul_harmonicSliceMass :
    ∃ C_H : ℝ, 0 < C_H ∧ ∀ {L R_star : ℕ}, 64 ≤ L → R_star ≤ L / 12 → ∀ ξ : ZMod (2 ^ L),
      swap3Avg L ξ ≤ C_H * harmonicSliceMass L ξ R_star := by
  obtain ⟨C_sub, hCsub_pos, hsub⟩ := swap3Avg_le_sqrt_mul_tiltedSliceMass
  refine ⟨49152 * C_sub, by linarith only [hCsub_pos], fun {L R_star} hL hR ξ => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  have h1 := hsub hL ξ
  have h2 := tiltedSliceMass_le_harmonic_div_sqrt hL hR ξ
  have h3 : C_sub * Real.sqrt (L : ℝ) * tiltedSliceMass L ξ (L / 6) ≤
      C_sub * Real.sqrt (L : ℝ) * ((49152 / Real.sqrt (L : ℝ)) * harmonicSliceMass L ξ R_star) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg hCsub_pos.le hsqrt_pos.le)
  have h4 : C_sub * Real.sqrt (L : ℝ) * ((49152 / Real.sqrt (L : ℝ)) * harmonicSliceMass L ξ R_star) =
      (49152 * C_sub) * harmonicSliceMass L ξ R_star := by
    field_simp [hsqrt_pos.ne']
  exact h1.trans (h3.trans_eq h4)

/-- Weakened sublinear harmonic-potential slice decay hypothesis (`O(L^(-5δ))` at some
early checkpoint `R_star ≤ L / 12`, removing the `O(L^(-1/2))` ballot survival penalty). -/
def PolyBandHarmonicSliceDecay (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → (circDist L ξ : ℝ) < (L : ℝ) ^ (4 * δ) →
      ∃ R_star : ℕ, R_star ≤ L / 12 ∧ harmonicSliceMass L ξ R_star ≤ C / (L : ℝ) ^ (5 * δ)

/-- **Harmonic Decay Implies Sublinear Slice-Mass Decay (`Track 48A`):**
Every `O(L^(-5δ))` decay of `harmonicSliceMass` at an early checkpoint `R_star ≤ L / 12`
upgrades automatically to `PolyBandSublinearSliceMassDecay δ` (`O(L^(-1/2 - 5δ))`). -/
theorem poly_band_harmonic_slice_decay_implies_sublinear {δ : ℝ} (_hδ_pos : 0 < δ)
    (hdec : PolyBandHarmonicSliceDecay δ) :
    PolyBandSublinearSliceMassDecay δ := by
  rcases hdec with ⟨C, hC_pos, L₀, hL₀, hbd⟩
  refine ⟨49152 * C, by linarith only [hC_pos], L₀, hL₀, fun L hL ξ hξ hdist => ?_⟩
  have hL64 : 64 ≤ L := le_trans hL₀ hL
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsqrt_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
  obtain ⟨R_star, hR, hharm⟩ := hbd L hL ξ hξ hdist
  have hts := tiltedSliceMass_le_harmonic_div_sqrt hL64 hR ξ
  have hmul : (49152 / Real.sqrt (L : ℝ)) * harmonicSliceMass L ξ R_star ≤
      (49152 / Real.sqrt (L : ℝ)) * (C / (L : ℝ) ^ (5 * δ)) :=
    mul_le_mul_of_nonneg_left hharm (by positivity)
  have hrpow_eq : Real.sqrt (L : ℝ) * (L : ℝ) ^ (5 * δ) = (L : ℝ) ^ ((1 / 2 : ℝ) + 5 * δ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hL_pos]
  have heq : (49152 / Real.sqrt (L : ℝ)) * (C / (L : ℝ) ^ (5 * δ)) =
      (49152 * C) / (L : ℝ) ^ ((1 / 2 : ℝ) + 5 * δ) := by
    rw [← hrpow_eq]; ring
  exact hts.trans (hmul.trans_eq heq)

/-- **Harmonic Bridge 1 Threshold Collapse (`Track 48A`):**
Under the strictly weaker `PolyBandHarmonicSliceDecay δ` (`0 < δ ≤ 1 / 2`), all three
Bridge 1 outputs close: polynomial-band `swap3Avg = O(L^(-5δ))`, polynomial `cellTV`
and `w1Dist = O(L^(-δ))`, and Post-Meander `K^(-3/2 - η)` shell sparsity. -/
theorem poly_band_harmonic_slice_decay_closes_bridge1 {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hdec : PolyBandHarmonicSliceDecay δ) :
    (∃ C_avg : ℝ, 0 < C_avg ∧ ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → (circDist L ξ : ℝ) < (L : ℝ) ^ (4 * δ) →
        swap3Avg L ξ ≤ C_avg * (L : ℝ) ^ (-(5 * δ))) ∧
    (∃ C_tv : ℝ, 0 < C_tv ∧ ∀ L : ℕ, 2 ≤ L →
      cellTV (a_poly_eps δ L) L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-δ) ∧
      w1Dist L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-δ)) ∧
    (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      let M : ℕ := Nat.floor ((δ / 4) * Real.logb 2 (K : ℝ))
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotLiftIndH 1 1 (K + M) x ≤
        (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) * (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) :=
  poly_band_sublinear_slice_mass_closes_bridge1 hδ_pos hδ_half
    (poly_band_harmonic_slice_decay_implies_sublinear hδ_pos hdec)

end CollatzAnalytic.HarmonicMeanderSupermartingaleBridge1Core

-- APAF Bioinformatics | HarmonicMeanderSupermartingaleBridge1Core.lean | Approved | 2026-12-13

