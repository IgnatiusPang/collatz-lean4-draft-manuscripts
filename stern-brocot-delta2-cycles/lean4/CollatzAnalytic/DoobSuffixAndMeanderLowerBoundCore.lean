/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SpitzerBallotLowerBoundCore
import CollatzAnalytic.Swap3MeanderTransferOperatorCore
import CollatzAnalytic.MultiStepMeanderConeContractionCore

/-!
# Doob Suffix Conditioning & Cramér-Tilted `dpBlock` Contraction (`≤ 749 / 750`)

Builds on `SpitzerBallotLowerBoundCore`, `Swap3MeanderTransferOperatorCore`, and
`MultiStepMeanderConeContractionCore` to prove:

1. **`doobSuffixCount` & `doobSuffixCount_mono`:** Monotonicity of exact strict-ballot suffix
   counts in the current odd-step prefix sum `a`.
2. **`tiltedStepMat_row_sum_le_one`:** Universal Cramér-tilted single-step row non-expansion
   (`≤ 1`) across every state `(r, a)`, including boundary-strip and `Stubborn` states.
3. **`tiltedStepMat_cushioned_le_749_div_750`:** Strict `749 / 750` Cramér-tilted contraction on
   all cushioned states outside `3 ∣ srem ∧ 20 * |srem| ≤ 2 ^ (L - 3 * r)`.
4. **`swap3TransferDP_le_two_pow_binEntropy_mul_tilted`:** Exact pointwise ballot tilt inequality
   `swap3TransferDP L ξ ≤ 2 ^ (H₂(p₀) * L) * tiltedTransferDP L ξ`.
-/

namespace CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore

/-! ## 1. Exact Doob Suffix Count Monotonicity -/

/-- Exact backward Doob suffix count: number of suffix paths from `(t, a)` to length `L`
remaining inside the strict ballot region `2^s < 3^(a_s)` for all `t + 1 ≤ s ≤ L`. -/
def doobSuffixCount (L : ℕ) : ℕ → ℕ → ℕ
  | t, a =>
    if _ht : L ≤ t then if 1 ≤ L then if 2 ^ L < 3 ^ a then 1 else 0 else 1
    else doobSuffixCount L (t + 1) a + doobSuffixCount L (t + 1) (a + 1)
termination_by t _ => L - t

private lemma doobSuffixCount_lt {L t a : ℕ} (ht : t < L) :
    doobSuffixCount L t a = doobSuffixCount L (t + 1) a + doobSuffixCount L (t + 1) (a + 1) := by
  have hn : ¬ (L ≤ t) := by omega
  conv_lhs => rw [doobSuffixCount]
  simp only [hn, ↓reduceDIte]

private lemma doobSuffixCount_mono_aux (L : ℕ) :
    ∀ rem t a₁ a₂ : ℕ, L - t = rem → a₁ ≤ a₂ →
      doobSuffixCount L t a₁ ≤ doobSuffixCount L t a₂
  | 0, t, a₁, a₂, hrem, ha => by
      have ht : L ≤ t := by omega
      unfold doobSuffixCount
      simp only [ht, ↓reduceDIte]
      split_ifs with hL h1 h2
      · exact le_rfl
      · exfalso
        have hp : 3 ^ a₁ ≤ 3 ^ a₂ := Nat.pow_le_pow_right (by decide) ha
        omega
      · norm_num
      · exact le_rfl
      · exact le_rfl
  | rem + 1, t, a₁, a₂, hrem, ha => by
      have ht_lt : t < L := by omega
      have hrem1 : L - (t + 1) = rem := by omega
      rw [doobSuffixCount_lt ht_lt, doobSuffixCount_lt ht_lt]
      exact add_le_add
        (doobSuffixCount_mono_aux L rem (t + 1) a₁ a₂ hrem1 ha)
        (doobSuffixCount_mono_aux L rem (t + 1) (a₁ + 1) (a₂ + 1) hrem1 (Nat.add_le_add_right ha 1))

lemma doobSuffixCount_mono {L t a₁ a₂ : ℕ} (ha : a₁ ≤ a₂) :
    doobSuffixCount L t a₁ ≤ doobSuffixCount L t a₂ :=
  doobSuffixCount_mono_aux L (L - t) t a₁ a₂ rfl ha

/-! ## 2. Cramér-Tilted 1D Transfer Operator (`749 / 750` Contraction) -/

/-- Hamming weight of a `3`-bit block `(b₀, b₁, b₂)`. -/
def bitWeight3 (b₀ b₁ b₂ : Bool) : ℕ :=
  (if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0)

/-- Cramér-tilted `3`-bit block character norm weight. -/
noncomputable def tiltedBlockWeight (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ)
    (b₀ b₁ b₂ : Bool) : ℝ :=
  cramerP0 ^ (bitWeight3 b₀ b₁ b₂) * cramerQ0 ^ (3 - bitWeight3 b₀ b₁ b₂) *
    blockWeight L ξ r a b₀ b₁ b₂

/-- Cramér-tilted `3`-bit block transfer matrix `T̃_r(a, a')`. -/
noncomputable def tiltedStepMat (L : ℕ) (ξ : ZMod (2 ^ L)) (r a a' : ℕ) : ℝ :=
  ∑ t : Bool × Bool × Bool,
    if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
    then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0

/-- Cramér-tilted `1`-bit tail transition matrix. -/
noncomputable def tiltedTailMat (t a a' : ℕ) : ℝ :=
  ∑ b : Bool, if 2 ^ (t + 1) < 3 ^ (a + if b then 1 else 0) ∧ a + (if b then 1 else 0) = a'
    then cramerP0 ^ (if b then 1 else 0) * cramerQ0 ^ (1 - if b then 1 else 0) else 0

/-- Forward Cramér-tilted DP vector after `k` `3`-bit blocks. -/
noncomputable def tiltedDPBlock (L : ℕ) (ξ : ZMod (2 ^ L)) : ℕ → ℕ → ℝ
  | 0, a => if a = 0 then 1 else 0
  | k + 1, a' => ∑ a ∈ Finset.range (3 * k + 1), tiltedDPBlock L ξ k a * tiltedStepMat L ξ k a a'

/-- Records the step recursion of `tiltedDPBlock`. -/
lemma tiltedDPBlock_succ_eq (L : ℕ) (ξ : ZMod (2 ^ L)) (k a' : ℕ) :
    tiltedDPBlock L ξ (k + 1) a' =
      ∑ a ∈ Finset.range (3 * k + 1), tiltedDPBlock L ξ k a * tiltedStepMat L ξ k a a' := rfl

/-- Forward Cramér-tilted tail DP vector for remainder steps. -/
noncomputable def tiltedDPTail (L : ℕ) (ξ : ZMod (2 ^ L)) : ℕ → ℕ → ℝ
  | 0, a => tiltedDPBlock L ξ (L / 3) a
  | m + 1, a' => ∑ a ∈ Finset.range (3 * (L / 3) + m + 1),
      tiltedDPTail L ξ m a * tiltedTailMat (3 * (L / 3) + m) a a'

/-- Total Cramér-tilted DP mass `tiltedTransferDP L ξ`. -/
noncomputable def tiltedTransferDP (L : ℕ) (ξ : ZMod (2 ^ L)) : ℝ :=
  ∑ a ∈ Finset.range (L + 1), tiltedDPTail L ξ (L - 3 * (L / 3)) a

lemma tiltedBlockWeight_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) (b₀ b₁ b₂ : Bool) :
    0 ≤ tiltedBlockWeight L ξ r a b₀ b₁ b₂ := by
  unfold tiltedBlockWeight blockWeight
  exact mul_nonneg
    (mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _))
    (by split_ifs <;> positivity)

lemma tiltedStepMat_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) (r a a' : ℕ) :
    0 ≤ tiltedStepMat L ξ r a a' :=
  Finset.sum_nonneg fun t _ => by
    by_cases h : blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
    · simp only [h, and_self, ↓reduceIte]; exact tiltedBlockWeight_nonneg _ _ _ _ _ _ _
    · simp [h]

lemma tiltedDPBlock_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) : ∀ k a : ℕ, 0 ≤ tiltedDPBlock L ξ k a
  | 0, a => by unfold tiltedDPBlock; split_ifs <;> norm_num
  | k + 1, a' => Finset.sum_nonneg fun a _ =>
      mul_nonneg (tiltedDPBlock_nonneg L ξ k a) (tiltedStepMat_nonneg L ξ k a a')

lemma tiltedTailMat_nonneg (t a a' : ℕ) : 0 ≤ tiltedTailMat t a a' :=
  Finset.sum_nonneg fun b _ => by
    cases b
    · by_cases h : 2 ^ (t + 1) < 3 ^ a ∧ a = a'
      · rcases h with ⟨h1, rfl⟩; simp [h1, cramerQ0_pos.le]
      · simp [h]
    · by_cases h : 2 ^ (t + 1) < 3 ^ (a + 1) ∧ a + 1 = a'
      · rcases h with ⟨h1, rfl⟩; simp [h1, cramerP0_pos.le]
      · simp [h]

lemma tiltedDPTail_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) : ∀ m _a' : ℕ, 0 ≤ tiltedDPTail L ξ m _a'
  | 0, a => tiltedDPBlock_nonneg L ξ (L / 3) a
  | m + 1, _ => Finset.sum_nonneg fun a _ =>
      mul_nonneg (tiltedDPTail_nonneg L ξ m a) (tiltedTailMat_nonneg _ _ _)

private lemma sum_tiltedStepMat_le_sum_cube (L S : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) :
    ∑ a' ∈ Finset.range S, tiltedStepMat L ξ r a a' ≤
      ∑ t : Bool × Bool × Bool, tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 := by
  unfold tiltedStepMat
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  have hw := tiltedBlockWeight_nonneg L ξ r a t.1 t.2.1 t.2.2
  by_cases hm : a + bitWeight3 t.1 t.2.1 t.2.2 ∈ Finset.range S
  · have hsplit : ∀ a' ∈ Finset.range S,
        (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
          then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) ≤
        if a + bitWeight3 t.1 t.2.1 t.2.2 = a' then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0 := by
      intro a' _
      by_cases h2 : a + bitWeight3 t.1 t.2.1 t.2.2 = a'
      · by_cases h1 : blockValid3 r a t.1 t.2.1 t.2.2 = true
        · simp [h1, h2]
        · simp [h1, h2, hw]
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

private lemma sum_cube_cramer_weights_eq_one :
    ∑ t : Bool × Bool × Bool,
      cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bitWeight3]
  norm_num
  have hpq := cramerP0_add_cramerQ0
  linear_combination (cramerP0 ^ 2 + 2 * cramerP0 * cramerQ0 + cramerQ0 ^ 2 + cramerP0 + cramerQ0 + 1) * hpq

/-- Universal Cramér-tilted single-step row non-expansion (`≤ 1` everywhere, even in the
boundary strip and at `Stubborn` states). -/
theorem tiltedStepMat_row_sum_le_one (L S : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) :
    ∑ a' ∈ Finset.range S, tiltedStepMat L ξ r a a' ≤ 1 := by
  refine le_trans (sum_tiltedStepMat_le_sum_cube L S ξ r a) ?_
  calc ∑ t : Bool × Bool × Bool, tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2
      ≤ ∑ t : Bool × Bool × Bool,
          cramerP0 ^ bitWeight3 t.1 t.2.1 t.2.2 * cramerQ0 ^ (3 - bitWeight3 t.1 t.2.1 t.2.2) * 1 := by
        refine Finset.sum_le_sum fun t _ => ?_
        unfold tiltedBlockWeight
        exact mul_le_mul_of_nonneg_left (blockWeight_le_one L ξ r a t.1 t.2.1 t.2.2)
          (mul_nonneg (pow_nonneg cramerP0_pos.le _) (pow_nonneg cramerQ0_pos.le _))
    _ = 1 := by simp only [mul_one, sum_cube_cramer_weights_eq_one]

/-- Strict Cramér-tilted single-step bulk contraction `≤ 749 / 750` on cushioned states whenever
either `3 ∤ srem` or `20 * |srem| > 2^(L - 3 * r)`. -/
theorem tiltedStepMat_cushioned_le_749_div_750 {L r a S : ℕ} (hrL : 3 * r < L)
    (hcush : IsMeanderCushionedInterior r a) (ξ : ZMod (2 ^ L))
    (hgood : ¬ ((3 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a)) ∨
      (2 : ℤ) ^ (L - 3 * r) < 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)|) :
    ∑ a' ∈ Finset.range S, tiltedStepMat L ξ r a a' ≤ (749 / 750 : ℝ) := by
  unfold IsMeanderCushionedInterior at hcush
  have htrig : (2 + 3 * ‖stateFactor1C L ξ r a‖ + 3 * ‖stateFactor2C L ξ r a‖) / 8 ≤ (399 / 400 : ℝ) := by
    rcases hgood with hndvd | hlarge
    · exact le_trans (dual_valuation_trig_row_le_43_div_50 hrL ξ hndvd) (by norm_num)
    · exact large_srem_trig_row_le_399_div_400 hrL ξ hlarge
  have hsum_f : ‖stateFactor1C L ξ r a‖ + ‖stateFactor2C L ξ r a‖ ≤ 2 - 1 / 150 := by linarith
  have hf1_le : ‖stateFactor1C L ξ r a‖ ≤ 1 := threeStep_norm_stateFactor1_le_one L ξ r a
  have hf2_le : ‖stateFactor2C L ξ r a‖ ≤ 1 := norm_stateFactor2_le_one L ξ r a
  have hc1 : 2 ^ (3 * r + 1) < 3 ^ a :=
    lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) hcush
  have hcube_eq : ∑ t : Bool × Bool × Bool, tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 =
      cramerQ0 ^ 3 + 3 * cramerP0 * cramerQ0 ^ 2 * ‖stateFactor1C L ξ r a‖ +
        3 * cramerP0 ^ 2 * cramerQ0 * ‖stateFactor2C L ξ r a‖ + cramerP0 ^ 3 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, tiltedBlockWeight, blockWeight, bitWeight3]
    simp only [hcush, hc1]
    norm_num
    ring
  have hcube_id : cramerQ0 ^ 3 + 3 * cramerP0 * cramerQ0 ^ 2 + 3 * cramerP0 ^ 2 * cramerQ0 + cramerP0 ^ 3 = 1 := by
    linear_combination (cramerP0 ^ 2 + 2 * cramerP0 * cramerQ0 + cramerQ0 ^ 2 + cramerP0 + cramerQ0 + 1) * cramerP0_add_cramerQ0
  have hd1 : (1 / 5 : ℝ) * (1 - ‖stateFactor1C L ξ r a‖) ≤
      3 * cramerP0 * cramerQ0 ^ 2 * (1 - ‖stateFactor1C L ξ r a‖) :=
    mul_le_mul_of_nonneg_right one_fifth_le_three_p0_q0sq (by linarith)
  have hd2 : (1 / 5 : ℝ) * (1 - ‖stateFactor2C L ξ r a‖) ≤
      3 * cramerP0 ^ 2 * cramerQ0 * (1 - ‖stateFactor2C L ξ r a‖) :=
    mul_le_mul_of_nonneg_right one_fifth_le_three_p0sq_q0 (by linarith)
  refine le_trans (sum_tiltedStepMat_le_sum_cube L S ξ r a) ?_
  rw [hcube_eq]
  linarith

lemma tiltedTailMat_row_sum_le_one (t a S : ℕ) :
    ∑ a' ∈ Finset.range S, tiltedTailMat t a a' ≤ 1 := by
  unfold tiltedTailMat
  rw [Finset.sum_comm]
  have hterm0 : ∑ a' ∈ Finset.range S,
      (if 2 ^ (t + 1) < 3 ^ (a + if false = true then 1 else 0) ∧
          a + (if false = true then 1 else 0) = a'
        then cramerP0 ^ (if false = true then 1 else 0) * cramerQ0 ^ (1 - if false = true then 1 else 0)
        else 0) ≤ cramerQ0 := by
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, pow_zero, one_mul, Nat.sub_zero, pow_one]
    by_cases hm : a ∈ Finset.range S
    · calc ∑ a' ∈ Finset.range S, (if 2 ^ (t + 1) < 3 ^ a ∧ a = a' then cramerQ0 else 0)
          ≤ ∑ a' ∈ Finset.range S, (if a = a' then cramerQ0 else 0) :=
            Finset.sum_le_sum fun a' _ => by
              by_cases h2 : a = a'
              · subst h2; by_cases h1 : 2 ^ (t + 1) < 3 ^ a <;> simp [h1, cramerQ0_pos.le]
              · simp [h2]
        _ = cramerQ0 := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro x _ hx; simp [hx.symm]
            · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero fun a' ha' => by
        have hne : a ≠ a' := fun h => hm (h ▸ ha')
        simp [hne]]
      exact cramerQ0_pos.le
  have hterm1 : ∑ a' ∈ Finset.range S,
      (if 2 ^ (t + 1) < 3 ^ (a + if true = true then 1 else 0) ∧
          a + (if true = true then 1 else 0) = a'
        then cramerP0 ^ (if true = true then 1 else 0) * cramerQ0 ^ (1 - if true = true then 1 else 0)
        else 0) ≤ cramerP0 := by
    simp only [↓reduceIte, pow_one, Nat.sub_self, pow_zero, mul_one]
    by_cases hm : a + 1 ∈ Finset.range S
    · calc ∑ a' ∈ Finset.range S, (if 2 ^ (t + 1) < 3 ^ (a + 1) ∧ a + 1 = a' then cramerP0 else 0)
          ≤ ∑ a' ∈ Finset.range S, (if a + 1 = a' then cramerP0 else 0) :=
            Finset.sum_le_sum fun a' _ => by
              by_cases h2 : a + 1 = a'
              · rw [← h2]; by_cases h1 : 2 ^ (t + 1) < 3 ^ (a + 1) <;> simp [h1, cramerP0_pos.le]
              · simp [h2]
        _ = cramerP0 := by
            rw [Finset.sum_eq_single (a + 1)]
            · simp
            · intro x _ hx; simp [hx.symm]
            · intro h; exact absurd hm h
    · rw [Finset.sum_eq_zero fun a' ha' => by
        have hne : a + 1 ≠ a' := fun h => hm (h ▸ ha')
        simp [hne]]
      exact cramerP0_pos.le
  rw [Fintype.sum_bool]
  linarith [cramerP0_add_cramerQ0]

private lemma swap3StepMat_eq_tiltedStepMat_mul (L : ℕ) (ξ : ZMod (2 ^ L)) (r a a' : ℕ)
    (ha_le : a ≤ 3 * r) (ha'_le : a' ≤ 3 * (r + 1)) :
    cramerP0 ^ a' * cramerQ0 ^ (3 * (r + 1) - a') * swap3StepMat L ξ r a a' =
      tiltedStepMat L ξ r a a' * cramerP0 ^ a * cramerQ0 ^ (3 * r - a) := by
  unfold swap3StepMat tiltedStepMat
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  by_cases hc : blockValid3 r a t.1 t.2.1 t.2.2 = true ∧
      a + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) = a'
  · have hc' : blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a' := by
      unfold bitWeight3; simpa only [Nat.add_assoc] using hc
    have hL : (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧
          a + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) = a'
        then blockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) = blockWeight L ξ r a t.1 t.2.1 t.2.2 := by
      simp [hc.1, hc.2]
    have hR : (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
        then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) = tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 := by
      simp [hc'.1, hc'.2]
    rw [hL, hR]
    unfold tiltedBlockWeight
    have ha_w : a' = a + bitWeight3 t.1 t.2.1 t.2.2 := hc'.2.symm
    have hw3 : bitWeight3 t.1 t.2.1 t.2.2 ≤ 3 := by unfold bitWeight3; split_ifs <;> omega
    have hexp_q : 3 * (r + 1) - a' = (3 * r - a) + (3 - bitWeight3 t.1 t.2.1 t.2.2) := by omega
    rw [hexp_q, pow_add cramerQ0 (3 * r - a), ha_w, pow_add cramerP0 a]
    ring
  · have hL : (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧
          a + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) = a'
        then blockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) = 0 := by
      simp [hc]
    have hc' : ¬ (blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a') := by
      unfold bitWeight3; simpa only [Nat.add_assoc] using hc
    have hR : (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ a + bitWeight3 t.1 t.2.1 t.2.2 = a'
        then tiltedBlockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) = 0 := by
      simp [hc']
    rw [hL, hR]; ring

lemma dpBlock_mul_cramer_eq (L : ℕ) (ξ : ZMod (2 ^ L)) : ∀ k a : ℕ, a ≤ 3 * k →
    cramerP0 ^ a * cramerQ0 ^ (3 * k - a) * dpBlock L ξ k a = tiltedDPBlock L ξ k a
  | 0, a, ha => by
      have : a = 0 := by omega
      subst this; simp [dpBlock, tiltedDPBlock]
  | k + 1, a', ha' => by
      unfold dpBlock tiltedDPBlock
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ 3 * k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have ih := dpBlock_mul_cramer_eq L ξ k a ha_le
      have hstep := swap3StepMat_eq_tiltedStepMat_mul L ξ k a a' ha_le ha'
      calc cramerP0 ^ a' * cramerQ0 ^ (3 * (k + 1) - a') * (dpBlock L ξ k a * swap3StepMat L ξ k a a')
          = dpBlock L ξ k a * (cramerP0 ^ a' * cramerQ0 ^ (3 * (k + 1) - a') * swap3StepMat L ξ k a a') := by ring
        _ = dpBlock L ξ k a * (tiltedStepMat L ξ k a a' * cramerP0 ^ a * cramerQ0 ^ (3 * k - a)) := by rw [hstep]
        _ = (cramerP0 ^ a * cramerQ0 ^ (3 * k - a) * dpBlock L ξ k a) * tiltedStepMat L ξ k a a' := by ring
        _ = tiltedDPBlock L ξ k a * tiltedStepMat L ξ k a a' := by rw [ih]

lemma dpTail_mul_cramer_eq (L : ℕ) (ξ : ZMod (2 ^ L)) : ∀ m a : ℕ, a ≤ 3 * (L / 3) + m →
    cramerP0 ^ a * cramerQ0 ^ (3 * (L / 3) + m - a) * dpTail L ξ m a = tiltedDPTail L ξ m a
  | 0, a, ha => by
      simpa [dpTail, tiltedDPTail, Nat.add_zero] using dpBlock_mul_cramer_eq L ξ (L / 3) a ha
  | m + 1, a', ha' => by
      unfold dpTail tiltedDPTail
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha_le : a ≤ 3 * (L / 3) + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have ih := dpTail_mul_cramer_eq L ξ m a ha_le
      unfold swap3TailMat tiltedTailMat
      simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, pow_zero, one_mul,
        Nat.sub_zero, pow_one, Nat.sub_self, mul_one]
      have h0 : cramerP0 ^ a' * cramerQ0 ^ (3 * (L / 3) + (m + 1) - a') *
          (dpTail L ξ m a * if 2 ^ (3 * (L / 3) + m + 1) < 3 ^ (a + 1) ∧ a + 1 = a' then (1 : ℝ) else 0) =
          tiltedDPTail L ξ m a * if 2 ^ (3 * (L / 3) + m + 1) < 3 ^ (a + 1) ∧ a + 1 = a' then cramerP0 else 0 := by
        by_cases hb : 2 ^ (3 * (L / 3) + m + 1) < 3 ^ (a + 1) ∧ a + 1 = a'
        · rcases hb with ⟨hb1, rfl⟩
          have hexp : 3 * (L / 3) + (m + 1) - (a + 1) = 3 * (L / 3) + m - a := by omega
          have hL : (if 2 ^ (3 * (L / 3) + m + 1) < 3 ^ (a + 1) ∧ a + 1 = a + 1 then (1 : ℝ) else 0) = 1 := by
            simp [hb1]
          have hR : (if 2 ^ (3 * (L / 3) + m + 1) < 3 ^ (a + 1) ∧ a + 1 = a + 1 then cramerP0 else 0) = cramerP0 := by
            simp [hb1]
          rw [hL, hR, hexp, ← ih, pow_add cramerP0 a, pow_one]
          ring
        · simp [hb]
      have h1 : cramerP0 ^ a' * cramerQ0 ^ (3 * (L / 3) + (m + 1) - a') *
          (dpTail L ξ m a * if 2 ^ (3 * (L / 3) + m + 1) < 3 ^ a ∧ a = a' then (1 : ℝ) else 0) =
          tiltedDPTail L ξ m a * if 2 ^ (3 * (L / 3) + m + 1) < 3 ^ a ∧ a = a' then cramerQ0 else 0 := by
        by_cases hb : 2 ^ (3 * (L / 3) + m + 1) < 3 ^ a ∧ a = a'
        · rcases hb with ⟨hb1, rfl⟩
          have hexp : 3 * (L / 3) + (m + 1) - a = (3 * (L / 3) + m - a) + 1 := by omega
          have hL : (if 2 ^ (3 * (L / 3) + m + 1) < 3 ^ a ∧ a = a then (1 : ℝ) else 0) = 1 := by
            simp [hb1]
          have hR : (if 2 ^ (3 * (L / 3) + m + 1) < 3 ^ a ∧ a = a then cramerQ0 else 0) = cramerQ0 := by
            simp [hb1]
          rw [hL, hR, hexp, ← ih, pow_add cramerQ0 (3 * (L / 3) + m - a), pow_one]
          ring
        · simp [hb]
      linear_combination h0 + h1

lemma dpBlock_support_valid {L : ℕ} (ξ : ZMod (2 ^ L)) :
    ∀ k a : ℕ, 1 ≤ k → 3 ^ a ≤ 2 ^ (3 * k) → dpBlock L ξ k a = 0
  | 0, _, hk, _ => by omega
  | k + 1, a', _, hle => by
      unfold dpBlock
      refine Finset.sum_eq_zero fun a _ => ?_
      suffices h : swap3StepMat L ξ k a a' = 0 by rw [h, mul_zero]
      unfold swap3StepMat
      refine Finset.sum_eq_zero fun t _ => ?_
      by_cases hc : blockValid3 k a t.1 t.2.1 t.2.2 = true ∧
          a + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) = a'
      · exfalso
        have h3 : 2 ^ (3 * k + 3) < 3 ^ (a + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0)) := by
          have hv := hc.1; unfold blockValid3 at hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hv; exact hv.2
        rw [hc.2, show 3 * k + 3 = 3 * (k + 1) by omega] at h3
        omega
      · simp only [hc, ↓reduceIte]

lemma dpTail_support_valid {L : ℕ} (ξ : ZMod (2 ^ L)) :
    ∀ m a : ℕ, 1 ≤ 3 * (L / 3) + m → 3 ^ a ≤ 2 ^ (3 * (L / 3) + m) → dpTail L ξ m a = 0
  | 0, a, h1, hle => by
      have hk : 1 ≤ L / 3 := by omega
      exact dpBlock_support_valid ξ (L / 3) a hk (by simpa using hle)
  | m + 1, a', _, hle => by
      unfold dpTail
      refine Finset.sum_eq_zero fun a _ => ?_
      suffices h : swap3TailMat (3 * (L / 3) + m) a a' = 0 by rw [h, mul_zero]
      unfold swap3TailMat
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : 2 ^ (3 * (L / 3) + m + 1) < 3 ^ (a + if b then 1 else 0) ∧ a + (if b then 1 else 0) = a'
      · exfalso
        have hlt := hb.1
        rw [hb.2, show 3 * (L / 3) + m + 1 = 3 * (L / 3) + (m + 1) by omega] at hlt
        omega
      · simp only [hb, ↓reduceIte]

/-- Pointwise strict-ballot Cramér tilt bridge:
`swap3TransferDP L ξ ≤ 2 ^ (binEntropy cramerP0 * L) * tiltedTransferDP L ξ` for all `L ≥ 1`. -/
theorem swap3TransferDP_le_two_pow_binEntropy_mul_tilted {L : ℕ} (hL : 1 ≤ L)
    (ξ : ZMod (2 ^ L)) :
    swap3TransferDP L ξ ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * tiltedTransferDP L ξ := by
  unfold swap3TransferDP tiltedTransferDP
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have ha_le : a ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hm_eq : 3 * (L / 3) + (L - 3 * (L / 3)) = L := by omega
  have hdt := dpTail_mul_cramer_eq L ξ (L - 3 * (L / 3)) a (by omega)
  rw [hm_eq] at hdt
  by_cases hpow : 2 ^ L < 3 ^ a
  · have htilt := cramer_ballot_tilt_ge_two_pow_neg_binEntropy ha_le hpow
    have hdp_nn : 0 ≤ dpTail L ξ (L - 3 * (L / 3)) a := by
      have hfac_pos : 0 < cramerP0 ^ a * cramerQ0 ^ (L - a) :=
        mul_pos (pow_pos cramerP0_pos a) (pow_pos cramerQ0_pos (L - a))
      have htt_nn := tiltedDPTail_nonneg L ξ (L - 3 * (L / 3)) a
      nlinarith
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
    have hinv : (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) *
        (2 : ℝ) ^ (-(binEntropy cramerP0 * (L : ℝ))) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      simp
    calc dpTail L ξ (L - 3 * (L / 3)) a
        = (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) *
            ((2 : ℝ) ^ (-(binEntropy cramerP0 * (L : ℝ))) * dpTail L ξ (L - 3 * (L / 3)) a) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) *
            ((cramerP0 ^ a * cramerQ0 ^ (L - a)) * dpTail L ξ (L - 3 * (L / 3)) a) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htilt hdp_nn) h2pos.le
      _ = (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * tiltedDPTail L ξ (L - 3 * (L / 3)) a := by
          rw [hdt]
  · have hzero : dpTail L ξ (L - 3 * (L / 3)) a = 0 := by
      apply dpTail_support_valid ξ (L - 3 * (L / 3)) a
      · omega
      · rw [hm_eq]; omega
    rw [hzero]
    exact mul_nonneg (by positivity) (tiltedDPTail_nonneg _ _ _ _)

end CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore

-- APAF Bioinformatics | DoobSuffixAndMeanderLowerBoundCore.lean | Approved | 2026-12-11
