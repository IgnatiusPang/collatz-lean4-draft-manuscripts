/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ThreeStepBinomialCorridorCore

/-!
# Multi-Step Meander-Cushioned `swap3Avg` Cone Contraction & Foster-Lyapunov Inequality (`Track 31A`)

Formalises the `d = 3` multi-step binomial cone contraction across consecutive `3`-bit blocks
on the 1D `swap3Avg` transfer operator (`Swap3MeanderTransferOperatorCore`):
1. `IsThreeStepCushioned`, `swap3ThreeStepMat`, and `dpBlock_add_three_eq`: exact 3-step
   transfer-matrix composition `r₀ ↦ r₀ + 3`.
2. `three_step_cushioned_cone_contraction_le_399_div_400`: proves **unconditionally** that
   for every cushioned state `(r₀, a₀)` (`2^(3*(r₀+2)+2) < 3^a₀`, `a₀ ≤ 3 * r₀`, `3 * (r₀ + 2) < L`)
   outside the sloped `27 ∣ srem` corridor, the normalised 3-step transfer cone contracts
   strictly below `399 / 400`.
3. `three_step_meander_strip_card_le_six` & `foster_lyapunov_three_step_dpBlock_bound`: bounds the
   width-`6` `3`-step meander boundary strip (`≤ 6` states) and derives the Foster-Lyapunov weighted
   `3`-step cone inequality on `dpBlock L ξ (r₀ + 3)`.
-/

namespace CollatzAnalytic.MultiStepMeanderConeContractionCore

open scoped BigOperators
open Real
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore

private instance instNeZeroTwoPowMSMC (n : ℕ) : NeZero (2 ^ n) :=
  ⟨Nat.ne_of_gt (pow_pos (by decide : 0 < 2) n)⟩

/-! ## 1. `3`-Step Composed Kernel `swap3ThreeStepMat` & Non-Negativity -/

/-- `3`-step meander cushion ensuring all `8` local bit transitions are active across blocks
`r₀, r₀ + 1, r₀ + 2`. -/
def IsThreeStepCushioned (r₀ a₀ : ℕ) : Prop :=
  2 ^ (3 * (r₀ + 2) + 2) < 3 ^ a₀

instance instDecidableIsThreeStepCushioned (r₀ a₀ : ℕ) :
    Decidable (IsThreeStepCushioned r₀ a₀) := by
  unfold IsThreeStepCushioned; infer_instance

/-- Composed `3`-step transfer matrix kernel from `(r₀, a₀)` to `(r₀ + 3, a₃)`. -/
noncomputable def swap3ThreeStepMat (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ a₀ a₃ : ℕ) : ℝ :=
  ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1),
    ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1),
      swap3StepMat L ξ r₀ a₀ a₁ * swap3StepMat L ξ (r₀ + 1) a₁ a₂ *
        swap3StepMat L ξ (r₀ + 2) a₂ a₃

lemma swap3StepMat_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) (r a a' : ℕ) :
    0 ≤ swap3StepMat L ξ r a a' := by
  unfold swap3StepMat
  refine Finset.sum_nonneg fun t _ => ?_
  by_cases h : blockValid3 r a t.1 t.2.1 t.2.2 = true ∧
      a + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) = a'
  · simp only [h, and_self, ↓reduceIte]
    unfold blockWeight; dsimp only
    by_cases h1 : (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) = 1 ∧
        2 ^ (3 * r + 2) < 3 ^ a
    · simp only [h1, and_self, ↓reduceIte]; positivity
    · simp only [h1, ↓reduceIte]
      by_cases h2 : (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) = 2 ∧
          2 ^ (3 * r + 1) < 3 ^ a
      · simp only [h2, and_self, ↓reduceIte]; positivity
      · simp only [h2, ↓reduceIte]; positivity
  · simp only [h, ↓reduceIte, le_rfl]

lemma swap3ThreeStepMat_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ a₀ a₃ : ℕ) :
    0 ≤ swap3ThreeStepMat L ξ r₀ a₀ a₃ := by
  unfold swap3ThreeStepMat
  refine Finset.sum_nonneg fun a₁ _ => Finset.sum_nonneg fun a₂ _ => ?_
  exact mul_nonneg (mul_nonneg (swap3StepMat_nonneg _ _ _ _ _) (swap3StepMat_nonneg _ _ _ _ _))
    (swap3StepMat_nonneg _ _ _ _ _)

lemma dpBlock_nonneg (L : ℕ) (ξ : ZMod (2 ^ L)) :
    ∀ k a : ℕ, 0 ≤ dpBlock L ξ k a
  | 0, a => by unfold dpBlock; split_ifs <;> norm_num
  | k + 1, a' => by
      unfold dpBlock
      exact Finset.sum_nonneg fun a _ =>
        mul_nonneg (dpBlock_nonneg L ξ k a) (swap3StepMat_nonneg L ξ k a a')

private lemma dpBlock_succ_eq (L : ℕ) (ξ : ZMod (2 ^ L)) (k a' : ℕ) :
    dpBlock L ξ (k + 1) a' =
      ∑ a ∈ Finset.range (3 * k + 1), dpBlock L ξ k a * swap3StepMat L ξ k a a' := rfl

/-- Exact `3`-step `dpBlock` evolution via `swap3ThreeStepMat`. -/
theorem dpBlock_add_three_eq (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ a₃ : ℕ) :
    dpBlock L ξ (r₀ + 3) a₃ =
      ∑ a₀ ∈ Finset.range (3 * r₀ + 1),
        dpBlock L ξ r₀ a₀ * swap3ThreeStepMat L ξ r₀ a₀ a₃ := by
  conv_lhs =>
    rw [show r₀ + 3 = (r₀ + 2) + 1 by omega, dpBlock_succ_eq]
    arg 2; ext a₂
    rw [dpBlock_succ_eq]
    arg 1; arg 2; ext a₁
    rw [dpBlock_succ_eq]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a₁
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₀ _ => ?_
  unfold swap3ThreeStepMat
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  ring

/-! ## 2. General-Range Row Sums & Active Weight-`1` Cushion Equalities -/

lemma blockWeight_le_one (L : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ) (b₀ b₁ b₂ : Bool) :
    blockWeight L ξ r a b₀ b₁ b₂ ≤ 1 := by
  unfold blockWeight
  dsimp only
  by_cases h1 : (if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0) = 1 ∧
      2 ^ (3 * r + 2) < 3 ^ a
  · simp only [h1, and_self, ↓reduceIte, threeStep_norm_stateFactor1_le_one]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0) = 2 ∧
        2 ^ (3 * r + 1) < 3 ^ a
    · simp only [h2, and_self, ↓reduceIte, norm_stateFactor2_le_one]
    · simp only [h2, ↓reduceIte, le_rfl]

lemma swap3StepMat_row_sum_range_le_blockWeight_sum (L r a S : ℕ) (ξ : ZMod (2 ^ L)) :
    ∑ a' ∈ Finset.range S, swap3StepMat L ξ r a a' ≤
      ∑ t : Bool × Bool × Bool, blockWeight L ξ r a t.1 t.2.1 t.2.2 := by
  unfold swap3StepMat
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ => ?_
  let target := a + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0)
  have hbw_nn : 0 ≤ blockWeight L ξ r a t.1 t.2.1 t.2.2 := by
    unfold blockWeight; split_ifs <;> positivity
  calc ∑ a' ∈ Finset.range S,
          (if blockValid3 r a t.1 t.2.1 t.2.2 = true ∧ target = a'
            then blockWeight L ξ r a t.1 t.2.1 t.2.2 else 0)
      ≤ ∑ a' ∈ Finset.range S, (if target = a' then blockWeight L ξ r a t.1 t.2.1 t.2.2 else 0) := by
          refine Finset.sum_le_sum fun a' _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exact absurd h1.2 h2
          · exact hbw_nn
          · exact le_rfl
    _ ≤ blockWeight L ξ r a t.1 t.2.1 t.2.2 := by
          by_cases hm : target ∈ Finset.range S
          · rw [Finset.sum_eq_single target]
            · simp
            · intro x _ hx; simp [hx.symm]
            · intro h; exact absurd hm h
          · simp only [Finset.sum_ite_eq, hm, ↓reduceIte, hbw_nn]

lemma swap3StepMat_row_sum_range_le_eight (L : ℕ) (ξ : ZMod (2 ^ L)) (r a S : ℕ) :
    ∑ a' ∈ Finset.range S, swap3StepMat L ξ r a a' ≤ 8 := by
  have h8 : (8 : ℝ) = ∑ _t : Bool × Bool × Bool, (1 : ℝ) := by simp
  calc ∑ a' ∈ Finset.range S, swap3StepMat L ξ r a a'
      ≤ ∑ t : Bool × Bool × Bool, blockWeight L ξ r a t.1 t.2.1 t.2.2 :=
          swap3StepMat_row_sum_range_le_blockWeight_sum L r a S ξ
    _ ≤ ∑ _t : Bool × Bool × Bool, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => blockWeight_le_one L ξ r a t.1 t.2.1 t.2.2
    _ = 8 := h8.symm

lemma swap3StepMat_row_sum_range_le_trig (L r a S : ℕ) (hcush : IsMeanderCushionedInterior r a)
    (ξ : ZMod (2 ^ L)) :
    ∑ a' ∈ Finset.range S, swap3StepMat L ξ r a a' ≤
      2 + 3 * ‖stateFactor1C L ξ r a‖ + 3 * ‖stateFactor2C L ξ r a‖ := by
  have hall_eq : (∑ t : Bool × Bool × Bool, blockWeight L ξ r a t.1 t.2.1 t.2.2) =
      2 + 3 * ‖stateFactor1C L ξ r a‖ + 3 * ‖stateFactor2C L ξ r a‖ := by
    unfold IsMeanderCushionedInterior at hcush
    have hc1 : 2 ^ (3 * r + 1) < 3 ^ a :=
      lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) hcush
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, blockWeight]
    simp [hcush, hc1]; ring
  exact le_trans (swap3StepMat_row_sum_range_le_blockWeight_sum L r a S ξ) (le_of_eq hall_eq)

lemma dual_valuation_row_sum_any_le_43_div_50 {L r a S : ℕ} (hrL : 3 * r < L)
    (hcush : IsMeanderCushionedInterior r a) (ξ : ZMod (2 ^ L))
    (hndvd3 : ¬ ((3 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a))) :
    ∑ a' ∈ Finset.range S, swap3StepMat L ξ r a a' ≤ (43 / 50 : ℝ) * 8 := by
  have h1 := swap3StepMat_row_sum_range_le_trig L r a S hcush ξ
  have h2 := dual_valuation_trig_row_le_43_div_50 hrL ξ hndvd3
  linarith

lemma large_srem_row_sum_any_le_399_div_400 {L r a S : ℕ} (hrL : 3 * r < L)
    (hcush : IsMeanderCushionedInterior r a) (ξ : ZMod (2 ^ L))
    (hlarge : (2 : ℤ) ^ (L - 3 * r) < 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)|) :
    ∑ a' ∈ Finset.range S, swap3StepMat L ξ r a a' ≤ (399 / 400 : ℝ) * 8 := by
  have h1 := swap3StepMat_row_sum_range_le_trig L r a S hcush ξ
  have h2 := large_srem_trig_row_le_399_div_400 hrL ξ hlarge
  linarith

lemma swap3StepMat_eq_zero_of_lt {L : ℕ} {ξ : ZMod (2 ^ L)} {r a a' : ℕ} (hlt : a' < a) :
    swap3StepMat L ξ r a a' = 0 := by
  unfold swap3StepMat
  refine Finset.sum_eq_zero fun t _ => ?_
  have hne : a + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) ≠ a' := by
    have hle : a ≤ a + (if t.1 then 1 else 0) + (if t.2.1 then 1 else 0) + (if t.2.2 then 1 else 0) :=
      le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    omega
  simp only [hne, and_false, ↓reduceIte]

lemma swap3StepMat_add_one_of_cushioned {L r a : ℕ} (hcush : IsMeanderCushionedInterior r a)
    (ξ : ZMod (2 ^ L)) :
    swap3StepMat L ξ r a (a + 1) = 3 * ‖stateFactor1C L ξ r a‖ := by
  unfold IsMeanderCushionedInterior at hcush
  have hc1 : 2 ^ (3 * r + 1) < 3 ^ a :=
    lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) hcush
  have hc2 : 2 ^ (3 * r + 2) < 3 ^ (a + 1) :=
    lt_trans hcush (Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega))
  have hc1' : 2 ^ (3 * r + 1) < 3 ^ (a + 1) :=
    lt_trans hc1 (Nat.pow_lt_pow_right (by decide : 1 < 3) (by omega))
  have hc3 : 2 ^ (3 * r + 3) < 3 ^ (a + 1) := by
    have hpow2 : 2 ^ (3 * r + 3) = 2 * 2 ^ (3 * r + 2) := by rw [pow_succ]; ring
    have hpow3 : 3 ^ (a + 1) = 3 * 3 ^ a := by rw [pow_succ]; ring
    omega
  have hvalid1 : blockValid3 r a true false false = true := by
    simp only [blockValid3, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hc1', hc2⟩, hc3⟩
  have hvalid2 : blockValid3 r a false true false = true := by
    simp only [blockValid3, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hc1, hc2⟩, hc3⟩
  have hvalid3 : blockValid3 r a false false true = true := by
    simp only [blockValid3, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hc1, hcush⟩, hc3⟩
  unfold swap3StepMat blockWeight
  have hterm : ∀ b₀ b₁ b₂ : Bool,
      (if blockValid3 r a b₀ b₁ b₂ = true ∧
          a + (if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0) = a + 1
        then if ((if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0)) = 1 ∧
            2 ^ (3 * r + 2) < 3 ^ a
          then ‖stateFactor1C L ξ r a‖
          else if ((if b₀ then 1 else 0) + (if b₁ then 1 else 0) + (if b₂ then 1 else 0)) = 2 ∧
              2 ^ (3 * r + 1) < 3 ^ a
            then ‖stateFactor2C L ξ r a‖
            else 1
        else 0) =
      if (b₀ = true ∧ b₁ = false ∧ b₂ = false) ∨
         (b₀ = false ∧ b₁ = true ∧ b₂ = false) ∨
         (b₀ = false ∧ b₁ = false ∧ b₂ = true)
      then ‖stateFactor1C L ξ r a‖ else 0 := by
    intro b₀ b₁ b₂
    cases b₀ <;> cases b₁ <;> cases b₂ <;> simp [hvalid1, hvalid2, hvalid3, hcush]; omega
  simp only [Fintype.sum_prod_type]
  have hsum8 : (∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
      (if blockValid3 r a x y z = true ∧
          a + (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) = a + 1
        then if ((if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0)) = 1 ∧
            2 ^ (3 * r + 2) < 3 ^ a
          then ‖stateFactor1C L ξ r a‖
          else if ((if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0)) = 2 ∧
              2 ^ (3 * r + 1) < 3 ^ a
            then ‖stateFactor2C L ξ r a‖
            else 1
        else 0)) =
      ∑ x : Bool, ∑ y : Bool, ∑ z : Bool,
        if (x = true ∧ y = false ∧ z = false) ∨
           (x = false ∧ y = true ∧ z = false) ∨
           (x = false ∧ y = false ∧ z = true)
        then ‖stateFactor1C L ξ r a‖ else 0 := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => hterm x y z
  rw [hsum8]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true, false_and,
    and_false, or_false, false_or, and_self, add_zero, zero_add]
  ring

lemma swap3ThreeStepMat_row_sum_le_512 (L r₀ a₀ S : ℕ) (ξ : ZMod (2 ^ L)) :
    ∑ a₃ ∈ Finset.range S, swap3ThreeStepMat L ξ r₀ a₀ a₃ ≤ 512 := by
  unfold swap3ThreeStepMat
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext a₁
    rw [Finset.sum_comm]
  calc ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1),
        ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1),
          ∑ a₃ ∈ Finset.range S,
            swap3StepMat L ξ r₀ a₀ a₁ * swap3StepMat L ξ (r₀ + 1) a₁ a₂ * swap3StepMat L ξ (r₀ + 2) a₂ a₃
      = ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1),
          swap3StepMat L ξ r₀ a₀ a₁ *
            ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1),
              swap3StepMat L ξ (r₀ + 1) a₁ a₂ *
                ∑ a₃ ∈ Finset.range S, swap3StepMat L ξ (r₀ + 2) a₂ a₃ := by
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          simp_rw [mul_assoc, Finset.mul_sum]
    _ ≤ ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1),
          swap3StepMat L ξ r₀ a₀ a₁ *
            ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), swap3StepMat L ξ (r₀ + 1) a₁ a₂ * 8 := by
          refine Finset.sum_le_sum fun a₁ _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a₂ _ => mul_le_mul_of_nonneg_left
              (swap3StepMat_row_sum_range_le_eight L ξ (r₀ + 2) a₂ S)
              (swap3StepMat_nonneg _ _ _ _ _))
            (swap3StepMat_nonneg _ _ _ _ _)
    _ ≤ ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1), swap3StepMat L ξ r₀ a₀ a₁ * (8 * 8) := by
          refine Finset.sum_le_sum fun a₁ _ => mul_le_mul_of_nonneg_left ?_
            (swap3StepMat_nonneg _ _ _ _ _)
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (swap3StepMat_row_sum_range_le_eight L ξ (r₀ + 1) a₁ (3 * (r₀ + 2) + 1)) (by norm_num)
    _ ≤ 8 * (8 * 8) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (swap3StepMat_row_sum_range_le_eight L ξ r₀ a₀ (3 * (r₀ + 1) + 1)) (by norm_num)
    _ = 512 := by norm_num

/-! ## 3. Uniform `d = 3` Cushioned Cone Contraction (`≤ 399 / 400`) -/

private lemma sum_weighted_drop_le {s : Finset ℕ} {P R : ℕ → ℝ} {k : ℕ} {M δ : ℝ}
    (hk : k ∈ s) (hPnn : ∀ x ∈ s, 0 ≤ P x) (hRle : ∀ x ∈ s, R x ≤ M)
    (hRk : R k ≤ M - δ) :
    ∑ x ∈ s, P x * R x ≤ M * (∑ x ∈ s, P x) - δ * P k := by
  have hterm : ∀ x ∈ s, P x * R x ≤ M * P x - (if x = k then δ * P x else 0) := by
    intro x hx
    by_cases heq : x = k
    · subst heq; simp only [↓reduceIte]
      have hm := mul_le_mul_of_nonneg_left hRk (hPnn x hx)
      have hlin : P x * (M - δ) = M * P x - δ * P x := by ring
      exact le_trans hm (le_of_eq hlin)
    · simp only [heq, ↓reduceIte, sub_zero]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hRle x hx) (hPnn x hx)
  calc ∑ x ∈ s, P x * R x
      ≤ ∑ x ∈ s, (M * P x - (if x = k then δ * P x else 0)) := Finset.sum_le_sum hterm
    _ = M * (∑ x ∈ s, P x) - δ * P k := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_ite_eq']
        simp [hk]

private lemma cone_case3_arith {A S W : ℝ} (hS : S ≤ 8) (hW : 2 ≤ W)
    (hle : A ≤ 64 * S - (448 / 50 : ℝ) * W) : A ≤ 399 / 400 * 512 := by
  linarith

private lemma cone_case4_arith {A S P : ℝ} (hS : S ≤ 64) (hP : 2 ≤ P)
    (hle : A ≤ 8 * S - (56 / 50 : ℝ) * P) : A ≤ 399 / 400 * 512 := by
  linarith

/-- **Uniform `d = 3` Cushioned Cone Contraction (`Track 31A`):**
for every `3`-step meander-cushioned state `(r₀, a₀)` (`2^(3*(r₀+2)+2) < 3^a₀`, `a₀ ≤ 3 * r₀`,
`3 * (r₀ + 2) < L`) outside `27 ∣ srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)`, the normalised
`3`-step transfer cone contracts strictly below `399 / 400`. -/
theorem three_step_cushioned_cone_contraction_le_399_div_400 {L r₀ a₀ S : ℕ}
    (hrL2 : 3 * (r₀ + 2) < L) (ha_le : a₀ ≤ 3 * r₀)
    (hcush3 : IsThreeStepCushioned r₀ a₀) (ξ : ZMod (2 ^ L))
    (hndvd27 : ¬ ((27 : ℤ) ∣ srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀))) :
    (∑ a₃ ∈ Finset.range S, swap3ThreeStepMat L ξ r₀ a₀ a₃) / 512 ≤ (399 / 400 : ℝ) := by
  let s₀ := srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)
  have hcush0 : IsMeanderCushionedInterior r₀ a₀ :=
    lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)) hcush3
  have hcush_shift : ∀ r a, r ≤ r₀ + 2 → a₀ ≤ a → IsMeanderCushionedInterior r a := by
    intro r a hr ha
    unfold IsMeanderCushionedInterior
    calc 2 ^ (3 * r + 2) ≤ 2 ^ (3 * (r₀ + 2) + 2) :=
          Nat.pow_le_pow_right (by decide) (by omega)
      _ < 3 ^ a₀ := hcush3
      _ ≤ 3 ^ a := Nat.pow_le_pow_right (by decide) ha
  have hsum_expand : ∑ a₃ ∈ Finset.range S, swap3ThreeStepMat L ξ r₀ a₀ a₃ =
      ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1),
        swap3StepMat L ξ r₀ a₀ a₁ *
          ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1),
            swap3StepMat L ξ (r₀ + 1) a₁ a₂ *
              ∑ a₃ ∈ Finset.range S, swap3StepMat L ξ (r₀ + 2) a₂ a₃ := by
    unfold swap3ThreeStepMat
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a₁
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp_rw [mul_assoc, Finset.mul_sum]
  rw [hsum_expand, div_le_iff₀ (by norm_num : (0 : ℝ) < 512)]
  by_cases hlarge : (2 : ℤ) ^ (L - 3 * r₀) < 20 * |s₀|
  · have hstep0 := large_srem_row_sum_any_le_399_div_400 (S := 3 * (r₀ + 1) + 1)
      (by omega : 3 * r₀ < L) hcush0 ξ hlarge
    have h12 : ∀ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1),
        ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1),
          swap3StepMat L ξ (r₀ + 1) a₁ a₂ *
            ∑ a₃ ∈ Finset.range S, swap3StepMat L ξ (r₀ + 2) a₂ a₃ ≤ 64 := by
      intro a₁ _
      calc _ ≤ ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), swap3StepMat L ξ (r₀ + 1) a₁ a₂ * 8 :=
            Finset.sum_le_sum fun a₂ _ => mul_le_mul_of_nonneg_left
              (swap3StepMat_row_sum_range_le_eight _ _ _ _ _) (swap3StepMat_nonneg _ _ _ _ _)
        _ ≤ 8 * 8 := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right
              (swap3StepMat_row_sum_range_le_eight _ _ _ _ _) (by norm_num)
        _ = 64 := by norm_num
    calc _ ≤ ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1), swap3StepMat L ξ r₀ a₀ a₁ * 64 :=
          Finset.sum_le_sum fun a₁ ha₁ => mul_le_mul_of_nonneg_left (h12 a₁ ha₁)
            (swap3StepMat_nonneg _ _ _ _ _)
      _ = (∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1), swap3StepMat L ξ r₀ a₀ a₁) * 64 :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((399 / 400 : ℝ) * 8) * 64 := by nlinarith
      _ = 399 / 400 * 512 := by norm_num
  · have hsmall : 20 * |s₀| ≤ (2 : ℤ) ^ (L - 3 * r₀) := le_of_not_gt hlarge
    by_cases hdvd3 : (3 : ℤ) ∣ s₀
    · rcases hdvd3 with ⟨t₁, ht1⟩
      have hrem1 := small_srem_div3_proj3Residue_step (by omega : 3 * (r₀ + 1) < L) ξ hsmall ht1
      by_cases hdvd9 : (3 : ℤ) ∣ t₁
      · rcases hdvd9 with ⟨t₂, ht2⟩
        have ht0_9 : s₀ = 9 * t₂ := by rw [ht1, ht2]; ring
        have hndvd3_t2 : ¬ ((3 : ℤ) ∣ t₂) := by
          intro ⟨m, hm⟩; apply hndvd27; refine ⟨m, ?_⟩; change s₀ = 27 * m; rw [ht0_9, hm]; ring
        have htwo := small_srem_div9_proj3Residue_two_step hrL2 ξ hsmall ht0_9
        have hndvd3_s2 : ¬ ((3 : ℤ) ∣ srem (L - 3 * (r₀ + 2)) (proj3Residue L ξ (r₀ + 2) (a₀ + 2))) := by
          rw [htwo.2]; exact hndvd3_t2
        have hrow2_c : ∑ a₃ ∈ Finset.range S, swap3StepMat L ξ (r₀ + 2) (a₀ + 2) a₃ ≤ (43 / 50 : ℝ) * 8 :=
          dual_valuation_row_sum_any_le_43_div_50 hrL2 (hcush_shift (r₀ + 2) (a₀ + 2) le_rfl (by omega))
            ξ hndvd3_s2
        let R2 : ℕ → ℝ := fun a₂ => ∑ a₃ ∈ Finset.range S, swap3StepMat L ξ (r₀ + 2) a₂ a₃
        let P2 : ℕ → ℝ := fun a₂ => ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1),
          swap3StepMat L ξ r₀ a₀ a₁ * swap3StepMat L ξ (r₀ + 1) a₁ a₂
        have hP2_nn : ∀ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), 0 ≤ P2 a₂ := fun a₂ _ =>
          Finset.sum_nonneg fun a₁ _ => mul_nonneg (swap3StepMat_nonneg _ _ _ _ _)
            (swap3StepMat_nonneg _ _ _ _ _)
        have hP2_sum : ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), P2 a₂ ≤ 64 := by
          calc ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), P2 a₂
              = ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1),
                  swap3StepMat L ξ r₀ a₀ a₁ * ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1),
                    swap3StepMat L ξ (r₀ + 1) a₁ a₂ := by
                dsimp [P2]; rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a₁ _ => (Finset.mul_sum _ _ _).symm
            _ ≤ ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1), swap3StepMat L ξ r₀ a₀ a₁ * 8 :=
                Finset.sum_le_sum fun a₁ _ => mul_le_mul_of_nonneg_left
                  (swap3StepMat_row_sum_range_le_eight _ _ _ _ _) (swap3StepMat_nonneg _ _ _ _ _)
            _ ≤ 8 * 8 := by
                rw [← Finset.sum_mul]
                exact mul_le_mul_of_nonneg_right (swap3StepMat_row_sum_range_le_eight _ _ _ _ _) (by norm_num)
            _ = 64 := by norm_num
        have ha2_mem : a₀ + 2 ∈ Finset.range (3 * (r₀ + 2) + 1) := Finset.mem_range.mpr (by omega)
        have ha1_mem : a₀ + 1 ∈ Finset.range (3 * (r₀ + 1) + 1) := Finset.mem_range.mpr (by omega)
        have hP2_ge2 : (2 : ℝ) ≤ P2 (a₀ + 2) := by
          have hsingle : swap3StepMat L ξ r₀ a₀ (a₀ + 1) * swap3StepMat L ξ (r₀ + 1) (a₀ + 1) (a₀ + 2) ≤
              P2 (a₀ + 2) := by
            dsimp only [P2]
            exact Finset.single_le_sum
              (f := fun a₁ => swap3StepMat L ξ r₀ a₀ a₁ * swap3StepMat L ξ (r₀ + 1) a₁ (a₀ + 2))
              (fun a₁ _ => mul_nonneg (swap3StepMat_nonneg L ξ r₀ a₀ a₁)
                (swap3StepMat_nonneg L ξ (r₀ + 1) a₁ (a₀ + 2))) ha1_mem
          have hs0_ge2 : (2 : ℝ) ≤ swap3StepMat L ξ r₀ a₀ (a₀ + 1) := by
            rw [swap3StepMat_add_one_of_cushioned hcush0 ξ]
            exact three_mul_norm_stateFactor1_ge_two_of_small (by omega) ξ hsmall
          have hs1_band : 15 * |srem (L - 3 * (r₀ + 1)) (proj3Residue L ξ (r₀ + 1) (a₀ + 1))| ≤
              2 * (2 : ℤ) ^ (L - 3 * (r₀ + 1)) := by
            rw [htwo.1]
            have h2p : (2 : ℤ) ^ (L - 3 * r₀) = 8 * (2 : ℤ) ^ (L - 3 * (r₀ + 1)) := by
              rw [show L - 3 * r₀ = (L - 3 * (r₀ + 1)) + 3 by omega, pow_add]; ring
            have h9t : |9 * t₂| = 3 * |3 * t₂| := by
              rw [show 9 * t₂ = 3 * (3 * t₂) by ring, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 3)]
            have h0 : 20 * |9 * t₂| ≤ (2 : ℤ) ^ (L - 3 * r₀) := by
              rw [← ht0_9]; exact hsmall
            linarith
          have hs1_ge1 : (1 : ℝ) ≤ swap3StepMat L ξ (r₀ + 1) (a₀ + 1) (a₀ + 2) := by
            rw [swap3StepMat_add_one_of_cushioned (hcush_shift (r₀ + 1) (a₀ + 1) (by omega) (by omega)) ξ]
            exact three_mul_norm_stateFactor1_ge_one_of_four_fifteenths (by omega) ξ hs1_band
          exact le_trans (by nlinarith only [hs0_ge2, hs1_ge1]) hsingle
        have hswap_eq : ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1),
              swap3StepMat L ξ r₀ a₀ a₁ * ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1),
                swap3StepMat L ξ (r₀ + 1) a₁ a₂ * (∑ a₃ ∈ Finset.range S, swap3StepMat L ξ (r₀ + 2) a₂ a₃) =
            ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), P2 a₂ * R2 a₂ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          dsimp only [P2, R2]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₃ _ => (mul_assoc _ _ _).symm
        have hdiff_split : ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), P2 a₂ * R2 a₂ ≤
            8 * (∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), P2 a₂) - (56 / 50 : ℝ) * P2 (a₀ + 2) :=
          sum_weighted_drop_le ha2_mem hP2_nn
            (fun a₂ _ => swap3StepMat_row_sum_range_le_eight _ _ _ _ _)
            (by change ∑ a₃ ∈ Finset.range S, swap3StepMat L ξ (r₀ + 2) (a₀ + 2) a₃ ≤ 8 - 56 / 50; linarith only [hrow2_c])
        rw [hswap_eq]
        exact cone_case4_arith hP2_sum hP2_ge2 hdiff_split
      · have hndvd3_s1 : ¬ ((3 : ℤ) ∣ srem (L - 3 * (r₀ + 1)) (proj3Residue L ξ (r₀ + 1) (a₀ + 1))) := by
          rw [hrem1]; exact hdvd9
        have hrow1_c : ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), swap3StepMat L ξ (r₀ + 1) (a₀ + 1) a₂ ≤
            (43 / 50 : ℝ) * 8 :=
          dual_valuation_row_sum_any_le_43_div_50 (by omega)
            (hcush_shift (r₀ + 1) (a₀ + 1) (by omega) (by omega)) ξ hndvd3_s1
        let R12 : ℕ → ℝ := fun a₁ => ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1),
          swap3StepMat L ξ (r₀ + 1) a₁ a₂ * ∑ a₃ ∈ Finset.range S, swap3StepMat L ξ (r₀ + 2) a₂ a₃
        have hR12_le : ∀ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1), R12 a₁ ≤ 64 := fun a₁ _ => by
          calc R12 a₁ ≤ ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), swap3StepMat L ξ (r₀ + 1) a₁ a₂ * 8 :=
                Finset.sum_le_sum fun a₂ _ => mul_le_mul_of_nonneg_left
                  (swap3StepMat_row_sum_range_le_eight _ _ _ _ _) (swap3StepMat_nonneg _ _ _ _ _)
            _ ≤ 8 * 8 := by
                rw [← Finset.sum_mul]
                exact mul_le_mul_of_nonneg_right
                  (swap3StepMat_row_sum_range_le_eight _ _ _ _ _) (by norm_num)
            _ = 64 := by norm_num
        have hR12_c : R12 (a₀ + 1) ≤ (43 / 50 : ℝ) * 64 := by
          calc R12 (a₀ + 1) ≤ ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), swap3StepMat L ξ (r₀ + 1) (a₀ + 1) a₂ * 8 :=
                Finset.sum_le_sum fun a₂ _ => mul_le_mul_of_nonneg_left
                  (swap3StepMat_row_sum_range_le_eight _ _ _ _ _) (swap3StepMat_nonneg _ _ _ _ _)
            _ = (∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), swap3StepMat L ξ (r₀ + 1) (a₀ + 1) a₂) * 8 :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ ((43 / 50 : ℝ) * 8) * 8 := mul_le_mul_of_nonneg_right hrow1_c (by norm_num)
            _ = (43 / 50 : ℝ) * 64 := by norm_num
        have ha1_mem : a₀ + 1 ∈ Finset.range (3 * (r₀ + 1) + 1) := Finset.mem_range.mpr (by omega)
        have hw1_ge2 : (2 : ℝ) ≤ swap3StepMat L ξ r₀ a₀ (a₀ + 1) := by
          rw [swap3StepMat_add_one_of_cushioned hcush0 ξ]
          exact three_mul_norm_stateFactor1_ge_two_of_small (by omega) ξ hsmall
        have hsum0 := swap3StepMat_row_sum_range_le_eight L ξ r₀ a₀ (3 * (r₀ + 1) + 1)
        have hsplit : ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1), swap3StepMat L ξ r₀ a₀ a₁ * R12 a₁ ≤
            64 * (∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1), swap3StepMat L ξ r₀ a₀ a₁) -
              (448 / 50 : ℝ) * swap3StepMat L ξ r₀ a₀ (a₀ + 1) :=
          sum_weighted_drop_le ha1_mem
            (fun a₁ _ => swap3StepMat_nonneg _ _ _ _ _)
            hR12_le
            (by linarith only [hR12_c])
        exact cone_case3_arith hsum0 hw1_ge2 hsplit
    · have hstep0 := dual_valuation_row_sum_any_le_43_div_50 (S := 3 * (r₀ + 1) + 1)
        (by omega : 3 * r₀ < L) hcush0 ξ hdvd3
      have h12 : ∀ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1),
          ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1),
            swap3StepMat L ξ (r₀ + 1) a₁ a₂ *
              ∑ a₃ ∈ Finset.range S, swap3StepMat L ξ (r₀ + 2) a₂ a₃ ≤ 64 := by
        intro a₁ _
        calc _ ≤ ∑ a₂ ∈ Finset.range (3 * (r₀ + 2) + 1), swap3StepMat L ξ (r₀ + 1) a₁ a₂ * 8 :=
              Finset.sum_le_sum fun a₂ _ => mul_le_mul_of_nonneg_left
                (swap3StepMat_row_sum_range_le_eight _ _ _ _ _) (swap3StepMat_nonneg _ _ _ _ _)
          _ ≤ 8 * 8 := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right
                (swap3StepMat_row_sum_range_le_eight _ _ _ _ _) (by norm_num)
          _ = 64 := by norm_num
      calc _ ≤ ∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1), swap3StepMat L ξ r₀ a₀ a₁ * 64 :=
            Finset.sum_le_sum fun a₁ ha₁ => mul_le_mul_of_nonneg_left (h12 a₁ ha₁)
              (swap3StepMat_nonneg _ _ _ _ _)
        _ = (∑ a₁ ∈ Finset.range (3 * (r₀ + 1) + 1), swap3StepMat L ξ r₀ a₀ a₁) * 64 :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ ((43 / 50 : ℝ) * 8) * 64 := by nlinarith
        _ ≤ 399 / 400 * 512 := by norm_num

/-! ## 4. Width-`6` `3`-Step Meander Boundary Strip & Foster-Lyapunov Cone Inequality -/

/-- Every `3`-step meander boundary strip `2 ^ (3 * r₀) < 3 ^ a ∧ 3 ^ a ≤ 2 ^ (3 * (r₀ + 2) + 2)`
contains **at most `6`** integers `a` (`3 ^ 6 = 729 > 256 = 2 ^ 8`). -/
theorem three_step_meander_strip_card_le_six (r₀ : ℕ) :
    ((Finset.range (3 * r₀ + 9)).filter
      (fun a => 2 ^ (3 * r₀) < 3 ^ a ∧ 3 ^ a ≤ 2 ^ (3 * (r₀ + 2) + 2))).card ≤ 6 := by
  let S := (Finset.range (3 * r₀ + 9)).filter
    (fun a => 2 ^ (3 * r₀) < 3 ^ a ∧ 3 ^ a ≤ 2 ^ (3 * (r₀ + 2) + 2))
  change S.card ≤ 6
  by_contra hgt
  have hge7 : 7 ≤ S.card := by omega
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let a_min := S.min' hne
  let a_max := S.max' hne
  have hmin_mem : a_min ∈ S := Finset.min'_mem S hne
  have hmax_mem : a_max ∈ S := Finset.max'_mem S hne
  have hsub : S ⊆ Finset.Icc a_min a_max := fun a ha =>
    Finset.mem_Icc.mpr ⟨Finset.min'_le S a ha, Finset.le_max' S a ha⟩
  have hcard_le := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard_le
  have hgap : a_min + 6 ≤ a_max := by omega
  have hlo : 2 ^ (3 * r₀) < 3 ^ a_min := ((Finset.mem_filter.mp hmin_mem).2).1
  have hhi : 3 ^ a_max ≤ 2 ^ (3 * (r₀ + 2) + 2) := ((Finset.mem_filter.mp hmax_mem).2).2
  have hpow3 : 729 * 3 ^ a_min ≤ 3 ^ a_max := by
    calc 729 * 3 ^ a_min = 3 ^ (a_min + 6) := by rw [pow_add]; ring
      _ ≤ 3 ^ a_max := Nat.pow_le_pow_right (by decide) hgap
  have hpow2 : 2 ^ (3 * (r₀ + 2) + 2) = 256 * 2 ^ (3 * r₀) := by
    rw [show 3 * (r₀ + 2) + 2 = 3 * r₀ + 8 by omega, pow_add]; ring
  omega

/-- Partitioning `Finset.range (3 * r₀ + 1)` into contracting cushioned interior (`¬(27 ∣ srem)`) vs
residual corridor/strip establishes the `3`-step Foster-Lyapunov cone inequality on `dpBlock`. -/
theorem foster_lyapunov_three_step_dpBlock_bound {L r₀ S : ℕ} (hrL2 : 3 * (r₀ + 2) < L)
    (ξ : ZMod (2 ^ L)) :
    let GoodSet := (Finset.range (3 * r₀ + 1)).filter
      (fun a₀ => IsThreeStepCushioned r₀ a₀ ∧ ¬ ((27 : ℤ) ∣ srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)))
    let CorridorOrStripSet := (Finset.range (3 * r₀ + 1)).filter
      (fun a₀ => ¬ (IsThreeStepCushioned r₀ a₀ ∧ ¬ ((27 : ℤ) ∣ srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀))))
    ∑ a₃ ∈ Finset.range S, dpBlock L ξ (r₀ + 3) a₃ ≤
      (399 / 400 : ℝ) * 512 * (∑ a₀ ∈ GoodSet, dpBlock L ξ r₀ a₀) +
        512 * (∑ a₀ ∈ CorridorOrStripSet, dpBlock L ξ r₀ a₀) := by
  intro GoodSet CorridorOrStripSet
  have heq_dp : ∑ a₃ ∈ Finset.range S, dpBlock L ξ (r₀ + 3) a₃ =
      ∑ a₀ ∈ Finset.range (3 * r₀ + 1),
        dpBlock L ξ r₀ a₀ * ∑ a₃ ∈ Finset.range S, swap3ThreeStepMat L ξ r₀ a₀ a₃ := by
    simp_rw [dpBlock_add_three_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₀ _ => (Finset.mul_sum _ _ _).symm
  have hpart : ∀ f : ℕ → ℝ,
      ∑ a₀ ∈ Finset.range (3 * r₀ + 1), f a₀ =
        (∑ a₀ ∈ GoodSet, f a₀) + ∑ a₀ ∈ CorridorOrStripSet, f a₀ := by
    intro f
    exact (Finset.sum_filter_add_sum_filter_not (Finset.range (3 * r₀ + 1))
      (fun a₀ => IsThreeStepCushioned r₀ a₀ ∧
        ¬ ((27 : ℤ) ∣ srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀))) f).symm
  rw [heq_dp, hpart]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a₀ ha₀ => ?_
    have hm := Finset.mem_filter.mp ha₀
    have ha_le : a₀ ≤ 3 * r₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm.1)
    have hcone := three_step_cushioned_cone_contraction_le_399_div_400 (S := S) hrL2 ha_le
      hm.2.1 ξ hm.2.2
    have hrow_le : ∑ a₃ ∈ Finset.range S, swap3ThreeStepMat L ξ r₀ a₀ a₃ ≤ (399 / 400 : ℝ) * 512 := by
      linarith
    have hdp_nn := dpBlock_nonneg L ξ r₀ a₀
    rw [mul_comm ((399 / 400 : ℝ) * 512)]
    exact mul_le_mul_of_nonneg_left hrow_le hdp_nn
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a₀ _ => ?_
    have hrow_le := swap3ThreeStepMat_row_sum_le_512 L r₀ a₀ S ξ
    have hdp_nn := dpBlock_nonneg L ξ r₀ a₀
    rw [mul_comm (512 : ℝ)]
    exact mul_le_mul_of_nonneg_left hrow_le hdp_nn

end CollatzAnalytic.MultiStepMeanderConeContractionCore

-- APAF Bioinformatics | MultiStepMeanderConeContractionCore.lean | Approved | 2026-12-11
