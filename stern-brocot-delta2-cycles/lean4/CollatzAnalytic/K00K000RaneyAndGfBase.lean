/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.K00K000StarsAndBarsBase

/-!
# Exact 2D `(k_00, k_000)` Closed Forms, Rational GF Bounds & Zero-Shift Raney (`#621` Base 1b)

Proves the exact stars-and-bars closed forms, rational generating-function upper bounds, and
zero-shift Raney cyclic-shift lower bounds on actual unweighted `C_L`:

1. `slice2D_three_state_closed_form`, `exact_k00k000_slice_end1_card`,
   `exact_k00k000_slice_card`, `exact_no000_slice_card`, `exact_no000_slice_end1_card`.
2. `no000_slice_card_le_two_var_rat` and `k00k000_slice_card_le_three_var_rat`.
3. `raney_k00k000_slice_ballot_card_le` and projections to `no000BallotFinset`,
   `no000BoundaryFinset`, `k00k000WedgeBallotFinset`, and pruned boundary slices.

Honest scope: foundational base for `#621`; does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.K00K000RaneyAndGfBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.BallotShellParsevalBase
open CollatzAnalytic.BallotSlackConcentrationBase
open CollatzAnalytic.SturmianFreeDepthDiamondSupermartingaleBase
open CollatzAnalytic.PrunedBoundaryRigidityBase
open CollatzAnalytic.BoundedZeroZeroStarsAndBarsBase
open CollatzAnalytic.K00CyclicShiftAndBinomLowerBase
open CollatzAnalytic.K00K000StarsAndBarsBase

/-! ## 1. Exact 3-State Stars-and-Bars Closed Forms -/

private lemma finOnes_eq_n_imp_all_true {n : ℕ} {w : Fin n → Bool} (ho : finOnes n w = n) :
    w = fun _ => true := by
  funext i; by_contra hne
  have hf : w i = false := Bool.eq_false_iff.mpr hne
  have hlt : finOnes n w < n := by
    change (Finset.filter (fun j => extWord n w j = true) (Finset.range n)).card < n
    rw [show ((Finset.range n).filter (fun j => extWord n w j = true)).card =
        ∑ j ∈ Finset.range n, (if extWord n w j then 1 else 0) by simp [Finset.sum_boole]]
    have hl : ∑ j ∈ Finset.range n, (if extWord n w j then 1 else 0) < ∑ _j ∈ Finset.range n, 1 :=
      Finset.sum_lt_sum (fun j _ => by cases extWord n w j <;> simp)
        ⟨i.val, Finset.mem_range.mpr i.isLt, by simp [extWord, i.isLt, hf]⟩
    simpa [Finset.sum_const, Finset.card_range] using hl
  omega

private lemma slice2D_three_state_closed_form :
    ∀ L m k₂ k₃ : ℕ, 1 ≤ L → m < L →
      (slice2DEnd1 L m k₂ k₃).card = fEnd1 L m k₂ k₃ ∧
      (slice2DEnd01 L m k₂ k₃).card = fEnd01 L m k₂ k₃ ∧
      (slice2DEnd00 L m k₂ k₃).card = fEnd00 L m k₂ k₃ := by
  intro L
  induction L with
  | zero => intro _ _ _ h; omega
  | succ n ih =>
      intro m k₂ k₃ _ hm
      by_cases hn0 : n = 0
      · subst hn0; have hm0 : m = 0 := by omega
        subst hm0
        refine ⟨?_, ?_, ?_⟩
        · unfold slice2DEnd1; simp only [show 1 ≤ 1 by omega, ↓reduceDIte]
          have : (k00k000Slice 1 0 k₂ k₃).filter (fun w => w ⟨0, by omega⟩ = true) = ∅ := by
            ext w; simp only [Finset.mem_filter, k00k000Slice, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false]
            rintro ⟨⟨ho, _, _⟩, h0⟩
            have hw : w = fun _ => true := by funext i; fin_cases i; exact h0
            subst hw; have : finOnes 1 (fun _ => true) = 1 := by decide
            omega
          rw [this, Finset.card_empty]; unfold fEnd1
          by_cases hk2 : k₂ = 0
          · subst hk2; by_cases hk3 : k₃ = 0 <;> simp [hk3]
          · simp only [hk2, ↓reduceIte, Nat.sub_zero]
            by_cases hk3 : k₃ < k₂
            · rw [show 1 - k₂ = 0 by omega, Nat.choose_eq_zero_of_lt (show 0 < k₂ - k₃ by omega)]; simp
            · rw [Nat.choose_eq_zero_of_lt (show k₂ - 1 < k₃ by omega)]; simp
        · unfold slice2DEnd01; simp only [show 1 ≤ 1 by omega, show ¬ (2 ≤ 1) by omega, ↓reduceDIte, and_true]
          by_cases hc : k₂ = 0 ∧ k₃ = 0
          · rcases hc with ⟨rfl, rfl⟩
            have : (k00k000Slice 1 0 0 0).filter (fun w => w ⟨0, by omega⟩ = false) = {fun _ => false} := by
              ext w; simp only [Finset.mem_filter, k00k000Slice, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨_, h0⟩; funext i; fin_cases i; exact h0
              · intro hw; subst hw; refine ⟨⟨?_, ?_, ?_⟩, rfl⟩ <;> decide
            rw [this, Finset.card_singleton]; simp [fEnd01]
          · have : (k00k000Slice 1 0 k₂ k₃).filter (fun w => w ⟨0, by omega⟩ = false) = ∅ := by
              ext w; simp only [Finset.mem_filter, k00k000Slice, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]
              rintro ⟨⟨_, h2c, h3c⟩, h0⟩
              have hw : w = fun _ => false := by funext i; fin_cases i; exact h0
              subst hw
              have h2' : countZeroZero 1 (fun _ => false) = 0 := by decide
              have h3' : countZeroZeroZero 1 (fun _ => false) = 0 := by decide
              exact hc ⟨by omega, by omega⟩
            rw [this, Finset.card_empty]; unfold fEnd01
            by_cases hk2 : k₂ = 0
            · subst hk2; have hk3 : k₃ ≠ 0 := fun h => hc ⟨rfl, h⟩; simp [hk3]
            · simp [hk2]
        · simp [slice2DEnd00, fEnd00]
      · have hn1 : 1 ≤ n := by omega
        refine ⟨?_, ?_, ?_⟩
        · rw [slice2DEnd1_succ hn1]
          by_cases hm0 : m = 0
          · subst hm0; simp only [↓reduceIte, fEnd1]
            by_cases hk2 : k₂ = 0
            · subst hk2; by_cases hk3 : k₃ = 0
              · subst hk3; simp [Nat.choose_eq_zero_of_lt (show 0 < n + 1 by omega)]
              · simp [hk3]
            · simp only [hk2, ↓reduceIte]
              by_cases hz : n + 1 - k₂ = 0
              · have hgt : k₂ - 1 < k₃ ∨ 0 < k₂ - k₃ := by omega
                rw [Nat.sub_zero, hz]
                rcases hgt with hlt | hpos
                · simp [Nat.choose_eq_zero_of_lt hlt]
                · simp [Nat.choose_eq_zero_of_lt hpos]
              · simp [Nat.choose_eq_zero_of_lt (show 0 < n + 1 - k₂ by omega)]
          · simp only [hm0, ↓reduceIte]
            by_cases hmn : m < n
            · have ⟨h1, h2, h3⟩ := ih (m - 1) k₂ k₃ hn1 (by omega)
              rw [slice2D_partition hn1, h1, h2, h3, pascal_fEnd_sum n (m - 1) k₂ k₃ hn1 (by omega)]
              unfold fEnd1
              rw [show m - 1 + 1 = m by omega, show n - (m - 1) = n + 1 - m by omega]
            · have hmeq : m = n := by omega
              subst m
              have htot : (k00k000Slice n (n - 1) k₂ k₃).card = if k₂ = 0 ∧ k₃ = 0 then n else 0 := by
                have ⟨h1, h2, h3⟩ := ih (n - 1) k₂ k₃ hn1 (by omega)
                rw [slice2D_partition hn1, h1, h2, h3, pascal_fEnd_sum n (n - 1) k₂ k₃ hn1 (by omega)]
                rw [show n - (n - 1) = 1 by omega]
                by_cases hk2 : k₂ = 0
                · subst hk2; by_cases hk3 : k₃ = 0
                  · subst hk3; simp; omega
                  · simp [hk3]
                · simp only [hk2, false_and, ↓reduceIte]
                  rw [show 1 - k₂ = 0 by omega]
                  by_cases hk3 : k₃ < k₂
                  · simp [Nat.choose_eq_zero_of_lt (show 0 < k₂ - k₃ by omega)]
                  · simp [Nat.choose_eq_zero_of_lt (show k₂ - 1 < k₃ by omega)]
              rw [htot]; unfold fEnd1
              by_cases hk2 : k₂ = 0
              · subst hk2; by_cases hk3 : k₃ = 0 <;> simp [hk3, show n + 1 - n = 1 by omega]
              · simp only [hk2, false_and, ↓reduceIte]
                rw [show n + 1 - n - k₂ = 0 by omega]
                by_cases hk3 : k₃ < k₂
                · simp [Nat.choose_eq_zero_of_lt (show 0 < k₂ - k₃ by omega)]
                · simp [Nat.choose_eq_zero_of_lt (show k₂ - 1 < k₃ by omega)]
        · rw [slice2DEnd01_succ hn1]
          by_cases hmn : m < n
          · rw [(ih m k₂ k₃ hn1 hmn).1]; unfold fEnd1 fEnd01
            by_cases hk2 : k₂ = 0
            · subst hk2; simp [show n + 1 - m - 1 = n - m by omega]
            · simp only [hk2, ↓reduceIte]
              by_cases hle : n + 1 - m ≤ k₂
              · rw [ite_eq_left hle, show n - m - k₂ = 0 by omega]
                by_cases hk3 : k₃ < k₂
                · simp [Nat.choose_eq_zero_of_lt (show 0 < k₂ - k₃ by omega)]
                · simp [Nat.choose_eq_zero_of_lt (show k₂ - 1 < k₃ by omega)]
              · rw [ite_eq_right hle, show n + 1 - m - k₂ - 1 = n - m - k₂ by omega]
          · have hmeq : m = n := by omega
            subst m
            have he1 : (slice2DEnd1 n n k₂ k₃).card = if k₂ = 0 ∧ k₃ = 0 then 1 else 0 := by
              unfold slice2DEnd1; simp only [hn1, ↓reduceDIte]
              have hones_t : finOnes n (fun _ => true) = n := by
                unfold finOnes
                have : ∀ r ≤ n, onesTotal r (extWord n (fun _ => true)) = r := fun r hr => by
                  induction r with
                  | zero => rfl
                  | succ j ihj =>
                      rw [onesTotal_succ, ihj (by omega),
                        show extWord n (fun _ => true) j = true by simp [extWord, show j < n by omega]]
                      simp
                exact this n le_rfl
              have h2_t : countZeroZero n (fun _ => true) = 0 := by
                unfold countZeroZero; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro i hi; have hlt : i + 1 < n := by have := Finset.mem_range.mp hi; omega
                simp [hlt]
              have h3_t : countZeroZeroZero n (fun _ => true) = 0 := by
                unfold countZeroZeroZero; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro i hi; have hlt : i + 2 < n := by have := Finset.mem_range.mp hi; omega
                simp [hlt]
              by_cases hc : k₂ = 0 ∧ k₃ = 0
              · rcases hc with ⟨rfl, rfl⟩
                have hs : (k00k000Slice n n 0 0).filter (fun w => w ⟨n - 1, by omega⟩ = true) =
                    {fun _ => true} := by
                  ext w; simp only [Finset.mem_filter, k00k000Slice, Finset.mem_univ, true_and, Finset.mem_singleton]
                  exact ⟨fun ⟨⟨ho, _, _⟩, _⟩ => finOnes_eq_n_imp_all_true ho,
                    fun hw => by subst hw; exact ⟨⟨hones_t, h2_t, h3_t⟩, rfl⟩⟩
                rw [hs, Finset.card_singleton]; simp
              · simp only [hc, ↓reduceIte]
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro w hw _; have ⟨ho, h2c, h3c⟩ := (Finset.mem_filter.mp hw).2
                rw [finOnes_eq_n_imp_all_true ho] at h2c h3c; exact hc ⟨by omega, by omega⟩
            rw [he1]; unfold fEnd01
            by_cases hk2 : k₂ = 0
            · subst hk2; by_cases hk3 : k₃ = 0 <;> simp [hk3]
            · simp [hk2]
        · rw [slice2DEnd00_succ hn1]
          by_cases hk2 : k₂ = 0
          · subst hk2; simp [fEnd00]
          · simp only [hk2, ↓reduceIte]
            by_cases hmn : m < n
            · have hA := (ih m (k₂ - 1) k₃ hn1 hmn).2.1
              have hB : (if k₃ = 0 then 0 else (slice2DEnd00 n m (k₂ - 1) (k₃ - 1)).card) =
                  if k₃ = 0 then 0 else fEnd00 n m (k₂ - 1) (k₃ - 1) := by
                by_cases hk3 : k₃ = 0 <;> simp [hk3, (ih m (k₂ - 1) (k₃ - 1) hn1 hmn).2.2]
              rw [hA, hB]; unfold fEnd01 fEnd00
              by_cases hle : n + 1 - m ≤ k₂
              · simp only [hk2, hle, false_or, ↓reduceIte]
                by_cases hk21 : k₂ = 1
                · subst hk21; omega
                · have hle' : n - m ≤ k₂ - 1 := by omega
                  simp [show k₂ - 1 ≠ 0 by omega, hle']
              · simp only [hk2, hle, false_or, ↓reduceIte]
                by_cases hk21 : k₂ = 1
                · subst hk21; simp only [Nat.sub_self, ↓reduceIte]
                  by_cases hk3 : k₃ = 0
                  · subst hk3; simp [show n + 1 - m - 1 - 1 = n - m - 1 by omega]
                  · simp [hk3, Nat.choose_eq_zero_of_lt (show 0 < k₃ by omega)]
                · have hnot' : ¬ (n - m ≤ k₂ - 1) := by omega
                  simp only [show k₂ - 1 ≠ 0 by omega, hnot', false_or, ↓reduceIte]
                  have hzn : n - m - (k₂ - 1) - 1 = n + 1 - m - k₂ - 1 := by omega
                  have hdk : k₂ - 1 - k₃ = k₂ - k₃ - 1 := by omega
                  rw [hzn, hdk]
                  by_cases hk3 : k₃ = 0
                  · subst hk3; simp [show k₂ - 1 - 1 = k₂ - 2 by omega]
                  · simp only [hk3, ↓reduceIte]
                    rw [show k₂ - 1 - (k₃ - 1) - 1 = k₂ - k₃ - 1 by omega, ← mul_add]
                    congr 1
                    have hp := Nat.choose_succ_succ (k₂ - 2) (k₃ - 1)
                    simp only [Nat.succ_eq_add_one] at hp
                    rw [show k₂ - 2 + 1 = k₂ - 1 by omega, show k₃ - 1 + 1 = k₃ by omega] at hp
                    rw [show k₂ - 1 - 1 = k₂ - 2 by omega]
                    linarith
            · have hmeq : m = n := by omega
              subst m
              have h01_e : slice2DEnd01 n n (k₂ - 1) k₃ = ∅ := by
                ext w; simp only [slice2DEnd01, hn1, ↓reduceDIte, Finset.mem_filter,
                  k00k000Slice, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                rintro ⟨⟨ho, _, _⟩, hl, _⟩
                have htrue := congrFun (finOnes_eq_n_imp_all_true ho) ⟨n - 1, by omega⟩
                simp_all
              have h00_e : slice2DEnd00 n n (k₂ - 1) (k₃ - 1) = ∅ := by
                by_cases h2 : 2 ≤ n
                · ext w; simp only [slice2DEnd00, h2, ↓reduceDIte, Finset.mem_filter,
                    k00k000Slice, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
                  rintro ⟨⟨ho, _, _⟩, hl, _⟩
                  have htrue := congrFun (finOnes_eq_n_imp_all_true ho) ⟨n - 1, by omega⟩
                  simp_all
                · simp [slice2DEnd00, h2]
              rw [h01_e, h00_e]; simp [fEnd00, hk2]

/-- Exact cardinality of `slice2DEnd1 L m k₂ k₃` for all `L ≥ 1, m < L`. -/
theorem exact_k00k000_slice_end1_card {L m k₂ k₃ : ℕ} (hL : 1 ≤ L) (hm : m < L) :
    (slice2DEnd1 L m k₂ k₃).card =
      if k₂ = 0 then (if k₃ = 0 then Nat.choose m (L - m) else 0)
      else Nat.choose m (L - m - k₂) * Nat.choose (L - m - k₂) (k₂ - k₃) * Nat.choose (k₂ - 1) k₃ :=
  (slice2D_three_state_closed_form L m k₂ k₃ hL hm).1

/-- Exact 3-binomial stars-and-bars cardinality of `k00k000Slice L m k₂ k₃` (`L ≥ 1, m < L`). -/
theorem exact_k00k000_slice_card {L m k₂ k₃ : ℕ} (hL : 1 ≤ L) (hm : m < L) :
    (k00k000Slice L m k₂ k₃).card =
      if k₂ = 0 then (if k₃ = 0 then Nat.choose (m + 1) (L - m) else 0)
      else Nat.choose (m + 1) (L - m - k₂) * Nat.choose (L - m - k₂) (k₂ - k₃) * Nat.choose (k₂ - 1) k₃ := by
  have ⟨h1, h2, h3⟩ := slice2D_three_state_closed_form L m k₂ k₃ hL hm
  rw [slice2D_partition hL, h1, h2, h3, pascal_fEnd_sum L m k₂ k₃ hL hm]

/-- Exact 2-binomial stars-and-bars cardinality of `000`-free slices (`k₃ = 0`, all `k₂ : ℕ`). -/
theorem exact_no000_slice_card {L m k₂ : ℕ} (hL : 1 ≤ L) (hm : m < L) :
    (k00k000Slice L m k₂ 0).card =
      Nat.choose (m + 1) (L - m - k₂) * Nat.choose (L - m - k₂) k₂ := by
  rw [exact_k00k000_slice_card hL hm]
  by_cases hk2 : k₂ = 0 <;> simp [hk2]

/-- Exact 2-binomial stars-and-bars cardinality of `000`-free words ending in `true`. -/
theorem exact_no000_slice_end1_card {L m k₂ : ℕ} (hL : 1 ≤ L) (hm : m < L) :
    (slice2DEnd1 L m k₂ 0).card =
      Nat.choose m (L - m - k₂) * Nat.choose (L - m - k₂) k₂ := by
  rw [exact_k00k000_slice_end1_card hL hm]
  by_cases hk2 : k₂ = 0 <;> simp [hk2]

/-! ## 2. Generating-Function Rational Upper Bounds -/

private lemma choose_le_one_add_pow_div {N r : ℕ} {x : ℝ} (hx : 0 < x) :
    (Nat.choose N r : ℝ) ≤ (1 + x) ^ N / x ^ r := by
  by_cases hr : r ≤ N
  · rw [le_div_iff₀ (pow_pos hx r)]
    have hsum : (1 + x) ^ N = ∑ j ∈ Finset.range (N + 1), (Nat.choose N j : ℝ) * x ^ j := by
      rw [show 1 + x = x + 1 by ring, add_pow]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]
    exact Finset.single_le_sum (f := fun j => (Nat.choose N j : ℝ) * x ^ j)
      (fun _ _ => by positivity) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega : N < r)]; simp; positivity

lemma no000_slice_card_le_two_var_rat {L m k₂ : ℕ} (hL : 1 ≤ L) (hm : m < L)
    {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) :
    ((k00k000Slice L m k₂ 0).card : ℝ) ≤
      (1 + x₁) ^ (m + 1) * (1 + x₂) ^ (L - m - k₂) / (x₁ ^ (L - m - k₂) * x₂ ^ k₂) := by
  rw [exact_no000_slice_card hL hm]; push_cast
  have h1 := choose_le_one_add_pow_div (N := m + 1) (r := L - m - k₂) hx₁
  have h2 := choose_le_one_add_pow_div (N := L - m - k₂) (r := k₂) hx₂
  exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)

lemma k00k000_slice_card_le_three_var_rat {L m k₂ k₃ : ℕ} (hL : 1 ≤ L) (hm : m < L)
    {x₁ x₂ v : ℝ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hv : 0 < v) :
    ((k00k000Slice L m k₂ k₃).card : ℝ) ≤
      (1 + x₁) ^ (m + 1) * (1 + x₂) ^ (L - m - k₂) * (1 + v) ^ k₂ /
        (x₁ ^ (L - m - k₂) * x₂ ^ (k₂ - k₃) * v ^ k₃) := by
  rw [exact_k00k000_slice_card hL hm]
  by_cases hk2 : k₂ = 0
  · subst hk2; by_cases hk3 : k₃ = 0
    · subst hk3; simp only [↓reduceIte, Nat.sub_zero, pow_zero, mul_one]
      have h1 := choose_le_one_add_pow_div (N := m + 1) (r := L - m) hx₁
      have h2 : (1 : ℝ) ≤ (1 + x₂) ^ (L - m) := one_le_pow₀ (by linarith)
      calc (Nat.choose (m + 1) (L - m) : ℝ)
          ≤ (1 + x₁) ^ (m + 1) / x₁ ^ (L - m) := h1
        _ ≤ (1 + x₁) ^ (m + 1) * (1 + x₂) ^ (L - m) / x₁ ^ (L - m) :=
            div_le_div_of_nonneg_right
              (le_mul_of_one_le_right (by positivity) h2) (by positivity)
    · simp [hk3]; positivity
  · simp only [hk2, ↓reduceIte]; push_cast
    have h1 := choose_le_one_add_pow_div (N := m + 1) (r := L - m - k₂) hx₁
    have h2 := choose_le_one_add_pow_div (N := L - m - k₂) (r := k₂ - k₃) hx₂
    have hch_le : Nat.choose (k₂ - 1) k₃ ≤ Nat.choose k₂ k₃ := by
      cases k₃ with
      | zero => simp
      | succ j =>
          have hp := Nat.choose_succ_succ (k₂ - 1) j
          simp only [Nat.succ_eq_add_one] at hp
          rw [show k₂ - 1 + 1 = k₂ by omega] at hp; omega
    have h3 : (Nat.choose (k₂ - 1) k₃ : ℝ) ≤ (1 + v) ^ k₂ / v ^ k₃ :=
      (by exact_mod_cast hch_le : (Nat.choose (k₂ - 1) k₃ : ℝ) ≤ (Nat.choose k₂ k₃ : ℝ)).trans
        (choose_le_one_add_pow_div (N := k₂) (r := k₃) hv)
    exact (mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by positivity) (by positivity)).trans_eq
      (by ring)

/-! ## 3. Zero-Shift Raney Cyclic-Shift Lower Bounds via `slice2DEnd1` -/

/-- **Zero-shift Raney lower bound:** every word in `slice2DEnd1 L m k₂ k₃` ends in `true`, so
any cyclic rotation keeps `cycZeroZero = countZeroZero` and `cycZeroZeroZero = countZeroZeroZero`,
and the ballot rotation starts with `true`, preserving both linear counts **exactly**. -/
theorem raney_k00k000_slice_ballot_card_le {L m k₂ k₃ : ℕ} (hL : 1 ≤ L) (hgt : 2 ^ L < 3 ^ m) :
    (slice2DEnd1 L m k₂ k₃).card ≤
      L * ((ballotFinset 0 0 L).filter
        (fun w => finOnes L w = m ∧ countZeroZero L w = k₂ ∧ countZeroZeroZero L w = k₃)).card := by
  let target := (ballotFinset 0 0 L).filter
    (fun w => finOnes L w = m ∧ countZeroZero L w = k₂ ∧ countZeroZeroZero L w = k₃)
  have hsub : slice2DEnd1 L m k₂ k₃ ⊆
      ((Finset.univ : Finset (Fin L)) ×ˢ target).image
        (fun ku => rotWord L hL ⟨(L - ku.1.val) % L, Nat.mod_lt _ (by omega)⟩ ku.2) := by
    intro w hw
    unfold slice2DEnd1 at hw; simp only [hL, ↓reduceDIte] at hw
    rcases Finset.mem_filter.mp hw with ⟨hsw, hlast⟩
    rcases Finset.mem_filter.mp hsw with ⟨_, hwm, hwk2, hwk3⟩
    obtain ⟨k, hk⟩ := exists_rotWord_mem_ballotFinset hL hgt hwm
    set wr := rotWord L hL k w
    have hwr_head : wr ⟨0, by omega⟩ = true := ballotFinset_head_true hL hk
    have hrm : finOnes L wr = m := (finOnes_rotWord L hL k w).trans hwm
    have hrk2 : countZeroZero L wr = k₂ := by
      rw [countZeroZero_eq_cyc_of_end_or_head_true hL (Or.inl hwr_head), cycZeroZero_rotWord,
        ← countZeroZero_eq_cyc_of_end_or_head_true hL (Or.inr hlast), hwk2]
    have hrk3 : countZeroZeroZero L wr = k₃ := by
      rw [countZeroZeroZero_eq_cyc_of_end_or_head_true hL (Or.inl hwr_head), cycZeroZeroZero_rotWord,
        ← countZeroZeroZero_eq_cyc_of_end_or_head_true hL (Or.inr hlast), hwk3]
    exact Finset.mem_image.mpr
      ⟨(k, wr), Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hk, hrm, hrk2, hrk3⟩⟩, rotWord_rotSub_rotWord L hL k w⟩
  calc (slice2DEnd1 L m k₂ k₃).card
      ≤ (((Finset.univ : Finset (Fin L)) ×ˢ target).image _).card := Finset.card_le_card hsub
    _ ≤ ((Finset.univ : Finset (Fin L)) ×ˢ target).card := Finset.card_image_le
    _ = L * target.card := by rw [Finset.card_product, Finset.card_fin]

theorem raney_no000BallotFinset_lower_bound {L m k₂ K₂ : ℕ} (hL : 1 ≤ L) (hgt : 2 ^ L < 3 ^ m)
    (hk₂ : k₂ ≤ K₂) :
    (slice2DEnd1 L m k₂ 0).card ≤ L * (no000BallotFinset L K₂).card :=
  (raney_k00k000_slice_ballot_card_le hL hgt).trans (Nat.mul_le_mul_left L (Finset.card_le_card fun w hw => by
    rcases Finset.mem_filter.mp hw with ⟨hb, _, h2c, h3c⟩
    exact Finset.mem_filter.mpr ⟨hb, h3c, by omega⟩))

theorem raney_no000BoundaryFinset_lower_bound {L k₂ K₂ : ℕ} (hL : 1 ≤ L) (hk₂ : k₂ ≤ K₂) :
    (slice2DEnd1 L (ballotMinM L) k₂ 0).card ≤ L * (no000BoundaryFinset L K₂).card :=
  (raney_k00k000_slice_ballot_card_le hL (two_pow_lt_three_pow_ballotMinM L)).trans
    (Nat.mul_le_mul_left L (Finset.card_le_card fun w hw => by
      rcases Finset.mem_filter.mp hw with ⟨hb, hm, h2c, h3c⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hb, h3c, by omega⟩, hm⟩))

theorem raney_k00k000WedgeBallotFinset_lower_bound {L m k₂ k₃ K₂ K₃ : ℕ} (hL : 1 ≤ L)
    (hgt : 2 ^ L < 3 ^ m) (hk₂ : k₂ ≤ K₂) (hk₃ : K₃ ≤ k₃) :
    (slice2DEnd1 L m k₂ k₃).card ≤ L * (k00k000WedgeBallotFinset L K₂ K₃).card :=
  (raney_k00k000_slice_ballot_card_le hL hgt).trans (Nat.mul_le_mul_left L (Finset.card_le_card fun w hw => by
    rcases Finset.mem_filter.mp hw with ⟨hb, _, h2c, h3c⟩
    exact Finset.mem_filter.mpr ⟨hb, by omega, by omega⟩))

/-- **Raney cyclic-shift lower bound on `000`-free pruned boundary slice (`isFreeDepth (L - 1) = false`).** -/
theorem raney_no000PrunedBoundary_lower_bound {L k₂ K₂ : ℕ} (hL : 2 ≤ L) (hk₂ : k₂ ≤ K₂)
    (hpruned : isFreeDepth (L - 1) = false) :
    (slice2DEnd1 (L - 1) (ballotMinM L - 1) k₂ 0).card ≤
      (L - 1) * ((prunedBoundaryFinset L).filter
        (fun w => countZeroZeroZero L w = 0 ∧ countZeroZero L w ≤ K₂)).card := by
  cases L with
  | zero => omega
  | succ n =>
    simp only [Nat.add_sub_cancel] at hpruned ⊢
    have hnot_free : ¬ (isFreeDepth n = true) := by rw [hpruned]; decide
    have hm_eq : ballotMinM (n + 1) = ballotMinM n + 1 := by
      rw [ballotMinM_succ_eq n, ite_eq_right hnot_free]
    have hprev_gt : 2 ^ n < 3 ^ (ballotMinM (n + 1) - 1) := by
      rw [show ballotMinM (n + 1) - 1 = ballotMinM n by omega]
      exact two_pow_lt_three_pow_ballotMinM n
    refine (raney_k00k000_slice_ballot_card_le (by omega : 1 ≤ n) hprev_gt).trans (Nat.mul_le_mul_left n ?_)
    set src := (ballotFinset 0 0 n).filter
      (fun u => finOnes n u = ballotMinM (n + 1) - 1 ∧ countZeroZero n u = k₂ ∧ countZeroZeroZero n u = 0)
    set dst := (prunedBoundaryFinset (n + 1)).filter
      (fun w => countZeroZeroZero (n + 1) w = 0 ∧ countZeroZero (n + 1) w ≤ K₂)
    let lift (u : Fin n → Bool) : Fin (n + 1) → Bool := Fin.snoc (α := fun _ => Bool) u true
    have hinj : Function.Injective lift := fun u₁ u₂ heq => funext fun j => by
      simpa [lift] using congrArg (fun f : Fin (n + 1) → Bool => f j.castSucc) heq
    rw [← Finset.card_image_of_injective src hinj]
    refine Finset.card_le_card fun w hw => ?_
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    rcases Finset.mem_filter.mp hu with ⟨hub, hum, h2u, h3u⟩
    have hones_w : finOnes (n + 1) (lift u) = ballotMinM (n + 1) := by
      change finOnes (n + 1) (snocWord u true) = ballotMinM (n + 1)
      rw [finOnes_snocWord, hum]; simp; omega
    have hzz_w : countZeroZero (n + 1) (lift u) = k₂ := by
      change countZeroZero (n + 1) (snocWord u true) = k₂
      rw [countZeroZero_snocWord (by omega : 1 ≤ n), h2u]; simp
    have hzzz_w : countZeroZeroZero (n + 1) (lift u) = 0 := by
      rw [countZeroZeroZero_snoc_true, h3u]
    have hlast_w : extWord (n + 1) (lift u) n = true := by
      simp only [extWord, show n < n + 1 by omega, ↓reduceDIte, lift]
      have : (⟨n, by omega⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
      rw [this, Fin.snoc_last]
    have hbal_w : lift u ∈ ballotFinset 0 0 (n + 1) := by
      simp only [ballotFinset, Finset.mem_filter, Finset.mem_univ, true_and, IsShiftedStrictBallot, zero_add] at hub ⊢
      intro s
      by_cases hs : s.val < n
      · have hpre : ∀ r ≤ n, onesTotal r (extWord (n + 1) (lift u)) = onesTotal r (extWord n u) := fun r hr => by
          induction r with
          | zero => rfl
          | succ j ih =>
              rw [onesTotal_succ, onesTotal_succ, ih (by omega)]
              have hj : j < n := by omega
              have h1' : extWord (n + 1) (lift u) j = u ⟨j, hj⟩ := by
                simp only [extWord, show j < n + 1 by omega, ↓reduceDIte, lift]
                have hj_eq : (⟨j, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨j, hj⟩ := Fin.ext rfl
                rw [hj_eq, Fin.snoc_castSucc]
              rw [h1', show extWord n u j = u ⟨j, hj⟩ by simp [extWord, hj]]
        rw [hpre (s.val + 1) (by omega)]; exact hub ⟨s.val, hs⟩
      · have hsn : s.val = n := by omega
        rw [hsn, show onesTotal (n + 1) (extWord (n + 1) (lift u)) = finOnes (n + 1) (lift u) from rfl, hones_w]
        exact two_pow_lt_three_pow_ballotMinM (n + 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hbal_w, hones_w, by simpa using hlast_w⟩,
      hzzz_w, by omega⟩

lemma no000BallotFinset_card_pos (L K₂ : ℕ) : 0 < (no000BallotFinset L K₂).card := by
  refine Finset.card_pos.mpr ⟨fun _ => true, ?_⟩
  have hbal : (fun _ : Fin L => true) ∈ ballotFinset 0 0 L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => ?_⟩
    have hg : ∀ j ≤ L, onesTotal j (extWord L (fun _ => true)) = j := fun j hj => by
      induction j with
      | zero => rfl
      | succ r ih =>
          rw [onesTotal_succ, ih (by omega),
            show extWord L (fun _ => true) r = true by simp [extWord, show r < L by omega]]
          simp
    simp only [zero_add]; rw [hg (s.val + 1) (by omega)]
    exact Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega)
  have h00 : countZeroZero L (fun _ => true) = 0 := by
    unfold countZeroZero; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi; have hlt : i + 1 < L := by have := Finset.mem_range.mp hi; omega
    simp [hlt]
  have h000 : countZeroZeroZero L (fun _ => true) = 0 := by
    unfold countZeroZeroZero; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi; have hlt : i + 2 < L := by have := Finset.mem_range.mp hi; omega
    simp [hlt]
  exact Finset.mem_filter.mpr ⟨hbal, h000, by omega⟩

end

end CollatzAnalytic.K00K000RaneyAndGfBase

/- APAF Bioinformatics | K00K000RaneyAndGfBase.lean | Approved | 2026-12-23 -/
