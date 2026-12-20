/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.BallotShellParsevalBase

/-!
# Universal `7/8` All-Frequency Spectral Gap & Top-2 Mellin Vanishing on `C_L` (`#609` Base 1)

Proves unconditionally (`0` extra axioms, zero `sorryAx`, zero `Lean.ofReduceBool`) on the
actual unweighted Collatz strict-ballot tree `C_L`:
1. **Theorem 1A (`norm_ballotNu_conductor_shell_le_marginal_bias`):**
   Non-negativity of `shellCountDiff L l m` and exact marginal-bias ceiling
   `‖ballotNu 0 0 L (2^(L - l) * r₀)‖ ≤ (shellN1 L l - shellN0 L l) / ballotCount 0 0 L`
   for every `1 ≤ l ≤ L` and odd `r₀` (specialising to the exact boundary-slice fraction at `l = L`).
2. **Theorem 1B (`shellN1_le_fifteen_mul_shellN0` & `universal_seven_eighths_spectral_gap_all_nontrivial`):**
   The `u · 111` `7`-to-`1` boundary-to-interior injection combined with `#602`'s
   `ballotCount_succ_m_le_eight_mul` gives `shellN1 L l ≤ 15 * shellN0 L l` and hence
   **`‖ballotNu 0 0 L r‖ ≤ 7 / 8`** for **all** `3 ≤ L` and **all** `2^L - 4` non-trivial
   frequencies `r : ZMod (2 ^ L)` with `¬ (2 ^ (L - 2) ∣ r.val)`.
3. **Theorem 1C (`zPreimage_mod_four_eq_three` & `actual_ballot_top_two_mellin_conductor_vanishing`):**
   Every `w ∈ C_L` (`L ≥ 2`) satisfies `zPreimage L w ≡ 3 (mod 4)`, giving exact quarter-periodicity
   of `‖ballotNu 0 0 L r‖` and exact vanishing of the Dirichlet-Mellin transform on all
   multiplicative characters of top two conductors `2^L` and `2^(L - 1)`.
-/

namespace CollatzAnalytic.UniversalAllFrequencySpectralGapAndMellinBase

noncomputable section

open scoped BigOperators Classical
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.TwoAdicFourierTransferAndOddShellBase
open CollatzAnalytic.BallotPrunedTreeTransferAndForkAnnihilationBase
open CollatzAnalytic.AdelicPrefixSuffixSplittingBase
open CollatzAnalytic.BallotShellParsevalBase

/-! ## 1. Theorem 1A: Shell Marginal Counts & Exact Bias Ceiling -/

/-- Total `1`-branch completion count at depth `l` in `C_L`. -/
def shellN1 (L l : ℕ) : ℕ :=
  ∑ w' ∈ ballotFinset 0 0 (l - 1),
    if 2 ^ l < 3 ^ (finOnes (l - 1) w' + 1) then
      ballotCount l (finOnes (l - 1) w' + 1) (L - l)
    else 0

/-- Total `0`-branch completion count at depth `l` in `C_L`. -/
def shellN0 (L l : ℕ) : ℕ :=
  ∑ w' ∈ ballotFinset 0 0 (l - 1),
    if 2 ^ l < 3 ^ (finOnes (l - 1) w') then
      ballotCount l (finOnes (l - 1) w') (L - l)
    else 0

lemma shellCountDiff_nonneg (L l m : ℕ) : 0 ≤ shellCountDiff L l m := by
  unfold shellCountDiff
  by_cases h0 : 2 ^ l < 3 ^ m
  · have h1 : 2 ^ l < 3 ^ (m + 1) :=
      lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide) (Nat.le_succ m))
    simp only [h0, h1, ↓reduceIte, sub_nonneg]
    exact_mod_cast ballotCount_mono_m l (L - l) (Nat.le_succ m)
  · simp only [h0, ↓reduceIte, sub_zero]
    split_ifs <;> positivity

lemma shellN0_le_shellN1 (L l : ℕ) : shellN0 L l ≤ shellN1 L l := by
  unfold shellN0 shellN1
  refine Finset.sum_le_sum fun w' _ => ?_
  by_cases h0 : 2 ^ l < 3 ^ finOnes (l - 1) w'
  · have h1 : 2 ^ l < 3 ^ (finOnes (l - 1) w' + 1) :=
      lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    simp only [h0, h1, ↓reduceIte]
    exact ballotCount_mono_m l (L - l) (Nat.le_succ _)
  · simp only [h0, ↓reduceIte]; exact Nat.zero_le _

lemma shellN0_add_shellN1_eq {L l : ℕ} (hl1 : 1 ≤ l) (hlL : l ≤ L) :
    shellN0 L l + shellN1 L l = ballotCount 0 0 L := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hlL
  unfold shellN0 shellN1
  have hsub_eq : k.succ - 1 = k := by omega
  rw [hsub_eq, show k.succ + s - k.succ = s by omega]
  rw [← Finset.sum_add_distrib]
  have hcnt : ballotCount 0 0 (k.succ + s) =
      ∑ w' ∈ ballotFinset 0 0 k, ballotCount k (finOnes k w') (s + 1) := by
    unfold ballotCount
    rw [show k.succ + s = k + (s + 1) by omega]
    have h := ballotSum_append 0 0 k (s + 1) (fun _ => (1 : ℕ))
    simpa [ballotCount] using h
  rw [hcnt]
  refine Finset.sum_congr rfl fun w' _ => ?_
  rw [ballotCount_succ k (finOnes k w') s]

private lemma sum_shellCountDiff_eq (k s : ℕ) :
    ∑ w' ∈ ballotFinset 0 0 k, (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w') : ℝ) =
      (shellN1 (k + 1 + s) (k + 1) : ℝ) - (shellN0 (k + 1 + s) (k + 1) : ℝ) := by
  unfold shellCountDiff shellN1 shellN0
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub]
  push_cast
  rw [Finset.sum_sub_distrib]

/-- **Theorem 1A (`0` Axioms, Shell Marginal-Bias Ceiling on `C_L`):**
For every `1 ≤ L`, `1 ≤ l ≤ L`, and odd `r₀`, `‖ballotNu 0 0 L (2^(L - l) * r₀)‖` is bounded
by the exact marginal `1`-vs-`0` bias `(shellN1 L l - shellN0 L l) / ballotCount 0 0 L`. -/
theorem norm_ballotNu_conductor_shell_le_marginal_bias {L l r₀ : ℕ}
    (hl1 : 1 ≤ l) (hlL : l ≤ L) (hodd : Odd r₀) :
    ‖ballotNu 0 0 L (((2 ^ (L - l) * r₀ : ℕ) : ZMod (2 ^ L)))‖ ≤
      ((shellN1 L l : ℝ) - (shellN0 L l : ℝ)) / (ballotCount 0 0 L : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hlL
  rw [show k.succ + s - k.succ = s by omega]
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 (k + 1 + s) : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (by simp : 2 ^ 0 ≤ 3 ^ 0)
  unfold ballotNu
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hcnt_pos.le]
  refine div_le_div_of_nonneg_right ?_ hcnt_pos.le
  rw [ballotFourierSum_conductor_shell_eq k s r₀ hodd, norm_neg]
  calc ‖∑ w' ∈ ballotFinset 0 0 k,
          (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w') : ℂ) *
            addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) *
              zPreimage (k + 1) (appendWord w' (fun _ : Fin 1 => false)))‖
      ≤ ∑ w' ∈ ballotFinset 0 0 k,
          ‖(shellCountDiff (k + 1 + s) (k + 1) (finOnes k w') : ℂ) *
            addCharB (k + 1) ((r₀ : ZMod (2 ^ (k + 1))) *
              zPreimage (k + 1) (appendWord w' (fun _ : Fin 1 => false)))‖ :=
        norm_sum_le _ _
    _ = ∑ w' ∈ ballotFinset 0 0 k,
          (shellCountDiff (k + 1 + s) (k + 1) (finOnes k w') : ℝ) := by
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [norm_mul, norm_addCharB, mul_one, Complex.norm_intCast,
          abs_of_nonneg (by exact_mod_cast shellCountDiff_nonneg _ _ _)]
    _ = (shellN1 (k + 1 + s) (k + 1) : ℝ) - (shellN0 (k + 1 + s) (k + 1) : ℝ) :=
        sum_shellCountDiff_eq k s

/-! ## 2. Theorem 1B: Universal `7/8` Spectral Gap on All `2^L - 4` Non-Trivial Frequencies -/

private lemma ballot_first_two_true {L : ℕ} (hL : 2 ≤ L) {w : Fin L → Bool}
    (hw : w ∈ ballotFinset 0 0 L) :
    w ⟨0, by omega⟩ = true ∧ w ⟨1, by omega⟩ = true := by
  have hmem := (Finset.mem_filter.mp hw).2
  have h0 : w ⟨0, by omega⟩ = true := by
    have ht := hmem ⟨0, by omega⟩
    simp only [Nat.zero_add] at ht
    have ho : onesTotal 1 (extWord L w) = if w ⟨0, by omega⟩ then 1 else 0 := by
      rw [onesTotal_succ, show onesTotal 0 (extWord L w) = 0 by simp [onesTotal], zero_add]
      simp [extWord, show 0 < L by omega]
    rw [ho] at ht
    cases hw0 : w ⟨0, by omega⟩ <;> simp_all
  have h1 : w ⟨1, by omega⟩ = true := by
    have ht := hmem ⟨1, by omega⟩
    simp only [Nat.zero_add] at ht
    have ho : onesTotal 2 (extWord L w) =
        (if w ⟨0, by omega⟩ then 1 else 0) + (if w ⟨1, by omega⟩ then 1 else 0) := by
      rw [onesTotal_succ, onesTotal_succ, show onesTotal 0 (extWord L w) = 0 by simp [onesTotal], zero_add]
      simp [extWord, show 0 < L by omega, show 1 < L by omega]
    rw [ho, h0] at ht
    cases hw1 : w ⟨1, by omega⟩
    · rw [hw1] at ht; norm_num at ht
    · rfl
  exact ⟨h0, h1⟩

private lemma finOnes_eq_of_ballot_two {w : Fin 2 → Bool} (hw : w ∈ ballotFinset 0 0 2) :
    finOnes 2 w = 2 := by
  have ⟨h0, h1⟩ := ballot_first_two_true le_rfl hw
  unfold finOnes
  rw [onesTotal_succ, onesTotal_succ, show onesTotal 0 (extWord 2 w) = 0 by simp [onesTotal], zero_add]
  have he0 : extWord 2 w 0 = true := by simp [extWord]; exact h0
  have he1 : extWord 2 w 1 = true := by simp [extWord]; exact h1
  rw [he0, he1]; decide

private lemma two_pow_le_three_pow_finOnes_of_ballot {n : ℕ} {w : Fin n → Bool}
    (hw : w ∈ ballotFinset 0 0 n) : 2 ^ n ≤ 3 ^ finOnes n w := by
  cases n with
  | zero => simp [finOnes, onesTotal]
  | succ k =>
      have hmem := (Finset.mem_filter.mp hw).2 ⟨k, by omega⟩
      simp only [Nat.zero_add] at hmem
      exact le_of_lt hmem

private lemma finOnes_lt_three_of_ne_all_true {b : Fin 3 → Bool}
    (hne : b ≠ fun _ : Fin 3 => true) : finOnes 3 b < 3 := by
  have hex : ∃ i : Fin 3, b i = false := by
    by_contra hall; push Not at hall
    exact hne (funext fun i => by cases h : b i <;> simp_all)
  rcases hex with ⟨i, hi⟩
  have hsum : finOnes 3 b = (if b 0 then 1 else 0) + (if b 1 then 1 else 0) +
      (if b 2 then 1 else 0) := by
    unfold finOnes
    rw [onesTotal_succ, onesTotal_succ, onesTotal_succ,
      show onesTotal 0 (extWord 3 b) = 0 by simp [onesTotal], zero_add]
    simp [extWord]
  rw [hsum]
  fin_cases i <;> simp_all <;> split_ifs <;> omega

private lemma appendWord_all_true_three_mem {q : ℕ} {u : Fin q → Bool}
    (hu : u ∈ ballotFinset 0 0 q) :
    appendWord u (fun _ : Fin 3 => true) ∈ ballotFinset 0 0 (q + 3) ∧
      2 ^ (q + 4) < 3 ^ finOnes (q + 3) (appendWord u (fun _ : Fin 3 => true)) := by
  have hle_u : 2 ^ q ≤ 3 ^ finOnes q u := two_pow_le_three_pow_finOnes_of_ballot hu
  have ht_mem : (fun _ : Fin 3 => true) ∈ ballotFinset q (finOnes q u) 3 :=
    all_true_mem_ballotFinset hle_u
  have hmem : appendWord u (fun _ : Fin 3 => true) ∈ ballotFinset 0 0 (q + 3) := by
    rw [ballotFinset, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (isShiftedStrictBallot_append_iff _ _).mpr ?_⟩
    exact ⟨(Finset.mem_filter.mp hu).2, by simpa [zero_add, finOnes] using (Finset.mem_filter.mp ht_mem).2⟩
  have hones3 : finOnes 3 (fun _ : Fin 3 => true) = 3 := by
    unfold finOnes
    rw [onesTotal_succ, onesTotal_succ, onesTotal_succ,
      show onesTotal 0 (extWord 3 (fun _ : Fin 3 => true)) = 0 by simp [onesTotal], zero_add]
    simp [extWord]
  have hgt : 2 ^ (q + 4) < 3 ^ finOnes (q + 3) (appendWord u (fun _ : Fin 3 => true)) := by
    rw [finOnes_appendWord, hones3, pow_add 2 q 4, pow_add 3 (finOnes q u) 3]
    have h1 : 2 ^ 4 < 3 ^ 3 := by decide
    have h2 : 0 < 2 ^ q := by positivity
    calc 2 ^ q * 2 ^ 4 < 2 ^ q * 3 ^ 3 := Nat.mul_lt_mul_of_pos_left h1 h2
      _ ≤ 3 ^ finOnes q u * 3 ^ 3 := Nat.mul_le_mul_right _ hle_u
  exact ⟨hmem, hgt⟩

/-- **Universal `15`-to-`1` Branch Ratio (`0` Axioms):**
For every `3 ≤ l ≤ L`, `shellN1 L l ≤ 15 * shellN0 L l` on actual `C_L`. -/
theorem shellN1_le_fifteen_mul_shellN0 {L l : ℕ} (hl3 : 3 ≤ l) :
    shellN1 L l ≤ 15 * shellN0 L l := by
  by_cases h3 : l = 3
  · subst h3
    have hle8 : shellN1 L 3 ≤ 8 * shellN0 L 3 := by
      unfold shellN1 shellN0
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w' hw' => ?_
      have hm2 : finOnes 2 w' = 2 := finOnes_eq_of_ballot_two hw'
      rw [hm2]
      have hok : 2 ^ 3 < 3 ^ 2 := by decide
      have hok1 : 2 ^ 3 < 3 ^ 3 := by decide
      simp only [hok, hok1, ↓reduceIte]
      exact ballotCount_succ_m_le_eight_mul (by decide : 2 ^ 3 ≤ 3 ^ 2) (L - 3)
    omega
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, l = q + 4 := ⟨l - 4, by omega⟩
    have hsub : (q + 4) - 1 = q + 3 := by omega
    set I : Finset (Fin (q + 3) → Bool) :=
      (ballotFinset 0 0 (q + 3)).filter (fun w' => 2 ^ (q + 4) < 3 ^ finOnes (q + 3) w')
    set B : Finset (Fin (q + 3) → Bool) :=
      (ballotFinset 0 0 (q + 3)).filter (fun w' => ¬ (2 ^ (q + 4) < 3 ^ finOnes (q + 3) w'))
    have hsplit : shellN1 L (q + 4) =
        (∑ w' ∈ I, if 2 ^ (q + 4) < 3 ^ (finOnes (q + 3) w' + 1) then
          ballotCount (q + 4) (finOnes (q + 3) w' + 1) (L - (q + 4)) else 0) +
        (∑ w' ∈ B, if 2 ^ (q + 4) < 3 ^ (finOnes (q + 3) w' + 1) then
          ballotCount (q + 4) (finOnes (q + 3) w' + 1) (L - (q + 4)) else 0) := by
      unfold shellN1; rw [hsub]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hN0_eq : shellN0 L (q + 4) =
        ∑ w' ∈ I, ballotCount (q + 4) (finOnes (q + 3) w') (L - (q + 4)) := by
      unfold shellN0; rw [hsub]
      rw [← Finset.sum_filter]
    have hI_le : (∑ w' ∈ I, if 2 ^ (q + 4) < 3 ^ (finOnes (q + 3) w' + 1) then
          ballotCount (q + 4) (finOnes (q + 3) w' + 1) (L - (q + 4)) else 0) ≤
        8 * shellN0 L (q + 4) := by
      rw [hN0_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun w' hw' => ?_
      have hgt : 2 ^ (q + 4) < 3 ^ finOnes (q + 3) w' := (Finset.mem_filter.mp hw').2
      have hgt1 : 2 ^ (q + 4) < 3 ^ (finOnes (q + 3) w' + 1) :=
        lt_of_lt_of_le hgt (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      simp only [hgt1, ↓reduceIte]
      exact ballotCount_succ_m_le_eight_mul (le_of_lt hgt) (L - (q + 4))
    let allT : Fin 3 → Bool := fun _ => true
    let tailSet : Finset (Fin 3 → Bool) := Finset.univ.erase allT
    have htail_card : tailSet.card = 7 := by
      have h := Finset.card_erase_of_mem (Finset.mem_univ allT : allT ∈ (Finset.univ : Finset (Fin 3 → Bool)))
      have hc : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by decide
      rw [h, hc]
    have hB_sub : B ⊆ (ballotFinset 0 0 q).biUnion (fun u => tailSet.image (fun b => appendWord u b)) := by
      intro w' hw'
      rw [Finset.mem_filter] at hw'
      rcases hw' with ⟨hw_mem, hnot_gt⟩
      have hu_mem : takePrefix (t₀ := q) (s := 3) w' ∈ ballotFinset 0 0 q := by
        rw [ballotFinset, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have h := (isShiftedStrictBallot_append_iff (takePrefix (t₀ := q) (s := 3) w')
          (dropPrefix (t₀ := q) (s := 3) w')).mp
          (by rw [appendWord_takePrefix_dropPrefix]; exact (Finset.mem_filter.mp hw_mem).2)
        exact h.1
      have hne_allT : dropPrefix (t₀ := q) (s := 3) w' ≠ allT := by
        intro heq
        have hfull : w' = appendWord (takePrefix (t₀ := q) (s := 3) w') allT := by
          rw [← heq]; exact (appendWord_takePrefix_dropPrefix w').symm
        rw [hfull] at hnot_gt
        exact hnot_gt (appendWord_all_true_three_mem hu_mem).2
      rw [Finset.mem_biUnion]
      exact ⟨takePrefix w', hu_mem, Finset.mem_image.mpr
        ⟨dropPrefix w', Finset.mem_erase.mpr ⟨hne_allT, Finset.mem_univ _⟩,
          appendWord_takePrefix_dropPrefix w'⟩⟩
    have hB_le : (∑ w' ∈ B, if 2 ^ (q + 4) < 3 ^ (finOnes (q + 3) w' + 1) then
          ballotCount (q + 4) (finOnes (q + 3) w' + 1) (L - (q + 4)) else 0) ≤
        7 * shellN0 L (q + 4) := by
      have hterm_le : ∀ w' ∈ B,
          (if 2 ^ (q + 4) < 3 ^ (finOnes (q + 3) w' + 1) then
            ballotCount (q + 4) (finOnes (q + 3) w' + 1) (L - (q + 4)) else 0) ≤
          ballotCount (q + 4) (finOnes (q + 3) (appendWord (takePrefix (t₀ := q) (s := 3) w') allT))
            (L - (q + 4)) := by
        intro w' hw'
        split_ifs with h1
        · have hnot_gt := (Finset.mem_filter.mp hw').2
          have hw_eq := appendWord_takePrefix_dropPrefix (t₀ := q) (s := 3) w'
          have hu_mem : takePrefix (t₀ := q) (s := 3) w' ∈ ballotFinset 0 0 q := by
            rw [ballotFinset, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have h := (isShiftedStrictBallot_append_iff (takePrefix (t₀ := q) (s := 3) w')
              (dropPrefix (t₀ := q) (s := 3) w')).mp
              (by rw [hw_eq]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw').1).2)
            exact h.1
          have hne_allT : dropPrefix (t₀ := q) (s := 3) w' ≠ allT := by
            intro heq
            have hfull : w' = appendWord (takePrefix (t₀ := q) (s := 3) w') allT := by
              rw [← heq]; exact hw_eq.symm
            rw [hfull] at hnot_gt
            exact hnot_gt (appendWord_all_true_three_mem hu_mem).2
          have hlt3 : finOnes 3 (dropPrefix (t₀ := q) (s := 3) w') < 3 :=
            finOnes_lt_three_of_ne_all_true hne_allT
          have hones3 : finOnes 3 allT = 3 := by
            unfold allT finOnes
            rw [onesTotal_succ, onesTotal_succ, onesTotal_succ,
              show onesTotal 0 (extWord 3 (fun _ : Fin 3 => true)) = 0 by simp [onesTotal], zero_add]
            simp [extWord]
          have hm_le : finOnes (q + 3) w' + 1 ≤
              finOnes (q + 3) (appendWord (takePrefix (t₀ := q) (s := 3) w') allT) := by
            have h1 := finOnes_appendWord (takePrefix (t₀ := q) (s := 3) w')
              (dropPrefix (t₀ := q) (s := 3) w')
            rw [hw_eq] at h1
            rw [h1, finOnes_appendWord, hones3]; omega
          exact ballotCount_mono_m (q + 4) (L - (q + 4)) hm_le
        · exact Nat.zero_le _
      let g : (Fin (q + 3) → Bool) → ℕ := fun w' =>
        ballotCount (q + 4) (finOnes (q + 3) (appendWord (takePrefix (t₀ := q) (s := 3) w') allT))
          (L - (q + 4))
      calc (∑ w' ∈ B, if 2 ^ (q + 4) < 3 ^ (finOnes (q + 3) w' + 1) then
              ballotCount (q + 4) (finOnes (q + 3) w' + 1) (L - (q + 4)) else 0)
          ≤ ∑ w' ∈ B, g w' := Finset.sum_le_sum hterm_le
        _ ≤ ∑ w' ∈ (ballotFinset 0 0 q).biUnion
              (fun u => tailSet.image (fun b => appendWord u b)), g w' :=
            Finset.sum_le_sum_of_subset hB_sub
        _ ≤ ∑ u ∈ ballotFinset 0 0 q,
              ∑ w' ∈ tailSet.image (fun b => appendWord u b), g w' := by
            refine Finset.induction_on (ballotFinset 0 0 q) (by simp) fun a s ha ih => ?_
            rw [Finset.biUnion_insert, Finset.sum_insert ha]
            calc ∑ w' ∈ tailSet.image (fun b => appendWord a b) ∪
                    s.biUnion (fun u => tailSet.image (fun b => appendWord u b)), g w'
                ≤ ∑ w' ∈ tailSet.image (fun b => appendWord a b), g w' +
                    ∑ w' ∈ s.biUnion (fun u => tailSet.image (fun b => appendWord u b)), g w' := by
                  have h := Finset.sum_union_inter (s₁ := tailSet.image (fun b => appendWord a b))
                    (s₂ := s.biUnion (fun u => tailSet.image (fun b => appendWord u b))) (f := g)
                  omega
              _ ≤ ∑ w' ∈ tailSet.image (fun b => appendWord a b), g w' +
                    ∑ u ∈ s, ∑ w' ∈ tailSet.image (fun b => appendWord u b), g w' :=
                  Nat.add_le_add_left ih _
        _ = ∑ u ∈ ballotFinset 0 0 q,
              7 * ballotCount (q + 4) (finOnes (q + 3) (appendWord u allT)) (L - (q + 4)) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_image (fun b₁ _ b₂ _ h => (appendWord_inj h).2)]
            have hconst : ∀ b ∈ tailSet, g (appendWord u b) =
                ballotCount (q + 4) (finOnes (q + 3) (appendWord u allT)) (L - (q + 4)) := by
              intro b _; simp [g, takePrefix_appendWord]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, htail_card]
        _ = 7 * ∑ u ∈ (ballotFinset 0 0 q).image (fun u => appendWord u allT),
              ballotCount (q + 4) (finOnes (q + 3) u) (L - (q + 4)) := by
            rw [Finset.mul_sum, Finset.sum_image (fun u₁ _ u₂ _ h => (appendWord_inj h).1)]
        _ ≤ 7 * ∑ w' ∈ I, ballotCount (q + 4) (finOnes (q + 3) w') (L - (q + 4)) := by
            refine Nat.mul_le_mul_left 7 (Finset.sum_le_sum_of_subset ?_)
            intro w' hw'
            rcases Finset.mem_image.mp hw' with ⟨u, hu, rfl⟩
            exact Finset.mem_filter.mpr (appendWord_all_true_three_mem hu)
        _ = 7 * shellN0 L (q + 4) := by rw [hN0_eq]
    rw [hsplit]; omega

private lemma factor_two_pow_mul_odd : ∀ n : ℕ, n ≠ 0 → ∃ v r₀ : ℕ, Odd r₀ ∧ n = 2 ^ v * r₀ := by
  intro n
  refine Nat.strongRecOn n fun n ih hn => ?_
  by_cases he : 2 ∣ n
  · rcases he with ⟨m, rfl⟩
    have hm : m ≠ 0 := by omega
    rcases ih m (by omega) hm with ⟨v, r₀, hodd, rfl⟩
    exact ⟨v + 1, r₀, hodd, by rw [pow_succ']; ring⟩
  · exact ⟨0, n, Nat.odd_iff.mpr (by omega), by simp⟩

/-- **Theorem 1B (`0` Axioms, Universal `7/8` Spectral Gap on All `2^L - 4` Non-Trivial Frequencies):**
For every `L ≥ 3` and every `r : ZMod (2 ^ L)` with `¬ (2 ^ (L - 2) ∣ r.val)`,
`‖ballotNu 0 0 L r‖ ≤ 7 / 8`. -/
theorem universal_seven_eighths_spectral_gap_all_nontrivial {L : ℕ} (hL : 3 ≤ L)
    (r : ZMod (2 ^ L)) (hnt : ¬ (2 ^ (L - 2) ∣ r.val)) :
    ‖ballotNu 0 0 L r‖ ≤ (7 : ℝ) / 8 := by
  have hne0 : r.val ≠ 0 := fun h0 => hnt (by rw [h0]; exact dvd_zero _)
  obtain ⟨v, r₀, hodd, hfac⟩ := factor_two_pow_mul_odd r.val hne0
  have hv_lt : v < L - 2 := by
    by_contra hge; push Not at hge
    exact hnt (by rw [hfac]; exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hge) r₀)
  set l : ℕ := L - v
  have hl3 : 3 ≤ l := by omega
  have hlL : l ≤ L := by omega
  have hcast : r = ((2 ^ (L - l) * r₀ : ℕ) : ZMod (2 ^ L)) := by
    rw [show L - l = v by omega, ← hfac, ZMod.natCast_zmod_val]
  rw [hcast]
  have hbias := norm_ballotNu_conductor_shell_le_marginal_bias (L := L) (l := l) (r₀ := r₀)
    (by omega) hlL hodd
  have h15 : (shellN1 L l : ℝ) ≤ 15 * (shellN0 L l : ℝ) := by
    exact_mod_cast shellN1_le_fifteen_mul_shellN0 (L := L) hl3
  have hsum : (shellN0 L l : ℝ) + (shellN1 L l : ℝ) = (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast shellN0_add_shellN1_eq (by omega) hlL
  have hcnt_pos : (0 : ℝ) < (ballotCount 0 0 L : ℝ) := by
    exact_mod_cast ballotCount_pos_of_ge (by simp : 2 ^ 0 ≤ 3 ^ 0)
  have hfrac : ((shellN1 L l : ℝ) - (shellN0 L l : ℝ)) / (ballotCount 0 0 L : ℝ) ≤ 7 / 8 := by
    rw [div_le_iff₀ hcnt_pos, ← hsum]; linarith
  exact hbias.trans hfrac

/-! ## 3. Theorem 1C: `z_L(w) ≡ 3 (mod 4)` & Exact Top-Two-Conductor Mellin Vanishing -/

private lemma wordC_mod_four_eq_three_pow {L : ℕ} (hL : 2 ≤ L) {w : Fin L → Bool}
    (hw : w ∈ ballotFinset 0 0 L) :
    ((finWordC L w : ℕ) : ZMod 4) = (3 : ZMod 4) ^ finOnes L w := by
  have ⟨h0, h1⟩ := ballot_first_two_true hL hw
  have hind : ∀ k : ℕ, 2 ≤ k → k ≤ L →
      ((wordC k (extWord L w) : ℕ) : ZMod 4) = (3 : ZMod 4) ^ onesTotal k (extWord L w) := by
    intro k hk2 hkL
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hke : k = 1
        · subst hke
          rw [wordC_succ, wordC_succ, show wordC 0 (extWord L w) = 0 by simp [wordC]]
          rw [onesTotal_succ, onesTotal_succ, show onesTotal 0 (extWord L w) = 0 by simp [onesTotal]]
          simp only [extWord, show 0 < L by omega, show 1 < L by omega,
            ↓reduceDIte, h0, h1, ↓reduceIte]
          change ((3 * (0 + 1) + 2 ^ 1 : ℕ) : ZMod 4) = (3 : ZMod 4) ^ (0 + 1 + 1)
          norm_num; rfl
        · have hk_ge2 : 2 ≤ k := by omega
          rw [wordC_succ, onesTotal_succ]
          have hih := ih hk_ge2 (by omega)
          have h2k0 : ((2 ^ k : ℕ) : ZMod 4) = 0 := by
            have hdvd : 4 ∣ 2 ^ k := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hk_ge2
            exact (ZMod.natCast_eq_zero_iff (2 ^ k) 4).mpr hdvd
          cases extWord L w k
          · simp [hih]
          · simp only [↓reduceIte]; push_cast
            rw [hih, show (2 : ZMod 4) ^ k = ((2 ^ k : ℕ) : ZMod 4) by push_cast; rfl,
              h2k0, add_zero, pow_succ']
  exact hind L hL le_rfl

/-- Every strict-ballot preimage `zPreimage L w` (`L ≥ 2`) satisfies `zPreimage L w ≡ 3 (mod 4)`. -/
theorem zPreimage_mod_four_eq_three {L : ℕ} (hL : 2 ≤ L) {w : Fin L → Bool}
    (hw : w ∈ ballotFinset 0 0 L) :
    ZMod.castHom (show 4 ∣ 2 ^ L by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hL)
      (ZMod 4) (zPreimage L w) = 3 := by
  let φ : ZMod (2 ^ L) →+* ZMod 4 :=
    ZMod.castHom (show 4 ∣ 2 ^ L by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hL) (ZMod 4)
  have heq := congrArg φ (three_pow_mul_zPreimage L w)
  rw [map_mul, map_pow, map_neg, map_natCast, map_ofNat, wordC_mod_four_eq_three_pow hL hw] at heq
  have hunit : (3 : ZMod 4) ^ finOnes L w = 1 ∨ (3 : ZMod 4) ^ finOnes L w = 3 := by
    have : ∀ m : ℕ, (3 : ZMod 4) ^ m = 1 ∨ (3 : ZMod 4) ^ m = 3 := fun m => by
      induction m with
      | zero => left; rfl
      | succ m ih => rcases ih with h | h <;> rw [pow_succ, h] <;> [right; left] <;> rfl
    exact this (finOnes L w)
  change φ (zPreimage L w) = 3
  rcases hunit with hu | hu <;> rw [hu] at heq
  · rw [one_mul] at heq; exact heq.trans (by rfl)
  · have h3 : (3 : ZMod 4) * (3 : ZMod 4) = 1 := rfl
    have hmul := congrArg (fun x : ZMod 4 => (3 : ZMod 4) * x) heq
    rw [← mul_assoc, h3, one_mul] at hmul
    exact hmul.trans (by rfl)

private lemma addCharB_quarter_mul_eq {L : ℕ} (hL : 2 ≤ L) (z : ZMod (2 ^ L)) :
    addCharB L (((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L)) * z) =
      addCharB 2 (ZMod.castHom
        (show 4 ∣ 2 ^ L by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hL) (ZMod 4) z) := by
  have hdvd : 4 ∣ 2 ^ L := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 hL
  set q : ℕ := z.val / 4
  set rem : ℕ := z.val % 4
  have hval_split : z.val = 4 * q + rem := (Nat.div_add_mod z.val 4).symm
  have hpow : 2 ^ L = 4 * 2 ^ (L - 2) := by
    conv_lhs => rw [show L = 2 + (L - 2) by omega, pow_add]; norm_num
  have hmul : ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L)) * z =
      ((2 ^ (L - 2) * rem : ℕ) : ZMod (2 ^ L)) := by
    rw [show z = ((z.val : ℕ) : ZMod (2 ^ L)) by exact (ZMod.natCast_zmod_val z).symm,
      hval_split]
    have h0 : ((2 ^ L : ℕ) : ZMod (2 ^ L)) = 0 := ZMod.natCast_self _
    have hstep : ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L)) * ((4 * q + rem : ℕ) : ZMod (2 ^ L)) =
        (q : ZMod (2 ^ L)) * ((2 ^ L : ℕ) : ZMod (2 ^ L)) +
          ((2 ^ (L - 2) * rem : ℕ) : ZMod (2 ^ L)) := by
      rw [hpow]; push_cast; ring
    rw [hstep, h0, mul_zero, zero_add]
  have hrem_cast : (ZMod.castHom hdvd (ZMod 4) z).val = rem := by
    have h1 : ZMod.castHom hdvd (ZMod 4) z = ((z.val : ℕ) : ZMod 4) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val z]
      exact map_natCast (ZMod.castHom hdvd (ZMod 4)) z.val
    rw [h1, ZMod.val_natCast]
  rw [hmul]
  unfold addCharB e2Pow
  have hrem_lt : rem < 4 := Nat.mod_lt _ (by decide)
  have hprod_lt : 2 ^ (L - 2) * rem < 2 ^ L := by
    rw [hpow]; calc 2 ^ (L - 2) * rem < 2 ^ (L - 2) * 4 := Nat.mul_lt_mul_of_pos_left hrem_lt (by positivity)
      _ = 4 * 2 ^ (L - 2) := mul_comm _ _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hprod_lt, hrem_cast]
  congr 1
  have hpow_c : ((2 ^ L : ℕ) : ℂ) = 4 * ((2 ^ (L - 2) : ℕ) : ℂ) := by exact_mod_cast hpow
  have h2_ne : ((2 ^ (L - 2) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 ^ (L - 2) ≠ 0)
  rw [show ((2 ^ 2 : ℕ) : ℂ) = 4 by norm_num, hpow_c]
  push_cast
  field_simp [h2_ne]

/-- Exact quarter-periodicity of `‖ballotNu 0 0 L r‖` for all `L ≥ 2`. -/
theorem norm_ballotNu_add_quarter_eq {L : ℕ} (hL : 2 ≤ L) (r : ZMod (2 ^ L)) :
    ‖ballotNu 0 0 L (r + ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L)))‖ = ‖ballotNu 0 0 L r‖ := by
  have hsum : ballotFourierSum 0 0 L (r + ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L))) =
      addCharB 2 3 * ballotFourierSum 0 0 L r := by
    unfold ballotFourierSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [add_mul, addCharB_add, addCharB_quarter_mul_eq hL, zPreimage_mod_four_eq_three hL hw,
      mul_comm]
  unfold ballotNu
  rw [hsum, norm_div, norm_div, norm_mul, norm_addCharB, one_mul]

/-- **Theorem 1C (`0` Axioms, Exact Top-Two-Conductor Dirichlet-Mellin Annihilation on `C_L`):**
For every `L ≥ 3` and every multiplicative character `χ : (ZMod (2 ^ L))ˣ →* ℂ` that does not
factor through `(ZMod (2 ^ (L - 2)))ˣ` (i.e. `χ(1 + 2^(L - 2)) ≠ 1` or `χ(1 + 2^(L - 1)) ≠ 1`),
the Dirichlet-Mellin transform of `‖ballotNu 0 0 L ·‖²` vanishes identically. -/
theorem actual_ballot_top_two_mellin_conductor_vanishing {L : ℕ} (hL : 3 ≤ L)
    (χ : (ZMod (2 ^ L))ˣ →* ℂ)
    (hcond : ∃ g : (ZMod (2 ^ L))ˣ,
      ((g : ZMod (2 ^ L)) = 1 + ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L)) ∨
       (g : ZMod (2 ^ L)) = 1 + ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L))) ∧ χ g ≠ 1) :
    ∑ u : (ZMod (2 ^ L))ˣ, χ u * ((‖ballotNu 0 0 L (u : ZMod (2 ^ L))‖ ^ 2 : ℝ) : ℂ) = 0 := by
  rcases hcond with ⟨g, hg_val, hχg⟩
  have hshift_eq : ∀ (r : ZMod (2 ^ L)) (k : ℕ),
      ‖ballotNu 0 0 L (r + ((k : ℕ) : ZMod (2 ^ L)) * ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L)))‖ =
      ‖ballotNu 0 0 L r‖ := by
    intro r k
    induction k with
    | zero => simp
    | succ k ih =>
        have hrw : r + ((k + 1 : ℕ) : ZMod (2 ^ L)) * ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L)) =
            (r + ((k : ℕ) : ZMod (2 ^ L)) * ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L))) +
              ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L)) := by push_cast; ring
        rw [hrw, norm_ballotNu_add_quarter_eq (by omega), ih]
  have hinv : ∀ u : (ZMod (2 ^ L))ˣ,
      ‖ballotNu 0 0 L ((u * g : (ZMod (2 ^ L))ˣ) : ZMod (2 ^ L))‖ =
      ‖ballotNu 0 0 L (u : ZMod (2 ^ L))‖ := by
    intro u
    rw [Units.val_mul]
    rcases hg_val with hg | hg
    · rw [hg, mul_add, mul_one]
      have hu : (u : ZMod (2 ^ L)) * ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L)) =
          (((u : ZMod (2 ^ L)).val : ℕ) : ZMod (2 ^ L)) * ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L)) := by
        rw [ZMod.natCast_zmod_val]
      rw [hu]; exact hshift_eq _ _
    · rw [hg, mul_add, mul_one]
      have hpow : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
        conv_lhs => rw [show L - 1 = (L - 2) + 1 by omega, pow_succ']
      have hu : (u : ZMod (2 ^ L)) * ((2 ^ (L - 1) : ℕ) : ZMod (2 ^ L)) =
          ((2 * (u : ZMod (2 ^ L)).val : ℕ) : ZMod (2 ^ L)) * ((2 ^ (L - 2) : ℕ) : ZMod (2 ^ L)) := by
        rw [hpow]; push_cast; rw [ZMod.natCast_zmod_val]; ring
      rw [hu]; exact hshift_eq _ _
  set S : ℂ := ∑ u : (ZMod (2 ^ L))ˣ, χ u * ((‖ballotNu 0 0 L (u : ZMod (2 ^ L))‖ ^ 2 : ℝ) : ℂ)
  have hmul : χ g * S = S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    have hre : ∑ u : (ZMod (2 ^ L))ˣ,
          χ g * (χ u * ((‖ballotNu 0 0 L (u : ZMod (2 ^ L))‖ ^ 2 : ℝ) : ℂ)) =
        ∑ u : (ZMod (2 ^ L))ˣ,
          χ (u * g) * ((‖ballotNu 0 0 L ((u * g : (ZMod (2 ^ L))ˣ) : ZMod (2 ^ L))‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_mul, hinv u]; ring
    rw [hre]
    exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)
  have hzero : (χ g - 1) * S = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hχg)

end

end CollatzAnalytic.UniversalAllFrequencySpectralGapAndMellinBase

/- APAF Bioinformatics | UniversalAllFrequencySpectralGapAndMellinBase.lean | Approved | 2026-12-20 -/
