/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AdjacentSwapChristoffelReduction
import CollatzAnalytic.SturmianSwapTwoThreeValuationSieve

/-!
# Campaign 13 Track 13A Part 2: Arbitrary Run-Length Transpositions (`0 1^b <-> 1^b 0`, `0^a 1 <-> 1 0^a`)

Extends the single-adjacent-swap Christoffel reduction (`Δ = 3`) in
`AdjacentSwapChristoffelReduction` to arbitrary run-length prefix transpositions
(`Δ = max a b + 2 → ∞`):
- `rotPrefixRight`, `rotPrefixLeft`: periodic prefix rotations modulo `S` realizing both
  `1^b 0 ↔ 0 1^b` and `0^a 1 ↔ 1 0^a`;
- `sturmianOneRunY`, `sturmianZeroRunY`: reduced 3-term/4-term `{2, 3}`-exponential forms
  governing arbitrary `1`-run and `0`-run transpositions;
- `wordC_one_run_and_zero_run_transposition_identities`: exact subtraction-free `wordC`
  identities `(3^(A - b) * (3^b - 2^b))` and `(3^(A - 1) * (2^a - 1))`;
- `run_transposition_christoffel_three_term_reduction_and_pade_cap`: couples run transpositions
  with `ChristoffelClosedFormModD` to establish exact `↔` divisibility mod `2^S - 3^A`,
  non-vanishing, `3^min`-valuation divisibility, and Padé `κ = 14` quotient caps.
-/

namespace CollatzAnalytic.RunTranspositionChristoffelReduction

open Real
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ChristoffelClosedFormModD
open CollatzAnalytic.AdjacentSwapChristoffelReduction
open CollatzAnalytic.SturmianSwapTwoThreeValuationSieve

/-! ## 1. Prefix Run Rotations & Exact `wordC` Transposition Identities -/

/-- Cyclic right rotation of indices `0 .. m` modulo `S`: sends `w m ↦ 0` and `w (i - 1) ↦ i`
for `1 ≤ i ≤ m`, realizing both `1^b 0 → 0 1^b` (`m = b`) and `0^a 1 → 1 0^a` (`m = a`). -/
def rotPrefixRight (S m : ℕ) (w : ℕ → Bool) (k : ℕ) : Bool :=
  if k % S = 0 then w m else if k % S ≤ m then w (k % S - 1) else w k

/-- Cyclic left rotation of indices `0 .. m` modulo `S`: sends `w (i + 1) ↦ i` for `i < m`
and `w 0 ↦ m`, realizing both `0 1^b → 1^b 0` (`m = b`) and `1 0^a → 0^a 1` (`m = a`). -/
def rotPrefixLeft (S m : ℕ) (w : ℕ → Bool) (k : ℕ) : Bool :=
  if k % S < m then w (k % S + 1) else if k % S = m then w 0 else w k

/-- Reduced `{2, 3}`-unit integer governing `1`-run transpositions `1^b 0 ↔ 0 1^b`. -/
def sturmianOneRunY (A S c r A_r jStar b : ℕ) (ε : ℤ) : ℤ :=
  (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
    ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b)

/-- Reduced `{2, 3}`-unit integer governing `0`-run transpositions `1 0^a ↔ 0^a 1`. -/
def sturmianZeroRunY (A S c r A_r jStar a : ℕ) (ε : ℤ) : ℤ :=
  (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
    ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * ((2 : ℤ) ^ a - 1)

private lemma onesTotal_all_true (m : ℕ) (w : ℕ → Bool) (h : ∀ i < m, w i = true) :
    onesTotal m w = m := by
  induction m with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [onesTotal_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h t (Nat.lt_succ_self t)]
    simp

private lemma onesTotal_all_false (m : ℕ) (w : ℕ → Bool) (h : ∀ i < m, w i = false) :
    onesTotal m w = 0 := by
  induction m with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [onesTotal_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h t (Nat.lt_succ_self t)]
    simp

private lemma wordC_all_true (m : ℕ) (w : ℕ → Bool) (h : ∀ i < m, w i = true) :
    wordC m w = 3 ^ m - 2 ^ m := by
  induction m with
  | zero => simp [wordC]
  | succ t ih =>
    have h23 : 2 ^ t ≤ 3 ^ t := Nat.pow_le_pow_left (by decide) t
    rw [wordC_succ, h t (Nat.lt_succ_self t)]
    simp only [↓reduceIte, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), pow_succ']
    omega

private lemma wordC_all_false (m : ℕ) (w : ℕ → Bool) (h : ∀ i < m, w i = false) :
    wordC m w = 0 := by
  induction m with
  | zero => simp [wordC]
  | succ t ih =>
    rw [wordC_succ, h t (Nat.lt_succ_self t)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi))

private lemma run_prefix_tail_eq (S m : ℕ) (hmS : m + 1 ≤ S) (w : ℕ → Bool) :
    (∀ k < S - (m + 1), rotPrefixRight S m w (k + (m + 1)) = w (k + (m + 1))) ∧
    (∀ k < S - (m + 1), rotPrefixLeft S m w (k + (m + 1)) = w (k + (m + 1))) := by
  constructor
  · intro k hk
    have hlt : k + (m + 1) < S := by omega
    dsimp only [rotPrefixRight]
    rw [Nat.mod_eq_of_lt hlt]
    simp only [show k + (m + 1) ≠ 0 by omega, show ¬ (k + (m + 1) ≤ m) by omega, ↓reduceIte]
  · intro k hk
    have hlt : k + (m + 1) < S := by omega
    dsimp only [rotPrefixLeft]
    rw [Nat.mod_eq_of_lt hlt]
    simp only [show ¬ (k + (m + 1) < m) by omega, show k + (m + 1) ≠ m by omega, ↓reduceIte]

private lemma onesTotal_and_wordC_leading_one_run (b : ℕ)
    (w : ℕ → Bool) (hhead : (∀ i < b, w i = true) ∧ w b = false) :
    onesTotal (b + 1) w = b ∧ wordC (b + 1) w = 3 ^ b - 2 ^ b := by
  rw [onesTotal_succ, wordC_succ, hhead.2]
  simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
  exact ⟨onesTotal_all_true b w hhead.1, wordC_all_true b w hhead.1⟩

private lemma onesTotal_and_wordC_trailing_one_run (b : ℕ)
    (w : ℕ → Bool) (hhead : w 0 = false ∧ (∀ i : ℕ, 1 ≤ i → i ≤ b → w i = true)) :
    onesTotal (b + 1) w = b ∧ wordC (b + 1) w = 2 * (3 ^ b - 2 ^ b) := by
  have h1b : 1 + b = b + 1 := Nat.add_comm 1 b
  have hone1 : onesTotal 1 w = 0 := onesTotal_all_false 1 w fun i hi => by
    have : i = 0 := by omega
    subst this; exact hhead.1
  have hwc1 : wordC 1 w = 0 := wordC_all_false 1 w fun i hi => by
    have : i = 0 := by omega
    subst this; exact hhead.1
  have htail_1 : ∀ i < b, w (i + 1) = true := fun i hi => hhead.2 (i + 1) (by omega) (by omega)
  constructor
  · have ha := onesTotal_append 1 b w; rw [h1b] at ha
    rw [ha, hone1, onesTotal_congr htail_1, onesTotal_all_true _ _ (fun _ _ => rfl), zero_add]
  · have ha := wordC_append 1 b w; rw [h1b] at ha
    rw [ha, hwc1, mul_zero, zero_add, pow_one, wordC_congr htail_1, wordC_all_true _ _ (fun _ _ => rfl)]

private lemma onesTotal_and_wordC_leading_zero_run (a : ℕ)
    (w : ℕ → Bool) (hhead : (∀ i < a, w i = false) ∧ w a = true) :
    onesTotal (a + 1) w = 1 ∧ wordC (a + 1) w = 2 ^ a := by
  rw [onesTotal_succ, wordC_succ, hhead.2]
  simp only [↓reduceIte]
  rw [onesTotal_all_false a w hhead.1, wordC_all_false a w hhead.1]
  omega

private lemma onesTotal_and_wordC_trailing_zero_run (a : ℕ)
    (w : ℕ → Bool) (hhead : w 0 = true ∧ (∀ i : ℕ, 1 ≤ i → i ≤ a → w i = false)) :
    onesTotal (a + 1) w = 1 ∧ wordC (a + 1) w = 1 := by
  have h1a : 1 + a = a + 1 := Nat.add_comm 1 a
  have h1w : ∀ i < 1, w i = true := fun i hi => by rw [show i = 0 by omega]; exact hhead.1
  have hone1 : onesTotal 1 w = 1 := onesTotal_all_true 1 w h1w
  have hwc1 : wordC 1 w = 1 := by rw [wordC_all_true 1 w h1w]; decide
  have htail_0 : ∀ i < a, w (i + 1) = false := fun i hi => hhead.2 (i + 1) (by omega) (by omega)
  constructor
  · have ha1 := onesTotal_append 1 a w; rw [h1a] at ha1
    rw [ha1, hone1, onesTotal_congr htail_0, onesTotal_all_false _ _ (fun _ _ => rfl), add_zero]
  · have ha1 := wordC_append 1 a w; rw [h1a] at ha1
    rw [ha1, hwc1, onesTotal_congr htail_0, onesTotal_all_false _ _ (fun _ _ => rfl),
      wordC_congr htail_0, wordC_all_false _ _ (fun _ _ => rfl)]; simp

private lemma prefix_swap_diff_nat (S p A : ℕ) (hpS : p ≤ S) (w w' : ℕ → Bool)
    (htail : ∀ k < S - p, w' (k + p) = w (k + p))
    (hp_ones : onesTotal p w' = onesTotal p w) (hones : onesTotal S w = A) :
    onesTotal S w' = A ∧
    wordC S w' + 3 ^ (A - onesTotal p w) * wordC p w =
      wordC S w + 3 ^ (A - onesTotal p w) * wordC p w' := by
  have hsplit : p + (S - p) = S := Nat.add_sub_cancel' hpS
  have ho_t := onesTotal_congr htail
  have hc_t := wordC_congr htail
  have ha1 := onesTotal_append p (S - p) w
  have ha2 := onesTotal_append p (S - p) w'
  rw [hsplit] at ha1 ha2
  have htail_cnt : onesTotal (S - p) (fun k => w (k + p)) = A - onesTotal p w := by omega
  have hones_w' : onesTotal S w' = A := by omega
  have hwc1 := wordC_append p (S - p) w
  have hwc2 := wordC_append p (S - p) w'
  rw [hsplit, htail_cnt] at hwc1
  rw [hsplit, ho_t, htail_cnt, hc_t] at hwc2
  refine ⟨hones_w', ?_⟩
  linarith [hwc1, hwc2]

/-- **Principal Declaration 4 (`wordC_one_run_and_zero_run_transposition_identities`):**
Exact subtraction-free `wordC` formulas for arbitrary run-length prefix transpositions
(`1^b 0 ↔ 0 1^b` and `1 0^a ↔ 0^a 1`) in any word `w` with `onesTotal S w = A`. -/
theorem wordC_one_run_and_zero_run_transposition_identities (S A : ℕ) (w : ℕ → Bool)
    (hones : onesTotal S w = A) :
    (∀ b : ℕ, 1 ≤ b → b ≤ A → b + 1 ≤ S →
      (((∀ i < b, w i = true) ∧ w b = false) →
        onesTotal S (rotPrefixRight S b w) = A ∧
        (wordC S (rotPrefixRight S b w) : ℤ) =
          (wordC S w : ℤ) + (3 : ℤ) ^ (A - b) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) ∧
      ((w 0 = false ∧ (∀ i : ℕ, 1 ≤ i → i ≤ b → w i = true)) →
        onesTotal S (rotPrefixLeft S b w) = A ∧
        (wordC S (rotPrefixLeft S b w) : ℤ) =
          (wordC S w : ℤ) - (3 : ℤ) ^ (A - b) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b))) ∧
    (∀ a : ℕ, 1 ≤ a → 1 ≤ A → a + 1 ≤ S →
      ((w 0 = true ∧ (∀ i : ℕ, 1 ≤ i → i ≤ a → w i = false)) →
        onesTotal S (rotPrefixLeft S a w) = A ∧
        (wordC S (rotPrefixLeft S a w) : ℤ) =
          (wordC S w : ℤ) + (3 : ℤ) ^ (A - 1) * ((2 : ℤ) ^ a - 1)) ∧
      (((∀ i < a, w i = false) ∧ w a = true) →
        onesTotal S (rotPrefixRight S a w) = A ∧
        (wordC S (rotPrefixRight S a w) : ℤ) =
          (wordC S w : ℤ) - (3 : ℤ) ^ (A - 1) * ((2 : ℤ) ^ a - 1))) := by
  constructor
  · intro b hb hbA hbS
    have htail := run_prefix_tail_eq S b hbS w
    have h23 : 2 ^ b ≤ 3 ^ b := Nat.pow_le_pow_left (by decide) b
    constructor
    · rintro ⟨h1s, hb0⟩
      let w2 := rotPrefixRight S b w
      have hw2_head : w2 0 = false ∧ (∀ i : ℕ, 1 ≤ i → i ≤ b → w2 i = true) := by
        refine ⟨by dsimp [w2, rotPrefixRight]; simp [hb0], fun i hi1 hib => ?_⟩
        dsimp only [w2, rotPrefixRight]; rw [Nat.mod_eq_of_lt (by omega : i < S)]
        simp only [show i ≠ 0 by omega, hib, ↓reduceIte]; exact h1s (i - 1) (by omega)
      have hpw := onesTotal_and_wordC_leading_one_run b w ⟨h1s, hb0⟩
      have hpw2 := onesTotal_and_wordC_trailing_one_run b w2 hw2_head
      have hdiff := prefix_swap_diff_nat S (b + 1) A hbS w w2 htail.1 (by rw [hpw.1, hpw2.1]) hones
      rw [hpw.1, hpw.2, hpw2.2] at hdiff
      have hmul2 : 3 ^ (A - b) * (2 * (3 ^ b - 2 ^ b)) =
          3 ^ (A - b) * (3 ^ b - 2 ^ b) + 3 ^ (A - b) * (3 ^ b - 2 ^ b) := by ring
      have hZ : (wordC S w2 : ℤ) = (wordC S w : ℤ) + ((3 ^ (A - b) * (3 ^ b - 2 ^ b) : ℕ) : ℤ) := by
        exact_mod_cast (by omega : wordC S w2 = wordC S w + 3 ^ (A - b) * (3 ^ b - 2 ^ b))
      rw [hZ]; push_cast [h23]; exact ⟨hdiff.1, rfl⟩
    · rintro ⟨hw0, h1s⟩
      let w2 := rotPrefixLeft S b w
      have hw2_head : (∀ i < b, w2 i = true) ∧ w2 b = false := by
        refine ⟨fun i hib => ?_, by dsimp [w2, rotPrefixLeft]; rw [Nat.mod_eq_of_lt (by omega : b < S)]; simp [hw0]⟩
        dsimp only [w2, rotPrefixLeft]; rw [Nat.mod_eq_of_lt (by omega : i < S)]; simp only [hib, ↓reduceIte]
        exact h1s (i + 1) (by omega) (by omega)
      have hpw := onesTotal_and_wordC_trailing_one_run b w ⟨hw0, h1s⟩
      have hpw2 := onesTotal_and_wordC_leading_one_run b w2 hw2_head
      have hdiff := prefix_swap_diff_nat S (b + 1) A hbS w w2 htail.2 (by rw [hpw.1, hpw2.1]) hones
      rw [hpw.1, hpw.2, hpw2.2] at hdiff
      have hmul2 : 3 ^ (A - b) * (2 * (3 ^ b - 2 ^ b)) =
          3 ^ (A - b) * (3 ^ b - 2 ^ b) + 3 ^ (A - b) * (3 ^ b - 2 ^ b) := by ring
      have hZ : (wordC S w2 : ℤ) + ((3 ^ (A - b) * (3 ^ b - 2 ^ b) : ℕ) : ℤ) = (wordC S w : ℤ) := by
        exact_mod_cast (by omega : wordC S w2 + 3 ^ (A - b) * (3 ^ b - 2 ^ b) = wordC S w)
      push_cast [h23] at hZ; exact ⟨hdiff.1, by linarith⟩
  · intro a ha hA haS
    have htail := run_prefix_tail_eq S a haS w
    have h12 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by decide)
    constructor
    · rintro ⟨hw0, h0s⟩
      let w2 := rotPrefixLeft S a w
      have hw2_head : (∀ i < a, w2 i = false) ∧ w2 a = true := by
        refine ⟨fun i hia => ?_, by dsimp [w2, rotPrefixLeft]; rw [Nat.mod_eq_of_lt (by omega : a < S)]; simp [hw0]⟩
        dsimp only [w2, rotPrefixLeft]; rw [Nat.mod_eq_of_lt (by omega : i < S)]; simp only [hia, ↓reduceIte]
        exact h0s (i + 1) (by omega) (by omega)
      have hpw := onesTotal_and_wordC_trailing_zero_run a w ⟨hw0, h0s⟩
      have hpw2 := onesTotal_and_wordC_leading_zero_run a w2 hw2_head
      have hdiff := prefix_swap_diff_nat S (a + 1) A haS w w2 htail.2 (by rw [hpw.1, hpw2.1]) hones
      rw [hpw.1, hpw.2, hpw2.2] at hdiff
      have hsub_mul : 3 ^ (A - 1) * 1 + 3 ^ (A - 1) * (2 ^ a - 1) = 3 ^ (A - 1) * 2 ^ a := by
        rw [← mul_add, Nat.add_sub_of_le h12]
      have hZ : (wordC S w2 : ℤ) = (wordC S w : ℤ) + ((3 ^ (A - 1) * (2 ^ a - 1) : ℕ) : ℤ) := by
        exact_mod_cast (by omega : wordC S w2 = wordC S w + 3 ^ (A - 1) * (2 ^ a - 1))
      rw [hZ]; push_cast [h12]; exact ⟨hdiff.1, rfl⟩
    · rintro ⟨h0s, hwa⟩
      let w2 := rotPrefixRight S a w
      have hw2_head : w2 0 = true ∧ (∀ i : ℕ, 1 ≤ i → i ≤ a → w2 i = false) := by
        refine ⟨by dsimp [w2, rotPrefixRight]; simp [hwa], fun i hi1 hia => ?_⟩
        dsimp only [w2, rotPrefixRight]; rw [Nat.mod_eq_of_lt (by omega : i < S)]
        simp only [show i ≠ 0 by omega, hia, ↓reduceIte]; exact h0s (i - 1) (by omega)
      have hpw := onesTotal_and_wordC_leading_zero_run a w ⟨h0s, hwa⟩
      have hpw2 := onesTotal_and_wordC_trailing_zero_run a w2 hw2_head
      have hdiff := prefix_swap_diff_nat S (a + 1) A haS w w2 htail.1 (by rw [hpw.1, hpw2.1]) hones
      rw [hpw.1, hpw.2, hpw2.2] at hdiff
      have hsub_mul : 3 ^ (A - 1) * 1 + 3 ^ (A - 1) * (2 ^ a - 1) = 3 ^ (A - 1) * 2 ^ a := by
        rw [← mul_add, Nat.add_sub_of_le h12]
      have hZ : (wordC S w2 : ℤ) + ((3 ^ (A - 1) * (2 ^ a - 1) : ℕ) : ℤ) = (wordC S w : ℤ) := by
        exact_mod_cast (by omega : wordC S w2 + 3 ^ (A - 1) * (2 ^ a - 1) = wordC S w)
      push_cast [h12] at hZ; exact ⟨hdiff.1, by linarith⟩

/-! ## 2. Exact 3-Term `{2, 3}`-Unit Run-Transposition Reduction & Padé `κ = 14` Cap -/

private lemma coprime_int_two_three_pow (A S a b : ℕ) (hA : 1 ≤ A) (hlt : 3 ^ A < 2 ^ S) :
    IsCoprime ((3 : ℤ) ^ a * (2 : ℤ) ^ b) ((2 : ℤ) ^ S - (3 : ℤ) ^ A) := by
  have hS : 1 ≤ S := by
    by_contra h0
    have hz : S = 0 := by omega
    rw [hz, pow_zero] at hlt
    have h3 : 1 ≤ 3 ^ A := Nat.one_le_pow _ _ (by decide)
    omega
  have hcop_nat : Nat.Coprime (3 ^ a * 2 ^ b) (2 ^ S - 3 ^ A) :=
    (coprime_diff_smooth hS hA hlt a b).symm
  have hD_cast : ((2 ^ S - 3 ^ A : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by zify [hlt.le]
  rw [← hD_cast, show (3 : ℤ) ^ a * (2 : ℤ) ^ b = ((3 ^ a * 2 ^ b : ℕ) : ℤ) by push_cast; rfl,
    Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
  exact hcop_nat

private lemma two_pow_mod_three_eq (b : ℕ) : 2 ^ b % 3 = 1 ∨ 2 ^ b % 3 = 2 := by
  induction b with
  | zero => left; decide
  | succ k ih => rw [pow_succ']; rcases ih with h | h <;> [right; left] <;> omega

private lemma run_parity_odd_ne_zero (t1 t2 ε : ℤ) (ht1 : t1 % 2 = 0)
    (ht2 : t2 % 2 = 1) (hε : ε = 1 ∨ ε = -1) : t1 + ε * t2 ≠ 0 := by
  intro hz
  have hm := congrArg (· % 2) hz
  rcases hε with rfl | rfl
  · rw [Int.add_emod, ht1, zero_add, one_mul] at hm; simp [ht2] at hm
  · rw [Int.add_emod, ht1, zero_add, Int.mul_emod, ht2] at hm; norm_num at hm

private lemma run_mechPos_zero_jStar (A S c jStar : ℕ) (hA : 2 ≤ A) (hAS : A < S)
    (hs0 : mechPos A S c jStar = 0) : jStar = 0 := by
  unfold mechPos at hs0
  by_contra hjnz
  have hnum : A ≤ jStar * S + c := by nlinarith [Nat.pos_of_ne_zero hjnz]
  have hdiv : 1 ≤ (jStar * S + c) / A := Nat.div_pos hnum (by omega)
  omega

private lemma run_three_min_dvd (k A_r A r S : ℕ) (hArA : A_r ≤ A) (p2 ε coef : ℤ) :
    (3 : ℤ) ^ min k A_r ∣
      (3 : ℤ) ^ k * p2 + ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * coef := by
  rw [mul_assoc ε]
  exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow (3 : ℤ) (min_le_left _ _)) _)
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_sub
      (dvd_mul_of_dvd_right (pow_dvd_pow (3 : ℤ) (min_le_right _ _)) _)
      (pow_dvd_pow (3 : ℤ) (le_trans (min_le_right _ _) hArA))) _) _)

private lemma sturmianOneRunY_ne_zero (A S c r A_r jStar b : ℕ) (hA : 2 ≤ A) (hAS : A < S)
    (hr : r < S) (_hSAr : S * A_r = r * A + 1) (hAr_lt : A_r < A) (hjStar : jStar < A)
    (hb : 1 ≤ b) (_hbA : b ≤ A) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    sturmianOneRunY A S c r A_r jStar b ε ≠ 0 := by
  by_cases hs0 : mechPos A S c jStar = 0
  · have hj0 := run_mechPos_zero_jStar A S c jStar hA hAS hs0
    subst hj0
    dsimp only [sturmianOneRunY]
    rw [Nat.sub_zero, hs0, pow_zero, mul_one]
    have hmod_1 : (3 : ℤ) ^ (A_r + 1) ∣ (3 : ℤ) ^ (A + b - 1) := pow_dvd_pow (3 : ℤ) (by omega)
    have hmod_3A : (3 : ℤ) ^ (A_r + 1) ∣ (3 : ℤ) ^ A := pow_dvd_pow (3 : ℤ) (by omega)
    have hnd_diff : ¬ ((3 : ℤ) ∣ ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) := by
      have h2b : ((2 : ℤ) ^ b) % 3 = 1 ∨ ((2 : ℤ) ^ b) % 3 = 2 := by
        rcases two_pow_mod_three_eq b with h | h <;> [left; right] <;> exact_mod_cast h
      have h3b : (3 : ℤ) ∣ (3 : ℤ) ^ b := dvd_pow_self 3 (Nat.ne_of_gt hb)
      rcases h3b with ⟨k, hk⟩; rw [hk]; rcases h2b with h | h <;> omega
    have hnd_2 : ¬ ((3 : ℤ) ∣ (2 : ℤ) ^ (S - r)) := by
      intro h3
      have h3n : 3 ∣ 2 ^ (S - r) := Int.natCast_dvd.mp h3
      exact absurd ((Nat.Prime.dvd_of_dvd_pow (by decide) h3n)) (by decide)
    intro hz
    have hdvd_prod : (3 : ℤ) ^ (A_r + 1) ∣
        ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b) := by
      have hdvd_tot : (3 : ℤ) ^ (A_r + 1) ∣
          (3 : ℤ) ^ (A + b - 1) + ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) *
            ((3 : ℤ) ^ b - (2 : ℤ) ^ b) := by rw [hz]; exact dvd_zero _
      have heq : ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b) =
          ((3 : ℤ) ^ (A + b - 1) + ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) *
            ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) -
          (3 : ℤ) ^ (A + b - 1) + ε * (3 : ℤ) ^ A * ((3 : ℤ) ^ b - (2 : ℤ) ^ b) := by ring
      rw [heq]
      exact dvd_add (dvd_sub hdvd_tot hmod_1) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hmod_3A _) _)
    have hdvd_3Ar : (3 : ℤ) ^ (A_r + 1) ∣ (3 : ℤ) ^ A_r * (ε * (2 : ℤ) ^ (S - r) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) := by
      have heq : (3 : ℤ) ^ A_r * (ε * (2 : ℤ) ^ (S - r) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) =
          ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b) := by ring
      rwa [heq]
    have hpow_succ : (3 : ℤ) ^ (A_r + 1) = (3 : ℤ) ^ A_r * 3 := by rw [pow_succ]
    rw [hpow_succ] at hdvd_3Ar
    have h3_dvd : (3 : ℤ) ∣ ε * (2 : ℤ) ^ (S - r) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b) :=
      Int.dvd_of_mul_dvd_mul_left (by positivity : (3 : ℤ) ^ A_r ≠ 0) hdvd_3Ar
    have hp3 : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rcases hp3.dvd_or_dvd h3_dvd with h3e2 | h3d
    · rcases hp3.dvd_or_dvd h3e2 with h3e | h3_2
      · rcases hε with rfl | rfl <;> omega
      · exact hnd_2 h3_2
    · exact hnd_diff h3d
  · have hs1 : 1 ≤ mechPos A S c jStar := Nat.pos_of_ne_zero hs0
    rcases dvd_mul_of_dvd_right (dvd_pow_self (2 : ℤ) (Nat.ne_of_gt hs1)) ((3 : ℤ) ^ (A + b - 1 - jStar)) with ⟨k1, hk1⟩
    rcases dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega : S - r ≠ 0)) ((3 : ℤ) ^ A_r) with ⟨k2, hk2⟩
    rcases dvd_pow_self (2 : ℤ) (Nat.ne_of_gt hb) with ⟨k3, hk3⟩
    have h3odd : ((3 : ℤ) ^ A) % 2 = 1 := by exact_mod_cast (by simp [Nat.pow_mod] : 3 ^ A % 2 = 1)
    have h3b_odd : ((3 : ℤ) ^ b) % 2 = 1 := by exact_mod_cast (by simp [Nat.pow_mod] : 3 ^ b % 2 = 1)
    have h1m : ((3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar) % 2 = 0 := by rw [hk1]; omega
    have hxy : (((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) % 2 = 1 := by
      rw [Int.mul_emod, show ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) % 2 = 1 by rw [hk2]; omega,
        show ((3 : ℤ) ^ b - (2 : ℤ) ^ b) % 2 = 1 by rw [hk3]; omega]; decide
    have hne := run_parity_odd_ne_zero _ _ ε h1m hxy hε
    intro hz; apply hne; dsimp only [sturmianOneRunY] at hz; rwa [← mul_assoc]

private lemma sturmianZeroRunY_valid_ne_zero (A S c r A_r jStar a : ℕ) (hA : 2 ≤ A) (hAS : A < S)
    (hlt : 3 ^ A < 2 ^ S) (hr_pos : 1 ≤ r) (hr_lt : r < S) (hSAr : S * A_r = r * A + 1)
    (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1)
    (ha : 1 ≤ a) (wc : ℕ → Bool) (hwc : wc = fun k => decide (isMechOne A S c (k % S)))
    (ε : ℤ) (h_valid : (ε = 1 ∧ wc 0 = true) ∨ (ε = -1 ∧ wc 0 = false)) :
    sturmianZeroRunY A S c r A_r jStar a ε ≠ 0 := by
  by_cases hs0 : mechPos A S c jStar = 0
  · have hj0 := run_mechPos_zero_jStar A S c jStar hA hAS hs0
    subst hj0
    have hc_eq : c = A - 1 := by
      unfold mechPos at hs0
      simp only [zero_mul, zero_add] at hs0
      have hcA : c < A := by
        by_contra hge
        exact absurd (Nat.div_pos (Nat.not_lt.mp hge) (by omega)) (by omega)
      rw [zero_mul, zero_add, Nat.mod_eq_of_lt hcA] at hjStar_mod
      exact hjStar_mod
    have hwc0 : wc 0 = true := by
      rw [hwc]; dsimp only
      rw [Nat.zero_mod, decide_eq_true_iff, isMechOne_iff_mod (by omega) hAS.le (by omega) (by omega),
        zero_mul, zero_add, Nat.mod_eq_of_lt (by omega : S - 1 - c < S)]
      omega
    have heps1 : ε = 1 := by
      rcases h_valid with ⟨rfl, _⟩ | ⟨_, hf⟩
      · rfl
      · exfalso; exact Bool.false_ne_true (hf.symm.trans hwc0)
    subst heps1
    have hp_gt : (3 : ℤ) ^ A < (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r := by
      have h3Ar_pow : (3 ^ A_r) ^ S = (3 ^ A) ^ r * 3 := by
        rw [← pow_mul, mul_comm A_r S, hSAr, pow_succ, mul_comm r A, pow_mul]
      have hpow : (3 ^ A) ^ S < (2 ^ (S - r) * 3 ^ A_r) ^ S := by
        have hlhs : (3 ^ A) ^ S = (3 ^ A) ^ (S - r) * (3 ^ A) ^ r := by
          rw [← pow_add, Nat.sub_add_cancel hr_lt.le]
        have hrhs : (2 ^ (S - r) * 3 ^ A_r) ^ S = ((2 ^ S) ^ (S - r) * (3 ^ A) ^ r) * 3 := by
          rw [mul_pow, ← pow_mul, mul_comm (S - r) S, pow_mul, h3Ar_pow]; ring
        have h1 : (3 ^ A) ^ (S - r) ≤ (2 ^ S) ^ (S - r) := Nat.pow_le_pow_left hlt.le _
        have h2 : (3 ^ A) ^ (S - r) * (3 ^ A) ^ r ≤ (2 ^ S) ^ (S - r) * (3 ^ A) ^ r :=
          Nat.mul_le_mul_right _ h1
        have hpos : 0 < (2 ^ S) ^ (S - r) * (3 ^ A) ^ r := by positivity
        omega
      exact_mod_cast (Nat.pow_lt_pow_iff_left (by omega : S ≠ 0)).mp hpow
    have h2a_ge : (1 : ℤ) ≤ (2 : ℤ) ^ a - 1 := by
      have h12 : (2 : ℤ) ≤ (2 : ℤ) ^ a := by
        exact_mod_cast le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha)
      linarith
    have hpos : (0 : ℤ) < sturmianZeroRunY A S c r A_r 0 a 1 := by
      dsimp only [sturmianZeroRunY]
      have h1 : (0 : ℤ) < (3 : ℤ) ^ (A - 0) * (2 : ℤ) ^ mechPos A S c 0 := by positivity
      have h2 : 0 ≤ 1 * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * ((2 : ℤ) ^ a - 1) := by
        nlinarith [sub_pos.mpr hp_gt, h2a_ge]
      linarith
    exact ne_of_gt hpos
  · have hs1 : 1 ≤ mechPos A S c jStar := Nat.pos_of_ne_zero hs0
    rcases dvd_mul_of_dvd_right (dvd_pow_self (2 : ℤ) (Nat.ne_of_gt hs1)) ((3 : ℤ) ^ (A - jStar)) with ⟨k1, hk1⟩
    rcases dvd_mul_of_dvd_left (dvd_pow_self (2 : ℤ) (by omega : S - r ≠ 0)) ((3 : ℤ) ^ A_r) with ⟨k2, hk2⟩
    rcases dvd_pow_self (2 : ℤ) (Nat.ne_of_gt ha) with ⟨k3, hk3⟩
    have h3odd : ((3 : ℤ) ^ A) % 2 = 1 := by exact_mod_cast (by simp [Nat.pow_mod] : 3 ^ A % 2 = 1)
    have h1m : ((3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar) % 2 = 0 := by rw [hk1]; omega
    have hxy : (((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * ((2 : ℤ) ^ a - 1)) % 2 = 1 := by
      rw [Int.mul_emod, show ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) % 2 = 1 by rw [hk2]; omega,
        show ((2 : ℤ) ^ a - 1) % 2 = 1 by rw [hk3]; omega]; decide
    have hε : ε = 1 ∨ ε = -1 := by rcases h_valid with ⟨h, _⟩ | ⟨h, _⟩ <;> [left; right] <;> exact h
    have hne := run_parity_odd_ne_zero _ _ ε h1m hxy hε
    intro hz; apply hne; dsimp only [sturmianZeroRunY] at hz; rwa [← mul_assoc]

private lemma run_mechTerm_lt_four_pow2 (A S c jStar : ℕ) (hA : 2 ≤ A) (hAS : A < S)
    (hc : c ≤ S - 2) (hlt : 3 ^ A < 2 ^ S) (hjStar : jStar < A) :
    (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar < 4 * (2 : ℤ) ^ S := by
  have hS_step1 : A * mechPos A S c jStar ≤ jStar * S + c := Nat.mul_div_le _ _
  have hc_lt_S : c < S := by omega
  have hpowA : (3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar) ^ A < (2 ^ S) ^ A := by
    have hlhs : (3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar) ^ A =
        (3 ^ A) ^ (A - 1 - jStar) * 2 ^ (A * mechPos A S c jStar) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (A - 1 - jStar) A,
        mul_comm (mechPos A S c jStar) A, pow_mul 3 A (A - 1 - jStar)]
    have h2_lt : 2 ^ (A * mechPos A S c jStar) < 2 ^ (jStar * S + S) :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    have h3_le : (3 ^ A) ^ (A - 1 - jStar) ≤ (2 ^ S) ^ (A - 1 - jStar) :=
      Nat.pow_le_pow_left hlt.le _
    calc (3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar) ^ A
        = (3 ^ A) ^ (A - 1 - jStar) * 2 ^ (A * mechPos A S c jStar) := hlhs
      _ < (3 ^ A) ^ (A - 1 - jStar) * 2 ^ (jStar * S + S) := Nat.mul_lt_mul_of_pos_left h2_lt (by positivity)
      _ ≤ (2 ^ S) ^ (A - 1 - jStar) * 2 ^ (jStar * S + S) := Nat.mul_le_mul_right _ h3_le
      _ = 2 ^ (S * (A - 1 - jStar) + (jStar * S + S)) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (S * A) := by
          congr 1; have : S * (A - 1 - jStar) + (jStar * S + S) = S * ((A - 1 - jStar) + (jStar + 1)) := by ring
          rw [this, show (A - 1 - jStar) + (jStar + 1) = A by omega]
      _ = (2 ^ S) ^ A := by rw [pow_mul]
  have hsub : 3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar < 2 ^ S :=
    (Nat.pow_lt_pow_iff_left (by omega : A ≠ 0)).mp hpowA
  have hsplit : 3 ^ (A - jStar) * 2 ^ mechPos A S c jStar =
      3 * (3 ^ (A - 1 - jStar) * 2 ^ mechPos A S c jStar) := by
    rw [show A - jStar = (A - 1 - jStar) + 1 by omega, pow_succ']; ring
  have hnat : 3 ^ (A - jStar) * 2 ^ mechPos A S c jStar < 4 * 2 ^ S := by omega
  exact_mod_cast hnat

private lemma six_pow2_le_pade14 (A S : ℕ) (hA : 2 ≤ A) (hAS : A < S) (hlt : 3 ^ A < 2 ^ S) :
    (6 : ℝ) * (2 : ℝ) ^ S ≤ (180 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
  have h15_ge1 : (1 : ℝ) ≤ (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14 := by
    have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 1 ≤ S)
    have hS14 : (1 : ℝ) ≤ (S : ℝ) ^ 14 := one_le_pow₀ hS1
    nlinarith [show (1 : ℝ) ≤ (15 * 10 ^ 55 : ℝ) by norm_num]
  by_cases h2 : 2 ^ S ≤ 2 * 3 ^ A
  · have hlin := CollatzAnalytic.linear_form_kappa14_tight_small S A (by omega) hAS.le
    have hpow_sub := CollatzAnalytic.pow_sub_ge_linear_form A S
    have hlog_pos : 0 < (S : ℝ) * log 2 - (A : ℝ) * log 3 := by
      have h3_lt_2 : (1 : ℝ) < (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
        rw [one_lt_div (by positivity : (0 : ℝ) < (3 : ℝ) ^ A)]
        exact_mod_cast hlt
      have hexp : Real.exp ((S : ℝ) * log 2 - (A : ℝ) * log 3) = (2 : ℝ) ^ S / (3 : ℝ) ^ A := by
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
      have := Real.log_pos h3_lt_2
      rwa [← hexp, Real.log_exp] at this
    rw [abs_of_pos hlog_pos] at hlin
    have h3A_cap : (3 : ℝ) ^ A ≤ ((15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14) * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
      have hDeq : ((2 ^ S - 3 ^ A : ℕ) : ℝ) = (2 : ℝ) ^ S - (3 : ℝ) ^ A := by
        have hsub : (2 ^ S - 3 ^ A : ℕ) + 3 ^ A = 2 ^ S := Nat.sub_add_cancel hlt.le
        have hR : ((2 ^ S - 3 ^ A : ℕ) : ℝ) + (3 : ℝ) ^ A = (2 : ℝ) ^ S := by exact_mod_cast hsub
        linarith
      rw [hDeq]
      have hmul := mul_le_mul_of_nonneg_left hpow_sub (by positivity : (0 : ℝ) ≤ (15 * 10 ^ 55 : ℝ) * (S : ℝ) ^ 14)
      nlinarith [hlin, hmul]
    have h2S_R : (2 : ℝ) ^ S ≤ 2 * (3 : ℝ) ^ A := by exact_mod_cast h2
    linarith
  · have hlt2 : 2 * 3 ^ A < 2 ^ S := Nat.not_le.mp h2
    have h2S_le_D : 2 ^ S < 2 * (2 ^ S - 3 ^ A) := by omega
    have h2S_R : (2 : ℝ) ^ S ≤ 2 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by exact_mod_cast h2S_le_D.le
    have hD_nn : (0 : ℝ) ≤ ((2 ^ S - 3 ^ A : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith

private lemma run_scaled_three_term_iff (A S c r A_r jStar k : ℕ) (hA : 2 ≤ A) (_hAS : A < S)
    (hlt : 3 ^ A < 2 ^ S) (hr : r < S) (hk1 : 1 ≤ k) (hkA : k ≤ A) (hjStar : jStar < A)
    (w2 : ℕ → Bool) (δ : ℤ)
    (hgen : ((2 ^ S - 3 ^ A) ∣ wordC S w2) ↔
      ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣
        ((3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar) +
          ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * ((wordC S w2 : ℤ) - (christoffelC A S c : ℤ)))))
    (hdiffZ : (wordC S w2 : ℤ) - (christoffelC A S c : ℤ) = (3 : ℤ) ^ (A - k) * δ) :
    ((2 ^ S - 3 ^ A) ∣ wordC S w2) ↔
      ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣
        ((3 : ℤ) ^ (A + k - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
          ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * δ)) := by
  let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ A
  let X : ℤ := (3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar) +
    ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * ((wordC S w2 : ℤ) - (christoffelC A S c : ℤ))
  let Y : ℤ := (3 : ℤ) ^ (A + k - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
    ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * δ
  have hD_split : (2 : ℤ) ^ S = D + (3 : ℤ) ^ A := by dsimp only [D]; ring
  have h2S : (2 : ℤ) ^ (S - r) * (2 : ℤ) ^ r = (2 : ℤ) ^ S := by rw [← pow_add, Nat.sub_add_cancel hr.le]
  have h3Aj : (3 : ℤ) ^ (A - k) * (3 : ℤ) ^ (A + k - 1 - jStar) =
      (3 : ℤ) ^ (A - 1 - jStar) * (3 : ℤ) ^ A := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hcong : (2 : ℤ) ^ (S - r) * X ≡ (3 : ℤ) ^ (A - k) * Y [ZMOD D] := by
    dsimp only [X, Y]; rw [hdiffZ, Int.modEq_iff_dvd]
    refine ⟨(3 : ℤ) ^ (A - k) * δ - (3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar, ?_⟩
    calc (3 : ℤ) ^ (A - k) * ((3 : ℤ) ^ (A + k - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
            ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * δ) -
          (2 : ℤ) ^ (S - r) * ((3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ (r + mechPos A S c jStar) +
            ((3 : ℤ) ^ A_r - (2 : ℤ) ^ r) * ((3 : ℤ) ^ (A - k) * δ))
        = ((3 : ℤ) ^ (A - k) * (3 : ℤ) ^ (A + k - 1 - jStar)) * (2 : ℤ) ^ mechPos A S c jStar -
            (3 : ℤ) ^ (A - k) * (3 : ℤ) ^ A * δ -
            (3 : ℤ) ^ (A - 1 - jStar) * ((2 : ℤ) ^ (S - r) * (2 : ℤ) ^ r) * (2 : ℤ) ^ mechPos A S c jStar +
            (3 : ℤ) ^ (A - k) * ((2 : ℤ) ^ (S - r) * (2 : ℤ) ^ r) * δ := by rw [pow_add]; ring
      _ = (3 : ℤ) ^ (A - 1 - jStar) * (3 : ℤ) ^ A * (2 : ℤ) ^ mechPos A S c jStar -
            (3 : ℤ) ^ (A - k) * (3 : ℤ) ^ A * δ -
            (3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ S * (2 : ℤ) ^ mechPos A S c jStar +
            (3 : ℤ) ^ (A - k) * (2 : ℤ) ^ S * δ := by rw [h2S, h3Aj]
      _ = D * ((3 : ℤ) ^ (A - k) * δ - (3 : ℤ) ^ (A - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar) := by
          rw [hD_split]; ring
  have hcop2 : IsCoprime ((2 : ℤ) ^ (S - r)) D := by
    simpa using coprime_int_two_three_pow A S 0 (S - r) (by omega) hlt
  have hcop3 : IsCoprime ((3 : ℤ) ^ (A - k)) D := by
    simpa using coprime_int_two_three_pow A S (A - k) 0 (by omega) hlt
  have hdvd2 : (D ∣ (2 : ℤ) ^ (S - r) * X) ↔ (D ∣ X) :=
    ⟨fun h => hcop2.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
  have hdvd3 : (D ∣ (3 : ℤ) ^ (A - k) * Y) ↔ (D ∣ Y) :=
    ⟨fun h => hcop3.symm.dvd_of_dvd_mul_left h, fun h => dvd_mul_of_dvd_right h _⟩
  exact hgen.trans (hdvd2.symm.trans ((Int.ModEq.dvd_iff hcong).trans hdvd3))

/-- **Principal Declaration 5 (`run_transposition_christoffel_three_term_reduction_and_pade_cap`):**
Couples arbitrary run-length transpositions (`0 1^b ↔ 1^b 0` and `0^a 1 ↔ 1 0^a`) with
`ChristoffelClosedFormModD` and Padé `κ = 14` (`TwoLogMeasureSharp`):
1. **`1`-run reductions (`1 ≤ b ≤ A`, `b + 1 ≤ S`):** exact equivalence `(2^S - 3^A) ∣ wordC S w2`
   `↔` `(2^S - 3^A) ∣ sturmianOneRunY`, universal non-vanishing `sturmianOneRunY ≠ 0`,
   valuation divisibility `3^min(A + b - 1 - jStar, A_r) ∣ sturmianOneRunY`, and Padé cap
   `|Y_1| ≤ 180 * 10^55 * 3^b * S^14 * (2^S - 3^A)`.
2. **`0`-run reductions (`1 ≤ a`, `a + 1 ≤ S`):** exact equivalence `(2^S - 3^A) ∣ wordC S w2`
   `↔` `(2^S - 3^A) ∣ sturmianZeroRunY`, valid-prefix non-vanishing, `3^min(A - jStar, A_r)`
   divisibility, and Padé cap `|Y_0| ≤ 180 * 10^55 * 2^a * S^14 * (2^S - 3^A)`. -/
theorem run_transposition_christoffel_three_term_reduction_and_pade_cap
    (A S c r jStar : ℕ) (hA : 2 ≤ A) (hAS : A < S) (hc : c ≤ S - 2) (hcop : Nat.Coprime A S)
    (hlt : 3 ^ A < 2 ^ S) (hr : r < S) (hrm : (r * A) % S = S - 1)
    (hjStar : jStar < A) (hjStar_mod : (jStar * S + c) % A = A - 1) :
    let A_r := (r * A + 1) / S
    let D : ℤ := (2 : ℤ) ^ S - (3 : ℤ) ^ A
    let wc : ℕ → Bool := fun k => decide (isMechOne A S c (k % S))
    (∀ b : ℕ, 1 ≤ b → b ≤ A → b + 1 ≤ S →
      (∀ ε : ℤ, ε = 1 ∨ ε = -1 →
        sturmianOneRunY A S c r A_r jStar b ε ≠ 0 ∧
        (3 : ℤ) ^ min (A + b - 1 - jStar) A_r ∣ sturmianOneRunY A S c r A_r jStar b ε ∧
        ((|sturmianOneRunY A S c r A_r jStar b ε| : ℝ) ≤
          (180 * 10 ^ 55 : ℝ) * (3 : ℝ) ^ b * (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ))) ∧
      ((∀ i < b, wc i = true) ∧ wc b = false →
        ((2 ^ S - 3 ^ A) ∣ wordC S (rotPrefixRight S b wc) ↔
          D ∣ sturmianOneRunY A S c r A_r jStar b 1)) ∧
      (wc 0 = false ∧ (∀ i : ℕ, 1 ≤ i → i ≤ b → wc i = true) →
        ((2 ^ S - 3 ^ A) ∣ wordC S (rotPrefixLeft S b wc) ↔
          D ∣ sturmianOneRunY A S c r A_r jStar b (-1)))) ∧
    (∀ a : ℕ, 1 ≤ a → a + 1 ≤ S →
      (∀ ε : ℤ, ε = 1 ∨ ε = -1 →
        (3 : ℤ) ^ min (A - jStar) A_r ∣ sturmianZeroRunY A S c r A_r jStar a ε ∧
        ((|sturmianZeroRunY A S c r A_r jStar a ε| : ℝ) ≤
          (180 * 10 ^ 55 : ℝ) * (2 : ℝ) ^ a * (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ))) ∧
      (wc 0 = true ∧ (∀ i : ℕ, 1 ≤ i → i ≤ a → wc i = false) →
        ((2 ^ S - 3 ^ A) ∣ wordC S (rotPrefixLeft S a wc) ↔
          D ∣ sturmianZeroRunY A S c r A_r jStar a 1) ∧
        sturmianZeroRunY A S c r A_r jStar a 1 ≠ 0) ∧
      ((∀ i < a, wc i = false) ∧ wc a = true →
        ((2 ^ S - 3 ^ A) ∣ wordC S (rotPrefixRight S a wc) ↔
          D ∣ sturmianZeroRunY A S c r A_r jStar a (-1)) ∧
        sturmianZeroRunY A S c r A_r jStar a (-1) ≠ 0)) := by
  intro A_r D wc
  have hbez := stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
  obtain ⟨r', hr'_lt, hr'_mod, hSAr', hr'_pos, hAr'_pos, hAr'_le, _, hpow_fn⟩ := hbez
  obtain ⟨_, _, hr'_uniq⟩ := exists_unique_carry_index (by omega : 1 ≤ S) hcop.symm
  have hr_eq : r = r' :=
    (hr'_uniq.2 r (Finset.mem_range.mpr hr) hrm).trans
      (hr'_uniq.2 r' (Finset.mem_range.mpr hr'_lt) hr'_mod).symm
  subst hr_eq
  obtain ⟨h2Sr_Ar, _⟩ := hpow_fn hlt
  have hAr_lt_A : A_r < A := by
    by_contra hge
    have hAr_eq : A_r = A := by omega
    change S * A_r = r * A + 1 at hSAr'
    rw [hAr_eq] at hSAr'
    have hmul : A * (S - r) = 1 := by
      have : S * A = r * A + 1 := hSAr'
      nlinarith [show r < S by omega]
    have hA1 : A ≤ 1 := by
      by_cases h0 : S - r = 0
      · omega
      · nlinarith [show 1 ≤ S - r by omega]
    omega
  have hones_wc : onesTotal S wc = A := by
    have hc_lt : c < S := by omega
    have hcongr : ∀ k < S, wc k = decide (S ≤ (k * A + (S - 1 - c)) % S + A) := fun k hk => by
      simp only [wc, Nat.mod_eq_of_lt hk, decide_eq_decide]
      exact isMechOne_iff_mod (by omega) hAS.le hc_lt hk
    rw [onesTotal_congr hcongr, onesTotal_mod_eq_div A S (by omega) hAS S (S - 1 - c) (by omega),
      Nat.mul_add_div (by omega : 0 < S), Nat.div_eq_of_lt (by omega : S - 1 - c < S), add_zero]
  have hwc_c : wordC S wc = christoffelC A S c :=
    wordC_isMechOne_eq_christoffelC A S c (by omega) hAS.le (by omega)
  have hgen := (one_swap_and_adjacent_swap_christoffel_three_term_iff A S c r jStar hA hAS hc hcop hlt
    hr hrm hjStar hjStar_mod).1
  have hids := wordC_one_run_and_zero_run_transposition_identities S A wc hones_wc
  have hpade_base := six_pow2_le_pade14 A S hA hAS hlt
  have ht1_4 : (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar < 4 * (2 : ℤ) ^ S :=
    run_mechTerm_lt_four_pow2 A S c jStar hA hAS hc hlt hjStar
  have hdiff_abs : |(2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A| < 2 * (2 : ℤ) ^ S := by
    have h1 : (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r < 2 * (2 : ℤ) ^ S := by
      have : ((2 ^ (S - r) * 3 ^ A_r : ℕ) : ℤ) < ((2 ^ (S + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr h2Sr_Ar
      simpa [pow_succ'] using this
    have h2 : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by exact_mod_cast hlt
    rw [abs_lt]; constructor <;> linarith [show (0 : ℤ) < (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r by positivity,
      show (0 : ℤ) < (3 : ℤ) ^ A by positivity]
  constructor
  · intro b hb hbA hbS
    have h1r_props : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
        sturmianOneRunY A S c r A_r jStar b ε ≠ 0 ∧
        (3 : ℤ) ^ min (A + b - 1 - jStar) A_r ∣ sturmianOneRunY A S c r A_r jStar b ε ∧
        ((|sturmianOneRunY A S c r A_r jStar b ε| : ℝ) ≤
          (180 * 10 ^ 55 : ℝ) * (3 : ℝ) ^ b * (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ)) := by
      intro ε hε
      have hne := sturmianOneRunY_ne_zero A S c r A_r jStar b hA hAS hr hSAr' hAr_lt_A hjStar hb hbA ε hε
      have h3m : (3 : ℤ) ^ min (A + b - 1 - jStar) A_r ∣ sturmianOneRunY A S c r A_r jStar b ε :=
        run_three_min_dvd (A + b - 1 - jStar) A_r A r S hAr'_le _ ε _
      have habs : |sturmianOneRunY A S c r A_r jStar b ε| ≤ (3 : ℤ) ^ b * (6 * (2 : ℤ) ^ S) := by
        have ht1_b : (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar ≤
            (3 : ℤ) ^ b * (4 * (2 : ℤ) ^ S) := by
          rw [show A + b - 1 - jStar = (b - 1) + (A - jStar) by omega, pow_add, mul_assoc]
          have h3b : (3 : ℤ) ^ (b - 1) ≤ (3 : ℤ) ^ b := pow_le_pow_right₀ (by norm_num) (by omega)
          have h1 := mul_le_mul h3b ht1_4.le (by positivity) (by positivity)
          linarith
        have hdiff_b : |(3 : ℤ) ^ b - (2 : ℤ) ^ b| ≤ (3 : ℤ) ^ b := by
          have h23 : (2 : ℤ) ^ b ≤ (3 : ℤ) ^ b := pow_le_pow_left₀ (by norm_num) (by norm_num) b
          have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ b := by positivity
          rw [abs_of_nonneg (by linarith)]; linarith
        have heps_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
        have htri := abs_add_le
          ((3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar)
          (ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b))
        have h1_nn : (0 : ℤ) ≤ (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar := by positivity
        rw [abs_of_nonneg h1_nn, abs_mul, abs_mul, heps_abs, one_mul] at htri
        have hmul_b : |((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A)| * |(3 : ℤ) ^ b - (2 : ℤ) ^ b| ≤
            (2 * (2 : ℤ) ^ S) * (3 : ℤ) ^ b :=
          mul_le_mul hdiff_abs.le hdiff_b (abs_nonneg _) (by positivity)
        dsimp only [sturmianOneRunY]; linarith
      have hpade_b : (3 : ℝ) ^ b * ((6 : ℝ) * (2 : ℝ) ^ S) ≤
          (180 * 10 ^ 55 : ℝ) * (3 : ℝ) ^ b * (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hpade_base (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ b)]
      exact ⟨hne, h3m, (by exact_mod_cast habs : (|sturmianOneRunY A S c r A_r jStar b ε| : ℝ) ≤ _).trans hpade_b⟩
    refine ⟨h1r_props, ?_, ?_⟩
    · intro hhead
      have h_id := (hids.1 b hb hbA hbS).1 hhead
      have hsc := run_scaled_three_term_iff A S c r A_r jStar b hA hAS hlt hr hb hbA hjStar
        (rotPrefixRight S b wc) (((3 : ℤ) ^ b - (2 : ℤ) ^ b)) (hgen _) (by rw [h_id.2, hwc_c]; ring)
      simpa [sturmianOneRunY] using hsc
    · intro hhead
      have h_id := (hids.1 b hb hbA hbS).2 hhead
      have hsc := run_scaled_three_term_iff A S c r A_r jStar b hA hAS hlt hr hb hbA hjStar
        (rotPrefixLeft S b wc) (-((3 : ℤ) ^ b - (2 : ℤ) ^ b)) (hgen _) (by rw [h_id.2, hwc_c]; ring)
      have heq : (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
          ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * -((3 : ℤ) ^ b - (2 : ℤ) ^ b) =
          sturmianOneRunY A S c r A_r jStar b (-1) := by dsimp only [sturmianOneRunY]; ring
      rwa [heq] at hsc
  · intro a ha haS
    have h0r_props : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
        (3 : ℤ) ^ min (A - jStar) A_r ∣ sturmianZeroRunY A S c r A_r jStar a ε ∧
        ((|sturmianZeroRunY A S c r A_r jStar a ε| : ℝ) ≤
          (180 * 10 ^ 55 : ℝ) * (2 : ℝ) ^ a * (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ)) := by
      intro ε hε
      have h3m : (3 : ℤ) ^ min (A - jStar) A_r ∣ sturmianZeroRunY A S c r A_r jStar a ε :=
        run_three_min_dvd (A - jStar) A_r A r S hAr'_le _ ε _
      have habs : |sturmianZeroRunY A S c r A_r jStar a ε| ≤ (2 : ℤ) ^ a * (6 * (2 : ℤ) ^ S) := by
        have h1_le_2a : (1 : ℤ) ≤ (2 : ℤ) ^ a := by exact_mod_cast Nat.one_le_pow a 2 (by decide)
        have ht1_a : (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar ≤
            (2 : ℤ) ^ a * (4 * (2 : ℤ) ^ S) := by
          have h1 := mul_le_mul h1_le_2a ht1_4.le (by positivity) (by positivity); linarith
        have hdiff_a : |(2 : ℤ) ^ a - 1| ≤ (2 : ℤ) ^ a := by rw [abs_of_nonneg (by linarith)]; linarith
        have heps_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
        have htri := abs_add_le
          ((3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar)
          (ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * ((2 : ℤ) ^ a - 1))
        have h1_nn : (0 : ℤ) ≤ (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar := by positivity
        rw [abs_of_nonneg h1_nn, abs_mul, abs_mul, heps_abs, one_mul] at htri
        have hmul_a : |((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A)| * |(2 : ℤ) ^ a - 1| ≤
            (2 * (2 : ℤ) ^ S) * (2 : ℤ) ^ a :=
          mul_le_mul hdiff_abs.le hdiff_a (abs_nonneg _) (by positivity)
        dsimp only [sturmianZeroRunY]; linarith
      have hpade_a : (2 : ℝ) ^ a * ((6 : ℝ) * (2 : ℝ) ^ S) ≤
          (180 * 10 ^ 55 : ℝ) * (2 : ℝ) ^ a * (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hpade_base (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ a)]
      exact ⟨h3m, (by exact_mod_cast habs : (|sturmianZeroRunY A S c r A_r jStar a ε| : ℝ) ≤ _).trans hpade_a⟩
    refine ⟨h0r_props, ?_, ?_⟩
    · intro hhead
      have h_id := (hids.2 a ha (by omega) haS).1 hhead
      have hsc := run_scaled_three_term_iff A S c r A_r jStar 1 hA hAS hlt hr le_rfl (by omega) hjStar
        (rotPrefixLeft S a wc) (((2 : ℤ) ^ a - 1)) (hgen _) (by rw [h_id.2, hwc_c]; ring)
      refine ⟨by simpa [sturmianZeroRunY, Nat.add_sub_cancel] using hsc, ?_⟩
      exact sturmianZeroRunY_valid_ne_zero A S c r A_r jStar a hA hAS hlt hr'_pos hr hSAr' hjStar
        hjStar_mod ha wc rfl 1 (Or.inl ⟨rfl, hhead.1⟩)
    · intro hhead
      have h_id := (hids.2 a ha (by omega) haS).2 hhead
      have hwc0 : wc 0 = false := hhead.1 0 ha
      have hsc := run_scaled_three_term_iff A S c r A_r jStar 1 hA hAS hlt hr le_rfl (by omega) hjStar
        (rotPrefixRight S a wc) (-((2 : ℤ) ^ a - 1)) (hgen _) (by rw [h_id.2, hwc_c]; ring)
      have heq : (3 : ℤ) ^ (A + 1 - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
          ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * -((2 : ℤ) ^ a - 1) =
          sturmianZeroRunY A S c r A_r jStar a (-1) := by
        dsimp only [sturmianZeroRunY]; rw [Nat.add_sub_cancel]; ring
      refine ⟨by rwa [heq] at hsc, ?_⟩
      exact sturmianZeroRunY_valid_ne_zero A S c r A_r jStar a hA hAS hlt hr'_pos hr hSAr' hjStar
        hjStar_mod ha wc rfl (-1) (Or.inr ⟨rfl, hwc0⟩)

end CollatzAnalytic.RunTranspositionChristoffelReduction

/- APAF Bioinformatics | RunTranspositionChristoffelReduction.lean | Approved | 2026-12-07 -/
