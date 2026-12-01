import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import CollatzLean.TwoSwapCycles
import CollatzAnalytic.NoChristoffelCycles

/-!
# General Word Numerator `wordC`, Append Identities & Equivalence Bridge

Provides the Mathlib4 `onesAfter` / `wordC` representation for arbitrary boolean parity words
`w : ℕ → Bool`, proving universal block telescoping (`collatz_block_eq_wordC`), congruence and
concatenation identities (`onesTotal_append`, `wordC_append`), and the exact equivalence bridge
`wordC_eq_shortcutWordDrift` to the Mathlib-free root library.
-/

namespace CollatzAnalytic.TwoSwapCutRotation

open scoped BigOperators
open CollatzAnalytic.NoChristoffelCycles

/-!
## 1. General Word Numerator `wordC` Without Sorted-Index Boilerplate
-/

/-- Count of `true` bits in `w` strictly between `k` and `S` (`k < i < S`). -/
def onesAfter (S : ℕ) (w : ℕ → Bool) (k : ℕ) : ℕ :=
  ((Finset.Ioo k S).filter (fun i => w i = true)).card

/-- Count of `true` bits in `w` on `0 .. S - 1`. -/
def onesTotal (S : ℕ) (w : ℕ → Bool) : ℕ :=
  ((Finset.range S).filter (fun i => w i = true)).card

/-- General Collatz cycle numerator `C(w)` defined directly via `onesAfter`. -/
def wordC (S : ℕ) (w : ℕ → Bool) : ℕ :=
  ∑ k ∈ Finset.range S, if w k then 3 ^ (onesAfter S w k) * 2 ^ k else 0

/-!
## 2. Telescoping `2^S * x S = 3^(onesTotal S w) * x 0 + wordC S w` for Arbitrary `w`
-/

lemma onesAfter_split {t S : ℕ} (ht : t < S) (w : ℕ → Bool) (k : ℕ) (hk : k < t) :
    onesAfter S w k =
      onesAfter t w k + (if w t then 1 else 0) + onesAfter S w t := by
  unfold onesAfter
  have h_part : Finset.Ioo k S = Finset.Ioo k t ∪ insert t (Finset.Ioo t S) := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_insert]
    omega
  have h_disj1 : Disjoint (Finset.Ioo k t) (insert t (Finset.Ioo t S)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Ioo, Finset.mem_insert] at hi1 hi2
    omega
  have ht_not : t ∉ (Finset.Ioo t S).filter (fun i => w i = true) := by simp
  rw [h_part, Finset.filter_union,
      Finset.card_union_of_disjoint (h_disj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.filter_insert]
  split_ifs with hwt
  · rw [Finset.card_insert_of_notMem ht_not]
    omega
  · omega

lemma onesTotal_succ (t : ℕ) (w : ℕ → Bool) :
    onesTotal (t + 1) w = onesTotal t w + (if w t then 1 else 0) := by
  unfold onesTotal
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hwt
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

lemma wordC_succ (t : ℕ) (w : ℕ → Bool) :
    wordC (t + 1) w =
      if w t then 3 * wordC t w + 2 ^ t else wordC t w := by
  unfold wordC
  rw [Finset.sum_range_succ]
  have h_top : onesAfter (t + 1) w t = 0 := by
    unfold onesAfter
    have : Finset.Ioo t (t + 1) = ∅ := by
      ext i
      simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
      omega
    simp [this]
  cases hwt : w t
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [h_top, hwt, Bool.false_eq_true, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa]
    · rfl
  · simp only [↓reduceIte, h_top, pow_zero, one_mul]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk_lt : k < t := Finset.mem_range.mp hk
    have h_oa := onesAfter_split (Nat.lt_succ_self t) w k hk_lt
    simp only [h_top, hwt, ↓reduceIte, add_zero] at h_oa
    split_ifs with hwk
    · rw [h_oa, pow_succ]
      ring
    · simp

/-- **Universal Block Telescoping Identity (`wordC`):**
For any parity word `w : ℕ → Bool` and trajectory `x : ℕ → ℕ` obeying `IsCollatzStep` on `0 .. S - 1`,
`2^S * x S = 3^(onesTotal S w) * x 0 + wordC S w`. -/
theorem collatz_block_eq_wordC (S : ℕ) (w : ℕ → Bool) (x : ℕ → ℕ)
    (h_step : ∀ k < S, IsCollatzStep (w k) (x k) (x (k + 1))) :
    2 ^ S * x S = 3 ^ (onesTotal S w) * x 0 + wordC S w := by
  induction S with
  | zero => simp [onesTotal, wordC]
  | succ t ih =>
    have ih_t := ih (fun k hk => h_step k (Nat.lt_succ_of_lt hk))
    have h_st := h_step t (Nat.lt_succ_self t)
    rw [onesTotal_succ, wordC_succ]
    cases hwt : w t
    · simp only [IsCollatzStep, hwt, Bool.false_eq_true, ↓reduceIte, add_zero] at h_st ⊢
      calc 2 ^ (t + 1) * x (t + 1)
          = 2 ^ t * (2 * x (t + 1)) := by rw [pow_succ]; ring
        _ = 2 ^ t * x t := by rw [h_st.2]
        _ = 3 ^ onesTotal t w * x 0 + wordC t w := ih_t
    · simp only [IsCollatzStep, hwt, ↓reduceIte] at h_st ⊢
      calc 2 ^ (t + 1) * x (t + 1)
          = 2 ^ t * (2 * x (t + 1)) := by rw [pow_succ]; ring
        _ = 2 ^ t * (3 * x t + 1) := by rw [h_st.2]
        _ = 3 * (2 ^ t * x t) + 2 ^ t := by ring
        _ = 3 * (3 ^ onesTotal t w * x 0 + wordC t w) + 2 ^ t := by rw [ih_t]
        _ = 3 ^ (onesTotal t w + 1) * x 0 + (3 * wordC t w + 2 ^ t) := by rw [pow_succ]; ring

/-!
## 3. Congruence, Append, and Equivalence Bridge to `shortcutWordDrift`
-/

lemma onesTotal_congr {S : ℕ} {u v : ℕ → Bool} (h : ∀ k < S, u k = v k) :
    onesTotal S u = onesTotal S v := by
  induction S with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [onesTotal_succ, onesTotal_succ, ih (fun k hk => h k (by omega)), h t (by omega)]

lemma wordC_congr {S : ℕ} {u v : ℕ → Bool} (h : ∀ k < S, u k = v k) :
    wordC S u = wordC S v := by
  induction S with
  | zero => simp [wordC]
  | succ t ih =>
    rw [wordC_succ, wordC_succ, ih (fun k hk => h k (by omega)), h t (by omega)]

/-- Ones count of a concatenation. -/
theorem onesTotal_append (S₁ S₂ : ℕ) (w : ℕ → Bool) :
    onesTotal (S₁ + S₂) w = onesTotal S₁ w + onesTotal S₂ (fun k => w (k + S₁)) := by
  induction S₂ with
  | zero => simp [onesTotal]
  | succ t ih =>
    rw [← Nat.add_assoc, onesTotal_succ, onesTotal_succ, ih, Nat.add_comm S₁ t]
    ring

/-- **Append identity:** `wordC` of a concatenation, for every word and every cut point. -/
theorem wordC_append (S₁ S₂ : ℕ) (w : ℕ → Bool) :
    wordC (S₁ + S₂) w =
      3 ^ onesTotal S₂ (fun k => w (k + S₁)) * wordC S₁ w +
        2 ^ S₁ * wordC S₂ (fun k => w (k + S₁)) := by
  induction S₂ with
  | zero => simp [onesTotal, wordC]
  | succ t ih =>
    rw [← Nat.add_assoc, wordC_succ, wordC_succ, onesTotal_succ, ih, Nat.add_comm S₁ t]
    cases h : w (t + S₁) with
    | false => simp
    | true =>
      simp [pow_succ, pow_add]
      ring

private lemma onesAfter_wordAt_cons_zero (b : Bool) (bs : List Bool) :
    onesAfter (bs.length + 1) (CollatzLean.wordAt (b :: bs)) 0 =
      onesTotal bs.length (CollatzLean.wordAt bs) := by
  unfold onesAfter onesTotal
  have h_img : Finset.Ioo 0 (bs.length + 1) = (Finset.range bs.length).image Nat.succ := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hi
      exact ⟨i - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [h_img, Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
  rfl

private lemma onesAfter_wordAt_cons_succ (b : Bool) (bs : List Bool) (k : ℕ) :
    onesAfter (bs.length + 1) (CollatzLean.wordAt (b :: bs)) (k + 1) =
      onesAfter bs.length (CollatzLean.wordAt bs) k := by
  unfold onesAfter
  have h_img : Finset.Ioo (k + 1) (bs.length + 1) = (Finset.Ioo k bs.length).image Nat.succ := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨i - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  rw [h_img, Finset.filter_image, Finset.card_image_of_injective _ Nat.succ_injective]
  rfl

/-- Exact equivalence between `onesTotal l.length (wordAt l)` and `CollatzLean.shortcutOnes l`. -/
theorem onesTotal_eq_shortcutOnes :
    ∀ l : List Bool,
      onesTotal l.length (CollatzLean.wordAt l) = CollatzLean.shortcutOnes l
  | [] => by simp [onesTotal, CollatzLean.shortcutOnes]
  | b :: bs => by
    have ih := onesTotal_eq_shortcutOnes bs
    rw [List.length_cons, CollatzLean.shortcutOnes, ← ih]
    unfold onesTotal
    have h_img : Finset.range (bs.length + 1) =
        insert 0 ((Finset.range bs.length).image Nat.succ) := by
      ext i
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro hi
        cases i with
        | zero => left; rfl
        | succ j => right; exact ⟨j, by omega, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩) <;> omega
    rw [h_img, Finset.filter_insert, Finset.filter_image]
    have h_fcong : ((Finset.range bs.length).filter (fun x => CollatzLean.wordAt (b :: bs) (Nat.succ x) = true)).image Nat.succ =
        ((Finset.range bs.length).filter (fun x => CollatzLean.wordAt bs x = true)).image Nat.succ := rfl
    rw [h_fcong]
    have h_not0_f : (0 : ℕ) ∉ ((Finset.range bs.length).filter (fun x => CollatzLean.wordAt bs x = true)).image Nat.succ := by
      simp only [Finset.mem_image]
      rintro ⟨j, _, hj⟩
      omega
    cases b
    · simp only [CollatzLean.wordAt, Bool.false_eq_true, ↓reduceIte, zero_add]
      exact Finset.card_image_of_injective _ Nat.succ_injective
    · simp only [CollatzLean.wordAt, ↓reduceIte]
      rw [Finset.card_insert_of_notMem h_not0_f,
          Finset.card_image_of_injective _ Nat.succ_injective]
      omega

/-- Exact equivalence between `wordC l.length (wordAt l)` and `CollatzLean.shortcutWordDrift l`. -/
theorem wordC_eq_shortcutWordDrift :
    ∀ l : List Bool,
      wordC l.length (CollatzLean.wordAt l) = CollatzLean.shortcutWordDrift l
  | [] => by simp [wordC, CollatzLean.shortcutWordDrift]
  | b :: bs => by
    have ih := wordC_eq_shortcutWordDrift bs
    unfold wordC
    rw [List.length_cons, Finset.sum_range_succ']
    have h_tail :
        (∑ k ∈ Finset.range bs.length,
          if CollatzLean.wordAt (b :: bs) (k + 1) then
            3 ^ onesAfter (bs.length + 1) (CollatzLean.wordAt (b :: bs)) (k + 1) * 2 ^ (k + 1)
          else 0) = 2 * wordC bs.length (CollatzLean.wordAt bs) := by
      unfold wordC
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [CollatzLean.wordAt, onesAfter_wordAt_cons_succ]
      split_ifs with hk
      · rw [pow_succ]; ring
      · ring
    rw [h_tail, ih, onesAfter_wordAt_cons_zero, onesTotal_eq_shortcutOnes]
    cases b
    · simp only [CollatzLean.wordAt, Bool.false_eq_true, ↓reduceIte, add_zero,
        CollatzLean.shortcutWordDrift]
    · simp only [CollatzLean.wordAt, ↓reduceIte, pow_zero, mul_one,
        CollatzLean.shortcutWordDrift]
      omega

end CollatzAnalytic.TwoSwapCutRotation
