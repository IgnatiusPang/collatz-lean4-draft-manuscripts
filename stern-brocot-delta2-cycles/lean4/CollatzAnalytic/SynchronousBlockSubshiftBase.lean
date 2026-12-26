/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SturmianDiscrepancyCycles
import CollatzAnalytic.LowSelfShiftSwapExclusion
import CollatzAnalytic.CycleWordFoundations

/-!
# Synchronous `{B₀, B₁}^N` Subshift Block Words & Selector Polynomials (Base)

Extracted Sections 1 to 2 for `SynchronousBlockSubshiftClosure` (same namespace for exact API
parity): `genBlocksWord`, `selPoly`, drift identities, complementarity, bounds, and rotation
non-vanishing.
-/

namespace CollatzAnalytic.SynchronousBlockSubshiftClosure

open CollatzLean
open CollatzAnalytic.SturmianDiscrepancyCycles
open CollatzAnalytic.LowSelfShiftSwapExclusion
open CollatzAnalytic.CycleWordFoundations

/-! ## 1. Block Words and the Selector Polynomial `selPoly` -/

/-- Concatenation of `B₀` (`false`) and `B₁` (`true`) indexed by selector `s : List Bool`. -/
def genBlocksWord (B₀ B₁ : List Bool) : List Bool → List Bool
  | [] => []
  | b :: bs => (if b then B₁ else B₀) ++ genBlocksWord B₀ B₁ bs

/-- Selector polynomial `∑_{j : s[j] = true} 2^(P*j) * 3^(Q*(N - 1 - j))`. -/
def selPoly (P Q : ℕ) : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 3 ^ (Q * bs.length) else 0) + 2 ^ P * selPoly P Q bs

theorem genBlocksWord_length (P : ℕ) (B₀ B₁ : List Bool)
    (h₀ : B₀.length = P) (h₁ : B₁.length = P) (s : List Bool) :
    (genBlocksWord B₀ B₁ s).length = P * s.length := by
  induction s with
  | nil => simp [genBlocksWord]
  | cons b bs ih =>
    cases b <;> simp only [genBlocksWord, Bool.false_eq_true, ↓reduceIte, List.length_append,
      h₀, h₁, ih, List.length_cons] <;> ring

theorem genBlocksWord_shortcutOnes (Q : ℕ) (B₀ B₁ : List Bool)
    (h₀ : shortcutOnes B₀ = Q) (h₁ : shortcutOnes B₁ = Q) (s : List Bool) :
    shortcutOnes (genBlocksWord B₀ B₁ s) = Q * s.length := by
  induction s with
  | nil => simp [genBlocksWord, shortcutOnes]
  | cons b bs ih =>
    cases b <;> simp only [genBlocksWord, Bool.false_eq_true, ↓reduceIte, shortcutOnes_append,
      h₀, h₁, ih, List.length_cons] <;> ring

theorem genBlocksWord_append (B₀ B₁ u v : List Bool) :
    genBlocksWord B₀ B₁ (u ++ v) = genBlocksWord B₀ B₁ u ++ genBlocksWord B₀ B₁ v := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, genBlocksWord, ih, List.append_assoc]

theorem rotateWordLeft_P_genBlocksWord (P : ℕ) (B₀ B₁ : List Bool)
    (h₀ : B₀.length = P) (h₁ : B₁.length = P) (s : List Bool) :
    rotateWordLeft P (genBlocksWord B₀ B₁ s) = genBlocksWord B₀ B₁ (rotateWordLeft1 s) := by
  cases s with
  | nil =>
    have hnil : ∀ r : ℕ, rotateWordLeft r [] = [] := by
      intro r
      induction r with
      | zero => rfl
      | succ r ih => simp [rotateWordLeft, rotateWordLeft1, ih]
    simp [genBlocksWord, rotateWordLeft1, hnil]
  | cons b bs =>
    let blk := if b then B₁ else B₀
    have hlen : blk.length = P := by cases b <;> [exact h₀; exact h₁]
    simp only [genBlocksWord, rotateWordLeft1]
    change rotateWordLeft P (blk ++ genBlocksWord B₀ B₁ bs) =
      genBlocksWord B₀ B₁ (bs ++ [b])
    rw [← hlen, rotateWordLeft_length_append blk (genBlocksWord B₀ B₁ bs), genBlocksWord_append]
    cases b <;> simp [blk, genBlocksWord]

/-- Exact affine decomposition of `shortcutWordDrift (genBlocksWord B₀ B₁ s)` in `selPoly P Q s`. -/
theorem shortcutWordDrift_genBlocksWord_eq (P Q : ℕ) (B₀ B₁ : List Bool)
    (h₀_len : B₀.length = P) (h₁_len : B₁.length = P)
    (h₀_ones : shortcutOnes B₀ = Q) (h₁_ones : shortcutOnes B₁ = Q)
    (s : List Bool) :
    (shortcutWordDrift (genBlocksWord B₀ B₁ s) : ℤ) =
      (shortcutWordDrift B₀ : ℤ) * (geomPQ P Q s.length : ℤ) +
        ((shortcutWordDrift B₁ : ℤ) - (shortcutWordDrift B₀ : ℤ)) * (selPoly P Q s : ℤ) := by
  induction s with
  | nil => simp [genBlocksWord, shortcutWordDrift, geomPQ, selPoly]
  | cons b bs ih =>
    let blk := if b then B₁ else B₀
    have hlen : blk.length = P := by cases b <;> [exact h₀_len; exact h₁_len]
    change (shortcutWordDrift (blk ++ genBlocksWord B₀ B₁ bs) : ℤ) =
      (shortcutWordDrift B₀ : ℤ) * (geomPQ P Q (bs.length + 1) : ℤ) +
        ((shortcutWordDrift B₁ : ℤ) - (shortcutWordDrift B₀ : ℤ)) * (selPoly P Q (b :: bs) : ℤ)
    rw [shortcutWordDrift_append, genBlocksWord_shortcutOnes Q B₀ B₁ h₀_ones h₁_ones bs, hlen]
    push_cast
    rw [ih]
    cases b <;> simp only [blk, Bool.false_eq_true, ↓reduceIte, geomPQ, selPoly] <;>
      push_cast <;> ring

/-! ## 2. Complementarity, Positivity, Sub-Modulus Bound & Non-Vanishing -/

theorem selPoly_add_map_not (P Q : ℕ) (s : List Bool) :
    selPoly P Q s + selPoly P Q (s.map Bool.not) = geomPQ P Q s.length := by
  induction s with
  | nil => simp [selPoly, geomPQ]
  | cons b bs ih =>
    cases b <;>
      simp only [List.map_cons, Bool.not_false, Bool.not_true, selPoly, List.length_map,
        List.length_cons, Bool.false_eq_true, ↓reduceIte, geomPQ] <;>
      · rw [← ih, Nat.mul_add]; ring

theorem selPoly_le_geomPQ (P Q : ℕ) (s : List Bool) :
    selPoly P Q s ≤ geomPQ P Q s.length := by
  have h := selPoly_add_map_not P Q s
  omega

theorem selPoly_pos_of_true_mem (P Q : ℕ) (s : List Bool) (ht : true ∈ s) :
    0 < selPoly P Q s := by
  induction s with
  | nil => simp at ht
  | cons b bs ih =>
    rw [List.mem_cons] at ht
    cases b
    · rcases ht with h | h
      · contradiction
      · have hbs := ih h
        have h2pos : 0 < 2 ^ P := Nat.pow_pos (by decide)
        rw [selPoly]
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        exact Nat.mul_pos h2pos hbs
    · rw [selPoly]
      simp only [↓reduceIte]
      have h3pos : 0 < 3 ^ (Q * bs.length) := Nat.pow_pos (by decide)
      omega

theorem selPoly_lt_geomPQ_of_false_mem (P Q : ℕ) (s : List Bool) (hf : false ∈ s) :
    selPoly P Q s < geomPQ P Q s.length := by
  have ht : true ∈ s.map Bool.not := List.mem_map.mpr ⟨false, hf, rfl⟩
  have hpos := selPoly_pos_of_true_mem P Q (s.map Bool.not) ht
  have hsum := selPoly_add_map_not P Q s
  omega

theorem selPoly_eq_zero_of_all_false (P Q : ℕ) (s : List Bool)
    (hf : ∀ b ∈ s, b = false) :
    selPoly P Q s = 0 := by
  induction s with
  | nil => rfl
  | cons b bs ih =>
    have hb : b = false := hf b (by simp)
    subst hb
    simp [selPoly, ih (fun x hx => hf x (by simp [hx]))]

theorem selPoly_eq_geomPQ_of_all_true (P Q : ℕ) (s : List Bool)
    (ht : ∀ b ∈ s, b = true) :
    selPoly P Q s = geomPQ P Q s.length := by
  have hnot0 : selPoly P Q (s.map Bool.not) = 0 := by
    apply selPoly_eq_zero_of_all_false
    intro x hx
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    simp [ht b hb]
  have hsum := selPoly_add_map_not P Q s
  omega

/-- Clean `selPoly` right-extension by `false`: multiplies by `3^Q`. -/
private theorem selPoly_append_false_clean (P Q : ℕ) (bs : List Bool) :
    selPoly P Q (bs ++ [false]) = 3 ^ Q * selPoly P Q bs := by
  induction bs with
  | nil => simp [selPoly]
  | cons b bs ih =>
    simp only [List.cons_append, selPoly, List.length_append, List.length_cons, List.length_nil]
    rw [ih]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      ring
    · simp only [↓reduceIte]
      have hpow : 3 ^ (Q * (bs.length + 1)) = 3 ^ Q * 3 ^ (Q * bs.length) := by
        rw [Nat.mul_succ, add_comm (Q * bs.length) Q, pow_add]
      rw [hpow]
      ring

private theorem rotateWordLeft1_mem_iff (x : Bool) (s : List Bool) :
    x ∈ rotateWordLeft1 s ↔ x ∈ s := by
  cases s with
  | nil => simp [rotateWordLeft1]
  | cons b bs =>
    simp only [rotateWordLeft1, List.mem_append, List.mem_cons]
    tauto

private theorem rotateWordLeft1_map (f : Bool → Bool) (s : List Bool) :
    (rotateWordLeft1 s).map f = rotateWordLeft1 (s.map f) := by
  cases s <;> simp [rotateWordLeft1]

/-- Under `3^Q < 2^P`, shifting ANY non-constant selector `s` strictly changes `selPoly P Q s`. -/
theorem selPoly_rotateWordLeft1_ne (P Q : ℕ) (hlt : 3 ^ Q < 2 ^ P)
    (s : List Bool) (ht : true ∈ s) (hf : false ∈ s) :
    selPoly P Q (rotateWordLeft1 s) ≠ selPoly P Q s := by
  cases s with
  | nil => simp at ht
  | cons b bs =>
    cases b
    · have ht_bs : true ∈ bs := by
        rcases List.mem_cons.mp ht with h | h
        · contradiction
        · exact h
      have hpos : 0 < selPoly P Q bs := selPoly_pos_of_true_mem P Q bs ht_bs
      have h1 : selPoly P Q (false :: bs) = 2 ^ P * selPoly P Q bs := by simp [selPoly]
      have h2 : selPoly P Q (rotateWordLeft1 (false :: bs)) = 3 ^ Q * selPoly P Q bs := by
        simp [rotateWordLeft1, selPoly_append_false_clean]
      rw [h1, h2]
      exact ne_of_lt (Nat.mul_lt_mul_of_pos_right hlt hpos)
    · have hf_bs : false ∈ bs := by
        rcases List.mem_cons.mp hf with h | h
        · contradiction
        · exact h
      let s' := (true :: bs).map Bool.not
      have ht' : true ∈ bs.map Bool.not := List.mem_map.mpr ⟨false, hf_bs, rfl⟩
      have hpos' : 0 < selPoly P Q (bs.map Bool.not) :=
        selPoly_pos_of_true_mem P Q (bs.map Bool.not) ht'
      have h1' : selPoly P Q s' = 2 ^ P * selPoly P Q (bs.map Bool.not) := by
        simp [s', List.map_cons, selPoly]
      have h2' : selPoly P Q (rotateWordLeft1 s') =
          3 ^ Q * selPoly P Q (bs.map Bool.not) := by
        simp [s', List.map_cons, rotateWordLeft1, selPoly_append_false_clean]
      have hne' : selPoly P Q (rotateWordLeft1 s') ≠ selPoly P Q s' := by
        rw [h1', h2']
        exact ne_of_lt (Nat.mul_lt_mul_of_pos_right hlt hpos')
      have hsum1 := selPoly_add_map_not P Q (true :: bs)
      change selPoly P Q (true :: bs) + selPoly P Q s' = geomPQ P Q (true :: bs).length at hsum1
      have hsum2 := selPoly_add_map_not P Q (rotateWordLeft1 (true :: bs))
      rw [rotateWordLeft1_length, rotateWordLeft1_map Bool.not (true :: bs)] at hsum2
      change selPoly P Q (rotateWordLeft1 (true :: bs)) + selPoly P Q (rotateWordLeft1 s') =
        geomPQ P Q (true :: bs).length at hsum2
      intro heq
      rw [heq] at hsum2
      apply hne'
      omega

/-- Discrepancy `|selPoly (rot s) - selPoly s|` stays strictly inside `(0, geomPQ P Q s.length)`. -/
theorem selPoly_rotateWordLeft1_diff_lt_geomPQ (P Q : ℕ) (hlt : 3 ^ Q < 2 ^ P)
    (s : List Bool) (ht : true ∈ s) (hf : false ∈ s) :
    0 < |(selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)| ∧
      |(selPoly P Q (rotateWordLeft1 s) : ℤ) - (selPoly P Q s : ℤ)| <
        (geomPQ P Q s.length : ℤ) := by
  have hne := selPoly_rotateWordLeft1_ne P Q hlt s ht hf
  have hpos_s : 0 < selPoly P Q s := selPoly_pos_of_true_mem P Q s ht
  have hlt_s : selPoly P Q s < geomPQ P Q s.length := selPoly_lt_geomPQ_of_false_mem P Q s hf
  have hpos_r : 0 < selPoly P Q (rotateWordLeft1 s) :=
    selPoly_pos_of_true_mem P Q (rotateWordLeft1 s) ((rotateWordLeft1_mem_iff true s).mpr ht)
  have hlt_r : selPoly P Q (rotateWordLeft1 s) < geomPQ P Q s.length := by
    simpa [rotateWordLeft1_length] using
      selPoly_lt_geomPQ_of_false_mem P Q (rotateWordLeft1 s) ((rotateWordLeft1_mem_iff false s).mpr hf)
  refine ⟨abs_pos.mpr ?_, ?_⟩
  · intro heq
    apply hne
    exact_mod_cast sub_eq_zero.mp heq
  · rw [abs_lt]
    constructor <;> omega

end CollatzAnalytic.SynchronousBlockSubshiftClosure

-- APAF Bioinformatics | SynchronousBlockSubshiftBase.lean | Approved | 2026-12-26
