/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.MultiRotMomentsAndCappedPadicBase
import CollatzAnalytic.CyclicReturnBoundedDropBase

/-!
# Binary-Digit `{1, 5}` Carry Algebra, `B = 2` Automaton & `SB #749` Core (`SB #749` File 3)

Standalone pure-Mathlib, zero-axiom formalisation of `W96-C1a` and the principal bundled
`SB #749` theorem (zero legacy `#613`/`#614`/`#689` hub imports, zero direct `MeasureTheory`,
zero direct `Padic`, zero `maxHeartbeats` or `maxRecDepth` overrides, zero `sorryAx`, zero
`Lean.ofReduceBool`; strictly excludes `W96-A1b`, `W96-B1b`, `W96-C1b` per Pattern #9;
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`).
Reconciles `W96-CAVEAT-3`, `W96-CAVEAT-4`, and `W96-CAVEAT-5`:

1. **Binary-digit `{1, 5}` swap identity (`W96-C1a`(i), `W96-CAVEAT-3`):**
   `C(1 0^{z₁} 11 0^{z₂}) - C(11 0^{z₂} 1 0^{z₁}) = 2(5 * 2^{z₁} - 2^{z₂ + 1} - 3)`,
   strictly `+6` at `B = 2` (`z₁ = z₂ = 1`) and positive for `z₁ = z₂ ≥ 1`, while explicitly
   flipping negative to `-2` at `(z₁, z₂) = (1, 2)` (`B ≥ 3`).
2. **Closed-form `{10, 110}*` extrema and uniqueness (`W96-C1a`(ii)):**
   `k = S - U`, `k₁ = 2S - 3U`, `k₂ = 2U - S`, `1/2 ≤ U/S < 1/α`,
   `C_min(k₁, k₂) = 5 * 3^{k₁}(9^{k₂} - 8^{k₂}) + 8^{k₂}(4^{k₁} - 3^{k₁})` uniquely at
   `(110)^{k₂}(10)^{k₁}`, and `C_max(k₁, k₂) = 9^{k₂}(4^{k₁} - 3^{k₁}) + 5 * 4^{k₁}(9^{k₂} - 8^{k₂})`
   uniquely at `(10)^{k₁}(110)^{k₂}`.
3. **Affine fixed points `(-5c, c)` and preceded run locks (`W96-C1a`(iii), `W96-CAVEAT-4`):**
   Under odd `c` (`3 ∤ c`) and explicit cyclic-predecessor entry `x_j ≡ c [ZMOD 3]`:
   `r` consecutive `110` blocks obey `8^r(x_{j+r} + 5c) = 9^r(x_j + 5c)`, `8^r ∣ x_j + 5c`,
   and `3^{2r+1} ∣ x_{j+r} + 5c`; `s` consecutive `10` blocks obey `4^s(x_{j+s} - c) = 3^s(x_j - c)`,
   `4^s ∣ x_j - c`, and `3^{s+1} ∣ x_{j+s} - c`. Explicit unpreceded counterexamples are included.
4. **`c = 1` transition automaton and peak floor (`W96-C1a`(iv), `W96-CAVEAT-4`, `W96-CAVEAT-5`):**
   Under `x_j ≡ 1 [ZMOD 3]`: `110 → 110` forces `x_j ≡ 187 [ZMOD 192]`, `x_{j+1} ≡ 211 [ZMOD 216]`,
   `x_{j+2} ≡ 238 [ZMOD 243]`; `110 → 10` forces `x_j ≡ 43 [ZMOD 96]`, `x_{j+1} ≡ 49 [ZMOD 108]`;
   any positive maximal `110^r → 10` run (`r ≥ 1`) satisfies `x_j ≥ 6 * 8^r - 5 ≥ 43` and
   `x_{j+r} ≥ 2 * 3^{2r+1} - 5 ≥ 49`.
   (Census note, `W96-CAVEAT-5`: across all `45` positive-`D` `{10, 110}*` slices with `S ≤ 24`,
   there are `0` `k₂ ≥ 1` `c = 1` hits and `12` repeat-`10` hits; in the `N ≤ 600` subset, `43`
   slices with `0` `k₂ ≥ 1` hits and `7` repeat-`10` hits.)
-/

namespace CollatzAnalytic.B2AffineAutomatonAndSB749Core

noncomputable section

open scoped BigOperators
open CollatzAnalytic
open CollatzAnalytic.GeneralPeriodicBlockCentreBase
open CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742
open CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase
open CollatzAnalytic.MultiRotMomentsAndCappedPadicBase
open CollatzAnalytic.CyclicReturnBoundedDropBase

/-! ## 1. Binary-Digit `{1, 5}` Block & `{10, 110}*` Definitions -/

/-- Block `1 0^z` (`u = 1`, digit `1`, multiplier `3`). -/
def block1 (z : ℕ) : List Bool := true :: List.replicate z false

/-- Block `11 0^z` (`u = 2`, digit `5`, multiplier `9`). -/
def block5 (z : ℕ) : List Bool := true :: true :: List.replicate z false

/-- Encode a word over `{10, 110}` (`false ↦ 10`, `true ↦ 110`). -/
def encodeB2 : List Bool → List Bool
  | [] => []
  | false :: rest => true :: false :: encodeB2 rest
  | true :: rest => true :: true :: false :: encodeB2 rest

/-- Closed-form minimum carry on `{10, 110}*` with `k₁` blocks of `10` and `k₂` of `110`. -/
def cMinB2 (k1 k2 : ℕ) : ℤ :=
  5 * (3 : ℤ) ^ k1 * ((9 : ℤ) ^ k2 - (8 : ℤ) ^ k2) +
    (8 : ℤ) ^ k2 * ((4 : ℤ) ^ k1 - (3 : ℤ) ^ k1)

/-- Closed-form maximum carry on `{10, 110}*` with `k₁` blocks of `10` and `k₂` of `110`. -/
def cMaxB2 (k1 k2 : ℕ) : ℤ :=
  (9 : ℤ) ^ k2 * ((4 : ℤ) ^ k1 - (3 : ℤ) ^ k1) +
    5 * (4 : ℤ) ^ k1 * ((9 : ℤ) ^ k2 - (8 : ℤ) ^ k2)

/-- Count of adjacent `false, true` inversions (distance to `true^{k₂} ++ false^{k₁}`). -/
def invFT : List Bool → ℕ
  | [] => 0
  | false :: rest => rest.count true + invFT rest
  | true :: rest => invFT rest

/-- Count of adjacent `true, false` inversions (distance to `false^{k₁} ++ true^{k₂}`). -/
def invTF : List Bool → ℕ
  | [] => 0
  | true :: rest => rest.count false + invTF rest
  | false :: rest => invTF rest

private lemma b2_carry_zeros : ∀ z : ℕ, blockCarry (List.replicate z false) = 0
  | 0 => rfl
  | z + 1 => by simp [List.replicate_succ, blockCarry, b2_carry_zeros z]

private lemma b2_ones_zeros : ∀ z : ℕ, blockOnes (List.replicate z false) = 0
  | 0 => rfl
  | z + 1 => by simp [List.replicate_succ, blockOnes, b2_ones_zeros z]

private lemma b2_encode_append (a b : List Bool) :
    encodeB2 (a ++ b) = encodeB2 a ++ encodeB2 b := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [encodeB2, ih]

private lemma b2_encode_len (ε : List Bool) :
    (encodeB2 ε).length = 2 * ε.count false + 3 * ε.count true := by
  induction ε with
  | nil => simp [encodeB2]
  | cons x xs ih => cases x <;> simp [encodeB2, ih] <;> omega

private lemma b2_encode_ones (ε : List Bool) :
    blockOnes (encodeB2 ε) = ε.count false + 2 * ε.count true := by
  induction ε with
  | nil => simp [encodeB2, blockOnes]
  | cons x xs ih => cases x <;> simp [encodeB2, blockOnes, ih] <;> omega

private lemma b2_count_rep_ne {a b : Bool} (h : a ≠ b) (n : ℕ) :
    (List.replicate n a).count b = 0 := by
  rw [List.count_replicate, ite_eq_right (by simpa [beq_iff_eq] using h)]

private lemma b2_carry_rep_false : ∀ k1 : ℕ,
    blockCarry (encodeB2 (List.replicate k1 false)) = (4 : ℤ) ^ k1 - (3 : ℤ) ^ k1
  | 0 => by simp [encodeB2, blockCarry]
  | k1 + 1 => by
      have ih := b2_carry_rep_false k1
      have ho : blockOnes (encodeB2 (List.replicate k1 false)) = k1 := by
        rw [b2_encode_ones, List.count_replicate_self,
          b2_count_rep_ne (by decide : false ≠ true)]; simp
      simp only [List.replicate_succ, encodeB2, blockCarry, Bool.false_eq_true, ↓reduceIte,
        blockOnes, ih, ho, pow_succ']
      ring

private lemma b2_carry_rep_true : ∀ k2 : ℕ,
    blockCarry (encodeB2 (List.replicate k2 true)) = 5 * ((9 : ℤ) ^ k2 - (8 : ℤ) ^ k2)
  | 0 => by simp [encodeB2, blockCarry]
  | k2 + 1 => by
      have ih := b2_carry_rep_true k2
      have ho : blockOnes (encodeB2 (List.replicate k2 true)) = 2 * k2 := by
        rw [b2_encode_ones, List.count_replicate_self,
          b2_count_rep_ne (by decide : true ≠ false)]; simp
      simp only [List.replicate_succ, encodeB2, blockCarry, Bool.false_eq_true, ↓reduceIte,
        blockOnes, ih, ho]
      rw [show (1 : ℕ) + (0 + 2 * k2) = 2 * k2 + 1 by omega, pow_succ', zero_add,
        show (9 : ℤ) ^ (k2 + 1) = 9 * (9 : ℤ) ^ k2 by ring,
        show (8 : ℤ) ^ (k2 + 1) = 8 * (8 : ℤ) ^ k2 by ring,
        show (3 : ℤ) ^ (2 * k2) = (9 : ℤ) ^ k2 by rw [pow_mul]; norm_num]
      ring

private lemma b2_swap_ft_eq (p q : List Bool) :
    blockCarry (encodeB2 (p ++ [false, true] ++ q)) =
      blockCarry (encodeB2 (p ++ [true, false] ++ q)) +
        6 * (2 : ℤ) ^ (encodeB2 p).length * (3 : ℤ) ^ blockOnes (encodeB2 q) := by
  simp only [b2_encode_append, List.append_assoc, blockCarry_append, blockOnes_append,
    encodeB2, List.length_cons, List.length_nil, blockOnes, blockCarry,
    Bool.false_eq_true, ↓reduceIte, zero_add, add_zero, pow_add]
  ring

private lemma b2_invFT_eq_zero_iff : ∀ ε : List Bool,
    invFT ε = 0 ↔ ε = List.replicate (ε.count true) true ++ List.replicate (ε.count false) false
  | [] => by simp [invFT]
  | true :: rest => by
      have ih := b2_invFT_eq_zero_iff rest
      simp only [invFT, List.count_cons_self, List.count_cons_of_ne (by decide : true ≠ false),
        List.replicate_succ, List.cons_append, List.cons.injEq, true_and]
      exact ih
  | false :: rest => by
      simp only [invFT]
      constructor
      · intro h
        have hct : rest.count true = 0 := by omega
        have hcf : rest = List.replicate (rest.count false) false := by
          have := (b2_invFT_eq_zero_iff rest).mp (by omega)
          rwa [hct, List.replicate_zero, List.nil_append] at this
        simp only [List.count_cons_of_ne (by decide : false ≠ true), hct,
          List.replicate_zero, List.nil_append, List.count_cons_self, List.replicate_succ,
          List.cons.injEq, true_and]
        exact hcf
      · intro h
        have hct_pos : 0 < (false :: rest).count true → False := fun hp => by
          have hhd := congrArg List.head? h
          cases hct : (false :: rest).count true with
          | zero => omega
          | succ n => rw [hct, List.replicate_succ, List.cons_append] at hhd; simp at hhd
        have hct : rest.count true = 0 := by
          have : (false :: rest).count true = rest.count true := by simp
          by_contra hn; exact hct_pos (by omega)
        have hsub : rest = List.replicate (rest.count false) false := by
          simp only [List.count_cons_of_ne (by decide : false ≠ true), hct,
            List.replicate_zero, List.nil_append, List.count_cons_self, List.replicate_succ,
            List.cons.injEq, true_and] at h
          exact h
        have h0 : invFT rest = 0 := (b2_invFT_eq_zero_iff rest).mpr (by rw [hct, hsub]; simp)
        omega

private lemma b2_invTF_eq_zero_iff : ∀ ε : List Bool,
    invTF ε = 0 ↔ ε = List.replicate (ε.count false) false ++ List.replicate (ε.count true) true
  | [] => by simp [invTF]
  | false :: rest => by
      have ih := b2_invTF_eq_zero_iff rest
      simp only [invTF, List.count_cons_self, List.count_cons_of_ne (by decide : false ≠ true),
        List.replicate_succ, List.cons_append, List.cons.injEq, true_and]
      exact ih
  | true :: rest => by
      simp only [invTF]
      constructor
      · intro h
        have hcf : rest.count false = 0 := by omega
        have hct : rest = List.replicate (rest.count true) true := by
          have := (b2_invTF_eq_zero_iff rest).mp (by omega)
          rwa [hcf, List.replicate_zero, List.nil_append] at this
        simp only [List.count_cons_of_ne (by decide : true ≠ false), hcf,
          List.replicate_zero, List.nil_append, List.count_cons_self, List.replicate_succ,
          List.cons.injEq, true_and]
        exact hct
      · intro h
        have hcf : rest.count false = 0 := by
          by_contra hn
          have hhd := congrArg List.head? h
          have hc : (true :: rest).count false = rest.count false := by simp
          cases hcf' : rest.count false with
          | zero => omega
          | succ n => rw [hc, hcf', List.replicate_succ, List.cons_append] at hhd; simp at hhd
        have hsub : rest = List.replicate (rest.count true) true := by
          simp only [List.count_cons_of_ne (by decide : true ≠ false), hcf,
            List.replicate_zero, List.nil_append, List.count_cons_self, List.replicate_succ,
            List.cons.injEq, true_and] at h
          exact h
        have h0 : invTF rest = 0 := (b2_invTF_eq_zero_iff rest).mpr (by rw [hcf, hsub]; simp)
        omega

private lemma b2_exists_adj_ft : ∀ ε : List Bool, 0 < invFT ε →
    ∃ p q : List Bool, ε = p ++ [false, true] ++ q
  | [], h => by simp [invFT] at h
  | [x], h => by cases x <;> simp [invFT] at h
  | true :: rest, h => by
      obtain ⟨p, q, hpq⟩ := b2_exists_adj_ft rest h
      exact ⟨true :: p, q, by simp [hpq]⟩
  | false :: true :: rest, _ => ⟨[], rest, by simp⟩
  | false :: false :: rest, h => by
      have h' : 0 < invFT (false :: rest) := by simpa [invFT] using h
      obtain ⟨p, q, hpq⟩ := b2_exists_adj_ft (false :: rest) h'
      exact ⟨false :: p, q, by simp [hpq]⟩

private lemma b2_exists_adj_tf : ∀ ε : List Bool, 0 < invTF ε →
    ∃ p q : List Bool, ε = p ++ [true, false] ++ q
  | [], h => by simp [invTF] at h
  | [x], h => by cases x <;> simp [invTF] at h
  | false :: rest, h => by
      obtain ⟨p, q, hpq⟩ := b2_exists_adj_tf rest h
      exact ⟨false :: p, q, by simp [hpq]⟩
  | true :: false :: rest, _ => ⟨[], rest, by simp⟩
  | true :: true :: rest, h => by
      have h' : 0 < invTF (true :: rest) := by simpa [invTF] using h
      obtain ⟨p, q, hpq⟩ := b2_exists_adj_tf (true :: rest) h'
      exact ⟨true :: p, q, by simp [hpq]⟩

private lemma b2_invFT_swap_lt (p q : List Bool) :
    invFT (p ++ [true, false] ++ q) + 1 = invFT (p ++ [false, true] ++ q) := by
  induction p with
  | nil => simp [invFT]; omega
  | cons x xs ih =>
      cases x
      · simp only [List.cons_append, invFT, List.count_append, List.count_cons]; omega
      · simp only [List.cons_append, invFT]; exact ih

private lemma b2_invTF_swap_lt (p q : List Bool) :
    invTF (p ++ [false, true] ++ q) + 1 = invTF (p ++ [true, false] ++ q) := by
  induction p with
  | nil => simp [invTF]; omega
  | cons x xs ih =>
      cases x
      · simp only [List.cons_append, invTF]; exact ih
      · simp only [List.cons_append, invTF, List.count_append, List.count_cons]; omega

/-! ## 2. Binary-Digit `{1, 5}` Swap Identity (`W96-C1a`(i), `W96-CAVEAT-3`) -/

/-- **`W96-C1a`(i): Exact binary-digit `{1, 5}` swap identity (`W96-CAVEAT-3`).**
`C(1 0^{z₁} 11 0^{z₂}) - C(11 0^{z₂} 1 0^{z₁}) = 2 (5 * 2^{z₁} - 2^{z₂ + 1} - 3)`:
equals `+6` strictly at `B = 2`, strictly positive whenever `z₁ = z₂ ≥ 1`, and explicitly
flips negative to `-2` at `(z₁, z₂) = (1, 2)` (`B ≥ 3`). -/
theorem binary_digit_15_swap_identity_and_b2_monotonicity :
    (∀ z1 z2 : ℕ,
      blockCarry (block1 z1 ++ block5 z2) - blockCarry (block5 z2 ++ block1 z1) =
        2 * (5 * (2 : ℤ) ^ z1 - (2 : ℤ) ^ (z2 + 1) - 3)) ∧
    (blockCarry (block1 1 ++ block5 1) - blockCarry (block5 1 ++ block1 1) = 6) ∧
    (∀ z : ℕ, 1 ≤ z →
      0 < blockCarry (block1 z ++ block5 z) - blockCarry (block5 z ++ block1 z)) ∧
    (blockCarry (block1 1 ++ block5 2) - blockCarry (block5 2 ++ block1 1) = -2) := by
  have hswap : ∀ z1 z2 : ℕ,
      blockCarry (block1 z1 ++ block5 z2) - blockCarry (block5 z2 ++ block1 z1) =
        2 * (5 * (2 : ℤ) ^ z1 - (2 : ℤ) ^ (z2 + 1) - 3) := fun z1 z2 => by
    rw [blockCarry_append (block1 z1) (block5 z2), blockCarry_append (block5 z2) (block1 z1)]
    have hc1 : blockCarry (block1 z1) = 1 := by simp [block1, blockCarry, b2_carry_zeros, b2_ones_zeros]
    have hc5 : blockCarry (block5 z2) = 5 := by
      simp [block5, blockCarry, blockOnes, b2_carry_zeros, b2_ones_zeros]
    have ho1 : blockOnes (block1 z1) = 1 := by simp [block1, blockOnes, b2_ones_zeros]
    have ho5 : blockOnes (block5 z2) = 2 := by simp [block5, blockOnes, b2_ones_zeros]
    have hl1 : (block1 z1).length = z1 + 1 := by simp [block1]
    have hl5 : (block5 z2).length = z2 + 2 := by simp [block5]
    rw [hc1, hc5, ho1, ho5, hl1, hl5, pow_succ', pow_add]
    norm_num; ring
  refine ⟨hswap, by rw [hswap]; norm_num, fun z hz => by
      rw [hswap, pow_succ']
      have h2z : (2 : ℤ) ≤ (2 : ℤ) ^ z := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hz
      linarith,
    by rw [hswap]; norm_num⟩

/-! ## 3. Closed-Form `{10, 110}*` Extrema & Uniqueness (`W96-C1a`(ii)) -/

/-- **`W96-C1a`(ii): Exact `{10, 110}*` count identities, closed-form `C_min` / `C_max`,
and strict uniqueness of `(110)^{k₂}(10)^{k₁}` and `(10)^{k₁}(110)^{k₂}`.** -/
theorem b2_extrema_closed_form_and_uniqueness (ε : List Bool) :
    let k1 := ε.count false
    let k2 := ε.count true
    let w := encodeB2 ε
    let S := w.length
    let U := blockOnes w
    (S = 2 * k1 + 3 * k2 ∧ U = k1 + 2 * k2 ∧ S - U = k1 + k2 ∧
      2 * S - 3 * U = k1 ∧ 2 * U - S = k2 ∧ S ≤ 2 * U) ∧
    (3 ^ U < 2 ^ S → 1 ≤ S →
      (1 : ℝ) / 2 ≤ (U : ℝ) / (S : ℝ) ∧
        (U : ℝ) / (S : ℝ) < (Real.log 3 / Real.log 2)⁻¹) ∧
    (blockCarry (encodeB2 (List.replicate k2 true ++ List.replicate k1 false)) = cMinB2 k1 k2 ∧
      blockCarry (encodeB2 (List.replicate k1 false ++ List.replicate k2 true)) = cMaxB2 k1 k2) ∧
    (cMinB2 k1 k2 ≤ blockCarry w ∧ blockCarry w ≤ cMaxB2 k1 k2) ∧
    (blockCarry w = cMinB2 k1 k2 ↔
      ε = List.replicate k2 true ++ List.replicate k1 false) ∧
    (blockCarry w = cMaxB2 k1 k2 ↔
      ε = List.replicate k1 false ++ List.replicate k2 true) := by
  intro k1 k2 w S U
  have hS : S = 2 * k1 + 3 * k2 := b2_encode_len ε
  have hU : U = k1 + 2 * k2 := b2_encode_ones ε
  have hcmin_val : ∀ k1 k2 : ℕ,
      blockCarry (encodeB2 (List.replicate k2 true ++ List.replicate k1 false)) = cMinB2 k1 k2 :=
    fun k1 k2 => by
      rw [b2_encode_append, blockCarry_append, b2_carry_rep_true, b2_carry_rep_false,
        b2_encode_len, b2_encode_ones, List.count_replicate_self,
        b2_count_rep_ne (by decide : true ≠ false), List.count_replicate_self,
        b2_count_rep_ne (by decide : false ≠ true)]
      simp only [mul_zero, add_zero, zero_add]
      rw [show (2 : ℤ) ^ (3 * k2) = (8 : ℤ) ^ k2 by rw [pow_mul]; norm_num]; unfold cMinB2; ring
  have hcmax_val : ∀ k1 k2 : ℕ,
      blockCarry (encodeB2 (List.replicate k1 false ++ List.replicate k2 true)) = cMaxB2 k1 k2 :=
    fun k1 k2 => by
      rw [b2_encode_append, blockCarry_append, b2_carry_rep_false, b2_carry_rep_true,
        b2_encode_len, b2_encode_ones, List.count_replicate_self,
        b2_count_rep_ne (by decide : false ≠ true), List.count_replicate_self,
        b2_count_rep_ne (by decide : true ≠ false)]
      simp only [mul_zero, add_zero, zero_add]
      rw [show (2 : ℤ) ^ (2 * k1) = (4 : ℤ) ^ k1 by rw [pow_mul]; norm_num,
        show (3 : ℤ) ^ (2 * k2) = (9 : ℤ) ^ k2 by rw [pow_mul]; norm_num]; unfold cMaxB2; ring
  have hmin_ind : ∀ n : ℕ, ∀ δ : List Bool, invFT δ = n →
      cMinB2 (δ.count false) (δ.count true) ≤ blockCarry (encodeB2 δ) ∧
      (0 < n → cMinB2 (δ.count false) (δ.count true) < blockCarry (encodeB2 δ)) := by
    intro n; induction n with
    | zero =>
        intro δ hn
        have hv : blockCarry (encodeB2 δ) = cMinB2 (δ.count false) (δ.count true) := by
          conv_lhs => rw [(b2_invFT_eq_zero_iff δ).mp hn]
          exact hcmin_val _ _
        exact ⟨hv.ge, fun h => by omega⟩
    | succ n ih =>
        intro δ hn
        obtain ⟨p, q, hpq⟩ := b2_exists_adj_ft δ (by omega)
        set δ' := p ++ [true, false] ++ q
        have hinv' : invFT δ' = n := by
          have := b2_invFT_swap_lt p q; rw [← hpq, hn] at this; change invFT (p ++ [true, false] ++ q) = n; omega
        have hcf : δ'.count false = δ.count false := by rw [hpq]; simp [δ', List.count_append]
        have hct : δ'.count true = δ.count true := by rw [hpq]; simp [δ', List.count_append]
        have hih := (ih δ' hinv').1; rw [hcf, hct] at hih
        have hst := hpq ▸ b2_swap_ft_eq p q
        have hpos : (0 : ℤ) < 6 * (2 : ℤ) ^ (encodeB2 p).length * (3 : ℤ) ^ blockOnes (encodeB2 q) := by positivity
        exact ⟨by linarith, fun _ => by linarith⟩
  have hmax_ind : ∀ n : ℕ, ∀ δ : List Bool, invTF δ = n →
      blockCarry (encodeB2 δ) ≤ cMaxB2 (δ.count false) (δ.count true) ∧
      (0 < n → blockCarry (encodeB2 δ) < cMaxB2 (δ.count false) (δ.count true)) := by
    intro n; induction n with
    | zero =>
        intro δ hn
        have hv : blockCarry (encodeB2 δ) = cMaxB2 (δ.count false) (δ.count true) := by
          conv_lhs => rw [(b2_invTF_eq_zero_iff δ).mp hn]
          exact hcmax_val _ _
        exact ⟨hv.le, fun h => by omega⟩
    | succ n ih =>
        intro δ hn
        obtain ⟨p, q, hpq⟩ := b2_exists_adj_tf δ (by omega)
        set δ' := p ++ [false, true] ++ q
        have hinv' : invTF δ' = n := by
          have := b2_invTF_swap_lt p q; rw [← hpq, hn] at this; change invTF (p ++ [false, true] ++ q) = n; omega
        have hcf : δ'.count false = δ.count false := by rw [hpq]; simp [δ', List.count_append]
        have hct : δ'.count true = δ.count true := by rw [hpq]; simp [δ', List.count_append]
        have hih := (ih δ' hinv').1; rw [hcf, hct] at hih
        have hst := hpq ▸ b2_swap_ft_eq p q
        have hpos : (0 : ℤ) < 6 * (2 : ℤ) ^ (encodeB2 p).length * (3 : ℤ) ^ blockOnes (encodeB2 q) := by positivity
        exact ⟨by linarith, fun _ => by linarith⟩
  have hm := hmin_ind (invFT ε) ε rfl
  have hM := hmax_ind (invTF ε) ε rfl
  refine ⟨⟨hS, hU, by omega, by omega, by omega, by omega⟩, fun hcyc hS1 => ?_,
    ⟨hcmin_val k1 k2, hcmax_val k1 k2⟩, ⟨hm.1, hM.1⟩,
    ⟨fun heq => (b2_invFT_eq_zero_iff ε).mp (by
        by_contra hne; linarith [hm.2 (by omega)]),
      fun heq => by dsimp [w]; rw [heq]; exact hcmin_val k1 k2⟩,
    ⟨fun heq => (b2_invTF_eq_zero_iff ε).mp (by
        by_contra hne; linarith [hM.2 (by omega)]),
      fun heq => by dsimp [w]; rw [heq]; exact hcmax_val k1 k2⟩⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hSp : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS1
  have hlog : (U : ℝ) * Real.log 3 < (S : ℝ) * Real.log 2 := by
    have h := Real.log_lt_log (by positivity) (by exact_mod_cast hcyc : (3 : ℝ) ^ U < (2 : ℝ) ^ S)
    rw [Real.log_pow, Real.log_pow] at h; exact h
  refine ⟨(div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hSp).mpr (by
      have h : (S : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast (by omega : S ≤ 2 * U)
      linarith),
    ?_⟩
  rw [div_lt_iff₀ hSp, inv_div]
  calc (U : ℝ) = ((U : ℝ) * Real.log 3) / Real.log 3 := by field_simp [hl3.ne']
    _ < ((S : ℝ) * Real.log 2) / Real.log 3 := div_lt_div_of_pos_right hlog hl3
    _ = Real.log 2 / Real.log 3 * (S : ℝ) := by ring

/-! ## 4. Affine Fixed Points `(-5c, c)` & Preceded Run Locks (`W96-C1a`(iii), `W96-CAVEAT-4`) -/

private lemma b2_coprime_three_two_pow (a b : ℕ) : IsCoprime ((3 : ℤ) ^ a) ((2 : ℤ) ^ b) :=
  (((Int.isCoprime_iff_nat_coprime (a := (3 : ℤ)) (b := (2 : ℤ))).mpr (by decide)).pow_left).pow_right

/-- **`W96-C1a`(iii): Exact affine fixed points `(-5c, c)` and preceded `3`-adic run locks
(`W96-CAVEAT-4`: explicit cyclic-predecessor hypothesis `xs 0 ≡ c [ZMOD 3]`).** -/
theorem b2_affine_fixed_points_and_preceded_run_locks :
    (∀ (r : ℕ) (c : ℤ) (xs : ℕ → ℤ),
      (∀ i < r, 8 * xs (i + 1) = 9 * xs i + 5 * c) →
      (8 : ℤ) ^ r * (xs r + 5 * c) = (9 : ℤ) ^ r * (xs 0 + 5 * c) ∧
      (8 : ℤ) ^ r ∣ xs 0 + 5 * c ∧
      (xs 0 ≡ c [ZMOD 3] → (3 : ℤ) ^ (2 * r + 1) ∣ xs r + 5 * c)) ∧
    (∀ (s : ℕ) (c : ℤ) (xs : ℕ → ℤ),
      (∀ i < s, 4 * xs (i + 1) = 3 * xs i + c) →
      (4 : ℤ) ^ s * (xs s - c) = (3 : ℤ) ^ s * (xs 0 - c) ∧
      (4 : ℤ) ^ s ∣ xs 0 - c ∧
      (xs 0 ≡ c [ZMOD 3] → (3 : ℤ) ^ (s + 1) ∣ xs s - c)) := by
  refine ⟨fun r c xs hstep => ?_, fun s c xs hstep => ?_⟩
  · have heq : ∀ m ≤ r, (8 : ℤ) ^ m * (xs m + 5 * c) = (9 : ℤ) ^ m * (xs 0 + 5 * c) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          have h1 : 8 * (xs (m + 1) + 5 * c) = 9 * (xs m + 5 * c) := by linarith [hstep m (by omega)]
          rw [pow_succ', pow_succ']; linear_combination (8 : ℤ) ^ m * h1 + 9 * ih (by omega)
    have hr := heq r le_rfl
    have hcop98 : IsCoprime ((8 : ℤ) ^ r) ((9 : ℤ) ^ r) := by
      have h := (b2_coprime_three_two_pow (2 * r) (3 * r)).symm
      rw [show (2 : ℤ) ^ (3 * r) = (8 : ℤ) ^ r by rw [pow_mul]; norm_num,
        show (3 : ℤ) ^ (2 * r) = (9 : ℤ) ^ r by rw [pow_mul]; norm_num] at h
      exact h
    have hd8 : (8 : ℤ) ^ r ∣ xs 0 + 5 * c :=
      hcop98.dvd_of_dvd_mul_left ⟨xs r + 5 * c, hr.symm⟩
    refine ⟨hr, hd8, fun hmod => ?_⟩
    have h3_0 : (3 : ℤ) ∣ xs 0 + 5 * c := by
      obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod.symm
      exact ⟨t + 2 * c, by linarith⟩
    have h3_rhs : (3 : ℤ) ^ (2 * r + 1) ∣ (8 : ℤ) ^ r * (xs r + 5 * c) := by
      rw [hr, pow_succ, show (3 : ℤ) ^ (2 * r) = (9 : ℤ) ^ r by rw [pow_mul]; norm_num]
      exact mul_dvd_mul_left _ h3_0
    have hcop38 : IsCoprime ((3 : ℤ) ^ (2 * r + 1)) ((8 : ℤ) ^ r) := by
      have h := b2_coprime_three_two_pow (2 * r + 1) (3 * r)
      rwa [show (2 : ℤ) ^ (3 * r) = (8 : ℤ) ^ r by rw [pow_mul]; norm_num] at h
    exact hcop38.dvd_of_dvd_mul_left h3_rhs
  · have heq : ∀ m ≤ s, (4 : ℤ) ^ m * (xs m - c) = (3 : ℤ) ^ m * (xs 0 - c) := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ih =>
          intro hm
          have h1 : 4 * (xs (m + 1) - c) = 3 * (xs m - c) := by linarith [hstep m (by omega)]
          rw [pow_succ', pow_succ']; linear_combination (4 : ℤ) ^ m * h1 + 3 * ih (by omega)
    have hs := heq s le_rfl
    have hcop34 : IsCoprime ((4 : ℤ) ^ s) ((3 : ℤ) ^ s) := by
      have h := (b2_coprime_three_two_pow s (2 * s)).symm
      rwa [show (2 : ℤ) ^ (2 * s) = (4 : ℤ) ^ s by rw [pow_mul]; norm_num] at h
    have hd4 : (4 : ℤ) ^ s ∣ xs 0 - c :=
      hcop34.dvd_of_dvd_mul_left ⟨xs s - c, hs.symm⟩
    refine ⟨hs, hd4, fun hmod => ?_⟩
    have h3_0 : (3 : ℤ) ∣ xs 0 - c := Int.modEq_iff_dvd.mp hmod.symm
    have h3_rhs : (3 : ℤ) ^ (s + 1) ∣ (4 : ℤ) ^ s * (xs s - c) := by
      rw [hs, pow_succ]; exact mul_dvd_mul_left _ h3_0
    have hcop34' : IsCoprime ((3 : ℤ) ^ (s + 1)) ((4 : ℤ) ^ s) := by
      have h := b2_coprime_three_two_pow (s + 1) (2 * s)
      rwa [show (2 : ℤ) ^ (2 * s) = (4 : ℤ) ^ s by rw [pow_mul]; norm_num] at h
    exact hcop34'.dvd_of_dvd_mul_left h3_rhs

/-! ## 5. `c = 1` Transition Automaton & Peak Floor (`W96-C1a`(iv), `W96-CAVEAT-4`) -/

/-- **`W96-C1a`(iv): Exact `c = 1` `{10, 110}*` transition automaton under explicit
cyclic-predecessor entry `x_j ≡ 1 [ZMOD 3]` (`W96-CAVEAT-4`) and maximal-run peak floor
`x_{j+r} ≥ 2 * 3^{2r+1} - 5 ≥ 49`.** -/
theorem b2_c1_transition_automaton_and_peak_floor :
    (∀ x0 x1 x2 : ℤ,
      x0 % 3 = 1 → 8 * x1 = 9 * x0 + 5 → 8 * x2 = 9 * x1 + 5 →
      x0 % 192 = 187 ∧ x1 % 216 = 211 ∧ x2 % 243 = 238) ∧
    (∀ x0 x1 x2 : ℤ,
      x0 % 3 = 1 → 8 * x1 = 9 * x0 + 5 → 4 * x2 = 3 * x1 + 1 →
      x0 % 96 = 43 ∧ x1 % 108 = 49) ∧
    (∀ (r : ℕ) (xs : ℕ → ℤ) (xNext : ℤ), 1 ≤ r → 1 ≤ xs 0 → xs 0 % 3 = 1 →
      (∀ i < r, 8 * xs (i + 1) = 9 * xs i + 5) →
      4 * xNext = 3 * xs r + 1 →
      6 * (8 : ℤ) ^ r - 5 ≤ xs 0 ∧ 2 * (3 : ℤ) ^ (2 * r + 1) - 5 ≤ xs r ∧
      43 ≤ xs 0 ∧ 49 ≤ xs r) := by
  refine ⟨fun x0 x1 x2 h3 h1 h2 => ⟨by omega, by omega, by omega⟩,
    fun x0 x1 x2 h3 h1 h2 => ⟨by omega, by omega⟩,
    fun r xs xNext hr hx0 hmod hrun hexit => ?_⟩
  have hlock := b2_affine_fixed_points_and_preceded_run_locks.1 r 1 xs (by simpa using hrun)
  have h3d : (3 : ℤ) ^ (2 * r + 1) ∣ xs r + 5 := by
    have := hlock.2.2 (Int.modEq_iff_dvd.mpr ⟨-(xs 0 / 3), by omega⟩); simpa using this
  obtain ⟨q, hq⟩ := h3d
  have hxsr_pos : 1 ≤ xs r := by
    have h8p : (0 : ℤ) < (8 : ℤ) ^ r := by positivity
    have h8_le_9 : (8 : ℤ) ^ r ≤ (9 : ℤ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
    have hmul : (8 : ℤ) ^ r * (xs r + 5) = (9 : ℤ) ^ r * (xs 0 + 5) := by simpa using hlock.1
    have hle : (8 : ℤ) ^ r * 6 ≤ (8 : ℤ) ^ r * (xs r + 5) := by
      rw [hmul]; exact mul_le_mul h8_le_9 (by omega) (by norm_num) (by positivity)
    have h6 : 6 ≤ xs r + 5 := le_of_mul_le_mul_left hle h8p
    omega
  have hq_pos : 1 ≤ q := by
    have h3p : (0 : ℤ) < (3 : ℤ) ^ (2 * r + 1) := by positivity
    nlinarith [hq, hxsr_pos, h3p]
  have hq_even : q % 2 = 0 := by
    have hxr_even : (xs r + 5) % 2 = 0 := by omega
    have h3_odd := three_pow_odd_int (2 * r + 1)
    have hmul_m : ((3 : ℤ) ^ (2 * r + 1) * q) % 2 = q % 2 := by
      rw [Int.mul_emod, h3_odd]; omega
    rw [hq] at hxr_even; omega
  have hq_ge2 : 2 ≤ q := by omega
  have hpeak_r : 2 * (3 : ℤ) ^ (2 * r + 1) - 5 ≤ xs r := by
    have h3p : (0 : ℤ) < (3 : ℤ) ^ (2 * r + 1) := by positivity
    nlinarith [hq, hq_ge2, h3p]
  have hpeak_0 : 6 * (8 : ℤ) ^ r - 5 ≤ xs 0 := by
    have hmul : (8 : ℤ) ^ r * (xs r + 5) = (9 : ℤ) ^ r * (xs 0 + 5) := by simpa using hlock.1
    have h9p : (0 : ℤ) < (9 : ℤ) ^ r := by positivity
    have h6 : 6 * (9 : ℤ) ^ r ≤ 2 * (3 : ℤ) ^ (2 * r + 1) := by
      rw [pow_succ, show (3 : ℤ) ^ (2 * r) = (9 : ℤ) ^ r by rw [pow_mul]; norm_num]; linarith
    have hstep : (8 : ℤ) ^ r * (6 * (9 : ℤ) ^ r) ≤ (9 : ℤ) ^ r * (xs 0 + 5) := by
      rw [← hmul]; exact mul_le_mul_of_nonneg_left (by linarith [hpeak_r, h6]) (by positivity)
    nlinarith [hstep, h9p]
  have h8r : (8 : ℤ) ≤ (8 : ℤ) ^ r := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 8) hr
  have h3r : (27 : ℤ) ≤ (3 : ℤ) ^ (2 * r + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 3) (by omega : 3 ≤ 2 * r + 1)
  exact ⟨hpeak_0, hpeak_r, by linarith, by linarith⟩

/-! ## 6. Non-Vacuity, `W96-CAVEAT-4` Unpreceded Counterexamples & Foil Witnesses (`W96-C1a`) -/

/-- Exact non-vacuity and multi-foil witnesses for `W96-C1a`:
- `3x - 1@5` (`[1, 1, 0]`, `D = -1, C = 5`, positive fixed point `+5`),
- `3x + 5@23` (`k₁ = 1, k₂ = 1, C_min = 23, C_max = 29, D = 5`, `0` mod-`5` hits),
- `3x + 13@319` (`k₁ = 1, k₂ = 2, C_min = 319, C_max = 421, D = 13`, `0` mod-`13` hits),
- `W96-CAVEAT-4` unpreceded counterexamples (`110`: `x₀ = 11 → 13`, `27 ∤ 18`;
  `10`: `x₀ = 17 → 13`, `9 ∤ 12`), and preceded `110 → 110` / `110 → 10` witnesses. -/
theorem w96_c1a_nonvacuity_and_foil_witnesses :
    (blockDenom [true, true, false] = -1 ∧ blockCarry [true, true, false] = 5 ∧
      8 * (5 : ℤ) = 9 * 5 + 5 * (-1)) ∧
    (cMinB2 1 1 = 23 ∧ cMaxB2 1 1 = 29 ∧ (2 : ℤ) ^ 5 - (3 : ℤ) ^ 3 = 5 ∧
      ([23, 29] : List ℤ).all (fun C => C % 5 ≠ 0) = true) ∧
    (cMinB2 1 2 = 319 ∧ cMaxB2 1 2 = 421 ∧ (2 : ℤ) ^ 8 - (3 : ℤ) ^ 5 = 13 ∧
      ([319, 421] : List ℤ).all (fun C => C % 13 ≠ 0) = true) ∧
    ((8 * (13 : ℤ) = 9 * 11 + 5 ∧ (11 : ℤ) % 3 ≠ 1 ∧ ¬ ((27 : ℤ) ∣ (13 + 5))) ∧
      (4 * (13 : ℤ) = 3 * 17 + 1 ∧ (17 : ℤ) % 3 ≠ 1 ∧ ¬ ((9 : ℤ) ∣ (13 - 1))) ∧
      (8 * (211 : ℤ) = 9 * 187 + 5 ∧ 8 * (238 : ℤ) = 9 * 211 + 5 ∧ (187 : ℤ) % 3 = 1) ∧
      (8 * (49 : ℤ) = 9 * 43 + 5 ∧ 4 * (37 : ℤ) = 3 * 49 + 1 ∧ (43 : ℤ) % 3 = 1)) := by
  decide

/-! ## 7. Principal Bundled `SB #749` Theorem -/

/-- **Principal `SB #749` Theorem (`w96_f3_multirot_moments_bidir_bounded_drop_and_b2_affine_automaton_core`):**
Bundles the three Gate-5-cleared, reconciled, zero-axiom Wave 96 Side-A theorems:
- **`W96-A1a`** (`MultiRotMomentsAndCappedPadicBase`): sub-word elimination, `r ≥ 1`
  multi-rotation moment laws, `gcd` & reconciled capped `min(v_p(C(rot^j w)), v_p(D))`
  invariance (`W96-CAVEAT-1`), and dual-end mod-`(2^j, 3^{m - t})` peeling congruences;
- **`W96-B1a`** (`CyclicReturnBoundedDropBase`): pure-integer backward cyclic-return bound,
  pure-integer bounded-drop collapse (`4 U < 7 R ≤ 7 R_max k`, `4 S < 11 R ≤ 11 R_max k`,
  tightened `11`-coeff backward bound per `W96-CAVEAT-2`), `3`-adic LTE exponent slack,
  and exact balanced `k = 3` Wu crossover `S_min = 382`;
- **`W96-C1a`** (`B2AffineAutomatonAndSB749Core`): binary-digit `{1, 5}` swap identity
  (`W96-CAVEAT-3`), closed-form `{10, 110}*` `C_min`/`C_max` uniqueness, affine fixed points
  `(-5c, c)` and preceded `3`-adic run locks (`W96-CAVEAT-4`), and the `c = 1` transition
  automaton with peak floor `≥ 49`.

Strictly excludes Side-B walls `W96-A1b`, `W96-B1b`, `W96-C1b` per Pattern #9 (`DE-0658`).
`collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`. -/
theorem w96_f3_multirot_moments_bidir_bounded_drop_and_b2_affine_automaton_core :
    -- W96-A1a: sub-word elimination, r >= 1 moments, capped v_p invariance, dual-end peeling
    (∀ {w : List Bool}, 1 ≤ w.length → 1 ≤ blockOnes w → blockDenom w ≠ 0 →
      (∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ ≤ w.length →
        (2 : ℤ) ^ (j₂ - j₁) * blockCarry (wordRot w j₂) -
          (3 : ℤ) ^ blockOnes ((w.drop j₁).take (j₂ - j₁)) * blockCarry (wordRot w j₁) =
          blockDenom w * blockCarry ((w.drop j₁).take (j₂ - j₁))) ∧
      (∀ j : ℕ, j ≤ w.length →
        Nat.gcd (blockCarry (wordRot w j)).natAbs (blockDenom w).natAbs =
          Nat.gcd (blockCarry w).natAbs (blockDenom w).natAbs ∧
        (∀ p : ℕ, p.Prime → (p : ℤ) ∣ blockDenom w →
          min (padicValNat p (blockCarry (wordRot w j)).natAbs)
              (padicValNat p (blockDenom w).natAbs) =
            min (padicValNat p (blockCarry w).natAbs)
              (padicValNat p (blockDenom w).natAbs)) ∧
        (2 : ℤ) ^ j ∣ blockDenom w * blockCarry (w.take j) +
          (3 : ℤ) ^ blockOnes (w.take j) * blockCarry w ∧
        (3 : ℤ) ^ (blockOnes w - blockOnes (w.take j)) ∣
          blockDenom w * blockCarry (w.drop j) -
            (2 : ℤ) ^ (w.length - j) * blockCarry w)) ∧
    (∀ {w : List Bool}, 1 ≤ w.length → ∀ {r : ℕ}, 1 ≤ r →
      ((2 : ℤ) ^ r - 1) *
          (∑ j ∈ Finset.range w.length,
            if w.getD j false = false then blockCarry (wordRot w j) ^ r else 0) -
        ((3 : ℤ) ^ r - (2 : ℤ) ^ r) *
          (∑ j ∈ Finset.range w.length,
            if w.getD j false = true then blockCarry (wordRot w j) ^ r else 0) =
        ∑ s ∈ Finset.range r, (r.choose s : ℤ) * (3 : ℤ) ^ s * blockDenom w ^ (r - s) *
          (∑ j ∈ Finset.range w.length,
            if w.getD j false = true then blockCarry (wordRot w j) ^ s else 0)) ∧
    -- W96-B1a: backward return, bounded-drop 11-coeff collapse, balanced k = 3 Wu S_min = 382
    (∀ {k Rmax : ℕ} (us rs xs qs : ℕ → ℕ) {c : ℕ},
      1 ≤ k → 1 ≤ Rmax →
      (∀ j < k, 1 ≤ us j) → (∀ j < k, rs j ≤ Rmax) → (∀ j < k, 1 ≤ qs j) →
      xs k = xs 0 →
      (∀ j < k, xs j + c = 2 ^ us j * qs j) →
      (∀ j < k, 2 ^ rs j * xs (j + 1) + c = 3 ^ us j * qs j) →
      3 ^ (∑ j ∈ Finset.range k, us j) <
        2 ^ (∑ j ∈ Finset.range k, us j + ∑ j ∈ Finset.range k, rs j) →
      4 * (∑ j ∈ Finset.range k, us j) < 7 * (∑ j ∈ Finset.range k, rs j) ∧
      4 * (∑ j ∈ Finset.range k, us j + ∑ j ∈ Finset.range k, rs j) <
        11 * Rmax * k ∧
      (∀ j < k,
        2 ^ (11 * us j + 4 * (k - 1 - j)) ≤ (xs 0 + c) ^ 7 * 2 ^ (7 * (k - j) * Rmax))) ∧
    ((381 : ℝ) < bal3WuRhs 381 ∧ ∀ S : ℕ, 382 ≤ S → bal3WuRhs S < (S : ℝ)) ∧
    -- W96-C1a: swap identity, {10, 110}* extrema uniqueness, preceded locks & c = 1 automaton
    (∀ z1 z2 : ℕ,
      blockCarry (block1 z1 ++ block5 z2) - blockCarry (block5 z2 ++ block1 z1) =
        2 * (5 * (2 : ℤ) ^ z1 - (2 : ℤ) ^ (z2 + 1) - 3)) ∧
    (∀ ε : List Bool,
      let k1 := ε.count false
      let k2 := ε.count true
      cMinB2 k1 k2 ≤ blockCarry (encodeB2 ε) ∧ blockCarry (encodeB2 ε) ≤ cMaxB2 k1 k2 ∧
      (blockCarry (encodeB2 ε) = cMinB2 k1 k2 ↔
        ε = List.replicate k2 true ++ List.replicate k1 false) ∧
      (blockCarry (encodeB2 ε) = cMaxB2 k1 k2 ↔
        ε = List.replicate k1 false ++ List.replicate k2 true)) ∧
    (∀ (r : ℕ) (xs : ℕ → ℤ) (xNext : ℤ), 1 ≤ r → 1 ≤ xs 0 → xs 0 % 3 = 1 →
      (∀ i < r, 8 * xs (i + 1) = 9 * xs i + 5) → 4 * xNext = 3 * xs r + 1 →
      43 ≤ xs 0 ∧ 49 ≤ xs r) := by
  refine ⟨fun {w} hw hm hD => ⟨(subword_and_dual_prefix_suffix_elimination hw).1, fun j hj => by
      have hg := multirot_gcd_capped_vp_and_non_denom_divisor hw hm hD j hj
      have hd := dual_end_mod_peeling_congruences hw hm j hj
      exact ⟨hg.1, hg.2.1, hd.1, hd.2.1⟩⟩,
    fun {w} hw {r} hr => (multirot_moment_law_all_r hw hr).1,
    fun {k Rmax} us rs xs qs {c} hk hRmax hu hr hq hxc hqd hst hcyc => by
      have hb := bounded_drop_pure_int_collapse us rs xs qs hk hRmax hu hr hq hxc hqd hst hcyc
      exact ⟨hb.1.1, lt_of_lt_of_le hb.2.1.1 hb.2.1.2, fun j hj => (hb.2.2 j hj).1⟩,
    ⟨balanced_k3_wu_crossover_382.1, balanced_k3_wu_crossover_382.2.1⟩,
    binary_digit_15_swap_identity_and_b2_monotonicity.1,
    fun ε => by
      have he := b2_extrema_closed_form_and_uniqueness ε
      exact ⟨he.2.2.2.1.1, he.2.2.2.1.2, he.2.2.2.2.1, he.2.2.2.2.2⟩,
    fun r xs xNext hr hx0 hmod hrun hexit => by
      have hp := b2_c1_transition_automaton_and_peak_floor.2.2 r xs xNext hr hx0 hmod hrun hexit
      exact ⟨hp.2.2.1, hp.2.2.2⟩⟩

end

end CollatzAnalytic.B2AffineAutomatonAndSB749Core

/- APAF Bioinformatics | B2AffineAutomatonAndSB749Core.lean | Approved | 2026-12-30 -/
