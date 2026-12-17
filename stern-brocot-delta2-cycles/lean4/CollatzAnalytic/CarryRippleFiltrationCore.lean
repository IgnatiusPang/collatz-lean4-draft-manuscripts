/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CycleWordFoundations

/-!
# Carry-Ripple Filtration Core (`#552`–`#553`)

Formalises the exact algebraic carry-splitting identity for the Collatz shortcut map `shortcutStep`
and proves zero divergence for the carry-free `𝔽₂[t]` polynomial map (`r = 0`):

1. **Exact Carry-Splitting Identity (`#552`):**
   `shortcutStep x = carryFreeShortcutStep x + exactCarry x` for all `x : ℕ`, where
   `carryFreeShortcutStep x = if x % 2 = 1 then x ^^^ (x / 2) else x / 2` and
   `exactCarry x = if x % 2 = 1 then 2 * (x &&& (x / 2)) + 1 else 0`.
2. **Carry-Free Bit-Length Invariance & Zero Divergence (`#553`):**
   Under `iterCarryFree`, every orbit starting below `2 ^ B` remains strictly below `2 ^ B` for all
   steps `t : ℕ`, so no carry-free trajectory can diverge (`∃ M, ∀ t, iterCarryFree t x ≤ M`).
-/

namespace CollatzAnalytic.CarryRippleFiltrationCore

open CollatzAnalytic.CycleWordFoundations

/-! ## 1. Carry-Free Step and Exact Carry Operator -/

/-- Carry-free `𝔽₂[t]` polynomial shortcut step (`T₀(x)`). -/
def carryFreeShortcutStep (x : ℕ) : ℕ :=
  if x % 2 = 1 then x ^^^ (x / 2) else x / 2

/-- Non-negative exact integer carry term (`C_exact(x) = T(x) - T₀(x)`). -/
def exactCarry (x : ℕ) : ℕ :=
  if x % 2 = 1 then 2 * (x &&& (x / 2)) + 1 else 0

/-- Iterated carry-free `𝔽₂[t]` shortcut map `T₀^[t](x)`. -/
def iterCarryFree : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => iterCarryFree t (carryFreeShortcutStep x)

@[simp]
lemma iterCarryFree_zero (x : ℕ) : iterCarryFree 0 x = x := rfl

lemma iterCarryFree_succ (t x : ℕ) :
    iterCarryFree (t + 1) x = iterCarryFree t (carryFreeShortcutStep x) := rfl

lemma iterCarryFree_add (a b x : ℕ) :
    iterCarryFree (a + b) x = iterCarryFree b (iterCarryFree a x) := by
  induction a generalizing x with
  | zero => simp [iterCarryFree]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (carryFreeShortcutStep x)

lemma iterCarryFree_succ_right (t x : ℕ) :
    iterCarryFree (t + 1) x = carryFreeShortcutStep (iterCarryFree t x) := by
  rw [iterCarryFree_add]; rfl

/-! ## 2. Exact Bitwise Addition Identity & Carry-Splitting (`#552`) -/

private lemma xor_mod_two_eq (a b : ℕ) :
    (a ^^^ b) % 2 = if (a % 2 = 1) != (b % 2 = 1) then 1 else 0 := by
  have htb := Nat.testBit_xor a b 0
  simp only [Nat.testBit_zero] at htb
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one (a ^^^ b) with hc | hc <;>
    simp_all

private lemma and_mod_two_eq (a b : ℕ) :
    (a &&& b) % 2 = if (a % 2 = 1) && (b % 2 = 1) then 1 else 0 := by
  have htb := Nat.testBit_and a b 0
  simp only [Nat.testBit_zero] at htb
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one (a &&& b) with hc | hc <;>
    simp_all

/-- Fundamental full-adder identity `a + b = (a ^^^ b) + 2 * (a &&& b)`. -/
theorem nat_add_eq_xor_add_two_mul_and (a b : ℕ) :
    a + b = (a ^^^ b) + 2 * (a &&& b) := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have h_div : a / 2 + b / 2 = (a / 2 ^^^ b / 2) + 2 * (a / 2 &&& b / 2) :=
        ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (by omega)) (b / 2)
      have hx := xor_mod_two_eq a b
      have hand := and_mod_two_eq a b
      have h1 := Nat.div_add_mod a 2
      have h2 := Nat.div_add_mod b 2
      have h3 := Nat.div_add_mod (a ^^^ b) 2
      have h4 := Nat.div_add_mod (a &&& b) 2
      rw [Nat.xor_div_two, hx] at h3
      rw [Nat.and_div_two, hand] at h4
      rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
        simp [ha, hb] at h1 h2 h3 h4 <;>
        omega

/-- Principal Declaration `#552`: Exact algebraic carry-splitting identity
`shortcutStep x = carryFreeShortcutStep x + exactCarry x` for all `x : ℕ`. -/
theorem shortcutStep_eq_carryFree_add_exactCarry (x : ℕ) :
    shortcutStep x = carryFreeShortcutStep x + exactCarry x := by
  unfold shortcutStep carryFreeShortcutStep exactCarry
  split_ifs with hev hodd1 hodd2 <;> try omega
  have hsplit := Nat.div_add_mod x 2
  have hnum : (3 * x + 1) / 2 = x + x / 2 + 1 := by omega
  rw [hnum, nat_add_eq_xor_add_two_mul_and x (x / 2)]
  omega

/-- Monotonicity corollary: carry-free `T₀(x)` never exceeds `shortcutStep x`. -/
theorem carryFreeShortcutStep_le_shortcutStep (x : ℕ) :
    carryFreeShortcutStep x ≤ shortcutStep x := by
  rw [shortcutStep_eq_carryFree_add_exactCarry]
  exact Nat.le_add_right _ _

/-- Every odd input carries a strictly positive integer carry `1 ≤ exactCarry x`. -/
theorem exactCarry_pos_of_odd {x : ℕ} (hx : x % 2 = 1) : 1 ≤ exactCarry x := by
  unfold exactCarry
  simp only [hx, ↓reduceIte]
  omega

/-! ## 3. Carry-Free Bit-Length Invariance & Zero Divergence (`#553`) -/

/-- Single-step bit-length invariance: if `x < 2 ^ B`, then `carryFreeShortcutStep x < 2 ^ B`. -/
theorem carryFreeShortcutStep_lt_two_pow {x B : ℕ} (hx : x < 2 ^ B) :
    carryFreeShortcutStep x < 2 ^ B := by
  unfold carryFreeShortcutStep
  have hhalf : x / 2 < 2 ^ B := lt_of_le_of_lt (Nat.div_le_self x 2) hx
  by_cases hodd : x % 2 = 1
  · simp only [hodd, ↓reduceIte]
    exact Nat.xor_lt_two_pow hx hhalf
  · simp only [hodd, ↓reduceIte]
    exact hhalf

/-- Multi-step bit-length invariance: `iterCarryFree t x < 2 ^ B` for every `t : ℕ`. -/
theorem iterCarryFree_lt_two_pow {x B : ℕ} (hx : x < 2 ^ B) (t : ℕ) :
    iterCarryFree t x < 2 ^ B := by
  induction t generalizing x with
  | zero => simpa using hx
  | succ t ih =>
    rw [iterCarryFree_succ]
    exact ih (carryFreeShortcutStep_lt_two_pow hx)

/-- Every carry-free trajectory is globally bounded above, eliminating all divergent orbits. -/
theorem carryFree_has_no_divergent_orbits (x : ℕ) :
    ∃ M : ℕ, ∀ t : ℕ, iterCarryFree t x ≤ M := by
  refine ⟨2 ^ (x + 1), fun t => ?_⟩
  have hx : x < 2 ^ (x + 1) := lt_trans (Nat.lt_succ_self x) Nat.lt_two_pow_self
  exact le_of_lt (iterCarryFree_lt_two_pow hx t)

/-- Fixed point `1` under `iterCarryFree`. -/
theorem iterCarryFree_one (t : ℕ) : iterCarryFree t 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterCarryFree_succ_right, ih]
    decide

/-- Principal Declaration `#553`: Joint theorem bundling the exact carry-splitting law,
dyadic bit-length invariance of `iterCarryFree`, global zero-divergence, and the `1` fixed point. -/
theorem carryFree_bit_length_invariant_and_no_divergence :
    (∀ x : ℕ, shortcutStep x = carryFreeShortcutStep x + exactCarry x) ∧
    (∀ x B t : ℕ, x < 2 ^ B → iterCarryFree t x < 2 ^ B) ∧
    (∀ x : ℕ, ∃ M : ℕ, ∀ t : ℕ, iterCarryFree t x ≤ M) ∧
    (∀ t : ℕ, iterCarryFree t 1 = 1) :=
  ⟨shortcutStep_eq_carryFree_add_exactCarry,
   fun _x _B t hx => iterCarryFree_lt_two_pow hx t,
   carryFree_has_no_divergent_orbits,
   iterCarryFree_one⟩

end CollatzAnalytic.CarryRippleFiltrationCore

/- APAF Bioinformatics | CarryRippleFiltrationCore.lean | Approved | 2026-12-17 -/
