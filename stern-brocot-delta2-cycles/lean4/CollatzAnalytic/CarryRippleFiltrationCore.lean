/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CycleWordFoundations

/-!
# Carry-Ripple Filtration Core (`#552`–`#554`)

Formalises the exact algebraic carry-splitting identity for the Collatz shortcut map `shortcutStep`,
proves zero divergence for the carry-free `𝔽₂[t]` map (`r = 0`), and proves universal 2-step drop
and global extinction to `0` for the single-bit carry map (`r = 1`):

1. **Exact Carry-Splitting Identity (`#552`):**
   `shortcutStep x = carryFreeShortcutStep x + exactCarry x` for all `x : ℕ`, where
   `carryFreeShortcutStep x = if x % 2 = 1 then x ^^^ (x / 2) else x / 2` and
   `exactCarry x = if x % 2 = 1 then 2 * (x &&& (x / 2)) + 1 else 0`.
2. **Carry-Free Bit-Length Invariance & Zero Divergence (`#553`):**
   Under `iterCarryFree`, every orbit starting below `2 ^ B` remains strictly below `2 ^ B` for all
   steps `t : ℕ`, so no carry-free trajectory can diverge (`∃ M, ∀ t, iterCarryFree t x ≤ M`).
3. **Single-Bit Carry (`r = 1`) 2-Step Drop & Extinction (`#554`):**
   With carries propagated at most `1` bit (`oneBitCarryShortcutStep`), every `x ≥ 2` drops strictly
   below `x` within `1` or `2` steps, and every `x : ℕ` reaches `0` in finite time.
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

/-! ## 4. Single-Bit Carry (`r = 1`) Universal 2-Step Drop & Extinction (`#554`) -/

/-- Single-bit carry-truncated shortcut step (`T₁(x)`): applies at most one XOR/AND carry round
to `x + ⌊x/2⌋ + 1` for odd `x`, and halves even `x`. -/
def oneBitCarryShortcutStep (x : ℕ) : ℕ :=
  if x % 2 = 1 then (x ^^^ (x / 2)) ^^^ (2 * (x &&& (x / 2)) + 1) else x / 2

/-- Iterated single-bit carry-truncated map `T₁^[t](x)`. -/
def iterOneBitCarry : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => iterOneBitCarry t (oneBitCarryShortcutStep x)

/-- Single-step bit-length invariance for `T₁`: `x < 2 ^ B → oneBitCarryShortcutStep x < 2 ^ B`. -/
theorem oneBitCarryShortcutStep_lt_two_pow {x B : ℕ} (hx : x < 2 ^ B) :
    oneBitCarryShortcutStep x < 2 ^ B := by
  unfold oneBitCarryShortcutStep
  cases B with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0; decide
  | succ k =>
    by_cases hodd : x % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hhalf : x / 2 < 2 ^ (k + 1) := lt_of_le_of_lt (Nat.div_le_self x 2) hx
      have hhalf_k : x / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hx
        omega
      have hand_k : (x &&& (x / 2)) < 2 ^ k :=
        lt_of_le_of_lt Nat.and_le_right hhalf_k
      have hcarry : 2 * (x &&& (x / 2)) + 1 < 2 ^ (k + 1) := by
        rw [Nat.pow_succ]
        omega
      exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hx hhalf) hcarry
    · simp only [hodd, ↓reduceIte]
      exact lt_of_le_of_lt (Nat.div_le_self x 2) hx

private lemma testBit_two_mul_add_one_succ (n k : ℕ) :
    (2 * n + 1).testBit (k + 1) = n.testBit k := by
  rw [Nat.testBit_succ]
  congr 1
  omega

private lemma testBit_eq_true_of_le_lt {x B : ℕ} (hlo : 2 ^ B ≤ x) (hhi : x < 2 ^ (B + 1)) :
    x.testBit B = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff]
  have hpow : 0 < 2 ^ B := by positivity
  have hq_ge : 1 ≤ x / 2 ^ B := (Nat.le_div_iff_mul_le hpow).mpr (by simpa using hlo)
  have hq_lt : x / 2 ^ B < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at hhi; linarith)
  omega

private lemma eq_zero_of_lt_two_of_mod_ne_one {q : ℕ} (hlt : q < 2) (hmod : q % 2 ≠ 1) :
    q = 0 := by
  omega

private lemma pos_of_mod_two_eq_one {q : ℕ} (hmod : q % 2 = 1) : 1 ≤ q := by
  omega

private lemma lt_two_pow_of_lt_succ_of_testBit_false {y B : ℕ}
    (hhi : y < 2 ^ (B + 1)) (htb : y.testBit B = false) : y < 2 ^ B := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at htb
  have hpow : 0 < 2 ^ B := by positivity
  have hq_lt : y / 2 ^ B < 2 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at hhi; linarith)
  have hq0 : y / 2 ^ B = 0 := eq_zero_of_lt_two_of_mod_ne_one hq_lt htb
  rcases Nat.div_eq_zero_iff.mp hq0 with hpow0 | hlt
  · omega
  · exact hlt

private lemma two_pow_le_of_testBit_true {y B : ℕ} (htb : y.testBit B = true) : 2 ^ B ≤ y := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at htb
  have hpow : 0 < 2 ^ B := by positivity
  have hq_pos : 1 ≤ y / 2 ^ B := pos_of_mod_two_eq_one htb
  simpa using (Nat.le_div_iff_mul_le hpow).mp hq_pos

private lemma oneBitCarry_top_bit_drop {x B : ℕ} (hB : 1 ≤ B)
    (hlo : 2 ^ B ≤ x) (hhi : x < 2 ^ (B + 1)) (hodd : x % 2 = 1)
    (htop1 : x.testBit (B - 1) = true) :
    oneBitCarryShortcutStep x < 2 ^ B := by
  have hlt_succ : oneBitCarryShortcutStep x < 2 ^ (B + 1) :=
    oneBitCarryShortcutStep_lt_two_pow hhi
  refine lt_two_pow_of_lt_succ_of_testBit_false hlt_succ ?_
  unfold oneBitCarryShortcutStep
  simp only [hodd, ↓reduceIte, Nat.testBit_xor, Nat.testBit_div_two]
  have hxB : x.testBit B = true := testBit_eq_true_of_le_lt hlo hhi
  have hxB1 : x.testBit (B + 1) = false := Nat.testBit_lt_two_pow hhi
  have hsub : B = (B - 1) + 1 := by omega
  have hcarryB : (2 * (x &&& (x / 2)) + 1).testBit B = true := by
    conv_lhs => rw [hsub]
    rw [testBit_two_mul_add_one_succ, Nat.testBit_and, Nat.testBit_div_two,
      show (B - 1) + 1 = B by omega, htop1, hxB]
    rfl
  simp [hxB, hxB1, hcarryB]

/-- Every `x ≥ 2` drops strictly below `x` within at most `2` steps under `oneBitCarryShortcutStep`. -/
theorem oneBitCarry_two_step_drop {x : ℕ} (hx : 2 ≤ x) :
    oneBitCarryShortcutStep x < x ∨
      oneBitCarryShortcutStep (oneBitCarryShortcutStep x) < x := by
  by_cases hev : x % 2 = 0
  · left
    unfold oneBitCarryShortcutStep
    have hodd : ¬(x % 2 = 1) := by omega
    simp only [hodd, ↓reduceIte]
    omega
  · have hodd : x % 2 = 1 := by omega
    set B := Nat.log 2 x
    have hB : 1 ≤ B := by
      have hlog : Nat.log 2 2 ≤ Nat.log 2 x := Nat.log_mono_right hx
      have hlog2 : Nat.log 2 2 = 1 := by decide
      omega
    have hx0 : x ≠ 0 := by omega
    have hlo : 2 ^ B ≤ x := Nat.pow_log_le_self 2 hx0
    have hhi : x < 2 ^ (B + 1) := Nat.lt_pow_succ_log_self (by omega) x
    by_cases htop1 : x.testBit (B - 1) = true
    · left
      exact lt_of_lt_of_le (oneBitCarry_top_bit_drop hB hlo hhi hodd htop1) hlo
    · have htop1_f : x.testBit (B - 1) = false := Bool.eq_false_iff.mpr htop1
      have hx0_bit : x.testBit 0 = true := by
        rw [Nat.testBit_zero]
        exact decide_eq_true (by omega)
      have hB2 : 2 ≤ B := by
        by_contra hlt
        have hB1 : B = 1 := by omega
        rw [hB1] at htop1_f
        simp [hx0_bit] at htop1_f
      right
      set y := oneBitCarryShortcutStep x
      have hy_lt : y < 2 ^ (B + 1) := oneBitCarryShortcutStep_lt_two_pow hhi
      have hxB : x.testBit B = true := testBit_eq_true_of_le_lt hlo hhi
      have hxB1 : x.testBit (B + 1) = false := Nat.testBit_lt_two_pow hhi
      have hsub : B = (B - 1) + 1 := by omega
      have hy_bitB : y.testBit B = true := by
        dsimp [y]
        unfold oneBitCarryShortcutStep
        simp only [hodd, ↓reduceIte, Nat.testBit_xor, Nat.testBit_div_two]
        have hcB : (2 * (x &&& (x / 2)) + 1).testBit B = false := by
          conv_lhs => rw [hsub]
          rw [testBit_two_mul_add_one_succ, Nat.testBit_and, Nat.testBit_div_two,
            show (B - 1) + 1 = B by omega, htop1_f, hxB]
          rfl
        simp [hxB, hxB1, hcB]
      have hy_lo : 2 ^ B ≤ y := two_pow_le_of_testBit_true hy_bitB
      have hsub2 : B - 1 = (B - 2) + 1 := by omega
      have hy_bitB1 : y.testBit (B - 1) = true := by
        dsimp [y]
        unfold oneBitCarryShortcutStep
        simp only [hodd, ↓reduceIte, Nat.testBit_xor, Nat.testBit_div_two,
          show (B - 1) + 1 = B by omega]
        have hcB1 : (2 * (x &&& (x / 2)) + 1).testBit (B - 1) = false := by
          conv_lhs => rw [hsub2]
          rw [testBit_two_mul_add_one_succ, Nat.testBit_and, Nat.testBit_div_two,
            show (B - 2) + 1 = B - 1 by omega, htop1_f]
          simp
        simp [htop1_f, hxB, hcB1]
      by_cases hy_odd : y % 2 = 1
      · exact lt_of_lt_of_le (oneBitCarry_top_bit_drop hB hy_lo hy_lt hy_odd hy_bitB1) hlo
      · have hy_half : oneBitCarryShortcutStep y = y / 2 := by
          unfold oneBitCarryShortcutStep
          simp [hy_odd]
        rw [hy_half]
        have hpow : y / 2 < 2 ^ B := by
          rw [Nat.pow_succ] at hy_lt
          omega
        exact lt_of_lt_of_le hpow hlo

/-- Principal Declaration `#554`: Universal single-bit carry (`r = 1`) 2-step drop and
complete extinction to `0` for all `x : ℕ`. -/
theorem oneBitCarry_universal_two_step_drop_and_extinction :
    (∀ x : ℕ, 2 ≤ x →
      oneBitCarryShortcutStep x < x ∨
        oneBitCarryShortcutStep (oneBitCarryShortcutStep x) < x) ∧
    (∀ x : ℕ, ∃ t : ℕ, iterOneBitCarry t x = 0) := by
  refine ⟨fun _x hx => oneBitCarry_two_step_drop hx, fun x => ?_⟩
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    rcases lt_trichotomy x 1 with hx0 | rfl | hx2
    · have hx_zero : x = 0 := by omega
      subst hx_zero
      exact ⟨0, rfl⟩
    · refine ⟨1, ?_⟩
      decide
    · have hx_ge2 : 2 ≤ x := hx2
      rcases oneBitCarry_two_step_drop hx_ge2 with h1 | h2
      · rcases ih (oneBitCarryShortcutStep x) h1 with ⟨t, ht⟩
        exact ⟨t + 1, by simpa [iterOneBitCarry] using ht⟩
      · rcases ih (oneBitCarryShortcutStep (oneBitCarryShortcutStep x)) h2 with ⟨t, ht⟩
        exact ⟨t + 2, by simpa [iterOneBitCarry] using ht⟩

end CollatzAnalytic.CarryRippleFiltrationCore

/- APAF Bioinformatics | CarryRippleFiltrationCore.lean | Approved | 2026-12-17 -/
