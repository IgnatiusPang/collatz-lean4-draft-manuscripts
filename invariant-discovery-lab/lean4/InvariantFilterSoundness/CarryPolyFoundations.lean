/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.PadicValNat
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Shared Carry, `2`-Adic Valuation, and Polynomial Sum Foundations (`CarryPolyFoundations`)

Centralises foundational `2`-adic valuation, `(2, 3)` coprime decomposition, finite polynomial sum,
and binary ripple-carry primitives reused across `InvariantFilterSoundness`.
-/

namespace InvariantFilterSoundness

open scoped BigOperators

/-- `v₂(x) = 0` for any odd natural number `x`. -/
lemma padicValNat_two_of_odd {x : ℕ} (hx : x % 2 = 1) : padicValNat 2 x = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd (by omega)

/-- `v₂(2 * k + 1) = 0` for every natural number `k`. -/
lemma padicValNat_two_odd (k : ℕ) : padicValNat 2 (2 * k + 1) = 0 :=
  padicValNat_two_of_odd (by omega)

/-- `v₂(2 * k) = v₂(k) + 1` for every non-zero `k`. -/
lemma padicValNat_two_mul {k : ℕ} (hk : k ≠ 0) :
    padicValNat 2 (2 * k) = padicValNat 2 k + 1 := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def]
  have h2ne0 : (2 : ℕ) ≠ 0 := by decide
  have h2ne1 : (2 : ℕ) ≠ 1 := by decide
  have hmul_ne : 2 * k ≠ 0 := Nat.mul_ne_zero h2ne0 hk
  refine le_antisymm ?_ ?_
  · by_contra hgt
    have hge : multiplicity 2 k + 2 ≤ multiplicity 2 (2 * k) := by omega
    have hd : 2 ^ (multiplicity 2 k + 2) ∣ 2 * k :=
      (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mpr hge
    rw [show multiplicity 2 k + 2 = 1 + (multiplicity 2 k + 1) by ring, pow_add, pow_one] at hd
    have hd' : 2 ^ (multiplicity 2 k + 1) ∣ k := (Nat.mul_dvd_mul_iff_left (by decide)).mp hd
    have hm := (Nat.pow_dvd_iff_le_multiplicity h2ne1 hk).mp hd'
    omega
  · have hd : 2 ^ (multiplicity 2 k + 1) ∣ 2 * k := by
      rw [add_comm, pow_add, pow_one]
      exact Nat.mul_dvd_mul_left 2 ((Nat.pow_dvd_iff_le_multiplicity h2ne1 hk).mpr le_rfl)
    exact (Nat.pow_dvd_iff_le_multiplicity h2ne1 hmul_ne).mp hd

/-- `v₂(2^a * m) = a` for any odd natural number `m`. -/
lemma padicValNat_two_pow_mul_odd (a m : ℕ) (hm : m % 2 = 1) :
    padicValNat 2 (2 ^ a * m) = a := by
  induction a with
  | zero => simp [padicValNat_two_of_odd hm]
  | succ a ih =>
    have hne : 2 ^ a * m ≠ 0 := Nat.mul_ne_zero (by positivity) (by omega)
    rw [pow_succ', mul_assoc, padicValNat_two_mul hne, ih]

/-- `v₂(3 * n + 1) ≥ 1` whenever `n` is odd. -/
lemma padicValNat_three_mul_add_one_pos {n : ℕ} (hodd : n % 2 = 1) :
    1 ≤ padicValNat 2 (3 * n + 1) := by
  have hdvd : 2 ^ 1 ∣ 3 * n + 1 := by omega
  rw [Nat.padicValNat_def]
  exact (Nat.pow_dvd_iff_le_multiplicity (by decide) (by omega)).mp hdvd

/-- `3 ^ c % 2 = 1` for every `c : ℕ`. -/
lemma three_pow_mod_two (c : ℕ) : 3 ^ c % 2 = 1 := by
  induction c with
  | zero => simp
  | succ c ih => rw [pow_succ', Nat.mul_mod, ih]

/-- Every positive integer `M ≥ 1` factors as `2^e * (3^c * M')` with `M' ≥ 1` coprime to `6`. -/
lemma exists_two_three_coprime_decomp :
    ∀ M : ℕ, 1 ≤ M → ∃ e c M' : ℕ,
      M = 2 ^ e * (3 ^ c * M') ∧ 1 ≤ M' ∧ M' % 2 ≠ 0 ∧ M' % 3 ≠ 0 := by
  intro M hM
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases h2 : M % 2 = 0
    · obtain ⟨e, c, M', hEq, hM1, h2ne, h3ne⟩ := ih (M / 2) (by omega) (by omega)
      refine ⟨e + 1, c, M', ?_, hM1, h2ne, h3ne⟩
      calc M = 2 * (M / 2) := by omega
        _ = 2 * (2 ^ e * (3 ^ c * M')) := by rw [hEq]
        _ = 2 ^ (e + 1) * (3 ^ c * M') := by rw [pow_succ', mul_assoc]
    · by_cases h3 : M % 3 = 0
      · obtain ⟨e, c, M', hEq, hM1, h2ne, h3ne⟩ := ih (M / 3) (by omega) (by omega)
        rcases eq_or_ne e 0 with rfl | he0
        · refine ⟨0, c + 1, M', ?_, hM1, h2ne, h3ne⟩
          simp only [pow_zero, one_mul] at hEq ⊢
          calc M = 3 * (M / 3) := by omega
            _ = 3 * (3 ^ c * M') := by rw [hEq]
            _ = 3 ^ (c + 1) * M' := by rw [pow_succ', mul_assoc]
        · exfalso
          have h2div : 2 ∣ 2 ^ e * (3 ^ c * M') :=
            dvd_mul_of_dvd_left (dvd_pow_self 2 he0) _
          rw [← hEq] at h2div
          omega
      · exact ⟨0, 0, M, by simp, hM, h2, h3⟩

/-- Coefficient extraction distributes over finite sums of polynomials. -/
lemma sum_poly_coeff {ι F : Type*} [DecidableEq ι] [Semiring F]
    (s : Finset ι) (f : ι → Polynomial F) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- Polynomial evaluation distributes over finite sums of polynomials. -/
lemma sum_poly_eval {ι R : Type*} [DecidableEq ι] [Semiring R]
    (s : Finset ι) (f : ι → Polynomial R) (z : R) :
    (∑ i ∈ s, f i).eval z = ∑ i ∈ s, (f i).eval z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

/-- Integer encoding the bit-by-bit ripple carries out of bit positions `0, 1, ...`
when adding `a + b + (if c then 1 else 0)`. -/
def rippleCarryBits (a b : ℕ) (c : Bool) : ℕ :=
  if h : a = 0 ∧ b = 0 then 0
  else
    let sum := a % 2 + b % 2 + (if c then 1 else 0)
    let c' := decide (2 ≤ sum)
    (if c' then 1 else 0) + 2 * rippleCarryBits (a / 2) (b / 2) c'
termination_by a + b
decreasing_by
  have ha_or_hb : 0 < a ∨ 0 < b := by omega
  rcases ha_or_hb with ha | hb
  · have hda : a / 2 < a := Nat.div_lt_self ha (by decide)
    have hdb : b / 2 ≤ b := Nat.div_le_self b 2
    omega
  · have _hda : a / 2 ≤ a := Nat.div_le_self a 2
    have hdb : b / 2 < b := Nat.div_lt_self hb (by decide)
    omega

@[simp] lemma rippleCarryBits_zero_zero (c : Bool) : rippleCarryBits 0 0 c = 0 := by
  rw [rippleCarryBits]; simp

lemma rippleCarryBits_step {a b : ℕ} (h : ¬(a = 0 ∧ b = 0)) (c : Bool) :
    rippleCarryBits a b c =
      (if decide (2 ≤ a % 2 + b % 2 + if c then 1 else 0) then 1 else 0) +
        2 * rippleCarryBits (a / 2) (b / 2)
          (decide (2 ≤ a % 2 + b % 2 + if c then 1 else 0)) := by
  conv_lhs => rw [rippleCarryBits]
  simp [h]

/-- Ripple-carry integer is bounded above by the sum `a + b`. -/
lemma rippleCarryBits_le_add (a b : ℕ) (c : Bool) : rippleCarryBits a b c ≤ a + b := by
  induction ha_ind : a + b using Nat.strongRecOn generalizing a b c with
  | ind N ih =>
    subst ha_ind
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · have hsum_lt : a / 2 + b / 2 < a + b := by
        have : 0 < a ∨ 0 < b := by omega
        rcases this with ha | hb <;> omega
      let cin : ℕ := if c then 1 else 0
      let c' : Bool := decide (2 ≤ a % 2 + b % 2 + cin)
      have ih_sub := ih (a / 2 + b / 2) hsum_lt (a / 2) (b / 2) c' rfl
      rw [rippleCarryBits_step h0 c]
      change (if c' then 1 else 0) + 2 * rippleCarryBits (a / 2) (b / 2) c' ≤ a + b
      by_cases hc' : c' = true
      · have hmod_ge : 1 ≤ a % 2 + b % 2 := by
          dsimp [c', cin] at hc'
          rcases c <;> simp at hc' <;> omega
        rw [hc'] at ih_sub ⊢
        simp only [↓reduceIte]
        omega
      · have hc'f : c' = false := Bool.eq_false_iff.mpr hc'
        rw [hc'f] at ih_sub ⊢
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        omega

end InvariantFilterSoundness
