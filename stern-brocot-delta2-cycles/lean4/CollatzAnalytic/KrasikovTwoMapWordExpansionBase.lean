/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import CollatzAnalytic.KrasikovTwoMapCollatzTransferBase

/-!
# Exact `n`-Step Binary Parity-Word Expansion of the Two-Map Collatz Operator (`#647` Base 2)

Expands `(twoMapCollatzIter p c α μ 1 (fun _ => 1) n r)` identically as a weighted sum over
binary parity words `w : Fin n → Bool` supported on exact `p`-adic valuation shells
`v_p(2^n * r - C_p^{(c)}(w)) = |w|₁` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero
`maxHeartbeats` overrides; `collatz_conjecture_closed = false`).
-/

namespace CollatzAnalytic.KrasikovTwoMapWordExpansionBase

noncomputable section

open scoped BigOperators Classical
open Real
open CollatzAnalytic.KrasikovMdpLiftDualityCore
open CollatzAnalytic.KrasikovTelescopingLiftBase
open CollatzAnalytic.KrasikovProfiniteContinuityBase
open CollatzAnalytic.KrasikovTwoMapCollatzTransferBase

/-- Number of `true` (`1`) steps in a binary parity word. -/
def wordOnes (w : List Bool) : ℕ :=
  w.count true

/-- Exact affine numerator `C_p^{(c)}(w)` for `2^|w| * r ≡ p^|w|₁ * y + C(w) (mod p^(1 + |w|₁))`. -/
def wordAffineC (p : ℕ) (c : ℤ) : List Bool → ℤ
  | [] => 0
  | false :: rest => wordAffineC p c rest
  | true :: rest => (p : ℤ) * wordAffineC p c rest + c * (2 : ℤ) ^ rest.length

/-- Exact valuation-shell predicate `v_p(2^|w| * r - C_p^{(c)}(w)) = |w|₁` over `ℤ`. -/
def exactWordShell (p : ℕ) (c : ℤ) (w : List Bool) (r : ℕ) : Prop :=
  ((p ^ wordOnes w : ℕ) : ℤ) ∣ ((2 : ℤ) ^ w.length * (r : ℤ) - wordAffineC p c w) ∧
    ¬ ((p ^ (wordOnes w + 1) : ℕ) : ℤ) ∣ ((2 : ℤ) ^ w.length * (r : ℤ) - wordAffineC p c w)

private lemma wordAffineC_mod_p_ne_zero {p : ℕ} {c : ℤ} {w : List Bool}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) (hpos : 1 ≤ wordOnes w) :
    ¬ ((p : ℤ) ∣ wordAffineC p c w) := by
  induction w with
  | nil => simp [wordOnes] at hpos
  | cons b rest ih =>
      cases b with
      | false =>
          have h1 : 1 ≤ wordOnes rest := by simpa [wordOnes] using hpos
          simpa [wordAffineC] using ih h1
      | true =>
          intro hd
          have hdef : wordAffineC p c (true :: rest) =
              (p : ℤ) * wordAffineC p c rest + c * (2 : ℤ) ^ rest.length := rfl
          rw [hdef] at hd
          have hd2 : (p : ℤ) ∣ c * (2 : ℤ) ^ rest.length := (dvd_add_right (dvd_mul_right _ _)).mp hd
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          rcases hpZ.dvd_or_dvd hd2 with hdc | hd2p
          · exact hc hdc
          · have h2 : (p : ℤ) ∣ (2 : ℤ) := hpZ.dvd_of_dvd_pow hd2p
            have hle : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide : (0 : ℤ) < 2) h2
            have := hp.two_le; omega

lemma exactWordShell_cons_false {p : ℕ} {c : ℤ} {k r : ℕ} {rest : List Bool}
    (_hp : p.Prime) (hlen : rest.length + 1 ≤ k) :
    exactWordShell p c (false :: rest) r ↔ exactWordShell p c rest (mul2ModP p (k + 1) r % p ^ k) := by
  unfold exactWordShell
  simp only [wordOnes, List.count_cons_of_ne (by decide : false ≠ true), List.length_cons, wordAffineC]
  set m := rest.count true
  have hm_le : m + 1 ≤ k := by have : rest.count true ≤ rest.length := List.count_le_length; omega
  have hmod : ((mul2ModP p (k + 1) r % p ^ k : ℕ) : ℤ) ≡ (2 : ℤ) * (r : ℤ)
      [ZMOD ((p ^ (m + 1) : ℕ) : ℤ)] := by
    unfold mul2ModP
    have hnat : ((2 * r) % p ^ (k + 1)) % p ^ k = (2 * r) % p ^ k :=
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p (by omega : k ≤ k + 1))
    rw [hnat]
    have h1 : (((2 * r) % p ^ k : ℕ) : ℤ) ≡ ((2 * r : ℕ) : ℤ) [ZMOD ((p ^ k : ℕ) : ℤ)] := by
      exact_mod_cast Nat.mod_modEq (2 * r) (p ^ k)
    simpa [Nat.cast_mul] using h1.of_dvd (by exact_mod_cast Nat.pow_dvd_pow p hm_le)
  have hdiff : ((p ^ (m + 1) : ℕ) : ℤ) ∣
      (((2 : ℤ) ^ rest.length * ((mul2ModP p (k + 1) r % p ^ k : ℕ) : ℤ) - wordAffineC p c rest) -
        ((2 : ℤ) ^ (rest.length + 1) * (r : ℤ) - wordAffineC p c rest)) := by
    rcases Int.modEq_iff_dvd.mp hmod.symm with ⟨t, ht⟩
    exact ⟨(2 : ℤ) ^ rest.length * t, by
      rw [pow_succ]; linear_combination (2 : ℤ) ^ rest.length * ht⟩
  have hdm' : ((p ^ m : ℕ) : ℤ) ∣
      (((2 : ℤ) ^ rest.length * ((mul2ModP p (k + 1) r % p ^ k : ℕ) : ℤ) - wordAffineC p c rest) -
        ((2 : ℤ) ^ (rest.length + 1) * (r : ℤ) - wordAffineC p c rest)) :=
    (by exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ m) :
      ((p ^ m : ℕ) : ℤ) ∣ ((p ^ (m + 1) : ℕ) : ℤ)).trans hdiff
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨by have := dvd_add hdm' ha; simpa using this,
      fun hc' => hb (by have := dvd_sub hc' hdiff; simpa using this)⟩
  · rintro ⟨ha, hb⟩
    refine ⟨by have := dvd_sub ha hdm'; simpa using this,
      fun hc' => hb (by have := dvd_add hdiff hc'; simpa using this)⟩

lemma exactWordShell_cons_true {p : ℕ} {c : ℤ} {k r : ℕ} {rest : List Bool}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c))
    (hlen : rest.length + 1 ≤ k) (hr : r ∈ coprimeModP p (k + 1)) :
    exactWordShell p c (true :: rest) r ↔
      ∃ u ∈ coprimeModP p k, oddChildModP p c (k + 1) u = r ∧ exactWordShell p c rest u := by
  set m := rest.count true
  have hm_le : m + 1 ≤ k := by have : rest.count true ≤ rest.length := List.count_le_length; omega
  have h2m : (2 : ℤ) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ) = ((p ^ (k + 1) : ℕ) : ℤ) + 1 := by
    exact_mod_cast two_mul_inv2_pow_p hp_odd (k := k + 1)
  have hchild_iff : ∀ u ∈ coprimeModP p k, oddChildModP p c (k + 1) u = r ↔
      (p : ℤ) * (u : ℤ) + c ≡ (2 : ℤ) * (r : ℤ) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := fun u _ => by
    have hcop : IsCoprime (2 : ℤ) ((p ^ (k + 1) : ℕ) : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr
        ((Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
          have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).pow_right (k + 1))
    have hc_eq : (2 : ℤ) * (oddChildModP p c (k + 1) u : ℤ) ≡ (p : ℤ) * (u : ℤ) + c
        [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
      have h1 : (oddChildModP p c (k + 1) u : ℤ) ≡
          ((p : ℤ) * (u : ℤ) + c) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ)
          [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
        rw [oddChildModP_cast_eq c hp u]; exact Int.mod_modEq _ _
      have h2 := h1.mul_left 2
      rw [show (2 : ℤ) * (((p : ℤ) * (u : ℤ) + c) * (((p ^ (k + 1) + 1) / 2 : ℕ) : ℤ)) =
          ((p : ℤ) * (u : ℤ) + c) * ((p ^ (k + 1) : ℕ) : ℤ) + ((p : ℤ) * (u : ℤ) + c) by
        linear_combination ((p : ℤ) * (u : ℤ) + c) * h2m] at h2
      exact h2.trans (Int.modEq_iff_dvd.mpr ⟨-((p : ℤ) * (u : ℤ) + c), by ring⟩)
    constructor
    · intro heq; rw [← heq]; exact hc_eq.symm
    · intro hmod
      have hnat : oddChildModP p c (k + 1) u % p ^ (k + 1) = r % p ^ (k + 1) :=
        Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr
          (hcop.symm.dvd_of_dvd_mul_left (by simpa [mul_sub] using Int.modEq_iff_dvd.mp (hc_eq.trans hmod))))
      rwa [Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp (oddChildModP_mem_loc hp hp_odd hc (by omega))).1,
           Nat.mod_eq_of_lt (coprimeModP_mem_iff.mp hr).1] at hnat
  have hrel : ∀ u : ℕ, ((p ^ (k + 1) : ℕ) : ℤ) ∣ ((2 : ℤ) * (r : ℤ) - ((p : ℤ) * (u : ℤ) + c)) →
      ((p ^ (m + 2) : ℕ) : ℤ) ∣
        (((2 : ℤ) ^ (rest.length + 1) * (r : ℤ) - wordAffineC p c (true :: rest)) -
          (p : ℤ) * ((2 : ℤ) ^ rest.length * (u : ℤ) - wordAffineC p c rest)) := fun u hdu => by
    rcases hdu with ⟨t, ht⟩
    rcases (show ((p ^ (m + 2) : ℕ) : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) by
      exact_mod_cast Nat.pow_dvd_pow p (by omega : m + 2 ≤ k + 1)) with ⟨s, hs⟩
    exact ⟨(2 : ℤ) ^ rest.length * (s * t), by
      simp only [wordAffineC]
      rw [show (2 : ℤ) ^ (rest.length + 1) = (2 : ℤ) ^ rest.length * 2 by rw [pow_succ]]
      linear_combination (2 : ℤ) ^ rest.length * ht + (2 : ℤ) ^ rest.length * t * hs⟩
  constructor
  · intro ⟨h1, h2⟩
    simp only [wordOnes, List.count_cons_self, List.length_cons, wordAffineC] at h1 h2
    have hd_p : (p : ℤ) ∣ ((2 : ℤ) * (r : ℤ) - c) := by
      have htot := (show (p : ℤ) ∣ ((p ^ (m + 1) : ℕ) : ℤ) by exact_mod_cast dvd_pow_self p (by omega)).trans h1
      have hpow : (p : ℤ) ∣ ((2 : ℤ) ^ rest.length * ((2 : ℤ) * (r : ℤ) - c)) := by
        have := dvd_add htot (dvd_mul_right (p : ℤ) (wordAffineC p c rest))
        simpa [show (2 : ℤ) ^ (rest.length + 1) * (r : ℤ) - ((p : ℤ) * wordAffineC p c rest +
          c * (2 : ℤ) ^ rest.length) + (p : ℤ) * wordAffineC p c rest =
          (2 : ℤ) ^ rest.length * ((2 : ℤ) * (r : ℤ) - c) by rw [pow_succ]; ring] using this
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpZ.dvd_or_dvd hpow with h2d | hok
      · have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) (hpZ.dvd_of_dvd_pow h2d); have := hp.two_le; omega
      · exact hok
    rcases hd_p with ⟨uZ, huZ⟩
    set u : ℕ := (uZ % ((p ^ k : ℕ) : ℤ)).toNat
    have hu_eq : (u : ℤ) = uZ % ((p ^ k : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (pow_pos hp.pos k).ne'))
    have hu_lt : u < p ^ k := by
      have hltZ : (u : ℤ) < ((p ^ k : ℕ) : ℤ) := by
        rw [hu_eq]
        exact Int.emod_lt_of_pos uZ (by exact_mod_cast pow_pos hp.pos k)
      exact_mod_cast hltZ
    have hu_mod : (p : ℤ) * (u : ℤ) + c ≡ (2 : ℤ) * (r : ℤ) [ZMOD ((p ^ (k + 1) : ℕ) : ℤ)] := by
      rcases Int.modEq_iff_dvd.mp (show (u : ℤ) ≡ uZ [ZMOD ((p ^ k : ℕ) : ℤ)] by
        rw [hu_eq]; exact Int.mod_modEq _ _) with ⟨q, hq⟩
      have hpk1 : ((p ^ (k + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ k : ℕ) : ℤ) := by
        exact_mod_cast pow_succ' p k
      exact Int.modEq_iff_dvd.mpr ⟨q, by rw [hpk1]; linear_combination (p : ℤ) * hq + huZ⟩
    have hdiff := hrel u (Int.modEq_iff_dvd.mp hu_mod)
    have hdiff' : ((p ^ (m + 2) : ℕ) : ℤ) ∣
        ((2 : ℤ) ^ (rest.length + 1) * (r : ℤ) - ((p : ℤ) * wordAffineC p c rest + c * (2 : ℤ) ^ rest.length) -
          (p : ℤ) * ((2 : ℤ) ^ rest.length * (u : ℤ) - wordAffineC p c rest)) := hdiff
    have hdiv_lhs : ((p ^ (m + 1) : ℕ) : ℤ) ∣
        (p : ℤ) * ((2 : ℤ) ^ rest.length * (u : ℤ) - wordAffineC p c rest) := by
      have hm1 : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((p ^ (m + 2) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ _)
      have hsub := dvd_sub h1 (hm1.trans hdiff')
      simpa [sub_sub_cancel] using hsub
    have hndiv_lhs : ¬ ((p ^ (m + 2) : ℕ) : ℤ) ∣
        (p : ℤ) * ((2 : ℤ) ^ rest.length * (u : ℤ) - wordAffineC p c rest) := fun hc' =>
      h2 (by
        have hadd := dvd_add hdiff' hc'
        have : ((2 : ℤ) ^ (rest.length + 1) * (r : ℤ) - ((p : ℤ) * wordAffineC p c rest + c * (2 : ℤ) ^ rest.length) -
            (p : ℤ) * ((2 : ℤ) ^ rest.length * (u : ℤ) - wordAffineC p c rest)) +
            (p : ℤ) * ((2 : ℤ) ^ rest.length * (u : ℤ) - wordAffineC p c rest) =
          (2 : ℤ) ^ (rest.length + 1) * (r : ℤ) - ((p : ℤ) * wordAffineC p c rest + c * (2 : ℤ) ^ rest.length) := by ring
        rw [this] at hadd; exact hadd)
    have hu_cop : u % p ≠ 0 := by
      intro hz
      have hpu : (p : ℤ) ∣ (u : ℤ) := by exact_mod_cast Nat.dvd_of_mod_eq_zero hz
      by_cases hm0 : m = 0
      · have hwc0 : wordAffineC p c rest = 0 := by
          have : ∀ l : List Bool, l.count true = 0 → wordAffineC p c l = 0 := fun l hl => by
            induction l with
            | nil => rfl
            | cons b ls ihs => cases b with
              | false => exact ihs (by simpa using hl)
              | true => simp at hl
          exact this rest (by simpa [m] using hm0)
        apply hndiv_lhs
        rw [hm0, hwc0, sub_zero, show ((p ^ (0 + 2) : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) by push_cast; ring]
        exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hpu _)
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have hp2 : ((p ^ 2 : ℕ) : ℤ) ∣ ((p ^ (m + 1) : ℕ) : ℤ) := by exact_mod_cast Nat.pow_dvd_pow p (by omega)
        have hpm := hp2.trans hdiv_lhs
        have hpu2 : (p : ℤ) ∣ ((2 : ℤ) ^ rest.length * (u : ℤ) - wordAffineC p c rest) := by
          rw [show ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) by push_cast; ring] at hpm
          exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp hpm
        exact wordAffineC_mod_p_ne_zero hp hp_odd hc hm1
          (by have := dvd_sub (dvd_mul_of_dvd_right hpu ((2 : ℤ) ^ rest.length)) hpu2; simpa using this)
    have hu_mem : u ∈ coprimeModP p k := coprimeModP_mem_iff.mpr ⟨hu_lt, hu_cop⟩
    refine ⟨u, hu_mem, (hchild_iff u hu_mem).mpr hu_mod, ?_, ?_⟩
    · rw [show ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) by exact_mod_cast pow_succ' p m] at hdiv_lhs
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp hdiv_lhs
    · intro hc'; apply hndiv_lhs
      rw [show ((p ^ (m + 2) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (m + 1) : ℕ) : ℤ) by exact_mod_cast pow_succ' p (m + 1)]
      exact mul_dvd_mul_left _ hc'
  · rintro ⟨u, hu_mem, heq, hu1, hu2⟩
    have hdiff' : ((p ^ (m + 2) : ℕ) : ℤ) ∣
        ((2 : ℤ) ^ (rest.length + 1) * (r : ℤ) - ((p : ℤ) * wordAffineC p c rest + c * (2 : ℤ) ^ rest.length) -
          (p : ℤ) * ((2 : ℤ) ^ rest.length * (u : ℤ) - wordAffineC p c rest)) :=
      hrel u (Int.modEq_iff_dvd.mp ((hchild_iff u hu_mem).mp heq))
    simp only [exactWordShell, wordOnes, List.count_cons_self, List.length_cons, wordAffineC]
    constructor
    · have hp_mul : ((p ^ (m + 1) : ℕ) : ℤ) ∣
          (p : ℤ) * ((2 : ℤ) ^ rest.length * (u : ℤ) - wordAffineC p c rest) := by
        rw [show ((p ^ (m + 1) : ℕ) : ℤ) = (p : ℤ) * ((p ^ m : ℕ) : ℤ) by exact_mod_cast pow_succ' p m]
        exact mul_dvd_mul_left _ hu1
      have hm1 : ((p ^ (m + 1) : ℕ) : ℤ) ∣ ((p ^ (m + 2) : ℕ) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow p (Nat.le_succ _)
      have hadd := dvd_add (hm1.trans hdiff') hp_mul
      have : ((2 : ℤ) ^ (rest.length + 1) * (r : ℤ) - ((p : ℤ) * wordAffineC p c rest + c * (2 : ℤ) ^ rest.length) -
          (p : ℤ) * ((2 : ℤ) ^ rest.length * (u : ℤ) - wordAffineC p c rest)) +
          (p : ℤ) * ((2 : ℤ) ^ rest.length * (u : ℤ) - wordAffineC p c rest) =
        (2 : ℤ) ^ (rest.length + 1) * (r : ℤ) - ((p : ℤ) * wordAffineC p c rest + c * (2 : ℤ) ^ rest.length) := by ring
      rw [this] at hadd; exact hadd
    · intro hc'
      have hp_mul : ((p ^ (m + 2) : ℕ) : ℤ) ∣
          (p : ℤ) * ((2 : ℤ) ^ rest.length * (u : ℤ) - wordAffineC p c rest) := by
        have hsub := dvd_sub hc' hdiff'
        simpa [sub_sub_cancel] using hsub
      rw [show ((p ^ (m + 2) : ℕ) : ℤ) = (p : ℤ) * ((p ^ (m + 1) : ℕ) : ℤ) by exact_mod_cast pow_succ' p (m + 1)] at hp_mul
      exact hu2 ((mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp hp_mul)

/-- **Exact `n`-Step Binary Parity-Word Expansion (`0` Axioms):**
`(L_{μ, α}^n 1)(r) = ∑_{w : Fin n → Bool} 2^(-n * α) * ((p : ℝ)^α / μ)^(|w|₁) * 1_{v_p(2^n * r - C(w)) = |w|₁}`. -/
theorem twoMapCollatzIter_eq_word_sum {p : ℕ} {c : ℤ} {α μ : ℝ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) (hc : ¬ ((p : ℤ) ∣ c)) :
    ∀ (n r : ℕ), r ∈ coprimeModP p (1 + n) →
      twoMapCollatzIter p c α μ 1 (fun _ => 1) n r =
        ∑ w : Fin n → Bool,
          (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn w) *
            (if exactWordShell p c (List.ofFn w) r then 1 else 0)
  | 0, r, hr => by
      simp only [twoMapCollatzIter, Nat.cast_zero, neg_zero, zero_mul, Real.rpow_zero, one_mul,
        Fintype.sum_unique, List.ofFn_zero, wordOnes, List.count_nil, pow_zero]
      have hshell : exactWordShell p c [] r := by
        unfold exactWordShell; simp only [wordOnes, List.count_nil, pow_zero, Nat.cast_one,
          List.length_nil, one_mul, wordAffineC, sub_zero, one_dvd, true_and]
        intro hd
        have hd' : p ∣ r := by simpa using (show p ^ (0 + 1) ∣ r by exact_mod_cast hd)
        exact (coprimeModP_mem_iff.mp hr).2 (Nat.mod_eq_zero_of_dvd hd')
      simp [hshell]
  | n + 1, r, hr => by
      have ih := twoMapCollatzIter_eq_word_sum (α := α) (μ := μ) hp hp_odd hc n
      have hsplit : ∑ w : Fin (n + 1) → Bool,
            (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn w) *
              (if exactWordShell p c (List.ofFn w) r then 1 else 0) =
          (∑ u : Fin n → Bool,
            (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn u) *
              (if exactWordShell p c (false :: List.ofFn u) r then 1 else 0))) +
          (∑ u : Fin n → Bool,
            ((p : ℝ) / 2) ^ α / μ * ((2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn u) *
              (if exactWordShell p c (true :: List.ofFn u) r then 1 else 0))) := by
        have hbij := Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (n + 1) => Bool)
          (fun pr : Bool × (Fin n → Bool) =>
            (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) *
              ((p : ℝ) ^ α / μ) ^ wordOnes (pr.1 :: List.ofFn pr.2) *
              (if exactWordShell p c (pr.1 :: List.ofFn pr.2) r then 1 else 0))
          (fun w => (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn w) *
            (if exactWordShell p c (List.ofFn w) r then 1 else 0))
          (fun ⟨b, u⟩ => by simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ])
        rw [← hbij, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
        have h2add : (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) = (2 : ℝ) ^ (-α) * (2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; push_cast; ring
        have hp2 : ((p : ℝ) / 2) ^ α = (2 : ℝ) ^ (-α) * (p : ℝ) ^ α := by
          rw [Real.div_rpow (by exact_mod_cast hp.pos.le) (by norm_num), Real.rpow_neg (by norm_num), div_eq_inv_mul]
        congr 1
        · refine Finset.sum_congr rfl fun u _ => by rw [h2add]; simp [wordOnes]; ring
        · refine Finset.sum_congr rfl fun u _ => by rw [h2add, hp2]; simp [wordOnes, pow_succ']; ring_nf
      have hfalse_term : ∑ u : Fin n → Bool,
            (2 : ℝ) ^ (-α) * ((2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn u) *
              (if exactWordShell p c (false :: List.ofFn u) r then 1 else 0)) =
          (2 : ℝ) ^ (-α) * twoMapCollatzIter p c α μ 1 (fun _ => 1) n (mul2ModP p (1 + n + 1) r % p ^ (1 + n)) := by
        have hm_mem : mul2ModP p (1 + n + 1) r % p ^ (1 + n) ∈ coprimeModP p (1 + n) := by
          have hm1 := mul2PowP_mem (j := 1) hp hp_odd (by omega) hr
          rw [coprimeModP_mem_iff] at hm1 ⊢
          refine ⟨Nat.mod_lt _ (pow_pos hp.pos _), ?_⟩
          rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by omega))]
          simpa [mul2ModP, mul2PowP, pow_one] using hm1.2
        rw [ih _ hm_mem, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
        have hiff := exactWordShell_cons_false (k := 1 + n) (c := c) (rest := List.ofFn u) (r := r) hp (by simp)
        simp [hiff]
      have htrue_term : ∑ u : Fin n → Bool,
            ((p : ℝ) / 2) ^ α / μ * ((2 : ℝ) ^ (-((n : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn u) *
              (if exactWordShell p c (true :: List.ofFn u) r then 1 else 0)) =
          ((p : ℝ) / 2) ^ α / μ * dualCP p c (1 + n + 1) (twoMapCollatzIter p c α μ 1 (fun _ => 1) n) r := by
        unfold dualCP; simp only [show 1 + n + 1 - 1 = 1 + n by omega, Finset.mul_sum]
        by_cases hex : ∃ v ∈ coprimeModP p (1 + n), oddChildModP p c (1 + n + 1) v = r
        · rcases hex with ⟨v, hv, hvr⟩
          rw [Finset.sum_eq_single v]
          · simp only [hvr, ↓reduceIte, ih v hv, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            have hiff : exactWordShell p c (true :: List.ofFn u) r ↔ exactWordShell p c (List.ofFn u) v := by
              rw [exactWordShell_cons_true (k := 1 + n) (c := c) hp hp_odd hc (by simp) hr]
              constructor
              · rintro ⟨v', hv', hvr', hs'⟩
                have := oddChildModP_injOn_coprime hp hp_odd (by omega : 2 ≤ 1 + n + 1)
                  (by simpa [show 1 + n + 1 - 1 = 1 + n by omega] using hv')
                  (by simpa [show 1 + n + 1 - 1 = 1 + n by omega] using hv) (hvr'.trans hvr.symm)
                rwa [this] at hs'
              · intro hs'; exact ⟨v, hv, hvr, hs'⟩
            simp [hiff]
          · intro v' hv' hne; split_ifs with hvr'
            · exact absurd (oddChildModP_injOn_coprime hp hp_odd (by omega : 2 ≤ 1 + n + 1)
                (by simpa [show 1 + n + 1 - 1 = 1 + n by omega] using hv')
                (by simpa [show 1 + n + 1 - 1 = 1 + n by omega] using hv) (hvr'.trans hvr.symm)) hne
            · ring
          · intro hnot; exact absurd hv hnot
        · push Not at hex
          have hrhs0 : ∑ v ∈ coprimeModP p (1 + n),
              ((p : ℝ) / 2) ^ α / μ * (if oddChildModP p c (1 + n + 1) v = r then
                twoMapCollatzIter p c α μ 1 (fun _ => 1) n v else 0) = 0 :=
            Finset.sum_eq_zero fun v hv => by simp [hex v hv]
          rw [hrhs0]; refine Finset.sum_eq_zero fun u _ => ?_
          have hno : ¬ exactWordShell p c (true :: List.ofFn u) r := by
            rw [exactWordShell_cons_true (k := 1 + n) (c := c) hp hp_odd hc (by simp) hr]
            rintro ⟨v, hv, hvr, _⟩; exact hex v hv hvr
          simp [hno]
      change twoMapCollatzStep p c α μ (1 + n + 1) (twoMapCollatzIter p c α μ 1 (fun _ => 1) n) r = _
      unfold twoMapCollatzStep; simp only [show 1 + n + 1 - 1 = 1 + n by omega]
      rw [show (∑ w : Fin (n + 1) → Bool,
          (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * α) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn w) *
            (if exactWordShell p c (List.ofFn w) r then 1 else 0)) =
        (∑ w : Fin (n + 1) → Bool,
          (2 : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * α)) * ((p : ℝ) ^ α / μ) ^ wordOnes (List.ofFn w) *
            (if exactWordShell p c (List.ofFn w) r then 1 else 0)) by
          exact Finset.sum_congr rfl fun _ _ => by ring_nf]
      rw [hsplit, hfalse_term, htrue_term]

lemma coprime_two_p_pow {p : ℕ} (hp : p.Prime) (hp_odd : p % 2 = 1) (k : ℕ) :
    Nat.Coprime 2 (p ^ k) :=
  (Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    have : p % 2 = 0 := Nat.mod_eq_zero_of_dvd hd; omega).pow_right k

lemma orderOf_two_mod_p_sq_eq_iff_prim_and_non_wieferich {p : ℕ}
    (hp : p.Prime) (hp_odd : p % 2 = 1) :
    orderOf (2 : ZMod (p ^ 2)) = p * (p - 1) ↔
      orderOf (2 : ZMod p) = p - 1 ∧ (2 : ZMod (p ^ 2)) ^ (p - 1) ≠ 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero (p ^ 2) := ⟨(pow_pos hp.pos 2).ne'⟩
  have hcop1 : Nat.Coprime 2 p := by simpa [pow_one] using coprime_two_p_pow hp hp_odd 1
  have hcop2 : Nat.Coprime 2 (p ^ 2) := coprime_two_p_pow hp hp_odd 2
  have hφ1 : Nat.totient p = p - 1 := Nat.totient_prime hp
  have hφ2 : Nat.totient (p ^ 2) = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by decide : 0 < 2)]; simp
  let u1 : (ZMod p)ˣ := ZMod.unitOfCoprime 2 hcop1
  let u2 : (ZMod (p ^ 2))ˣ := ZMod.unitOfCoprime 2 hcop2
  have hord1_eq : orderOf (2 : ZMod p) = orderOf u1 := by
    have h : orderOf (u1 : ZMod p) = orderOf u1 := orderOf_units
    simpa [u1, ZMod.coe_unitOfCoprime] using h
  have hord2_eq : orderOf (2 : ZMod (p ^ 2)) = orderOf u2 := by
    have h : orderOf (u2 : ZMod (p ^ 2)) = orderOf u2 := orderOf_units
    simpa [u2, ZMod.coe_unitOfCoprime] using h
  have hdvd1 : orderOf (2 : ZMod p) ∣ p - 1 := by
    rw [hord1_eq, ← hφ1, ← ZMod.card_units_eq_totient p]; exact orderOf_dvd_card
  have hdvd2 : orderOf (2 : ZMod (p ^ 2)) ∣ p * (p - 1) := by
    rw [hord2_eq, ← hφ2, ← ZMod.card_units_eq_totient (p ^ 2)]; exact orderOf_dvd_card
  have hdvd12 : orderOf (2 : ZMod p) ∣ orderOf (2 : ZMod (p ^ 2)) := by
    refine orderOf_dvd_of_pow_eq_one ?_
    have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))
      (pow_orderOf_eq_one (2 : ZMod (p ^ 2)))
    rw [map_pow, map_one, map_ofNat] at hcast; exact hcast
  constructor
  · intro heq
    refine ⟨?_, fun h1 => ?_⟩
    · have hpow_p : ((2 : ZMod (p ^ 2)) ^ orderOf (2 : ZMod p)) ^ p = 1 := by
        have hdvd_p : (p : ℤ) ∣ ((2 : ℤ) ^ orderOf (2 : ZMod p) - 1) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
            push_cast; rw [pow_orderOf_eq_one (2 : ZMod p)]; simp)
        rcases hdvd_p with ⟨t, ht⟩
        have hpow_z : ((2 : ℤ) ^ orderOf (2 : ZMod p)) ^ p ≡ 1 [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
          rw [show (2 : ℤ) ^ orderOf (2 : ZMod p) = 1 + (p : ℤ) * t by linarith]
          have hbin : (1 + (p : ℤ) * t) ^ p =
              ∑ k ∈ Finset.range (p + 1), ((p.choose k : ℕ) : ℤ) * ((p : ℤ) * t) ^ k := by
            rw [add_comm, add_pow]; exact Finset.sum_congr rfl fun _ _ => by ring
          rw [hbin, Finset.sum_range_succ']
          have hsum_tail : ∑ k ∈ Finset.range p,
              ((p.choose (k + 1) : ℕ) : ℤ) * ((p : ℤ) * t) ^ (k + 1) =
              ∑ k ∈ Finset.range (p - 1),
                ((p.choose (k + 2) : ℕ) : ℤ) * ((p : ℤ) * t) ^ (k + 2) +
              ((p ^ 2 : ℕ) : ℤ) * t := by
            have hs := Finset.sum_range_succ'
              (fun k => ((p.choose (k + 1) : ℕ) : ℤ) * ((p : ℤ) * t) ^ (k + 1)) (p - 1)
            rw [show p - 1 + 1 = p by have := hp.two_le; omega] at hs
            rw [hs]; simp [Nat.choose_one_right]; push_cast; ring
          have hrest : ((p ^ 2 : ℕ) : ℤ) ∣ ∑ k ∈ Finset.range (p - 1),
              ((p.choose (k + 2) : ℕ) : ℤ) * ((p : ℤ) * t) ^ (k + 2) :=
            Finset.dvd_sum fun k _ =>
              ⟨((p.choose (k + 2) : ℕ) : ℤ) * ((p : ℤ) ^ k * t ^ (k + 2)), by
                rw [pow_add, mul_pow]; push_cast; ring⟩
          rw [hsum_tail]; simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
          exact Int.modEq_iff_dvd.mpr (by
            have hd := (dvd_add hrest (dvd_mul_right ((p ^ 2 : ℕ) : ℤ) t)).neg_right
            simpa [add_sub_cancel_right] using hd)
        simpa using (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mpr hpow_z
      have hdiv_ord : orderOf (2 : ZMod (p ^ 2)) ∣ orderOf (2 : ZMod p) * p := by
        rw [← pow_mul] at hpow_p; exact orderOf_dvd_of_pow_eq_one hpow_p
      rw [heq] at hdiv_ord
      have hle1 : p - 1 ≤ orderOf (2 : ZMod p) :=
        Nat.le_of_dvd (hord1_eq.symm ▸ orderOf_pos u1)
          ((Nat.mul_dvd_mul_iff_left hp.pos).mp (by rwa [mul_comm (orderOf _) p] at hdiv_ord))
      have hle2 : orderOf (2 : ZMod p) ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hdvd1
      omega
    · have hle : orderOf (2 : ZMod (p ^ 2)) ≤ p - 1 :=
        Nat.le_of_dvd (by have := hp.two_le; omega) (orderOf_dvd_of_pow_eq_one h1)
      have hp2 : 2 ≤ p := hp.two_le
      have hp1 : 0 < p - 1 := by omega
      nlinarith
  · rintro ⟨hord1, hnw⟩
    rcases (hord1 ▸ hdvd12) with ⟨m, hm⟩
    rw [hm] at hdvd2
    have hm_dvd_p : m ∣ p := (Nat.mul_dvd_mul_iff_left (by have := hp.two_le; omega : 0 < p - 1)).mp
      (by rwa [mul_comm p (p - 1)] at hdvd2)
    rcases (Nat.dvd_prime hp).mp hm_dvd_p with hm1 | hmp
    · exfalso; apply hnw
      have hord_eq : orderOf (2 : ZMod (p ^ 2)) = p - 1 := by rw [hm, hm1, mul_one]
      rw [← hord_eq]; exact pow_orderOf_eq_one _
    · rw [hm, hmp, mul_comm]

end

end CollatzAnalytic.KrasikovTwoMapWordExpansionBase

/- APAF Bioinformatics | KrasikovTwoMapWordExpansionBase.lean | Approved | 2026-12-24 -/
