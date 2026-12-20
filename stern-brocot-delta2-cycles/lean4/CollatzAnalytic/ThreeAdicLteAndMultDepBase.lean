/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Elementary `3`-Adic LTE & Multiplicatively Dependent Case (`#607` Base 2A, `0` Axioms)

Provides reusable `3`-adic valuation helpers, Lifting-the-Exponent upper bounds for `2^n ± 1`
and `4^k - 1`, and the multiplicatively dependent linear-form bound needed by the `3`-adic
Bugeaud-Laurent theorem (`CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase`).
-/

namespace CollatzAnalytic.ThreeAdicLteAndMultDepBase

noncomputable section

open scoped BigOperators Classical

/-! ## 1. Elementary `3`-Adic LTE & Multiplicatively Dependent Case -/

lemma pow_three_padicValNat_dvd (n : ℕ) : 3 ^ padicValNat 3 n ∣ n := by
  rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd 3 n

lemma padicValNat_three_le_of_not_pow_dvd {n k : ℕ} (hnd : ¬ (3 ^ (k + 1) ∣ n)) :
    padicValNat 3 n ≤ k := by
  by_contra hgt; push Not at hgt
  exact hnd ((Nat.pow_dvd_pow 3 (by omega : k + 1 ≤ padicValNat 3 n)).trans (pow_three_padicValNat_dvd n))

lemma padicValNat_three_eq_zero_of_not_dvd {n : ℕ} (hnd : ¬ (3 ∣ n)) :
    padicValNat 3 n = 0 := by
  rw [Nat.padicValNat_def]; exact multiplicity_eq_zero_of_not_dvd hnd

lemma padicValNat_three_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 3 (a * b) = padicValNat 3 a + padicValNat 3 b := by
  have hd : ∀ n : ℕ, n ≠ 0 → padicValNat 3 n = n.factorization 3 := fun n _ => by
    rw [Nat.padicValNat_def, Nat.factorization_def n Nat.prime_three]
  rw [hd _ (Nat.mul_ne_zero ha hb), hd a ha, hd b hb, Nat.factorization_mul ha hb, Finsupp.add_apply]

private lemma padicValNat_three_four_pow_sub_one_le {k : ℕ} (hk : 1 ≤ k) :
    padicValNat 3 (4 ^ k - 1) ≤ 1 + padicValNat 3 k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h3 : 3 ∣ k
    · obtain ⟨k', rfl⟩ := h3
      have hk'_pos : 1 ≤ k' := by omega
      set a := 4 ^ k'
      have ha4 : 4 ≤ a := Nat.le_self_pow (by omega) 4
      have hfac : 4 ^ (3 * k') - 1 = (a - 1) * (a ^ 2 + a + 1) := by
        have hpow : 4 ^ (3 * k') = a ^ 3 := by dsimp only [a]; rw [mul_comm, pow_mul]
        have h1a : 1 ≤ a := by omega
        have h1a3 : 1 ≤ a ^ 3 := one_le_pow₀ h1a
        rw [hpow]
        zify [h1a, h1a3]; ring
      have h3_dvd_a1 : 3 ∣ (a - 1) := by
        have hm : a % 3 = 1 := by dsimp only [a]; rw [Nat.pow_mod]; norm_num
        omega
      have hv_quad : padicValNat 3 (a ^ 2 + a + 1) = 1 := by
        have h9 : (a ^ 2 + a + 1) % 9 = 3 ∨ (a ^ 2 + a + 1) % 9 = 6 := by
          obtain ⟨q, hq⟩ := h3_dvd_a1
          have ha_eq : a = 3 * q + 1 := by omega
          rw [ha_eq]
          have : (3 * q + 1) ^ 2 + (3 * q + 1) + 1 = 9 * q ^ 2 + 9 * q + 3 := by ring
          omega
        have hge : 1 ≤ padicValNat 3 (a ^ 2 + a + 1) := by
          rw [Nat.padicValNat_def]
          exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 3 ≠ 1) (by omega)).mp
            (by simpa using (by rcases h9 with h | h <;> omega : 3 ∣ a ^ 2 + a + 1))
        have hle := padicValNat_three_le_of_not_pow_dvd (by rcases h9 with h | h <;> omega : ¬ (3 ^ 2 ∣ a ^ 2 + a + 1))
        omega
      rw [hfac, padicValNat_three_mul (by omega) (by omega), hv_quad,
        padicValNat_three_mul (by decide : 3 ≠ 0) (by omega : k' ≠ 0),
        show padicValNat 3 3 = 1 by
          rw [Nat.padicValNat_def, ← Nat.factorization_def 3 Nat.prime_three,
            Nat.Prime.factorization_self Nat.prime_three]]
      have hih := ih k' (by omega) hk'_pos
      dsimp only [a] at *
      omega
    · have hm : (4 ^ k) % 9 = 4 ∨ (4 ^ k) % 9 = 7 := by
        have hmod3 : k % 3 = 1 ∨ k % 3 = 2 := by omega
        have h43 : (4 ^ 3) % 9 = 1 := by decide
        have hsplit : 4 ^ k = (4 ^ 3) ^ (k / 3) * 4 ^ (k % 3) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        rw [hsplit, Nat.mul_mod, Nat.pow_mod, h43, one_pow]
        rcases hmod3 with h | h <;> rw [h] <;> decide
      have h4pos : 4 ≤ 4 ^ k := Nat.le_self_pow (by omega) 4
      have hle := padicValNat_three_le_of_not_pow_dvd (by rcases hm with h | h <;> omega : ¬ (3 ^ 2 ∣ 4 ^ k - 1))
      omega

/-- For every `n ≥ 1`, `v_3(2^n - 1) ≤ 1 + Nat.log 3 n`. -/
lemma padicValNat_three_two_pow_sub_one_le {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 3 (2 ^ n - 1) ≤ 1 + Nat.log 3 n := by
  by_cases hev : 2 ∣ n
  · obtain ⟨k, rfl⟩ := hev
    have hk1 : 1 ≤ k := by omega
    rw [show 2 ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num]
    have hlog : padicValNat 3 k ≤ Nat.log 3 k :=
      Nat.le_log_of_pow_le (by decide : 1 < 3) (Nat.le_of_dvd hk1 (pow_three_padicValNat_dvd k))
    have hm := Nat.log_mono_right (b := 3) (by omega : k ≤ 2 * k)
    exact (padicValNat_three_four_pow_sub_one_le hk1).trans (by omega)
  · have hm : (2 ^ n) % 3 = 2 := by
      have ho : Odd n := Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ => hev ⟨t, by omega⟩
      rcases ho with ⟨t, rfl⟩
      rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
    rw [padicValNat_three_eq_zero_of_not_dvd (by
      have h2pos : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
      omega)]; omega

/-- For every `n ≥ 1`, `v_3(2^n + 1) ≤ 1 + Nat.log 3 n`. -/
lemma padicValNat_three_two_pow_add_one_le {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 3 (2 ^ n + 1) ≤ 1 + Nat.log 3 n := by
  have hfac : 4 ^ n - 1 = (2 ^ n - 1) * (2 ^ n + 1) := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hsq : 4 ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [hsq]; zify [h1, show 1 ≤ 2 ^ n * 2 ^ n by nlinarith]; ring
  have h1 : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  have hv := padicValNat_three_four_pow_sub_one_le hn
  rw [hfac, padicValNat_three_mul (by omega) (by omega)] at hv
  have hlog : padicValNat 3 n ≤ Nat.log 3 n :=
    Nat.le_log_of_pow_le (by decide : 1 < 3) (Nat.le_of_dvd hn (pow_three_padicValNat_dvd n))
  omega

/-- Multiplicative dependence of `(4, a^2 / b^2)` forces `|a|` and `|b|` to differ by a power of `2`. -/
lemma mult_dep_four_sq_ratio_implies_pow_two {b a : ℤ} (hb0 : b ≠ 0) (ha0 : a ≠ 0)
    (hdep : ¬ Function.Injective
      (fun xy : ℕ × ℕ => (4 : ℚ) ^ xy.1 * (((a : ℚ) ^ 2) / ((b : ℚ) ^ 2)) ^ xy.2)) :
    (∃ q : ℕ, a.natAbs = 2 ^ q * b.natAbs) ∨ (∃ q : ℕ, b.natAbs = 2 ^ q * a.natAbs) := by
  have hb_pos : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb0
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha0
  unfold Function.Injective at hdep; push Not at hdep
  obtain ⟨⟨a₁, c₁⟩, ⟨a₂, c₂⟩, heq, hne⟩ := hdep
  have hclear : (4 : ℚ) ^ a₁ * (a : ℚ) ^ (2 * c₁) * (b : ℚ) ^ (2 * c₂) =
      (4 : ℚ) ^ a₂ * (a : ℚ) ^ (2 * c₂) * (b : ℚ) ^ (2 * c₁) := by
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul] at heq
    field_simp [(by positivity : (b : ℚ) ^ (2 * c₁) ≠ 0), (by positivity : (b : ℚ) ^ (2 * c₂) ≠ 0)] at heq
    rw [← pow_mul (b : ℚ) 2 c₂, ← pow_mul (a : ℚ) 2 c₂] at heq
    linarith [show (4 : ℚ) ^ a₁ * (a : ℚ) ^ (2 * c₁) * (b : ℚ) ^ (2 * c₂) =
      (4 : ℚ) ^ a₁ * ((b : ℚ) ^ (2 * c₂) * (a : ℚ) ^ (2 * c₁)) by ring]
  have hsq_eq : ∀ z : ℤ, (z.natAbs : ℚ) ^ 2 = (z : ℚ) ^ 2 := fun z => by
    rw [show (z.natAbs : ℚ) = |(z : ℚ)| by
      rcases Int.natAbs_eq z with h | h
      · have hq : (z : ℚ) = (z.natAbs : ℚ) := congrArg (fun t : ℤ => (t : ℚ)) h
        rw [hq, abs_of_nonneg (Nat.cast_nonneg _)]
      · have hq : (z : ℚ) = -(z.natAbs : ℚ) := by simpa using congrArg (fun t : ℤ => (t : ℚ)) h
        rw [hq, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)], sq_abs]
  have hnat : 2 ^ (2 * a₁) * a.natAbs ^ (2 * c₁) * b.natAbs ^ (2 * c₂) =
      2 ^ (2 * a₂) * a.natAbs ^ (2 * c₂) * b.natAbs ^ (2 * c₁) := by
    have hq : ((2 ^ (2 * a₁) * a.natAbs ^ (2 * c₁) * b.natAbs ^ (2 * c₂) : ℕ) : ℚ) =
        ((2 ^ (2 * a₂) * a.natAbs ^ (2 * c₂) * b.natAbs ^ (2 * c₁) : ℕ) : ℚ) := by
      push_cast
      rw [show (2 : ℚ) ^ (2 * a₁) = (4 : ℚ) ^ a₁ by rw [pow_mul]; norm_num,
        show (2 : ℚ) ^ (2 * a₂) = (4 : ℚ) ^ a₂ by rw [pow_mul]; norm_num,
        pow_mul (a.natAbs : ℚ) 2 c₁, pow_mul (a.natAbs : ℚ) 2 c₂, hsq_eq a,
        pow_mul (b.natAbs : ℚ) 2 c₁, pow_mul (b.natAbs : ℚ) 2 c₂, hsq_eq b,
        ← pow_mul (a : ℚ) 2 c₁, ← pow_mul (a : ℚ) 2 c₂,
        ← pow_mul (b : ℚ) 2 c₁, ← pow_mul (b : ℚ) 2 c₂]
      exact hclear
    exact_mod_cast hq
  have hc_ne : c₁ ≠ c₂ := by
    intro hceq; subst hceq
    have h2 : 2 ^ (2 * a₁) = 2 ^ (2 * a₂) :=
      Nat.eq_of_mul_eq_mul_right (by positivity : 0 < a.natAbs ^ (2 * c₁) * b.natAbs ^ (2 * c₁))
        (by nlinarith only [hnat])
    have ha_eq : a₁ = a₂ := by
      have := (Nat.pow_right_injective (by decide : 2 ≤ 2)) h2; omega
    exact hne (Prod.ext ha_eq rfl)
  have hfac_ne2 : ∀ p : ℕ, p.Prime → p ≠ 2 →
      a.natAbs.factorization p = b.natAbs.factorization p := by
    intro p _hp hp2
    have hf := congrArg (fun n : ℕ => n.factorization p) hnat
    have h20 : (2 : ℕ).factorization p = 0 := by
      rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply,
        ite_eq_right (fun h => absurd h.symm hp2)]
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)] at hf
    simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      h20, mul_zero, zero_add] at hf
    have hf_z : (2 * (c₁ : ℤ)) * a.natAbs.factorization p + (2 * (c₂ : ℤ)) * b.natAbs.factorization p =
        (2 * (c₂ : ℤ)) * a.natAbs.factorization p + (2 * (c₁ : ℤ)) * b.natAbs.factorization p := by
      exact_mod_cast hf
    have h0 := (mul_eq_zero.mp (show (2 * ((c₁ : ℤ) - c₂)) *
      ((a.natAbs.factorization p : ℤ) - b.natAbs.factorization p) = 0 by linarith)).resolve_left (by omega)
    omega
  by_cases hle : b.natAbs.factorization 2 ≤ a.natAbs.factorization 2
  · left; refine ⟨a.natAbs.factorization 2 - b.natAbs.factorization 2, ?_⟩
    apply Nat.eq_of_factorization_eq (by omega) (by positivity)
    intro p; by_cases hp : p.Prime
    · rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hp2 : p = 2
      · subst hp2; rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_same, mul_one]; omega
      · rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply,
          ite_eq_right (fun h => absurd h.symm hp2), mul_zero, zero_add]; exact hfac_ne2 p hp hp2
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · right; refine ⟨b.natAbs.factorization 2 - a.natAbs.factorization 2, ?_⟩
    apply Nat.eq_of_factorization_eq (by omega) (by positivity)
    intro p; by_cases hp : p.Prime
    · rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hp2 : p = 2
      · subst hp2; rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_eq_same, mul_one]; omega
      · rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply,
          ite_eq_right (fun h => absurd h.symm hp2), mul_zero, zero_add]; exact (hfac_ne2 p hp hp2).symm
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

lemma padicValNat_three_two_pow_mul_sub_of_dep {e : ℕ} {b a : ℤ}
    (hb3 : ¬ ((3 : ℤ) ∣ b)) (ha3 : ¬ ((3 : ℤ) ∣ a)) (hne : (2 : ℤ) ^ e * b ≠ a)
    (hcases : (∃ q : ℕ, a.natAbs = 2 ^ q * b.natAbs) ∨ (∃ q : ℕ, b.natAbs = 2 ^ q * a.natAbs)) :
    padicValNat 3 ((2 : ℤ) ^ e * b - a).natAbs ≤
      1 + Nat.log 3 (e + max (Nat.log 2 b.natAbs) (Nat.log 2 a.natAbs) + 1) := by
  have hb_no3 : padicValNat 3 b.natAbs = 0 :=
    padicValNat_three_eq_zero_of_not_dvd fun h => hb3 (Int.natCast_dvd.mpr h)
  have ha_no3 : padicValNat 3 a.natAbs = 0 :=
    padicValNat_three_eq_zero_of_not_dvd fun h => ha3 (Int.natCast_dvd.mpr h)
  have hb_pos : 1 ≤ b.natAbs := Int.natAbs_pos.mpr fun h => hb3 (h ▸ dvd_zero _)
  have ha_pos : 1 ≤ a.natAbs := Int.natAbs_pos.mpr fun h => ha3 (h ▸ dvd_zero _)
  have h2no3 : ∀ y : ℕ, padicValNat 3 (2 ^ y) = 0 := fun y =>
    padicValNat_three_eq_zero_of_not_dvd fun h => by
      have := (Nat.prime_three.dvd_of_dvd_pow h); norm_num at this
  have hpm : ∀ (m : ℕ), 1 ≤ m →
      padicValNat 3 (2 ^ m - 1) ≤ 1 + Nat.log 3 m ∧
      padicValNat 3 (2 ^ m + 1) ≤ 1 + Nat.log 3 m :=
    fun m hm => ⟨padicValNat_three_two_pow_sub_one_le hm, padicValNat_three_two_pow_add_one_le hm⟩
  have hbound : ∀ (x y : ℕ) (sg : Bool),
      (x ≠ y ∨ sg = true) →
      padicValNat 3 (if sg then 2 ^ x + 2 ^ y else if y ≤ x then 2 ^ x - 2 ^ y else 2 ^ y - 2 ^ x) ≤
        1 + Nat.log 3 (max x y + 1) := by
    intro x y sg hne_xy
    cases sg with
    | true =>
        simp only [↓reduceIte]
        by_cases hle : y ≤ x
        · have heq : 2 ^ x + 2 ^ y = 2 ^ y * (2 ^ (x - y) + 1) := by
            rw [Nat.mul_add, mul_one, ← pow_add, show y + (x - y) = x by omega]
          rw [heq, padicValNat_three_mul (by positivity) (by positivity), h2no3 y, zero_add]
          by_cases hxy : x = y
          · subst hxy; rw [Nat.sub_self, pow_zero, padicValNat_three_eq_zero_of_not_dvd (by decide)]; omega
          · exact ((hpm (x - y) (by omega)).2).trans (by have := Nat.log_mono_right (b := 3) (by omega : x - y ≤ max x y + 1); omega)
        · have heq : 2 ^ x + 2 ^ y = 2 ^ x * (2 ^ (y - x) + 1) := by
            rw [Nat.mul_add, mul_one, ← pow_add, show x + (y - x) = y by omega, add_comm]
          rw [heq, padicValNat_three_mul (by positivity) (by positivity), h2no3 x, zero_add]
          exact ((hpm (y - x) (by omega)).2).trans (by have := Nat.log_mono_right (b := 3) (by omega : y - x ≤ max x y + 1); omega)
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hxy : x ≠ y := hne_xy.resolve_right (by decide)
        by_cases hle : y ≤ x
        · rw [ite_eq_left hle]
          have heq : 2 ^ x - 2 ^ y = 2 ^ y * (2 ^ (x - y) - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show y + (x - y) = x by omega]
          have h2 : 2 ≤ 2 ^ (x - y) := Nat.le_self_pow (by omega) 2
          rw [heq, padicValNat_three_mul (by positivity) (by omega), h2no3 y, zero_add]
          exact ((hpm (x - y) (by omega)).1).trans (by have := Nat.log_mono_right (b := 3) (by omega : x - y ≤ max x y + 1); omega)
        · rw [ite_eq_right hle]
          have heq : 2 ^ y - 2 ^ x = 2 ^ x * (2 ^ (y - x) - 1) := by
            rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show x + (y - x) = y by omega]
          have h2 : 2 ≤ 2 ^ (y - x) := Nat.le_self_pow (by omega) 2
          rw [heq, padicValNat_three_mul (by positivity) (by omega), h2no3 x, zero_add]
          exact ((hpm (y - x) (by omega)).1).trans (by have := Nat.log_mono_right (b := 3) (by omega : y - x ≤ max x y + 1); omega)
  have hdiff_nat : ∀ (x y : ℕ) (z : ℕ), z ≠ 0 → padicValNat 3 z = 0 →
      ∀ (s : ℤ), s = 1 ∨ s = -1 → (2 : ℤ) ^ x * s ≠ (2 : ℤ) ^ y →
      padicValNat 3 ((2 : ℤ) ^ x * s * (z : ℤ) - (2 : ℤ) ^ y * (z : ℤ)).natAbs ≤
        1 + Nat.log 3 (max x y + 1) := by
    intro x y z hz0 hv0 s hs hsne
    rcases hs with rfl | rfl
    · have hxy : x ≠ y := fun h => hsne (by rw [h, mul_one])
      have hna : ((2 : ℤ) ^ x * 1 * (z : ℤ) - (2 : ℤ) ^ y * (z : ℤ)).natAbs =
          z * (if y ≤ x then 2 ^ x - 2 ^ y else 2 ^ y - 2 ^ x) := by
        by_cases hle : y ≤ x
        · rw [ite_eq_left hle]
          have : (2 : ℤ) ^ x * 1 * (z : ℤ) - (2 : ℤ) ^ y * (z : ℤ) =
              ((z * (2 ^ x - 2 ^ y) : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_right (by decide) hle)]; push_cast; ring
          rw [this, Int.natAbs_natCast]
        · rw [ite_eq_right hle]
          have : (2 : ℤ) ^ x * 1 * (z : ℤ) - (2 : ℤ) ^ y * (z : ℤ) =
              -((z * (2 ^ y - 2 ^ x) : ℕ) : ℤ) := by
            rw [Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_right (by decide) (by omega))]; push_cast; ring
          rw [this, Int.natAbs_neg, Int.natAbs_natCast]
      have hpos_d : (if y ≤ x then 2 ^ x - 2 ^ y else 2 ^ y - 2 ^ x) ≠ 0 := by
        split_ifs with hle
        · have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : y < x); omega
        · have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : x < y); omega
      rw [hna, padicValNat_three_mul hz0 hpos_d, hv0, zero_add]
      exact hbound x y false (Or.inl hxy)
    · have hna : ((2 : ℤ) ^ x * (-1) * (z : ℤ) - (2 : ℤ) ^ y * (z : ℤ)).natAbs =
          z * (2 ^ x + 2 ^ y) := by
        have : (2 : ℤ) ^ x * (-1) * (z : ℤ) - (2 : ℤ) ^ y * (z : ℤ) =
            -((z * (2 ^ x + 2 ^ y) : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.natAbs_neg, Int.natAbs_natCast]
      rw [hna, padicValNat_three_mul hz0 (by positivity), hv0, zero_add]
      exact hbound x y true (Or.inr rfl)
  have hsign : ∀ u : ℤ, u = (u.natAbs : ℤ) ∨ u = -(u.natAbs : ℤ) := fun u =>
    Int.natAbs_eq u
  have hsolve : ∀ (x y z : ℕ), z ≠ 0 → padicValNat 3 z = 0 →
      (2 : ℤ) ^ x * (if b * a ≥ 0 then (1 : ℤ) else -1) * (z : ℤ) ≠ (2 : ℤ) ^ y * (z : ℤ) →
      ((2 : ℤ) ^ e * b - a).natAbs =
        ((2 : ℤ) ^ x * (if b * a ≥ 0 then (1 : ℤ) else -1) * (z : ℤ) - (2 : ℤ) ^ y * (z : ℤ)).natAbs →
      padicValNat 3 ((2 : ℤ) ^ e * b - a).natAbs ≤ 1 + Nat.log 3 (max x y + 1) := by
    intro x y z hz0 hv0 hnz heq
    rw [heq]
    set s : ℤ := if b * a ≥ 0 then 1 else -1
    have hs : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
    have hsne : (2 : ℤ) ^ x * s ≠ (2 : ℤ) ^ y := fun h => hnz (by rw [h])
    exact hdiff_nat x y z hz0 hv0 s hs hsne
  rcases hcases with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq_le : q ≤ Nat.log 2 a.natAbs :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (hq ▸ Nat.le_mul_of_pos_right _ hb_pos)
    have hna_eq : ((2 : ℤ) ^ e * b - a).natAbs =
        ((2 : ℤ) ^ e * (if b * a ≥ 0 then (1 : ℤ) else -1) * (b.natAbs : ℤ) - (2 : ℤ) ^ q * (b.natAbs : ℤ)).natAbs := by
      have ha_eq : (a.natAbs : ℤ) = (2 : ℤ) ^ q * (b.natAbs : ℤ) := by exact_mod_cast hq
      have hsub_eq : ∀ (x y : ℤ), x = y ∨ x = -y → x.natAbs = y.natAbs := fun x y h => by
        rcases h with rfl | rfl <;> simp [Int.natAbs_neg]
      apply hsub_eq
      rcases hsign b with hb | hb <;> rcases hsign a with ha | ha
      · have hba : b * a ≥ 0 := by rw [hb, ha]; positivity
        left; rw [ite_eq_left hba]; linear_combination (2 : ℤ) ^ e * hb - ha - ha_eq
      · have hba : ¬ (b * a ≥ 0) := by
          rw [hb, ha]
          have : (0 : ℤ) < (b.natAbs : ℤ) := by positivity
          have : (0 : ℤ) < (a.natAbs : ℤ) := by positivity
          nlinarith
        right; rw [ite_eq_right hba]; linear_combination (2 : ℤ) ^ e * hb - ha + ha_eq
      · have hba : ¬ (b * a ≥ 0) := by
          rw [hb, ha]
          have : (0 : ℤ) < (b.natAbs : ℤ) := by positivity
          have : (0 : ℤ) < (a.natAbs : ℤ) := by positivity
          nlinarith
        left; rw [ite_eq_right hba]; linear_combination (2 : ℤ) ^ e * hb - ha - ha_eq
      · have hba : b * a ≥ 0 := by rw [hb, ha]; nlinarith
        right; rw [ite_eq_left hba]; linear_combination (2 : ℤ) ^ e * hb - ha + ha_eq
    have hne_s : (2 : ℤ) ^ e * (if b * a ≥ 0 then (1 : ℤ) else -1) * (b.natAbs : ℤ) ≠
        (2 : ℤ) ^ q * (b.natAbs : ℤ) := by
      intro h; apply hne
      have : ((2 : ℤ) ^ e * b - a).natAbs = 0 := by rw [hna_eq, h, sub_self, Int.natAbs_zero]
      exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp this)
    exact (hsolve e q b.natAbs (by omega) hb_no3 hne_s hna_eq).trans
      (Nat.add_le_add_left (Nat.log_mono_right (by omega)) 1)
  · have hq_le : q ≤ Nat.log 2 b.natAbs :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (hq ▸ Nat.le_mul_of_pos_right _ ha_pos)
    have hna_eq : ((2 : ℤ) ^ e * b - a).natAbs =
        ((2 : ℤ) ^ (e + q) * (if b * a ≥ 0 then (1 : ℤ) else -1) * (a.natAbs : ℤ) - (2 : ℤ) ^ 0 * (a.natAbs : ℤ)).natAbs := by
      have hb_eq : (b.natAbs : ℤ) = (2 : ℤ) ^ q * (a.natAbs : ℤ) := by exact_mod_cast hq
      have hsub_eq : ∀ (x y : ℤ), x = y ∨ x = -y → x.natAbs = y.natAbs := fun x y h => by
        rcases h with rfl | rfl <;> simp [Int.natAbs_neg]
      apply hsub_eq
      rcases hsign b with hb | hb <;> rcases hsign a with ha | ha
      · have hba : b * a ≥ 0 := by rw [hb, ha]; positivity
        left; rw [ite_eq_left hba, pow_add, pow_zero, one_mul]
        linear_combination (2 : ℤ) ^ e * hb - ha + (2 : ℤ) ^ e * hb_eq
      · have hba : ¬ (b * a ≥ 0) := by
          rw [hb, ha]
          have : (0 : ℤ) < (b.natAbs : ℤ) := by positivity
          have : (0 : ℤ) < (a.natAbs : ℤ) := by positivity
          nlinarith
        right; rw [ite_eq_right hba, pow_add, pow_zero, one_mul]
        linear_combination (2 : ℤ) ^ e * hb - ha + (2 : ℤ) ^ e * hb_eq
      · have hba : ¬ (b * a ≥ 0) := by
          rw [hb, ha]
          have : (0 : ℤ) < (b.natAbs : ℤ) := by positivity
          have : (0 : ℤ) < (a.natAbs : ℤ) := by positivity
          nlinarith
        left; rw [ite_eq_right hba, pow_add, pow_zero, one_mul]
        linear_combination (2 : ℤ) ^ e * hb - ha - (2 : ℤ) ^ e * hb_eq
      · have hba : b * a ≥ 0 := by rw [hb, ha]; nlinarith
        right; rw [ite_eq_left hba, pow_add, pow_zero, one_mul]
        linear_combination (2 : ℤ) ^ e * hb - ha - (2 : ℤ) ^ e * hb_eq
    have hne_s : (2 : ℤ) ^ (e + q) * (if b * a ≥ 0 then (1 : ℤ) else -1) * (a.natAbs : ℤ) ≠
        (2 : ℤ) ^ 0 * (a.natAbs : ℤ) := by
      intro h; apply hne
      have : ((2 : ℤ) ^ e * b - a).natAbs = 0 := by rw [hna_eq, h, sub_self, Int.natAbs_zero]
      exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp this)
    exact (hsolve (e + q) 0 a.natAbs (by omega) ha_no3 hne_s hna_eq).trans
      (Nat.add_le_add_left (Nat.log_mono_right (by omega)) 1)


end

end CollatzAnalytic.ThreeAdicLteAndMultDepBase

/- APAF Bioinformatics | ThreeAdicLteAndMultDepBase.lean | Approved | 2026-12-20 -/
