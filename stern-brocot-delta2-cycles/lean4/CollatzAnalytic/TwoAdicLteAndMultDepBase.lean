/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Elementary `2`-Adic LTE & Multiplicatively Dependent Case (`#605` Base A1)

Self-contained elementary `2`-adic lemmas supporting the unconditional effective `2`-adic
two-logarithm theorem for `3^e * b - r` (`b, r` odd, `0` axioms):
1. `padicValNat_two_three_pow_add_one_le`: `v_2(3^n + 1) ≤ 2` for all `n : ℕ`.
2. `padicValNat_two_three_pow_sub_one_le`: `v_2(3^n - 1) ≤ 2 + Nat.log 2 n` for all `n ≥ 1`.
3. `mult_dep_nine_sq_ratio_implies_pow_three`: multiplicative dependence of `(9, r^2 / b^2)`
   forces `r = 3^q * |b|` or `|b| = 3^q * r`.
4. `padicValNat_two_three_pow_mul_sub_of_dep`: elementary logarithmic bound on `v_2(3^e * b - r)`
   in the multiplicatively dependent case.
-/

namespace CollatzAnalytic.TwoAdicLteAndMultDepBase

noncomputable section

open scoped Classical

private lemma pow_padicValNat_dvd_two {n : ℕ} : 2 ^ padicValNat 2 n ∣ n := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd 2 n

private lemma padicValNat_two_le_of_not_pow_dvd {n k : ℕ} (hnd : ¬ (2 ^ (k + 1) ∣ n)) :
    padicValNat 2 n ≤ k := by
  by_contra hgt; push Not at hgt
  exact hnd ((Nat.pow_dvd_pow 2 (by omega : k + 1 ≤ padicValNat 2 n)).trans pow_padicValNat_dvd_two)

private lemma padicValNat_two_eq_zero_of_odd {n : ℕ} (hn_odd : Odd n) :
    padicValNat 2 n = 0 := by
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd (by rcases hn_odd with ⟨k, rfl⟩; omega)

private lemma padicValNat_two_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat 2 (a * b) = padicValNat 2 a + padicValNat 2 b := by
  have hdef : ∀ n : ℕ, n ≠ 0 → padicValNat 2 n = n.factorization 2 := fun n hn => by
    rw [Nat.padicValNat_def, Nat.factorization_def n Nat.prime_two]
  rw [hdef _ (Nat.mul_ne_zero ha hb), hdef a ha, hdef b hb, Nat.factorization_mul ha hb, Finsupp.add_apply]

/-- For every `n : ℕ`, `v_2(3^n + 1) ≤ 2` since `3^n + 1 mod 8 ∈ {2, 4}`. -/
lemma padicValNat_two_three_pow_add_one_le (n : ℕ) :
    padicValNat 2 (3 ^ n + 1) ≤ 2 := by
  have hmod : (3 ^ n) % 8 = 1 ∨ (3 ^ n) % 8 = 3 := by
    induction n with
    | zero => left; decide
    | succ k ih =>
      rcases ih with h | h
      · right; rw [pow_succ]; omega
      · left; rw [pow_succ]; omega
  exact padicValNat_two_le_of_not_pow_dvd (by rcases hmod with h | h <;> omega)

private lemma padicValNat_two_three_pow_sub_one_odd {m : ℕ} (hm_odd : Odd m) :
    padicValNat 2 (3 ^ m - 1) = 1 := by
  have hmod : (3 ^ m) % 4 = 3 := by
    rcases hm_odd with ⟨k, rfl⟩
    have hpow : (3 ^ 2) ^ k % 4 = 1 := by
      rw [Nat.pow_mod, show (3 ^ 2) % 4 = 1 by decide, one_pow]; decide
    have hmul : 3 ^ (2 * k + 1) = (3 ^ 2) ^ k * 3 := by rw [pow_succ, pow_mul]
    rw [hmul, Nat.mul_mod, hpow]
  have hm1 : 1 ≤ m := by rcases hm_odd with ⟨k, rfl⟩; omega
  have h3m : 3 ≤ 3 ^ m := Nat.le_self_pow (by omega) 3
  have hpos : 0 < 3 ^ m - 1 := by omega
  have hge1 : 1 ≤ padicValNat 2 (3 ^ m - 1) := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hpos.ne').mp (by simpa using (by omega : 2 ∣ 3 ^ m - 1))
  have hle1 : padicValNat 2 (3 ^ m - 1) ≤ 1 :=
    padicValNat_two_le_of_not_pow_dvd (by omega : ¬ (2 ^ 2 ∣ 3 ^ m - 1))
  omega

/-- For every `n ≥ 1`, `v_2(3^n - 1) ≤ 2 + Nat.log 2 n`. -/
lemma padicValNat_two_three_pow_sub_one_le {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 2 (3 ^ n - 1) ≤ 2 + Nat.log 2 n := by
  have haux : ∀ k : ℕ, 1 ≤ k →
      padicValNat 2 (3 ^ k - 1) ≤ 2 + padicValNat 2 k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      by_cases hev : 2 ∣ k
      · obtain ⟨k', rfl⟩ := hev
        have hk'_pos : 1 ≤ k' := by omega
        have hpos1 : 1 ≤ 3 ^ k' := Nat.one_le_pow k' 3 (by decide)
        have h3k' : 3 ≤ 3 ^ k' := Nat.le_self_pow (by omega) 3
        have hsub_ne : 3 ^ k' - 1 ≠ 0 := by omega
        have hadd_ne : 3 ^ k' + 1 ≠ 0 := by omega
        have hfac : 3 ^ (2 * k') - 1 = (3 ^ k' - 1) * (3 ^ k' + 1) := by
          have hsq : 3 ^ (2 * k') = (3 ^ k') * (3 ^ k') := by rw [two_mul, pow_add]
          rw [hsq]; zify [hpos1, (show 1 ≤ 3 ^ k' * 3 ^ k' by nlinarith)]; ring
        rw [hfac, padicValNat_two_mul hsub_ne hadd_ne,
          padicValNat_two_mul (by decide : 2 ≠ 0) (by omega : k' ≠ 0),
          show padicValNat 2 2 = 1 by
            rw [Nat.padicValNat_def, ← Nat.factorization_def 2 Nat.prime_two,
              Nat.Prime.factorization_self Nat.prime_two]]
        have h1 := ih k' (by omega) hk'_pos
        have h2 := padicValNat_two_three_pow_add_one_le k'
        by_cases hk'_ev : 2 ∣ k'
        · have hadd1 : padicValNat 2 (3 ^ k' + 1) = 1 := by
            have hmod : (3 ^ k') % 4 = 1 := by
              obtain ⟨m', rfl⟩ := hk'_ev
              rw [pow_mul, Nat.pow_mod, show (3 ^ 2) % 4 = 1 by decide, one_pow]; decide
            have hge : 1 ≤ padicValNat 2 (3 ^ k' + 1) := by
              rw [Nat.padicValNat_def]
              exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 2 ≠ 1) hadd_ne).mp (by simpa using (by omega : 2 ∣ 3 ^ k' + 1))
            have hle := padicValNat_two_le_of_not_pow_dvd (by omega : ¬ (2 ^ 2 ∣ 3 ^ k' + 1))
            omega
          omega
        · have hk'_odd : Odd k' := Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ => hk'_ev ⟨t, by omega⟩
          have h1' := padicValNat_two_three_pow_sub_one_odd hk'_odd
          omega
      · have hk_odd : Odd k := Nat.not_even_iff_odd.mp fun ⟨t, ht⟩ => hev ⟨t, by omega⟩
        rw [padicValNat_two_three_pow_sub_one_odd hk_odd]; omega
  have hlog : padicValNat 2 n ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (Nat.le_of_dvd hn pow_padicValNat_dvd_two)
  exact (haux n hn).trans (by omega)

/-- If `(9, r^2 / b^2)` fails multiplicative injectivity on `ℕ × ℕ`, then `r` and `|b|` differ
only by a power of `3`. -/
lemma mult_dep_nine_sq_ratio_implies_pow_three {b : ℤ} {r : ℕ}
    (hb0 : b ≠ 0) (hr1 : 1 ≤ r)
    (hdep : ¬ Function.Injective
      (fun ab : ℕ × ℕ => (9 : ℚ) ^ ab.1 * (((r : ℚ) ^ 2) / ((b : ℚ) ^ 2)) ^ ab.2)) :
    (∃ q : ℕ, r = 3 ^ q * b.natAbs) ∨ (∃ q : ℕ, b.natAbs = 3 ^ q * r) := by
  have hb_pos : 1 ≤ b.natAbs := Int.natAbs_pos.mpr hb0
  unfold Function.Injective at hdep; push Not at hdep
  obtain ⟨⟨a₁, c₁⟩, ⟨a₂, c₂⟩, heq, hne⟩ := hdep
  have hclear : (9 : ℚ) ^ a₁ * (r : ℚ) ^ (2 * c₁) * (b : ℚ) ^ (2 * c₂) =
      (9 : ℚ) ^ a₂ * (r : ℚ) ^ (2 * c₂) * (b : ℚ) ^ (2 * c₁) := by
    rw [div_pow, div_pow, ← pow_mul, ← pow_mul] at heq
    have h1 : (b : ℚ) ^ (2 * c₁) ≠ 0 := by positivity
    have h2 : (b : ℚ) ^ (2 * c₂) ≠ 0 := by positivity
    field_simp [h1, h2] at heq
    rw [← pow_mul (b : ℚ) 2 c₂, ← pow_mul (r : ℚ) 2 c₂] at heq
    calc (9 : ℚ) ^ a₁ * (r : ℚ) ^ (2 * c₁) * (b : ℚ) ^ (2 * c₂)
        = (9 : ℚ) ^ a₁ * (r : ℚ) ^ (2 * c₁) * (b : ℚ) ^ (2 * c₂) := rfl
      _ = (9 : ℚ) ^ a₂ * (r : ℚ) ^ (2 * c₂) * (b : ℚ) ^ (2 * c₁) := by
          rw [mul_assoc (9 ^ a₁), ← mul_comm ((b : ℚ) ^ (2 * c₂))]; linarith
  have hnat : 3 ^ (2 * a₁) * r ^ (2 * c₁) * b.natAbs ^ (2 * c₂) =
      3 ^ (2 * a₂) * r ^ (2 * c₂) * b.natAbs ^ (2 * c₁) := by
    have hb_sq : (b.natAbs : ℚ) ^ 2 = (b : ℚ) ^ 2 := by
      have hab : (b.natAbs : ℚ) = |(b : ℚ)| := by
        rcases Int.natAbs_eq b with hb | hb
        · have hq : (b : ℚ) = (b.natAbs : ℚ) := congrArg (fun z : ℤ => (z : ℚ)) hb
          rw [hq, abs_of_nonneg (Nat.cast_nonneg _)]
        · have hq : (b : ℚ) = -(b.natAbs : ℚ) := by
            simpa using congrArg (fun z : ℤ => (z : ℚ)) hb
          rw [hq, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      rw [hab, sq_abs]
    have hq : ((3 ^ (2 * a₁) * r ^ (2 * c₁) * b.natAbs ^ (2 * c₂) : ℕ) : ℚ) =
        ((3 ^ (2 * a₂) * r ^ (2 * c₂) * b.natAbs ^ (2 * c₁) : ℕ) : ℚ) := by
      push_cast
      rw [show (3 : ℚ) ^ (2 * a₁) = (9 : ℚ) ^ a₁ by rw [pow_mul]; norm_num,
        show (3 : ℚ) ^ (2 * a₂) = (9 : ℚ) ^ a₂ by rw [pow_mul]; norm_num,
        pow_mul (b.natAbs : ℚ) 2 c₂, pow_mul (b.natAbs : ℚ) 2 c₁, hb_sq,
        ← pow_mul (b : ℚ) 2 c₂, ← pow_mul (b : ℚ) 2 c₁]
      exact hclear
    exact_mod_cast hq
  have hc_ne : c₁ ≠ c₂ := by
    intro hceq; subst hceq
    have hpos : 0 < r ^ (2 * c₁) * b.natAbs ^ (2 * c₁) := by positivity
    have h3 : 3 ^ (2 * a₁) = 3 ^ (2 * a₂) :=
      Nat.eq_of_mul_eq_mul_right hpos (by
        calc 3 ^ (2 * a₁) * (r ^ (2 * c₁) * b.natAbs ^ (2 * c₁))
            = 3 ^ (2 * a₁) * r ^ (2 * c₁) * b.natAbs ^ (2 * c₁) := by ring
          _ = 3 ^ (2 * a₂) * r ^ (2 * c₁) * b.natAbs ^ (2 * c₁) := hnat
          _ = 3 ^ (2 * a₂) * (r ^ (2 * c₁) * b.natAbs ^ (2 * c₁)) := by ring)
    have ha_eq : a₁ = a₂ := by
      have := (Nat.pow_right_injective (by decide : 2 ≤ 3)) h3; omega
    exact hne (Prod.ext ha_eq rfl)
  have hfac_eq_ne3 : ∀ p : ℕ, p.Prime → p ≠ 3 →
      r.factorization p = b.natAbs.factorization p := by
    intro p _hp hp3
    have hf := congrArg (fun n : ℕ => n.factorization p) hnat
    have h30 : (3 : ℕ).factorization p = 0 := by
      rw [Nat.Prime.factorization Nat.prime_three, Finsupp.single_apply,
        ite_eq_right (fun h => absurd h.symm hp3)]
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)] at hf
    simp only [Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      h30, mul_zero, zero_add] at hf
    have hf_z : (2 * (c₁ : ℤ)) * r.factorization p + (2 * (c₂ : ℤ)) * b.natAbs.factorization p =
        (2 * (c₂ : ℤ)) * r.factorization p + (2 * (c₁ : ℤ)) * b.natAbs.factorization p := by
      exact_mod_cast hf
    have hsub : (2 * ((c₁ : ℤ) - c₂)) * ((r.factorization p : ℤ) - b.natAbs.factorization p) = 0 := by
      linarith
    have h0 := (mul_eq_zero.mp hsub).resolve_left (by omega)
    omega
  by_cases hle : b.natAbs.factorization 3 ≤ r.factorization 3
  · left; refine ⟨r.factorization 3 - b.natAbs.factorization 3, ?_⟩
    apply Nat.eq_of_factorization_eq (by omega) (by positivity)
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hp3 : p = 3
      · subst hp3; rw [Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_same, mul_one]; omega
      · rw [Nat.Prime.factorization Nat.prime_three, Finsupp.single_apply,
          ite_eq_right (fun h => absurd h.symm hp3), mul_zero, zero_add]; exact hfac_eq_ne3 p hp hp3
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · right; refine ⟨b.natAbs.factorization 3 - r.factorization 3, ?_⟩
    apply Nat.eq_of_factorization_eq (by omega) (by positivity)
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hp3 : p = 3
      · subst hp3; rw [Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_same, mul_one]; omega
      · rw [Nat.Prime.factorization Nat.prime_three, Finsupp.single_apply,
          ite_eq_right (fun h => absurd h.symm hp3), mul_zero, zero_add]; exact (hfac_eq_ne3 p hp hp3).symm
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Multiplicatively dependent case of `v_2(3^e * b - r)`. -/
lemma padicValNat_two_three_pow_mul_sub_of_dep {e : ℕ} {b : ℤ} {r : ℕ}
    (hb_odd : Odd b) (hr_odd : Odd r) (hne : (3 : ℤ) ^ e * b ≠ (r : ℤ))
    (hcases : (∃ q : ℕ, r = 3 ^ q * b.natAbs) ∨ (∃ q : ℕ, b.natAbs = 3 ^ q * r)) :
    padicValNat 2 ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs ≤
      2 + Nat.log 2 (e + max (Nat.log 2 b.natAbs) (Nat.log 2 r) + 1) := by
  have hb_pos : 1 ≤ b.natAbs := Int.natAbs_pos.mpr (by rcases hb_odd with ⟨k, rfl⟩; omega)
  have hr_pos : 1 ≤ r := by rcases hr_odd with ⟨k, rfl⟩; omega
  have hb_no2 : padicValNat 2 b.natAbs = 0 :=
    padicValNat_two_eq_zero_of_odd (by
    have hb_mod : b.natAbs % 2 = 1 := by
      rcases hb_odd with ⟨k, rfl⟩; omega
    exact ⟨b.natAbs / 2, by omega⟩)
  have hr_no2 : padicValNat 2 r = 0 := padicValNat_two_eq_zero_of_odd hr_odd
  have h3pow_no2 : ∀ y : ℕ, padicValNat 2 (3 ^ y) = 0 := fun y =>
    padicValNat_two_eq_zero_of_odd (Odd.pow (by decide : Odd 3))
  have hpadic0 : padicValNat 2 0 = 0 := by
    rw [Nat.padicValNat_def]; simp
  have hdiff_nat : ∀ x y : ℕ, padicValNat 2 (3 ^ x - 3 ^ y) ≤
      2 + Nat.log 2 (max x y + 1) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; rw [Nat.sub_self, hpadic0]; exact Nat.zero_le _
    · rcases lt_or_gt_of_ne hxy with hlt | hgt
      · have : 3 ^ x - 3 ^ y = 0 := Nat.sub_eq_zero_of_le (Nat.pow_le_pow_right (by decide) hlt.le)
        rw [this, hpadic0]; exact Nat.zero_le _
      · have hfac : 3 ^ x - 3 ^ y = 3 ^ y * (3 ^ (x - y) - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show y + (x - y) = x by omega]
        have h3xy : 3 ≤ 3 ^ (x - y) := Nat.le_self_pow (by omega) 3
        rw [hfac, padicValNat_two_mul (by positivity) (by omega), h3pow_no2 y, zero_add]
        have hlog_le : Nat.log 2 (x - y) ≤ Nat.log 2 (max x y + 1) :=
          Nat.log_mono_right (by omega)
        exact (padicValNat_two_three_pow_sub_one_le (by omega)).trans (by omega)
  have hadd_nat : ∀ x y : ℕ, padicValNat 2 (3 ^ x + 3 ^ y) ≤ 2 := by
    intro x y
    wlog hle : y ≤ x generalizing x y
    · rw [add_comm]; exact this y x (by omega)
    have hfac : 3 ^ x + 3 ^ y = 3 ^ y * (3 ^ (x - y) + 1) := by
      rw [mul_add, mul_one, ← pow_add, show y + (x - y) = x by omega]
    rw [hfac, padicValNat_two_mul (by positivity) (Nat.succ_ne_zero _), h3pow_no2 y, zero_add]
    exact padicValNat_two_three_pow_add_one_le (x - y)
  rcases hcases with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hq_le : q ≤ Nat.log 2 r := by
      have h3q : 2 ^ q ≤ r := by
        rw [hq]; exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) q).trans
          (Nat.le_mul_of_pos_right _ hb_pos)
      exact Nat.le_log_of_pow_le (by decide : 1 < 2) h3q
    rcases Int.natAbs_eq b with hb_p | hb_n
    · have habs : ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs = b.natAbs * (3 ^ max e q - 3 ^ min e q) := by
        have hrew : (3 : ℤ) ^ e * b - (r : ℤ) = (b.natAbs : ℤ) * ((3 : ℤ) ^ e - (3 : ℤ) ^ q) := by
          conv_lhs => rw [hb_p, hq]
          push_cast; ring
        rw [hrew, Int.natAbs_mul, Int.natAbs_natCast]; congr 1
        rcases le_or_gt e q with h | h
        · rw [max_eq_right h, min_eq_left h, ← Int.natAbs_neg, neg_sub,
            show (3 : ℤ) ^ q - 3 ^ e = ((3 ^ q - 3 ^ e : ℕ) : ℤ) by
              rw [Int.ofNat_sub (Nat.pow_le_pow_right (by decide) h)]; push_cast; rfl,
            Int.natAbs_natCast]
        · rw [max_eq_left h.le, min_eq_right h.le,
            show (3 : ℤ) ^ e - 3 ^ q = ((3 ^ e - 3 ^ q : ℕ) : ℤ) by
              rw [Int.ofNat_sub (Nat.pow_le_pow_right (by decide) h.le)]; push_cast; rfl,
            Int.natAbs_natCast]
      have heq_ne : e ≠ q := by
        intro heq; subst heq; apply hne; rw [hb_p, hq]; push_cast; ring
      have hd_ne : 3 ^ max e q - 3 ^ min e q ≠ 0 := by
        have : 3 ^ min e q < 3 ^ max e q := Nat.pow_lt_pow_right (by decide) (by omega); omega
      rw [habs, padicValNat_two_mul (by omega) hd_ne, hb_no2, zero_add]
      have hm : Nat.log 2 (max (max e q) (min e q) + 1) ≤
          Nat.log 2 (e + max (Nat.log 2 b.natAbs) (Nat.log 2 r) + 1) :=
        Nat.log_mono_right (by omega)
      exact (hdiff_nat (max e q) (min e q)).trans (by omega)
    · have habs : ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs = b.natAbs * (3 ^ e + 3 ^ q) := by
        have hrew : (3 : ℤ) ^ e * b - (r : ℤ) = -((b.natAbs : ℤ) * ((3 : ℤ) ^ e + (3 : ℤ) ^ q)) := by
          conv_lhs => rw [hb_n, hq]
          push_cast; ring
        rw [hrew, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]; norm_cast
      rw [habs, padicValNat_two_mul (by omega) (by positivity), hb_no2, zero_add]
      exact (hadd_nat e q).trans (by omega)
  · rcases Int.natAbs_eq b with hb_p | hb_n
    · have habs : ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs = r * (3 ^ (e + q) - 1) := by
        rw [hb_p, hq]; push_cast
        have h1 : (3 : ℤ) ^ e * ((3 : ℤ) ^ q * (r : ℤ)) - (r : ℤ) =
            (r : ℤ) * ((3 : ℤ) ^ (e + q) - 1) := by rw [pow_add]; ring
        rw [h1, Int.natAbs_mul, Int.natAbs_natCast]; congr 1
        have hge : 1 ≤ 3 ^ (e + q) := Nat.one_le_pow _ 3 (by decide)
        rw [show (3 : ℤ) ^ (e + q) - 1 = ((3 ^ (e + q) - 1 : ℕ) : ℤ) by
          rw [Int.ofNat_sub hge]; push_cast; rfl, Int.natAbs_natCast]
      have heq_pos : 1 ≤ e + q := by
        by_contra h0; have : e = 0 ∧ q = 0 := by omega
        apply hne; rw [hb_p, hq, this.1, this.2]; push_cast; ring
      have hd_ne : 3 ^ (e + q) - 1 ≠ 0 := by
        have : 3 ≤ 3 ^ (e + q) := Nat.le_self_pow (by omega) 3; omega
      have hq_le : q ≤ Nat.log 2 b.natAbs := by
        have h3q : 2 ^ q ≤ b.natAbs := by
          rw [hq]; exact (Nat.pow_le_pow_left (by decide : 2 ≤ 3) q).trans
            (Nat.le_mul_of_pos_right _ hr_pos)
        exact Nat.le_log_of_pow_le (by decide : 1 < 2) h3q
      rw [habs, padicValNat_two_mul (by omega) hd_ne, hr_no2, zero_add]
      have hm := Nat.log_mono_right (b := 2) (by omega : e + q ≤ e + max (Nat.log 2 b.natAbs) (Nat.log 2 r) + 1)
      exact (padicValNat_two_three_pow_sub_one_le heq_pos).trans (by omega)
    · have habs : ((3 : ℤ) ^ e * b - (r : ℤ)).natAbs = r * (3 ^ (e + q) + 1) := by
        rw [hb_n, hq]; push_cast
        have h1 : (3 : ℤ) ^ e * -((3 : ℤ) ^ q * (r : ℤ)) - (r : ℤ) =
            -((r : ℤ) * ((3 : ℤ) ^ (e + q) + 1)) := by rw [pow_add]; ring
        rw [h1, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast]; norm_cast
      rw [habs, padicValNat_two_mul (by omega) (by positivity), hr_no2, zero_add]
      exact (padicValNat_two_three_pow_add_one_le (e + q)).trans (by omega)

lemma pow_two_padicValNat_dvd (n : ℕ) : 2 ^ padicValNat 2 n ∣ n := by
  rw [Nat.padicValNat_def]
  exact pow_multiplicity_dvd 2 n

lemma padicValNat_two_odd_eq_zero {n : ℕ} (hn : Odd n) : padicValNat 2 n = 0 := by
  by_contra hne
  have h1 : 1 ≤ padicValNat 2 n := Nat.pos_of_ne_zero hne
  have hdvd : 2 ∣ n :=
    (by simpa using Nat.pow_dvd_pow 2 h1 : 2 ∣ 2 ^ padicValNat 2 n).trans (pow_two_padicValNat_dvd n)
  rcases hn with ⟨k, rfl⟩; omega

end

end CollatzAnalytic.TwoAdicLteAndMultDepBase

/- APAF Bioinformatics | TwoAdicLteAndMultDepBase.lean | Approved | 2026-12-20 -/
