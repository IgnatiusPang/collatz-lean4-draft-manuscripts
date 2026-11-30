/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SparseBase23DigitGap
import CollatzLean.Base3KummerBorrow
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Phase 67 Wall 5: Senge–Straus for digit sums `(2, 2)` in bases `(2, 3)` (`SengeStrausTwoTwo`)

Integers with at most two binary digits `1` and base-3 digit sum at most two:
`n ∈ {2 ^ a, 2 ^ a + 2 ^ b (b < a)} ∩ {3 ^ c, 2 * 3 ^ c, 3 ^ c + 3 ^ e (e < c)}`.

* Valuation lemmas: `not_eight_dvd_three_pow_add_one`, `two_pow_dvd_three_pow_add_one`
  (`2 ^ b ∣ 3 ^ m + 1 → b ≤ 2`), `three_pow_succ_dvd_two_pow_add_one_iff` (lifting the exponent:
  for odd `k`, `3 ^ (j + 1) ∣ 2 ^ k + 1 ↔ 3 ^ j ∣ k`), `three_pow_le_of_dvd_two_pow_add_one`
  (`3 ^ j ∣ 2 ^ k + 1 → 3 ^ j ≤ 3 * k`).
* `two_two_main_bound`: every solution of `2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e` with `b < a`, `e < c`
  has `1 ≤ b ≤ 2`, `3 ^ e ≤ 3 * (a - b)` and `a ≤ 320764` (from the `κ = 14` digit-gap bound).
* Complete solution lists where a modular argument closes: `two_two_e_zero` (`e = 0`: only
  `8 + 2 = 9 + 1`), `two_two_adjacent` (`c = e + 1`: only `8 + 4 = 9 + 3`, `32 + 4 = 27 + 9`),
  and all five degenerate shapes (`pow_two_eq_pow_three`, `pow_two_eq_two_mul_pow_three`,
  `pow_two_eq_two_trits`, `two_bits_eq_pow_three`, `two_bits_eq_two_mul_pow_three`).
* Headline: `senge_straus_two_two_structure`, `senge_straus_two_two_le`,
  `senge_straus_two_two_bounded`, `senge_straus_two_two_finite`, and the digit-function forms
  `senge_straus_popcount_base3Sum_le`, `senge_straus_popcount_base3Sum_finite` through the
  bridges `isBinarySparseTwo_of_popcount_le_two`, `isTernarySparseTwo_of_base3Sum_le_two`.
* `(2, 4)` foil: `foil_24_single_digit_unbounded`.

With the `11801 ^ 22890` constant alone, the main shape with `e ≥ 1` and `c ≥ e + 2` is bounded
(`a ≤ 320764`), not classified.  Phase 69A closes it with the tight constant `15 * 10 ^ 55`:

* `two_two_main_bound_tight`: `a ≤ 326` (both bounds are instances of
  `two_two_main_bound_of_gap`).
* `residualCheck_207` (pure-kernel reflected check over `c < 207`, `e < 7`, `b < 3`) and
  `two_two_residual_empty`: the shape `e ≥ 1`, `c ≥ e + 2` has no solution.
* `two_two_main_classification`: the main shape has exactly the three solutions
  `8 + 2 = 9 + 1`, `8 + 4 = 9 + 3`, `32 + 4 = 27 + 9`.
* **Complete classification:** `senge_straus_two_two_iff`
  (`IsBinarySparseTwo n ∧ IsTernarySparseTwo n ↔ n ∈ [1, 2, 3, 4, 6, 9, 10, 12, 18, 36]`) and
  `senge_straus_popcount_base3Sum_iff`
  (`popcount n ≤ 2 ∧ base3Sum n ≤ 2 ↔ n ∈ [0, 1, 2, 3, 4, 6, 9, 10, 12, 18, 36]`).
-/

namespace CollatzAnalytic.SengeStrausTwoTwo

open CollatzAnalytic.EffectivePillai23
open CollatzAnalytic.SparseBase23DigitGap

/-! ## 1. Valuation lemmas -/

/-- `3 ^ m` is `1` or `3` modulo `8`. -/
theorem three_pow_mod_eight (m : ℕ) : 3 ^ m % 8 = 1 ∨ 3 ^ m % 8 = 3 := by
  induction m with
  | zero => left; norm_num
  | succ m ih =>
    rw [pow_succ]
    omega

/-- `v₂ (3 ^ m + 1) ≤ 2`, divisibility form. -/
theorem not_eight_dvd_three_pow_add_one (m : ℕ) : ¬ 8 ∣ 3 ^ m + 1 := by
  have := three_pow_mod_eight m
  omega

/-- `2 ^ b ∣ 3 ^ m + 1` forces `b ≤ 2`. -/
theorem two_pow_dvd_three_pow_add_one {b m : ℕ} (h : 2 ^ b ∣ 3 ^ m + 1) : b ≤ 2 := by
  by_contra hb
  push Not at hb
  have h8 : (8 : ℕ) ∣ 2 ^ b := by
    have : (2 : ℕ) ^ 3 ∣ 2 ^ b := pow_dvd_pow 2 hb
    simpa using this
  exact not_eight_dvd_three_pow_add_one m (h8.trans h)

/-- `2 ^ k` is `1` or `2` modulo `3`. -/
theorem two_pow_mod_three (k : ℕ) : 2 ^ k % 3 = 1 ∨ 2 ^ k % 3 = 2 := by
  induction k with
  | zero => left; norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

/-- `2 ^ (2 t) ≡ 1 (mod 3)`. -/
theorem two_pow_even_mod_three (t : ℕ) : 2 ^ (2 * t) % 3 = 1 := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    have e : 2 ^ (2 * (t + 1)) = 2 ^ (2 * t) * 4 := by
      rw [mul_add, pow_add]
      norm_num
    rw [e]
    omega

/-- `3 ∣ 2 ^ k + 1` forces `k` odd. -/
theorem odd_of_three_dvd_two_pow_add_one {k : ℕ} (h : 3 ∣ 2 ^ k + 1) : Odd k := by
  rw [← Nat.not_even_iff_odd]
  rintro ⟨t, rfl⟩
  have := two_pow_even_mod_three t
  rw [← two_mul] at h
  omega

/-- Lifting the exponent at `3`: `v₃ (2 ^ k + 1) = v₃ 3 + v₃ k` for odd `k`. -/
theorem multiplicity_three_two_pow_add_one {k : ℕ} (hk : Odd k) :
    multiplicity 3 (2 ^ k + 1) = multiplicity 3 3 + multiplicity 3 k := by
  have h := Nat.multiplicity_pow_add_pow (p := 3) (x := 2) (y := 1) (by decide) (by norm_num)
    (by norm_num) hk
  rwa [one_pow] at h

private lemma multiplicity_three_three : multiplicity 3 3 = 1 := by
  have h1 : 1 ≤ multiplicity 3 3 :=
    (multiplicity_dvd_iff_le (p := 3) (a := 3) (n := 1) (by norm_num)).1 (by norm_num)
  have h2 : ¬ 2 ≤ multiplicity 3 3 := fun h =>
    absurd ((multiplicity_dvd_iff_le (p := 3) (a := 3) (n := 2) (by norm_num)).2 h) (by norm_num)
  omega

/-- **Lifting the exponent, divisibility form.** For odd `k`,
    `3 ^ (j + 1) ∣ 2 ^ k + 1 ↔ 3 ^ j ∣ k`. -/
theorem three_pow_succ_dvd_two_pow_add_one_iff {j k : ℕ} (hk : Odd k) :
    3 ^ (j + 1) ∣ 2 ^ k + 1 ↔ 3 ^ j ∣ k := by
  have hk0 : k ≠ 0 := (Odd.pos hk).ne'
  rw [multiplicity_dvd_iff_le (p := 3) (Nat.succ_ne_zero _), multiplicity_dvd_iff_le (p := 3) hk0,
    multiplicity_three_two_pow_add_one hk, multiplicity_three_three]
  omega

/-- `3 ^ (j + 1) ∣ 2 ^ k + 1` forces `3 ^ j ∣ k` (oddness of `k` is automatic). -/
theorem three_pow_dvd_of_dvd_two_pow_add_one {j k : ℕ} (h : 3 ^ (j + 1) ∣ 2 ^ k + 1) :
    3 ^ j ∣ k := by
  have h3 : 3 ∣ 2 ^ k + 1 := (dvd_pow_self 3 (Nat.succ_ne_zero j)).trans h
  exact (three_pow_succ_dvd_two_pow_add_one_iff (odd_of_three_dvd_two_pow_add_one h3)).1 h

/-- **Size form of the `3`-adic valuation bound:** `3 ^ j ∣ 2 ^ k + 1` with `k ≥ 1` gives
    `3 ^ j ≤ 3 * k`. -/
theorem three_pow_le_of_dvd_two_pow_add_one {j k : ℕ} (hk : 1 ≤ k) (h : 3 ^ j ∣ 2 ^ k + 1) :
    3 ^ j ≤ 3 * k := by
  rcases j with _ | j
  · rw [pow_zero]
    omega
  · have hle := Nat.le_of_dvd hk (three_pow_dvd_of_dvd_two_pow_add_one h)
    rw [pow_succ]
    omega

/-! ## 2. Classical two-term inputs in `ℕ` form -/

/-- `2 ^ x = 3 ^ y + 1` has exactly the solutions `(1, 0)` and `(2, 1)`. -/
theorem two_pow_eq_three_pow_add_one {x y : ℕ} (h : 2 ^ x = 3 ^ y + 1) :
    (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) := by
  have habs : |(2 : ℤ) ^ x - 3 ^ y| = 1 := by
    have : (2 : ℤ) ^ x = 3 ^ y + 1 := by exact_mod_cast h
    rw [this]
    norm_num
  rcases (pillai_one_classification x y).1 habs with h1 | h1 | h1 | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · obtain ⟨rfl, rfl⟩ := h1
    norm_num at h
  · obtain ⟨rfl, rfl⟩ := h1
    norm_num at h

/-- `3 ^ y = 2 ^ x + 1` has exactly the solutions `(1, 1)` and `(3, 2)`. -/
theorem three_pow_eq_two_pow_add_one {x y : ℕ} (h : 3 ^ y = 2 ^ x + 1) :
    (x = 1 ∧ y = 1) ∨ (x = 3 ∧ y = 2) := by
  have habs : |(2 : ℤ) ^ x - 3 ^ y| = 1 := by
    have : (3 : ℤ) ^ y = 2 ^ x + 1 := by exact_mod_cast h
    rw [this]
    norm_num
  rcases (pillai_one_classification x y).1 habs with h1 | h1 | h1 | h1
  · obtain ⟨rfl, rfl⟩ := h1
    norm_num at h
  · obtain ⟨rfl, rfl⟩ := h1
    norm_num at h
  · exact Or.inl h1
  · exact Or.inr h1

private lemma three_pow_odd (c : ℕ) : 3 ^ c % 2 = 1 :=
  Nat.odd_iff.1 (Odd.pow (by decide))

private lemma two_pow_succ_even (a : ℕ) : 2 ^ (a + 1) % 2 = 0 := by
  rw [pow_succ]
  omega

/-! ## 3. The main shape `2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e` -/

/-- Cross divisibility: the low binary digit divides `3 ^ (c - e) + 1` and the low ternary digit
    divides `2 ^ (a - b) + 1`. -/
theorem two_two_cross_dvd {a b c e : ℕ} (hab : b < a) (hec : e < c)
    (h : 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e) :
    2 ^ b ∣ 3 ^ (c - e) + 1 ∧ 3 ^ e ∣ 2 ^ (a - b) + 1 := by
  have ha : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by
    rw [← pow_add]
    congr 1
    omega
  have hc : 3 ^ c = 3 ^ e * 3 ^ (c - e) := by
    rw [← pow_add]
    congr 1
    omega
  have h' : 2 ^ b * (2 ^ (a - b) + 1) = 3 ^ e * (3 ^ (c - e) + 1) := by
    rw [mul_add, mul_add, mul_one, mul_one, ← ha, ← hc]
    exact h
  have hcop : Nat.Coprime (2 ^ b) (3 ^ e) := Nat.Coprime.pow _ _ (by norm_num)
  exact ⟨hcop.dvd_of_dvd_mul_left (Dvd.intro _ h'),
    hcop.symm.dvd_of_dvd_mul_left (Dvd.intro _ h'.symm)⟩

private lemma lin_lt_two_pow : ∀ L : ℕ, 20 ≤ L → 15 * L + 320475 + 4 < 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- Generic form of the main-shape bound: a digit-gap bound with additive constant `G`, together
    with `15 * L + G + 4 < 2 ^ L` from `L0` on, gives `a ≤ 15 * (L0 - 1) + G + 4`. -/
theorem two_two_main_bound_of_gap {G L0 a b c e : ℕ} (hab : b < a) (hec : e < c)
    (h : 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e)
    (hg : a - b ≤ Nat.log 2 (max (3 ^ e) 1) + 14 * Nat.log 2 a + G)
    (hlin : ∀ L : ℕ, L0 ≤ L → 15 * L + G + 4 < 2 ^ L) (hL0 : 1 ≤ L0) :
    1 ≤ b ∧ b ≤ 2 ∧ 3 ^ e ≤ 3 * (a - b) ∧ a ≤ 15 * (L0 - 1) + G + 4 := by
  obtain ⟨hd2, hd3⟩ := two_two_cross_dvd hab hec h
  have hb2 : b ≤ 2 := two_pow_dvd_three_pow_add_one hd2
  have hb1 : 1 ≤ b := by
    by_contra hb
    have hb0 : b = 0 := by omega
    subst hb0
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hab)
    have h1 := two_pow_succ_even a'
    have h2 := three_pow_odd c
    have h3 := three_pow_odd e
    rw [pow_zero] at h
    omega
  have h3e : 3 ^ e ≤ 3 * (a - b) := three_pow_le_of_dvd_two_pow_add_one (by omega) hd3
  refine ⟨hb1, hb2, h3e, ?_⟩
  have ha0 : a ≠ 0 := by omega
  have hpow : 2 ^ Nat.log 2 a ≤ a := Nat.pow_log_le_self 2 ha0
  have hlt : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have hmax : max (3 ^ e) 1 ≤ 3 * a := by
    rw [max_eq_left (Nat.one_le_pow _ _ (by norm_num))]
    omega
  have hlog : Nat.log 2 (max (3 ^ e) 1) ≤ Nat.log 2 a + 2 := by
    have h3a : 3 * a < 2 ^ (Nat.log 2 a + 3) := by
      have e3 : 2 ^ (Nat.log 2 a + 3) = 4 * 2 ^ (Nat.log 2 a + 1) := by
        rw [show Nat.log 2 a + 3 = Nat.log 2 a + 1 + 2 by omega, pow_add]
        ring
      omega
    have := Nat.log_lt_of_lt_pow (by omega : 3 * a ≠ 0) h3a
    have := Nat.log_mono_right (b := 2) hmax
    omega
  generalize Nat.log 2 (max (3 ^ e) 1) = M at hg hlog
  generalize Nat.log 2 a = L at hg hlog hpow
  have hL : L < L0 := by
    by_contra hL
    push Not at hL
    have := hlin L hL
    omega
  omega

/-- **Effective bound for the main shape.** Every solution of
    `2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e` with `b < a`, `e < c` has `1 ≤ b ≤ 2`,
    `3 ^ e ≤ 3 * (a - b)` and `a ≤ 320764`. -/
theorem two_two_main_bound {a b c e : ℕ} (hab : b < a) (hec : e < c)
    (h : 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e) :
    1 ≤ b ∧ b ≤ 2 ∧ 3 ^ e ≤ 3 * (a - b) ∧ a ≤ 320764 :=
  two_two_main_bound_of_gap (G := 320475) (L0 := 20) hab hec h
    (sparse_two_term_gap_le a b c (3 ^ e) h) lin_lt_two_pow (by norm_num)

private lemma lin_lt_two_pow_tight : ∀ L : ℕ, 9 ≤ L → 15 * L + 202 + 4 < 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- **Effective bound for the main shape, tight constant (Phase 69A).** Every solution of
    `2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e` with `b < a`, `e < c` has `1 ≤ b ≤ 2`,
    `3 ^ e ≤ 3 * (a - b)` and `a ≤ 326`. -/
theorem two_two_main_bound_tight {a b c e : ℕ} (hab : b < a) (hec : e < c)
    (h : 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e) :
    1 ≤ b ∧ b ≤ 2 ∧ 3 ^ e ≤ 3 * (a - b) ∧ a ≤ 326 :=
  two_two_main_bound_of_gap (G := 202) (L0 := 9) hab hec h
    (sparse_two_term_gap_le_tight a b c (3 ^ e) h) lin_lt_two_pow_tight (by norm_num)

/-- **Complete list for `e = 0`:** `2 ^ a + 2 ^ b = 3 ^ c + 1` with `b < a`, `0 < c` holds only
    for `8 + 2 = 9 + 1`. -/
theorem two_two_e_zero {a b c : ℕ} (hab : b < a) (hc : 0 < c) (h : 2 ^ a + 2 ^ b = 3 ^ c + 1) :
    a = 3 ∧ b = 1 ∧ c = 2 := by
  have h' : 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ 0 := by rw [pow_zero]; exact h
  obtain ⟨hb1, hb2, -, -⟩ := two_two_main_bound hab hc h'
  have hb : b = 1 ∨ b = 2 := by omega
  rcases hb with rfl | rfl
  · have h3 : 3 ^ c = 2 ^ a + 1 := by omega
    rcases three_pow_eq_two_pow_add_one h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · exact ⟨rfl, rfl, rfl⟩
  · exfalso
    obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hc)
    have h2 := two_pow_mod_three a
    rw [pow_succ] at h
    omega

/-- **Complete list for adjacent ternary digits `c = e + 1`:** only `8 + 4 = 9 + 3` and
    `32 + 4 = 27 + 9`. -/
theorem two_two_adjacent {a b e : ℕ} (hab : b < a) (h : 2 ^ a + 2 ^ b = 3 ^ (e + 1) + 3 ^ e) :
    (a = 3 ∧ b = 2 ∧ e = 1) ∨ (a = 5 ∧ b = 2 ∧ e = 2) := by
  obtain ⟨hb1, hb2, -, -⟩ := two_two_main_bound hab (Nat.lt_succ_self e) h
  rw [pow_succ] at h
  have hb : b = 1 ∨ b = 2 := by omega
  rcases hb with rfl | rfl
  · exfalso
    obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
    rw [pow_add] at h
    omega
  · obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
    rw [pow_add] at h
    have h3 : 3 ^ e = 2 ^ k + 1 := by omega
    rcases three_pow_eq_two_pow_add_one h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩

/-! ### The residual shape `e ≥ 1`, `c ≥ e + 2` (Phase 69A, kernel-decided) -/

/-- Total `Bool` verifier for the residual shape: for all `c < C`, `1 ≤ e < 7`, `1 ≤ b < 3` with
    `e + 2 ≤ c`, the number `3 ^ c + 3 ^ e - 2 ^ b` is not a power of two (tested against
    `2 ^ Nat.log2 _`, a kernel-accelerated primitive). -/
def residualCheck (C : ℕ) : Bool :=
  (List.range C).all fun c => (List.range 7).all fun e => (List.range 3).all fun b =>
    !(decide (1 ≤ e) && decide (e + 2 ≤ c) && decide (1 ≤ b)) ||
      (2 ^ Nat.log2 (3 ^ c + 3 ^ e - 2 ^ b) != 3 ^ c + 3 ^ e - 2 ^ b)

/-- Symbolic soundness of `residualCheck`. -/
theorem residualCheck_sound {C a b c e : ℕ} (hC : residualCheck C = true) (hc : c < C)
    (he7 : e < 7) (hb3 : b < 3) (he : 1 ≤ e) (hce : e + 2 ≤ c) (hb : 1 ≤ b) :
    2 ^ a ≠ 3 ^ c + 3 ^ e - 2 ^ b := by
  unfold residualCheck at hC
  rw [List.all_eq_true] at hC
  have h1 := hC c (List.mem_range.2 hc)
  rw [List.all_eq_true] at h1
  have h2 := h1 e (List.mem_range.2 he7)
  rw [List.all_eq_true] at h2
  have h3 := h2 b (List.mem_range.2 hb3)
  simp only [he, hce, hb, decide_true, Bool.and_self, Bool.not_true, Bool.false_or, bne_iff_ne,
    ne_eq] at h3
  intro ha
  rw [← ha, Nat.log2_two_pow] at h3
  exact h3 rfl

/-- Pure-kernel certificate: `c < 207` covers every `3 ^ c < 2 ^ 327`. -/
theorem residualCheck_207 : residualCheck 207 = true := by decide +kernel

set_option exponentiation.threshold 400 in
private lemma two_pow_326_double_lt : 2 ^ 326 + 2 ^ 326 < 3 ^ 207 := by norm_num

set_option exponentiation.threshold 400 in
/-- **The residual shape is empty.** `2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e` has no solution with
    `b < a`, `1 ≤ e` and `e + 2 ≤ c`. -/
theorem two_two_residual_empty {a b c e : ℕ} (hab : b < a) (he : 1 ≤ e) (hce : e + 2 ≤ c) :
    2 ^ a + 2 ^ b ≠ 3 ^ c + 3 ^ e := by
  intro h
  obtain ⟨hb1, hb2, h3e, ha⟩ := two_two_main_bound_tight hab (by omega) h
  have he7 : e < 7 := by
    by_contra hc
    push Not at hc
    have : 3 ^ 7 ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) hc
    omega
  have hc207 : c < 207 := by
    by_contra hc
    push Not at hc
    have h1 : 3 ^ 207 ≤ 3 ^ c := Nat.pow_le_pow_right (by norm_num) hc
    have h2 : 2 ^ a ≤ 2 ^ 326 := Nat.pow_le_pow_right Nat.zero_lt_two ha
    have h3 : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hab.le
    have h5 : 3 ^ c < 2 ^ a + 2 ^ b := by
      rw [h]
      exact Nat.lt_add_of_pos_right (by positivity)
    have h6 : (3 : ℕ) ^ 207 < 3 ^ 207 :=
      calc 3 ^ 207 ≤ 3 ^ c := h1
        _ < 2 ^ a + 2 ^ b := h5
        _ ≤ 2 ^ 326 + 2 ^ 326 := Nat.add_le_add h2 (h3.trans h2)
        _ < 3 ^ 207 := two_pow_326_double_lt
    exact lt_irrefl _ h6
  exact residualCheck_sound (a := a) residualCheck_207 hc207 he7 (by omega) he hce hb1
    (Nat.eq_sub_of_add_eq h)

/-- **Complete list for the main shape.** `2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e` with `b < a`, `e < c`
    holds only for `8 + 2 = 9 + 1`, `8 + 4 = 9 + 3` and `32 + 4 = 27 + 9`. -/
theorem two_two_main_classification {a b c e : ℕ} (hab : b < a) (hec : e < c)
    (h : 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e) :
    (a = 3 ∧ b = 1 ∧ c = 2 ∧ e = 0) ∨ (a = 3 ∧ b = 2 ∧ c = 2 ∧ e = 1) ∨
      (a = 5 ∧ b = 2 ∧ c = 3 ∧ e = 2) := by
  rcases Nat.eq_zero_or_pos e with rfl | he
  · rw [pow_zero] at h
    obtain ⟨rfl, rfl, rfl⟩ := two_two_e_zero hab hec h
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hec) with hce | hce
    · subst hce
      rcases two_two_adjacent hab h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    · exact absurd h (two_two_residual_empty hab he hce)

/-! ## 4. Degenerate shapes: complete solution lists -/

/-- `2 ^ a = 3 ^ c` only for `1 = 1`. -/
theorem pow_two_eq_pow_three {a c : ℕ} (h : 2 ^ a = 3 ^ c) : a = 0 ∧ c = 0 := by
  have ha := two_pow_eq_three_pow h
  subst ha
  refine ⟨rfl, ?_⟩
  by_contra hc
  have : 3 ^ 1 ≤ 3 ^ c := Nat.pow_le_pow_right (by norm_num) (Nat.pos_iff_ne_zero.2 hc)
  omega

/-- `2 ^ a = 2 * 3 ^ c` only for `2 = 2 * 1`. -/
theorem pow_two_eq_two_mul_pow_three {a c : ℕ} (h : 2 ^ a = 2 * 3 ^ c) : a = 1 ∧ c = 0 := by
  rcases a with _ | a
  · omega
  · rw [pow_succ] at h
    obtain ⟨rfl, rfl⟩ := pow_two_eq_pow_three (a := a) (c := c) (by omega)
    exact ⟨rfl, rfl⟩

/-- `2 ^ a = 3 ^ c + 3 ^ e` with `e < c` only for `4 = 3 + 1`. -/
theorem pow_two_eq_two_trits {a c e : ℕ} (hec : e < c) (h : 2 ^ a = 3 ^ c + 3 ^ e) :
    a = 2 ∧ c = 1 ∧ e = 0 := by
  rcases e with _ | e
  · rw [pow_zero] at h
    rcases two_pow_eq_three_pow_add_one h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · omega
    · exact ⟨rfl, rfl, rfl⟩
  · exfalso
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have h2 := two_pow_mod_three a
    rw [pow_succ, pow_succ] at h
    omega

/-- `2 ^ a + 2 ^ b = 3 ^ c` with `b < a` only for `2 + 1 = 3` and `8 + 1 = 9`. -/
theorem two_bits_eq_pow_three {a b c : ℕ} (hab : b < a) (h : 2 ^ a + 2 ^ b = 3 ^ c) :
    b = 0 ∧ ((a = 1 ∧ c = 1) ∨ (a = 3 ∧ c = 2)) := by
  rcases b with _ | b
  · rw [pow_zero] at h
    exact ⟨rfl, three_pow_eq_two_pow_add_one h.symm⟩
  · exfalso
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have h1 := two_pow_succ_even a'
    have h2 := two_pow_succ_even b
    have h3 := three_pow_odd c
    omega

/-- `2 ^ a + 2 ^ b = 2 * 3 ^ c` with `b < a` only for `4 + 2 = 6` and `16 + 2 = 18`. -/
theorem two_bits_eq_two_mul_pow_three {a b c : ℕ} (hab : b < a)
    (h : 2 ^ a + 2 ^ b = 2 * 3 ^ c) :
    b = 1 ∧ ((a = 2 ∧ c = 1) ∨ (a = 4 ∧ c = 2)) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  rcases b with _ | b
  · exfalso
    have h1 := two_pow_succ_even a'
    rw [pow_zero] at h
    omega
  · rw [pow_succ, pow_succ] at h
    obtain ⟨rfl, hr⟩ := two_bits_eq_pow_three (a := a') (b := b) (c := c) (by omega) (by omega)
    refine ⟨rfl, ?_⟩
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-! ## 5. Headline: finiteness of the `(2, 2)` Senge–Straus set -/

/-- At most two binary digits `1` (and `n ≠ 0`), in exponent form. -/
def IsBinarySparseTwo (n : ℕ) : Prop :=
  (∃ a, n = 2 ^ a) ∨ ∃ a b, b < a ∧ n = 2 ^ a + 2 ^ b

/-- Base-3 digit sum at most two (and `n ≠ 0`), in exponent form. -/
def IsTernarySparseTwo (n : ℕ) : Prop :=
  (∃ c, n = 3 ^ c) ∨ (∃ c, n = 2 * 3 ^ c) ∨ ∃ c e, e < c ∧ n = 3 ^ c + 3 ^ e

/-- **Structure theorem.** A number that is sparse in both bases is one of
    `1, 2, 3, 4, 6, 9, 10, 12, 18, 36`, or a main-shape solution with `e ≥ 1`, `c ≥ e + 2`,
    `1 ≤ b ≤ 2` and `a ≤ 320764`. -/
theorem senge_straus_two_two_structure {n : ℕ} (h2 : IsBinarySparseTwo n)
    (h3 : IsTernarySparseTwo n) :
    n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 9 ∨ n = 10 ∨ n = 12 ∨ n = 18 ∨ n = 36 ∨
      ∃ a b c e, b < a ∧ 1 ≤ e ∧ e + 2 ≤ c ∧ n = 2 ^ a + 2 ^ b ∧ n = 3 ^ c + 3 ^ e ∧
        1 ≤ b ∧ b ≤ 2 ∧ 3 ^ e ≤ 3 * (a - b) ∧ a ≤ 320764 := by
  rcases h2 with ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩
  · rcases h3 with ⟨c, h⟩ | ⟨c, h⟩ | ⟨c, e, hec, h⟩
    · obtain ⟨rfl, rfl⟩ := pow_two_eq_pow_three h
      norm_num
    · obtain ⟨rfl, rfl⟩ := pow_two_eq_two_mul_pow_three h
      norm_num
    · obtain ⟨rfl, rfl, rfl⟩ := pow_two_eq_two_trits hec h
      norm_num
  · rcases h3 with ⟨c, h⟩ | ⟨c, h⟩ | ⟨c, e, hec, h⟩
    · obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := two_bits_eq_pow_three hab h <;> norm_num
    · obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := two_bits_eq_two_mul_pow_three hab h <;> norm_num
    · rcases Nat.eq_zero_or_pos e with rfl | he
      · rw [pow_zero] at h
        obtain ⟨rfl, rfl, rfl⟩ := two_two_e_zero hab hec h
        norm_num
      · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hec) with hce | hce
        · subst hce
          rcases two_two_adjacent hab h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
        · obtain ⟨hb1, hb2, h3e, ha⟩ := two_two_main_bound hab hec h
          refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr ⟨a, b, c, e, hab, he, hce, rfl, h, hb1, hb2, h3e, ha⟩)))))))))

private lemma two_bits_le {a b C : ℕ} (hab : b < a) (ha : a < C) :
    2 ^ a + 2 ^ b ≤ 2 ^ C := by
  have h1 : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hab.le
  have h2 : 2 ^ (a + 1) ≤ 2 ^ C := Nat.pow_le_pow_right (by norm_num) ha
  rw [pow_succ] at h2
  omega

private lemma small_le_two_pow {m B : ℕ} (hm : m ≤ 64) (hB : 6 ≤ B) : m ≤ 2 ^ B :=
  le_trans hm (le_trans (by norm_num : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by norm_num) hB))

/-- **Explicit bound.** Every `n` sparse in both bases satisfies `n ≤ 2 ^ 320765`. -/
theorem senge_straus_two_two_le {n : ℕ} (h2 : IsBinarySparseTwo n) (h3 : IsTernarySparseTwo n) :
    n ≤ 2 ^ 320765 := by
  rcases senge_straus_two_two_structure h2 h3 with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    ⟨a, b, c, e, hab, -, -, rfl, -, -, -, -, ha⟩
  all_goals first
    | (refine small_le_two_pow ?_ (by norm_num); norm_num; done)
    | exact two_bits_le hab (by omega)

/-- **Headline finiteness (bounded form).** -/
theorem senge_straus_two_two_bounded :
    ∃ N : ℕ, ∀ n : ℕ, IsBinarySparseTwo n → IsTernarySparseTwo n → n ≤ N :=
  ⟨2 ^ 320765, fun _ h2 h3 => senge_straus_two_two_le h2 h3⟩

/-- **Headline finiteness (set form).** -/
theorem senge_straus_two_two_finite :
    {n : ℕ | IsBinarySparseTwo n ∧ IsTernarySparseTwo n}.Finite :=
  (Set.finite_Iic (2 ^ 320765)).subset fun _ hn => senge_straus_two_two_le hn.1 hn.2

/-- The ten positive integers that are sparse in both bases. -/
def sengeStrausList : List ℕ := [1, 2, 3, 4, 6, 9, 10, 12, 18, 36]

/-- **Complete classification (Phase 69A).** A number sparse in both bases is one of
    `1, 2, 3, 4, 6, 9, 10, 12, 18, 36`. -/
theorem senge_straus_two_two_classification {n : ℕ} (h2 : IsBinarySparseTwo n)
    (h3 : IsTernarySparseTwo n) : n ∈ sengeStrausList := by
  rcases senge_straus_two_two_structure h2 h3 with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    ⟨a, b, c, e, hab, he, hce, rfl, h, -, -, -, -⟩
  all_goals first
    | decide
    | exact absurd h (two_two_residual_empty hab he hce)

/-- **Explicit bound, sharp.** Every `n` sparse in both bases satisfies `n ≤ 36`. -/
theorem senge_straus_two_two_le_tight {n : ℕ} (h2 : IsBinarySparseTwo n)
    (h3 : IsTernarySparseTwo n) : n ≤ 36 := by
  have h := senge_straus_two_two_classification h2 h3
  simp only [sengeStrausList, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-! ## 6. Bridges to the digit functions `CollatzLean.popcount`, `CollatzLean.base3Sum` -/

private lemma popcount_forms : ∀ n : ℕ,
    (CollatzLean.popcount n = 0 → n = 0) ∧
    (CollatzLean.popcount n = 1 → ∃ a, n = 2 ^ a) ∧
    (CollatzLean.popcount n = 2 → ∃ a b, b < a ∧ n = 2 ^ a + 2 ^ b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [CollatzLean.popcount_zero]
    · have hstep := CollatzLean.popcount_step n hn
      obtain ⟨i0, i1, i2⟩ := ih (n / 2) (by omega)
      have hr : n % 2 = 0 ∨ n % 2 = 1 := by omega
      have hdm := Nat.div_add_mod n 2
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := i0 (by omega)
        omega
      · rcases hr with hr | hr
        · obtain ⟨a, ha⟩ := i1 (by omega)
          exact ⟨a + 1, by rw [pow_succ]; omega⟩
        · have := i0 (by omega)
          exact ⟨0, by rw [pow_zero]; omega⟩
      · rcases hr with hr | hr
        · obtain ⟨a, b, hab, ha⟩ := i2 (by omega)
          exact ⟨a + 1, b + 1, by omega, by rw [pow_succ, pow_succ]; omega⟩
        · obtain ⟨a, ha⟩ := i1 (by omega)
          exact ⟨a + 1, 0, by omega, by rw [pow_succ, pow_zero]; omega⟩

private lemma base3Sum_forms : ∀ n : ℕ,
    (CollatzLean.base3Sum n = 0 → n = 0) ∧
    (CollatzLean.base3Sum n = 1 → ∃ c, n = 3 ^ c) ∧
    (CollatzLean.base3Sum n = 2 → (∃ c, n = 2 * 3 ^ c) ∨ ∃ c e, e < c ∧ n = 3 ^ c + 3 ^ e) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [CollatzLean.base3Sum_zero]
    · have hstep := CollatzLean.base3Sum_step hn
      obtain ⟨i0, i1, i2⟩ := ih (n / 3) (by omega)
      have hr : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      have hdm := Nat.div_add_mod n 3
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have := i0 (by omega)
        omega
      · rcases hr with hr | hr | hr
        · obtain ⟨c, hc⟩ := i1 (by omega)
          exact ⟨c + 1, by rw [pow_succ]; omega⟩
        · have := i0 (by omega)
          exact ⟨0, by rw [pow_zero]; omega⟩
        · omega
      · rcases hr with hr | hr | hr
        · rcases i2 (by omega) with ⟨c, hc⟩ | ⟨c, e, hec, hc⟩
          · exact Or.inl ⟨c + 1, by rw [pow_succ]; omega⟩
          · exact Or.inr ⟨c + 1, e + 1, by omega, by rw [pow_succ, pow_succ]; omega⟩
        · obtain ⟨c, hc⟩ := i1 (by omega)
          exact Or.inr ⟨c + 1, 0, by omega, by rw [pow_succ, pow_zero]; omega⟩
        · have := i0 (by omega)
          exact Or.inl ⟨0, by rw [pow_zero]; omega⟩

/-- Bridge: a positive `n` with `popcount n ≤ 2` has the binary exponent form. -/
theorem isBinarySparseTwo_of_popcount_le_two {n : ℕ} (hn : n ≠ 0)
    (h : CollatzLean.popcount n ≤ 2) : IsBinarySparseTwo n := by
  obtain ⟨i0, i1, i2⟩ := popcount_forms n
  have hc : CollatzLean.popcount n = 0 ∨ CollatzLean.popcount n = 1 ∨
      CollatzLean.popcount n = 2 := by omega
  rcases hc with hc | hc | hc
  · exact absurd (i0 hc) hn
  · exact Or.inl (i1 hc)
  · exact Or.inr (i2 hc)

/-- Bridge: a positive `n` with `base3Sum n ≤ 2` has the ternary exponent form. -/
theorem isTernarySparseTwo_of_base3Sum_le_two {n : ℕ} (hn : n ≠ 0)
    (h : CollatzLean.base3Sum n ≤ 2) : IsTernarySparseTwo n := by
  obtain ⟨i0, i1, i2⟩ := base3Sum_forms n
  have hc : CollatzLean.base3Sum n = 0 ∨ CollatzLean.base3Sum n = 1 ∨
      CollatzLean.base3Sum n = 2 := by omega
  rcases hc with hc | hc | hc
  · exact absurd (i0 hc) hn
  · exact Or.inl (i1 hc)
  · rcases i2 hc with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')

/-- **Headline, digit-function form.** `popcount n ≤ 2` and `base3Sum n ≤ 2` force
    `n ≤ 2 ^ 320765`. -/
theorem senge_straus_popcount_base3Sum_le {n : ℕ} (h2 : CollatzLean.popcount n ≤ 2)
    (h3 : CollatzLean.base3Sum n ≤ 2) : n ≤ 2 ^ 320765 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · exact senge_straus_two_two_le (isBinarySparseTwo_of_popcount_le_two hn.ne' h2)
      (isTernarySparseTwo_of_base3Sum_le_two hn.ne' h3)

/-- **Headline finiteness, digit-function form.** -/
theorem senge_straus_popcount_base3Sum_finite :
    {n : ℕ | CollatzLean.popcount n ≤ 2 ∧ CollatzLean.base3Sum n ≤ 2}.Finite :=
  (Set.finite_Iic (2 ^ 320765)).subset fun _ hn => senge_straus_popcount_base3Sum_le hn.1 hn.2

/-- The eleven naturals with `popcount ≤ 2` and `base3Sum ≤ 2` (`0` has both digit sums `0`). -/
def sengeStrausDigitList : List ℕ := [0, 1, 2, 3, 4, 6, 9, 10, 12, 18, 36]

/-- **Complete classification, digit-function form (Phase 69A).** -/
theorem senge_straus_popcount_base3Sum_classification {n : ℕ} (h2 : CollatzLean.popcount n ≤ 2)
    (h3 : CollatzLean.base3Sum n ≤ 2) : n ∈ sengeStrausDigitList := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  · exact List.mem_cons_of_mem 0
      (senge_straus_two_two_classification (isBinarySparseTwo_of_popcount_le_two hn.ne' h2)
        (isTernarySparseTwo_of_base3Sum_le_two hn.ne' h3))

/-- Converse (kernel-decided): every listed value has both digit sums at most two. -/
theorem sengeStrausDigitList_sound :
    ∀ n ∈ sengeStrausDigitList, CollatzLean.popcount n ≤ 2 ∧ CollatzLean.base3Sum n ≤ 2 := by
  decide +kernel

/-- **Senge–Straus `(2, 2)` for bases `(2, 3)`, complete.**
    `popcount n ≤ 2 ∧ base3Sum n ≤ 2 ↔ n ∈ [0, 1, 2, 3, 4, 6, 9, 10, 12, 18, 36]`. -/
theorem senge_straus_popcount_base3Sum_iff (n : ℕ) :
    (CollatzLean.popcount n ≤ 2 ∧ CollatzLean.base3Sum n ≤ 2) ↔ n ∈ sengeStrausDigitList :=
  ⟨fun h => senge_straus_popcount_base3Sum_classification h.1 h.2,
    sengeStrausDigitList_sound n⟩

/-- **Exponent-form classification, complete.**
    `IsBinarySparseTwo n ∧ IsTernarySparseTwo n ↔ n ∈ [1, 2, 3, 4, 6, 9, 10, 12, 18, 36]`. -/
theorem senge_straus_two_two_iff (n : ℕ) :
    (IsBinarySparseTwo n ∧ IsTernarySparseTwo n) ↔ n ∈ sengeStrausList := by
  refine ⟨fun h => senge_straus_two_two_classification h.1 h.2, fun h => ?_⟩
  have hd := sengeStrausDigitList_sound n (List.mem_cons_of_mem 0 h)
  have hn : n ≠ 0 := by
    rintro rfl
    exact absurd h (by decide)
  exact ⟨isBinarySparseTwo_of_popcount_le_two hn hd.1,
    isTernarySparseTwo_of_base3Sum_le_two hn hd.2⟩

/-- **Sharp bound, digit-function form.** `popcount n ≤ 2` and `base3Sum n ≤ 2` force `n ≤ 36`. -/
theorem senge_straus_popcount_base3Sum_le_tight {n : ℕ} (h2 : CollatzLean.popcount n ≤ 2)
    (h3 : CollatzLean.base3Sum n ≤ 2) : n ≤ 36 := by
  have h := senge_straus_popcount_base3Sum_classification h2 h3
  simp only [sengeStrausDigitList, List.mem_cons, List.not_mem_nil, or_false] at h
  omega

/-! ## 7. The `(2, 4)` foil -/

/-- **`(2, 4)` foil.** Unboundedly many `n` are a single digit `1` in base `2` and in base `4`
    simultaneously (`n = 4 ^ c = 2 ^ (2 c)`, with `popcount n = 1`), so the finiteness above
    genuinely uses the multiplicative independence of `2` and `3`. -/
theorem foil_24_single_digit_unbounded :
    ∀ N : ℕ, ∃ n, N < n ∧ (∃ a, n = 2 ^ a) ∧ (∃ c, n = 4 ^ c) ∧ CollatzLean.popcount n = 1 := by
  intro N
  have e : (4 : ℕ) ^ N = 2 ^ (2 * N) := by
    rw [pow_mul]
    norm_num
  refine ⟨4 ^ N, Nat.lt_pow_self (by norm_num), ⟨2 * N, e⟩, ⟨N, rfl⟩, ?_⟩
  have h := CollatzLean.popcount_mul_two_pow (2 * N) 1
  rw [mul_one, CollatzLean.popcount_one] at h
  rw [e]
  exact h

/-- The `(2, 4)` analogue of `senge_straus_two_two_bounded` is false. -/
theorem foil_24_not_bounded :
    ¬ ∃ N : ℕ, ∀ n : ℕ, (∃ a, n = 2 ^ a) → (∃ c, n = 4 ^ c) → n ≤ N := by
  rintro ⟨N, hN⟩
  obtain ⟨n, hlt, h2, h4, -⟩ := foil_24_single_digit_unbounded N
  exact absurd (hN n h2 h4) (by omega)

/-! ## 8. Non-vacuity witnesses -/

/-- All ten small members are genuinely sparse in both bases. -/
example : (2 ^ 0 = 3 ^ 0) ∧ (2 ^ 1 = 2 * 3 ^ 0) ∧ (2 ^ 1 + 2 ^ 0 = 3 ^ 1) ∧
    (2 ^ 2 = 3 ^ 1 + 3 ^ 0) ∧ (2 ^ 2 + 2 ^ 1 = 2 * 3 ^ 1) ∧ (2 ^ 3 + 2 ^ 0 = 3 ^ 2) ∧
    (2 ^ 3 + 2 ^ 1 = 3 ^ 2 + 3 ^ 0) ∧ (2 ^ 3 + 2 ^ 2 = 3 ^ 2 + 3 ^ 1) ∧
    (2 ^ 4 + 2 ^ 1 = 2 * 3 ^ 2) ∧ (2 ^ 5 + 2 ^ 2 = 3 ^ 3 + 3 ^ 2) := by
  norm_num

/-- The hypotheses of the headline theorems are satisfiable: `36 = 32 + 4 = 27 + 9`. -/
example : IsBinarySparseTwo 36 ∧ IsTernarySparseTwo 36 ∧
    CollatzLean.popcount 36 ≤ 2 ∧ CollatzLean.base3Sum 36 ≤ 2 := by
  have h1 := CollatzLean.base3Sum_three_mul_add (n := 0) (r := 1) (by norm_num)
  have h4 := CollatzLean.base3Sum_three_mul_add (n := 1) (r := 1) (by norm_num)
  have h12 := CollatzLean.base3Sum_three_mul_add (n := 4) (r := 0) (by norm_num)
  have h36 := CollatzLean.base3Sum_three_mul_add (n := 12) (r := 0) (by norm_num)
  norm_num [CollatzLean.base3Sum_zero] at h1
  norm_num [h1] at h4
  norm_num [h4] at h12
  norm_num [h12] at h36
  exact ⟨Or.inr ⟨5, 2, by norm_num, by norm_num⟩,
    Or.inr (Or.inr ⟨3, 2, by norm_num, by norm_num⟩), by decide, h36.le⟩

/-- The hypotheses of `two_two_main_bound` are satisfiable, and its conclusion holds there. -/
example : ∃ a b c e : ℕ, b < a ∧ e < c ∧ 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e ∧
    1 ≤ b ∧ b ≤ 2 ∧ 3 ^ e ≤ 3 * (a - b) ∧ a ≤ 320764 :=
  ⟨5, 2, 3, 2, by norm_num, by norm_num, by norm_num,
    two_two_main_bound (a := 5) (b := 2) (c := 3) (e := 2) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-- The hypotheses of `two_two_main_bound_tight` and `two_two_main_classification` are
    satisfiable (`32 + 4 = 27 + 9`), and the conclusions hold there. -/
example : ∃ a b c e : ℕ, b < a ∧ e < c ∧ 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e ∧
    (1 ≤ b ∧ b ≤ 2 ∧ 3 ^ e ≤ 3 * (a - b) ∧ a ≤ 326) ∧
    ((a = 3 ∧ b = 1 ∧ c = 2 ∧ e = 0) ∨ (a = 3 ∧ b = 2 ∧ c = 2 ∧ e = 1) ∨
      (a = 5 ∧ b = 2 ∧ c = 3 ∧ e = 2)) :=
  ⟨5, 2, 3, 2, by norm_num, by norm_num, by norm_num,
    two_two_main_bound_tight (a := 5) (b := 2) (c := 3) (e := 2) (by norm_num) (by norm_num)
      (by norm_num),
    two_two_main_classification (a := 5) (b := 2) (c := 3) (e := 2) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-- The hypotheses of the generic `two_two_main_bound_of_gap` hold at the tight parameters. -/
example : ∃ a b c e : ℕ, b < a ∧ e < c ∧ 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ e ∧
    a - b ≤ Nat.log 2 (max (3 ^ e) 1) + 14 * Nat.log 2 a + 202 ∧
    (∀ L : ℕ, 9 ≤ L → 15 * L + 202 + 4 < 2 ^ L) :=
  ⟨5, 2, 3, 2, by norm_num, by norm_num, by norm_num,
    sparse_two_term_gap_le_tight 5 2 3 (3 ^ 2) (by norm_num), lin_lt_two_pow_tight⟩

/-- The side conditions of `two_two_residual_empty` and `residualCheck_sound` are satisfiable
    (the theorem asserts that the equation then fails, here `2 ^ 6 + 2 ^ 2 ≠ 3 ^ 3 + 3 ^ 1`),
    and the checker is not vacuous: it rejects the box once the guard `e + 2 ≤ c` is dropped,
    as `3 ^ 3 + 3 ^ 2 - 2 ^ 2 = 2 ^ 5`. -/
example : (∃ a b c e : ℕ, b < a ∧ 1 ≤ e ∧ e + 2 ≤ c ∧ c < 207 ∧ e < 7 ∧ b < 3 ∧
    2 ^ a + 2 ^ b ≠ 3 ^ c + 3 ^ e) ∧
    2 ^ Nat.log2 (3 ^ 3 + 3 ^ 2 - 2 ^ 2) = 3 ^ 3 + 3 ^ 2 - 2 ^ 2 :=
  ⟨⟨6, 2, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    two_two_residual_empty (by norm_num) (by norm_num) (by norm_num)⟩, by decide +kernel⟩

/-- The classification theorems are attained at every listed value: the hypotheses hold exactly
    on the lists (`36` is the largest member). -/
example : (IsBinarySparseTwo 36 ∧ IsTernarySparseTwo 36) ∧
    (CollatzLean.popcount 36 ≤ 2 ∧ CollatzLean.base3Sum 36 ≤ 2) ∧
    (∀ n ∈ sengeStrausList, IsBinarySparseTwo n ∧ IsTernarySparseTwo n) :=
  ⟨(senge_straus_two_two_iff 36).2 (by decide),
    (senge_straus_popcount_base3Sum_iff 36).2 (by decide),
    fun n hn => (senge_straus_two_two_iff n).2 hn⟩

/-- No witness above `2 ^ 27` can exist for the main-shape or headline theorems: they prove
    `a ≤ 320764 < 2 ^ 27`.  The large witness is given on the intermediate valuation lemma:
    `k = 3 ^ 18 > 2 ^ 27` is odd and `3 ^ 19 ∣ 2 ^ (3 ^ 18) + 1`, where the size bound
    `3 ^ j ≤ 3 * k` is attained with equality. -/
example : ∃ j k : ℕ, 2 ^ 27 < k ∧ Odd k ∧ 3 ^ (j + 1) ∣ 2 ^ k + 1 ∧ 3 ^ (j + 1) = 3 * k := by
  have hodd : Odd (3 ^ 18) := Odd.pow (by decide)
  exact ⟨18, 3 ^ 18, by norm_num, hodd,
    (three_pow_succ_dvd_two_pow_add_one_iff hodd).2 (dvd_refl _), by rw [pow_succ, mul_comm]⟩

/-- The `2`-adic lemma at a large exponent: `8 ∤ 3 ^ (2 ^ 27 + 1) + 1`. -/
example : ¬ 8 ∣ 3 ^ (2 ^ 27 + 1) + 1 := not_eight_dvd_three_pow_add_one _

end CollatzAnalytic.SengeStrausTwoTwo

#print axioms CollatzAnalytic.SengeStrausTwoTwo.not_eight_dvd_three_pow_add_one
#print axioms CollatzAnalytic.SengeStrausTwoTwo.two_pow_dvd_three_pow_add_one
#print axioms CollatzAnalytic.SengeStrausTwoTwo.three_pow_succ_dvd_two_pow_add_one_iff
#print axioms CollatzAnalytic.SengeStrausTwoTwo.three_pow_le_of_dvd_two_pow_add_one
#print axioms CollatzAnalytic.SengeStrausTwoTwo.two_two_main_bound
#print axioms CollatzAnalytic.SengeStrausTwoTwo.two_two_e_zero
#print axioms CollatzAnalytic.SengeStrausTwoTwo.two_two_adjacent
#print axioms CollatzAnalytic.SengeStrausTwoTwo.pow_two_eq_pow_three
#print axioms CollatzAnalytic.SengeStrausTwoTwo.pow_two_eq_two_mul_pow_three
#print axioms CollatzAnalytic.SengeStrausTwoTwo.pow_two_eq_two_trits
#print axioms CollatzAnalytic.SengeStrausTwoTwo.two_bits_eq_pow_three
#print axioms CollatzAnalytic.SengeStrausTwoTwo.two_bits_eq_two_mul_pow_three
#print axioms CollatzAnalytic.SengeStrausTwoTwo.senge_straus_two_two_structure
#print axioms CollatzAnalytic.SengeStrausTwoTwo.senge_straus_two_two_le
#print axioms CollatzAnalytic.SengeStrausTwoTwo.senge_straus_two_two_bounded
#print axioms CollatzAnalytic.SengeStrausTwoTwo.senge_straus_two_two_finite
#print axioms CollatzAnalytic.SengeStrausTwoTwo.isBinarySparseTwo_of_popcount_le_two
#print axioms CollatzAnalytic.SengeStrausTwoTwo.isTernarySparseTwo_of_base3Sum_le_two
#print axioms CollatzAnalytic.SengeStrausTwoTwo.senge_straus_popcount_base3Sum_le
#print axioms CollatzAnalytic.SengeStrausTwoTwo.senge_straus_popcount_base3Sum_finite
#print axioms CollatzAnalytic.SengeStrausTwoTwo.foil_24_single_digit_unbounded
#print axioms CollatzAnalytic.SengeStrausTwoTwo.foil_24_not_bounded
#print axioms CollatzAnalytic.SengeStrausTwoTwo.two_two_main_bound_of_gap
#print axioms CollatzAnalytic.SengeStrausTwoTwo.two_two_main_bound_tight
#print axioms CollatzAnalytic.SengeStrausTwoTwo.residualCheck_207
#print axioms CollatzAnalytic.SengeStrausTwoTwo.two_two_residual_empty
#print axioms CollatzAnalytic.SengeStrausTwoTwo.two_two_main_classification
#print axioms CollatzAnalytic.SengeStrausTwoTwo.senge_straus_two_two_classification
#print axioms CollatzAnalytic.SengeStrausTwoTwo.senge_straus_two_two_le_tight
#print axioms CollatzAnalytic.SengeStrausTwoTwo.senge_straus_popcount_base3Sum_classification
#print axioms CollatzAnalytic.SengeStrausTwoTwo.sengeStrausDigitList_sound
#print axioms CollatzAnalytic.SengeStrausTwoTwo.senge_straus_popcount_base3Sum_iff
#print axioms CollatzAnalytic.SengeStrausTwoTwo.senge_straus_two_two_iff
#print axioms CollatzAnalytic.SengeStrausTwoTwo.senge_straus_popcount_base3Sum_le_tight
