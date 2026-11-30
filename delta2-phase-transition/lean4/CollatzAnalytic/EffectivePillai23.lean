/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.TwoLogMeasureSharp
import CollatzLean.ChristoffelCycles

/-!
# Phase 67 Track 4: Effective Pillai Bound for Bases `(2, 3)` (`EffectivePillai23`)

Turns the unconditional `κ = 14` two-logarithm measure
`linear_form_kappa14_unconditional : 1 ≤ |S log 2 - A log 3| * (11801 ^ 22890 * S ^ 14)`
into an explicit, unconditional effective Pillai theorem for `|2 ^ x - 3 ^ y| = c`:

* `pillai_gap_lower` (workhorse, generic distance `g ≥ |2 ^ x - 3 ^ y|`, `g ≥ 1`):
  `2 ^ x ≤ g * (K * x ^ κ + 1)` and `3 ^ y ≤ g * (K * x ^ κ + 2)`.
* `pillai_effective_bound`: the same with `g = c`, `K = 11801 ^ 22890`, `κ = 14`.
* `pillai_effective_max_le`: the closed form `max x y ≤ 2 * Nat.log 2 c + 640922`.
* `pillai_one_classification`: `|2 ^ x - 3 ^ y| = 1` iff
  `(x, y) ∈ {(1, 0), (2, 1), (1, 1), (3, 2)}` (re-export of the root Levi ben Gerson lemmas).
* Phase 69A (tight constant `K = 15 * 10 ^ 55 ≤ 2 ^ 187`): `pillai_effective_bound_tight`,
  `pillai_effective_max_le_tight : max x y ≤ 2 * Nat.log 2 c + 376`, and from it the
  kernel-decided complete solution lists `pillai_le_seven_classification` (all `(x, y)` with
  `|2 ^ x - 3 ^ y| ≤ 7`: a `381 × 381` reflected check) with the corollaries
  `pillai_two_classification`, `pillai_three_classification`, `pillai_five_classification`,
  `pillai_seven_classification`, `pillai_four_six_no_solution`.

Route: for `0 < Q < P`, `log P - log Q ≤ P / Q - 1`, so a lower bound `1 ≤ (log P - log Q) * M`
gives `Q ≤ (P - Q) * M`.  The measure needs `A ≤ S`; the remaining range `x < y` is trivial
(`3 ^ y ≥ 3 * 2 ^ x`).
-/

namespace CollatzAnalytic.EffectivePillai23

open Real

/-! ## 1. The measure hypothesis and its unconditional instance -/

/-- Polynomial two-logarithm measure for `(2, 3)` with constant `K` and exponent `κ`. -/
def LinearFormMeasure23 (K κ : ℕ) : Prop :=
  ∀ S A : ℕ, 1 ≤ S → A ≤ S →
    (1 : ℝ) ≤ |(S : ℝ) * log 2 - (A : ℝ) * log 3| * ((K : ℝ) * (S : ℝ) ^ κ)

/-- The unconditional `κ = 14` measure with `K = 11801 ^ 22890`. -/
theorem linearFormMeasure23_kappa14 : LinearFormMeasure23 (11801 ^ 22890) 14 := by
  intro S A hS hAS
  have h := CollatzAnalytic.linear_form_kappa14_unconditional S A hS hAS
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact h

/-- The tight unconditional `κ = 14` measure with `K = 15 * 10 ^ 55` (Phase 69A). -/
theorem linearFormMeasure23_kappa14_tight : LinearFormMeasure23 (15 * 10 ^ 55) 14 := by
  intro S A hS hAS
  have h := CollatzAnalytic.linear_form_kappa14_tight_small S A hS hAS
  rw [show ((15 * 10 ^ 55 : ℕ) : ℝ) = 15 * 10 ^ 55 by norm_num]
  exact h

/-! ## 2. From a logarithmic gap to a multiplicative gap -/

private lemma gap_of_log {P Q M : ℝ} (hQ : 0 < Q) (hQP : Q < P)
    (hM : 1 ≤ (log P - log Q) * M) : Q ≤ (P - Q) * M := by
  have hP : 0 < P := hQ.trans hQP
  have hlog : log P - log Q ≤ P / Q - 1 := by
    rw [← Real.log_div hP.ne' hQ.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hP hQ)
  have hpos : 0 < log P - log Q := sub_pos.2 (Real.log_lt_log hQ hQP)
  have hM0 : 0 ≤ M := by
    by_contra h
    push Not at h
    nlinarith
  have h1 : 1 ≤ (P / Q - 1) * M := hM.trans (mul_le_mul_of_nonneg_right hlog hM0)
  have h2 : (P / Q - 1) * M = (P - Q) * M / Q := by
    field_simp
  rw [h2, le_div_iff₀ hQ] at h1
  linarith

/-- If `3 ^ y < 2 ^ x` then `3 ^ y ≤ (2 ^ x - 3 ^ y) * (K * x ^ κ)`. -/
theorem three_pow_le_gap_mul {K κ : ℕ} (hK : LinearFormMeasure23 K κ) {x y : ℕ}
    (h : 3 ^ y < 2 ^ x) : 3 ^ y ≤ (2 ^ x - 3 ^ y) * (K * x ^ κ) := by
  have hyx : y ≤ x := by
    by_contra hc
    push Not at hc
    have h1 : 2 ^ x ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) hc.le
    have h2 : 2 ^ y ≤ 3 ^ y := Nat.pow_le_pow_left (by norm_num) y
    omega
  have hx : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · have : 1 ≤ 3 ^ y := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_zero] at h
      omega
    · exact hx
  have hm := hK x y hx hyx
  have hR : (3 : ℝ) ^ y < (2 : ℝ) ^ x := by exact_mod_cast h
  have hlt := Real.log_lt_log (by positivity) hR
  have habs : |(x : ℝ) * log 2 - (y : ℝ) * log 3| = log ((2 : ℝ) ^ x) - log ((3 : ℝ) ^ y) := by
    rw [Real.log_pow, Real.log_pow] at hlt ⊢
    exact abs_of_pos (by linarith)
  rw [habs] at hm
  have hgap := gap_of_log (by positivity) hR hm
  have hcast : ((3 ^ y : ℕ) : ℝ) ≤ (((2 ^ x - 3 ^ y) * (K * x ^ κ) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub h.le]
    push_cast
    exact hgap
  exact_mod_cast hcast

/-- If `2 ^ x < 3 ^ y` and `y ≤ x` then `2 ^ x ≤ (3 ^ y - 2 ^ x) * (K * x ^ κ)`. -/
theorem two_pow_le_gap_mul {K κ : ℕ} (hK : LinearFormMeasure23 K κ) {x y : ℕ}
    (h : 2 ^ x < 3 ^ y) (hyx : y ≤ x) : 2 ^ x ≤ (3 ^ y - 2 ^ x) * (K * x ^ κ) := by
  have hx : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · have hy : y = 0 := by omega
      subst hy
      simp at h
    · exact hx
  have hm := hK x y hx hyx
  have hR : (2 : ℝ) ^ x < (3 : ℝ) ^ y := by exact_mod_cast h
  have hlt := Real.log_lt_log (by positivity) hR
  have habs : |(x : ℝ) * log 2 - (y : ℝ) * log 3| = log ((3 : ℝ) ^ y) - log ((2 : ℝ) ^ x) := by
    rw [Real.log_pow, Real.log_pow] at hlt ⊢
    rw [abs_of_neg (by linarith)]
    ring
  rw [habs] at hm
  have hgap := gap_of_log (by positivity) hR hm
  have hcast : ((2 ^ x : ℕ) : ℝ) ≤ (((3 ^ y - 2 ^ x) * (K * x ^ κ) : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_sub h.le]
    push_cast
    exact hgap
  exact_mod_cast hcast

/-- `2 ^ x = 3 ^ y` forces `x = 0` (parity). -/
theorem two_pow_eq_three_pow {x y : ℕ} (h : 2 ^ x = 3 ^ y) : x = 0 := by
  by_contra hx
  have h2 : 2 ^ x % 2 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx
    rw [pow_succ]
    omega
  have h3 : 3 ^ y % 2 = 1 := by
    rw [Nat.pow_mod]
    simp
  omega

/-- **Workhorse (Pillai gap lower bound).** If `g ≥ 1` dominates `|2 ^ x - 3 ^ y|`
    (stated as the two natural-number inequalities), then both powers are at most
    `g` times a polynomial in `x`. -/
theorem pillai_gap_lower {K κ : ℕ} (hK : LinearFormMeasure23 K κ) {x y g : ℕ} (hg : 1 ≤ g)
    (h1 : 2 ^ x ≤ 3 ^ y + g) (h2 : 3 ^ y ≤ 2 ^ x + g) :
    2 ^ x ≤ g * (K * x ^ κ + 1) ∧ 3 ^ y ≤ g * (K * x ^ κ + 2) := by
  have e1 : g * (K * x ^ κ + 1) = g * (K * x ^ κ) + g := by ring
  have e2 : g * (K * x ^ κ + 2) = g * (K * x ^ κ) + 2 * g := by ring
  rw [e1, e2]
  rcases Nat.lt_trichotomy (3 ^ y) (2 ^ x) with hlt | heq | hgt
  · have hq := three_pow_le_gap_mul hK hlt
    have hle : (2 ^ x - 3 ^ y) * (K * x ^ κ) ≤ g * (K * x ^ κ) :=
      Nat.mul_le_mul_right _ (by omega)
    constructor <;> omega
  · have hx := two_pow_eq_three_pow heq.symm
    subst hx
    rw [pow_zero] at heq h1 h2 ⊢
    constructor <;> omega
  · rcases Nat.lt_or_ge x y with hxy | hyx
    · have h3 : 3 * 2 ^ x ≤ 3 ^ y := by
        calc 3 * 2 ^ x ≤ 3 * 3 ^ x := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by norm_num) x)
          _ = 3 ^ (x + 1) := by rw [pow_succ]; ring
          _ ≤ 3 ^ y := Nat.pow_le_pow_right (by norm_num) hxy
      constructor <;> omega
    · have hq := two_pow_le_gap_mul hK hgt hyx
      have hle : (3 ^ y - 2 ^ x) * (K * x ^ κ) ≤ g * (K * x ^ κ) :=
        Nat.mul_le_mul_right _ (by omega)
      constructor <;> omega

/-! ## 3. Effective Pillai theorem -/

/-- Generic-measure form of the effective Pillai bound. -/
theorem pillai_effective_bound_of_measure {K κ : ℕ} (hK : LinearFormMeasure23 K κ)
    (c : ℕ) (hc : 1 ≤ c) (x y : ℕ) (h : |(2 : ℤ) ^ x - 3 ^ y| = c) :
    2 ^ x ≤ c * (K * x ^ κ + 1) ∧ 3 ^ y ≤ c * (K * x ^ κ + 2) := by
  have habs := abs_le.1 h.le
  have h1 : 2 ^ x ≤ 3 ^ y + c := by
    have : (2 : ℤ) ^ x ≤ 3 ^ y + c := by linarith [habs.2]
    exact_mod_cast this
  have h2 : 3 ^ y ≤ 2 ^ x + c := by
    have : (3 : ℤ) ^ y ≤ 2 ^ x + c := by linarith [habs.1]
    exact_mod_cast this
  exact pillai_gap_lower hK hc h1 h2

/-- **Effective Pillai bound for `(2, 3)` (unconditional).**
    If `|2 ^ x - 3 ^ y| = c ≥ 1` then
    `2 ^ x ≤ c * (11801 ^ 22890 * x ^ 14 + 1)` and `3 ^ y ≤ c * (11801 ^ 22890 * x ^ 14 + 2)`. -/
theorem pillai_effective_bound (c : ℕ) (hc : 1 ≤ c) (x y : ℕ)
    (h : |(2 : ℤ) ^ x - 3 ^ y| = c) :
    2 ^ x ≤ c * (11801 ^ 22890 * x ^ 14 + 1) ∧ 3 ^ y ≤ c * (11801 ^ 22890 * x ^ 14 + 2) :=
  pillai_effective_bound_of_measure linearFormMeasure23_kappa14 c hc x y h

/-- **Effective Pillai bound, tight constant (Phase 69A).**
    If `|2 ^ x - 3 ^ y| = c ≥ 1` then
    `2 ^ x ≤ c * (15 * 10 ^ 55 * x ^ 14 + 1)` and `3 ^ y ≤ c * (15 * 10 ^ 55 * x ^ 14 + 2)`. -/
theorem pillai_effective_bound_tight (c : ℕ) (hc : 1 ≤ c) (x y : ℕ)
    (h : |(2 : ℤ) ^ x - 3 ^ y| = c) :
    2 ^ x ≤ c * (15 * 10 ^ 55 * x ^ 14 + 1) ∧ 3 ^ y ≤ c * (15 * 10 ^ 55 * x ^ 14 + 2) :=
  pillai_effective_bound_of_measure linearFormMeasure23_kappa14_tight c hc x y h

/-! ## 4. Closed-form exponent bounds -/

/-- `11801 ^ 22890 ≤ 2 ^ 320460` (from `11801 ≤ 2 ^ 14`). -/
theorem pow_le_two_pow_mul {a k : ℕ} (h : a ≤ 2 ^ k) (n : ℕ) : a ^ n ≤ 2 ^ (k * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left h n

/-- `11801 ^ 22890 ≤ 2 ^ 320460`, written with the exponent `14 * 22890`. -/
theorem kappa14_const_le : 11801 ^ 22890 ≤ 2 ^ (14 * 22890) :=
  pow_le_two_pow_mul (by norm_num) 22890

/-- `15 * 10 ^ 55 ≤ 2 ^ 187` (the tight constant has `187.6` bits). -/
theorem kappa14_tight_const_le : 15 * 10 ^ 55 ≤ 2 ^ 187 := by norm_num

/-- `K * x ^ 14 + 1 ≤ 2 ^ (E + 1 + 14 * (log₂ x + 1))` whenever `K ≤ 2 ^ E`. -/
theorem poly_le_two_pow {K E : ℕ} (hK : K ≤ 2 ^ E) (x : ℕ) :
    K * x ^ 14 + 1 ≤ 2 ^ (E + 1 + 14 * (Nat.log 2 x + 1)) := by
  have hlt : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
  have h14 : x ^ 14 ≤ 2 ^ (14 * (Nat.log 2 x + 1)) := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hlt.le 14
  have hmul : K * x ^ 14 ≤ 2 ^ E * 2 ^ (14 * (Nat.log 2 x + 1)) := Nat.mul_le_mul hK h14
  have hpos : 1 ≤ 2 ^ E * 2 ^ (14 * (Nat.log 2 x + 1)) :=
    Nat.one_le_iff_ne_zero.2 (by positivity)
  calc K * x ^ 14 + 1 ≤ 2 * (2 ^ E * 2 ^ (14 * (Nat.log 2 x + 1))) := by omega
    _ = 2 ^ (E + 1 + 14 * (Nat.log 2 x + 1)) := by
        rw [pow_add, pow_add]
        ring

/-- `2 ^ n ≤ g * 2 ^ e` forces `n ≤ log₂ g + e`. -/
theorem exponent_le_of_two_pow_le {g n e : ℕ} (h : 2 ^ n ≤ g * 2 ^ e) :
    n ≤ Nat.log 2 g + e := by
  have hg : g < 2 ^ (Nat.log 2 g + 1) := Nat.lt_pow_succ_log_self (by norm_num) g
  have hlt : 2 ^ n < 2 ^ (Nat.log 2 g + 1 + e) := by
    rw [pow_add]
    exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right hg (by positivity))
  have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 hlt
  omega

/-- Generic exponent extraction: `2 ^ n ≤ g * (K * x ^ 14 + 1)` with `K ≤ 2 ^ E` gives
    `n ≤ log₂ g + E + 1 + 14 * (log₂ x + 1)`. -/
theorem exponent_le_of_pillai_shape {K E g n x : ℕ} (hK : K ≤ 2 ^ E)
    (h : 2 ^ n ≤ g * (K * x ^ 14 + 1)) :
    n ≤ Nat.log 2 g + (E + 1 + 14 * (Nat.log 2 x + 1)) :=
  exponent_le_of_two_pow_le (h.trans (Nat.mul_le_mul_left g (poly_le_two_pow hK x)))

private lemma log_linear_le_pow : ∀ L : ℕ, 8 ≤ L → 28 * (L + 1) ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- Self-referential closure: `x ≤ G + 14 * (log₂ x + 1)` gives `x ≤ max 255 (2 * G)`,
    stated as `x ≤ 2 * G + 255`-free form `x ≤ 2 * G ∨ x < 256`. -/
theorem le_two_mul_of_le_add_log {x G : ℕ} (h : x ≤ G + 14 * (Nat.log 2 x + 1)) :
    x ≤ 2 * G ∨ x < 256 := by
  rcases Nat.lt_or_ge x 256 with hx | hx
  · exact Or.inr hx
  · left
    have hL : 8 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) (by simpa using hx)
    have h1 := log_linear_le_pow _ hL
    have h2 : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 (by omega)
    omega

/-- Generic closed form: a `κ = 14` measure with `K ≤ 2 ^ E` (`127 ≤ E`) gives
    `max x y ≤ 2 * Nat.log 2 c + 2 * (E + 1)` for every solution of `|2 ^ x - 3 ^ y| = c ≥ 1`. -/
theorem pillai_max_le_of_measure {K E : ℕ} (hK : LinearFormMeasure23 K 14) (hE : K ≤ 2 ^ E)
    (hE127 : 127 ≤ E) (c : ℕ) (hc : 1 ≤ c) (x y : ℕ)
    (h : |(2 : ℤ) ^ x - 3 ^ y| = c) : max x y ≤ 2 * Nat.log 2 c + 2 * (E + 1) := by
  have hb := (pillai_effective_bound_of_measure hK c hc x y h).1
  have hx0 := exponent_le_of_pillai_shape hE hb
  clear hb
  have hx : x ≤ 2 * Nat.log 2 c + 2 * (E + 1) := by
    rcases le_two_mul_of_le_add_log (x := x) (G := Nat.log 2 c + (E + 1)) (by omega) with h' | h'
    · omega
    · omega
  refine max_le hx ?_
  rcases Nat.lt_or_ge x y with hxy | hyx
  · have habs := abs_le.1 h.le
    have h2 : 3 ^ y ≤ 2 ^ x + c := by
      have : (3 : ℤ) ^ y ≤ 2 ^ x + c := by linarith [habs.1]
      exact_mod_cast this
    have h3 : 2 ^ y ≤ 3 ^ y := Nat.pow_le_pow_left (by norm_num) y
    have h4 : 2 * 2 ^ x ≤ 2 ^ y := by
      calc 2 * 2 ^ x = 2 ^ (x + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) hxy
    have h5 : 2 ^ (y - 1) ≤ c := by
      have h6 : 2 * 2 ^ (y - 1) = 2 ^ y := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
        rw [Nat.succ_sub_one, pow_succ]
        ring
      omega
    have h7 : y - 1 ≤ Nat.log 2 c := Nat.le_log_of_pow_le (by norm_num) h5
    omega
  · omega

/-- **Closed-form effective Pillai bound for `(2, 3)` (unconditional).**
    If `|2 ^ x - 3 ^ y| = c ≥ 1` then `max x y ≤ 2 * Nat.log 2 c + 640922`. -/
theorem pillai_effective_max_le (c : ℕ) (hc : 1 ≤ c) (x y : ℕ)
    (h : |(2 : ℤ) ^ x - 3 ^ y| = c) : max x y ≤ 2 * Nat.log 2 c + 640922 :=
  pillai_max_le_of_measure linearFormMeasure23_kappa14 kappa14_const_le (by norm_num) c hc x y h

/-- **Closed-form effective Pillai bound, tight constant (Phase 69A).**
    If `|2 ^ x - 3 ^ y| = c ≥ 1` then `max x y ≤ 2 * Nat.log 2 c + 376`. -/
theorem pillai_effective_max_le_tight (c : ℕ) (hc : 1 ≤ c) (x y : ℕ)
    (h : |(2 : ℤ) ^ x - 3 ^ y| = c) : max x y ≤ 2 * Nat.log 2 c + 376 :=
  pillai_max_le_of_measure linearFormMeasure23_kappa14_tight kappa14_tight_const_le
    (by norm_num) c hc x y h

/-! ## 5. The `c = 1` classification -/

/-- **`|2 ^ x - 3 ^ y| = 1` classification** (Levi ben Gerson), re-exporting the root lemmas
    `two_pow_sub_three_pow_eq_one` and `three_pow_sub_two_pow_eq_one`. -/
theorem pillai_one_classification (x y : ℕ) :
    |(2 : ℤ) ^ x - 3 ^ y| = 1 ↔
      (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 1) ∨ (x = 1 ∧ y = 1) ∨ (x = 3 ∧ y = 2) := by
  constructor
  · intro h
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.1 h with hp | hn
    · have hN : 2 ^ x = 3 ^ y + 1 := by
        have : (2 : ℤ) ^ x = 3 ^ y + 1 := by linarith
        exact_mod_cast this
      rcases Nat.eq_zero_or_pos y with rfl | hy
      · left
        have h2 : 2 ^ x = 2 ^ 1 := by rw [hN]; norm_num
        exact ⟨Nat.pow_right_injective (le_refl 2) h2, rfl⟩
      · right; left
        have := CollatzLean.two_pow_sub_three_pow_eq_one (A' := y) (S' := x) hy (by omega) (by omega)
        exact ⟨this.2, this.1⟩
    · have hN : 3 ^ y = 2 ^ x + 1 := by
        have : (3 : ℤ) ^ y = 2 ^ x + 1 := by linarith
        exact_mod_cast this
      have h2x : 1 ≤ 2 ^ x := Nat.one_le_pow _ _ (by norm_num)
      have hy : 1 ≤ y := by
        rcases Nat.eq_zero_or_pos y with rfl | hy
        · rw [pow_zero] at hN; omega
        · exact hy
      have hx : 1 ≤ x := by
        rcases Nat.eq_zero_or_pos x with rfl | hx
        · have h3 : 3 ^ 1 ≤ 3 ^ y := Nat.pow_le_pow_right (by norm_num) hy
          rw [pow_zero] at hN
          omega
        · exact hx
      right; right
      rcases CollatzLean.three_pow_sub_two_pow_eq_one (A' := y) (S' := x) hy hx (by omega) (by omega) with h' | h'
      · exact Or.inl ⟨h'.2, h'.1⟩
      · exact Or.inr ⟨h'.2, h'.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ## 6. Complete solution lists for `|2 ^ x - 3 ^ y| ≤ 7` (Phase 69A, kernel-decided) -/

/-- Natural-number distance `|2 ^ x - 3 ^ y|` (sum of the two truncated differences). -/
def powDist (x y : ℕ) : ℕ := (2 ^ x - 3 ^ y) + (3 ^ y - 2 ^ x)

/-- All triples `(x, y, |2 ^ x - 3 ^ y|)` with distance at most `7`. -/
def pillaiSmallList : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (0, 1, 2), (1, 0, 1), (1, 1, 1), (1, 2, 7), (2, 0, 3), (2, 1, 1), (2, 2, 5),
    (3, 0, 7), (3, 1, 5), (3, 2, 1), (4, 2, 7), (5, 3, 5)]

/-- Total `Bool` verifier: every `(x, y)` in the box `[0, B) ^ 2` has distance above `7` or is
    listed in `pillaiSmallList` with its distance. -/
def pillaiSmallCheck (B : ℕ) : Bool :=
  (List.range B).all fun x => (List.range B).all fun y =>
    decide (7 < powDist x y) || pillaiSmallList.contains (x, y, powDist x y)

/-- Symbolic soundness of `pillaiSmallCheck`. -/
theorem pillaiSmallCheck_sound {B x y : ℕ} (hB : pillaiSmallCheck B = true) (hx : x < B)
    (hy : y < B) (hd : powDist x y ≤ 7) : (x, y, powDist x y) ∈ pillaiSmallList := by
  unfold pillaiSmallCheck at hB
  rw [List.all_eq_true] at hB
  have h1 := hB x (List.mem_range.2 hx)
  rw [List.all_eq_true] at h1
  have h2 := h1 y (List.mem_range.2 hy)
  rw [Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h2
  rcases h2 with h2 | h2
  · omega
  · exact h2

/-- Pure-kernel certificate: the `381 × 381` box. -/
theorem pillaiSmallCheck_381 : pillaiSmallCheck 381 = true := by decide +kernel

/-- The integer absolute value is the natural distance. -/
theorem abs_eq_powDist (x y : ℕ) : |(2 : ℤ) ^ x - 3 ^ y| = (powDist x y : ℕ) := by
  unfold powDist
  have hP : ((2 ^ x : ℕ) : ℤ) = (2 : ℤ) ^ x := by push_cast; rfl
  have hQ : ((3 ^ y : ℕ) : ℤ) = (3 : ℤ) ^ y := by push_cast; rfl
  rw [← hP, ← hQ]
  generalize 2 ^ x = P
  generalize 3 ^ y = Q
  rcases abs_cases ((P : ℤ) - (Q : ℤ)) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- **Complete list for `|2 ^ x - 3 ^ y| ≤ 7`.** The distance is at most `7` exactly for the
    thirteen pairs of `pillaiSmallList`. -/
theorem pillai_le_seven_classification (x y c : ℕ) :
    (|(2 : ℤ) ^ x - 3 ^ y| = c ∧ c ≤ 7) ↔ (x, y, c) ∈ pillaiSmallList := by
  constructor
  · rintro ⟨h, hc7⟩
    have hd : powDist x y = c := by
      have := abs_eq_powDist x y
      rw [h] at this
      exact_mod_cast this.symm
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · have h0 : (2 : ℤ) ^ x = 3 ^ y := by
        have h0 : (2 : ℤ) ^ x - 3 ^ y = 0 := by simpa using h
        linarith
      have hN : 2 ^ x = 3 ^ y := by exact_mod_cast h0
      have hx := two_pow_eq_three_pow hN
      subst hx
      have hy : y = 0 := by
        by_contra hy
        have : 3 ^ 1 ≤ 3 ^ y := Nat.pow_le_pow_right (by norm_num) (Nat.pos_iff_ne_zero.2 hy)
        omega
      subst hy
      decide
    · have hmax := pillai_effective_max_le_tight c hc x y h
      have hlog : Nat.log 2 c < 3 := Nat.log_lt_of_lt_pow (by omega) (by omega)
      have hx : x < 381 := by have := le_max_left x y; omega
      have hy : y < 381 := by have := le_max_right x y; omega
      have := pillaiSmallCheck_sound pillaiSmallCheck_381 hx hy (by omega)
      rwa [hd] at this
  · intro h
    simp only [pillaiSmallList, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      obtain ⟨rfl, rfl, rfl⟩ := h <;> norm_num

/-- **`|2 ^ x - 3 ^ y| = 2`** only for `1 - 3`. -/
theorem pillai_two_classification (x y : ℕ) :
    |(2 : ℤ) ^ x - 3 ^ y| = 2 ↔ (x = 0 ∧ y = 1) := by
  simpa [pillaiSmallList] using pillai_le_seven_classification x y 2

/-- **`|2 ^ x - 3 ^ y| = 3`** only for `4 - 1`. -/
theorem pillai_three_classification (x y : ℕ) :
    |(2 : ℤ) ^ x - 3 ^ y| = 3 ↔ (x = 2 ∧ y = 0) := by
  simpa [pillaiSmallList] using pillai_le_seven_classification x y 3

/-- **`|2 ^ x - 3 ^ y| = 5`** only for `4 - 9`, `8 - 3`, `32 - 27`. -/
theorem pillai_five_classification (x y : ℕ) :
    |(2 : ℤ) ^ x - 3 ^ y| = 5 ↔ (x = 2 ∧ y = 2) ∨ (x = 3 ∧ y = 1) ∨ (x = 5 ∧ y = 3) := by
  simpa [pillaiSmallList] using pillai_le_seven_classification x y 5

/-- **`|2 ^ x - 3 ^ y| = 7`** only for `2 - 9`, `8 - 1`, `16 - 9`. -/
theorem pillai_seven_classification (x y : ℕ) :
    |(2 : ℤ) ^ x - 3 ^ y| = 7 ↔ (x = 1 ∧ y = 2) ∨ (x = 3 ∧ y = 0) ∨ (x = 4 ∧ y = 2) := by
  simpa [pillaiSmallList] using pillai_le_seven_classification x y 7

/-- **`|2 ^ x - 3 ^ y| ∈ {4, 6}` has no solution.** -/
theorem pillai_four_six_no_solution (x y : ℕ) :
    |(2 : ℤ) ^ x - 3 ^ y| ≠ 4 ∧ |(2 : ℤ) ^ x - 3 ^ y| ≠ 6 := by
  exact ⟨by simpa [pillaiSmallList] using pillai_le_seven_classification x y 4,
    by simpa [pillaiSmallList] using pillai_le_seven_classification x y 6⟩

/-! ## 7. Non-vacuity witnesses (above `2 ^ 27`) -/

/-- `2 ^ 29 - 3 ^ 18 = 149450423 > 2 ^ 27`: the hypotheses of `pillai_effective_bound` and
    `pillai_effective_max_le` are satisfiable with a large `c`, and the conclusions hold there. -/
example : ∃ c x y : ℕ, 2 ^ 27 < c ∧ |(2 : ℤ) ^ x - 3 ^ y| = c ∧
    2 ^ x ≤ c * (11801 ^ 22890 * x ^ 14 + 1) ∧ max x y ≤ 2 * Nat.log 2 c + 640922 := by
  have h : |(2 : ℤ) ^ 29 - 3 ^ 18| = ((149450423 : ℕ) : ℤ) := by norm_num
  exact ⟨149450423, 29, 18, by norm_num, h,
    (pillai_effective_bound 149450423 (by norm_num) 29 18 h).1,
    pillai_effective_max_le 149450423 (by norm_num) 29 18 h⟩

/-- Non-vacuity of the workhorse with the abstract measure instantiated. -/
example : ∃ g x y : ℕ, 2 ^ 27 < g ∧ 2 ^ x ≤ 3 ^ y + g ∧ 3 ^ y ≤ 2 ^ x + g ∧
    LinearFormMeasure23 (11801 ^ 22890) 14 :=
  ⟨149450423, 29, 18, by norm_num, by norm_num, by norm_num, linearFormMeasure23_kappa14⟩

/-- Non-vacuity of the tight bounds at the same large witness (`c > 2 ^ 27`). -/
example : ∃ c x y : ℕ, 2 ^ 27 < c ∧ |(2 : ℤ) ^ x - 3 ^ y| = c ∧
    2 ^ x ≤ c * (15 * 10 ^ 55 * x ^ 14 + 1) ∧ max x y ≤ 2 * Nat.log 2 c + 376 := by
  have h : |(2 : ℤ) ^ 29 - 3 ^ 18| = ((149450423 : ℕ) : ℤ) := by norm_num
  exact ⟨149450423, 29, 18, by norm_num, h,
    (pillai_effective_bound_tight 149450423 (by norm_num) 29 18 h).1,
    pillai_effective_max_le_tight 149450423 (by norm_num) 29 18 h⟩

/-- Non-vacuity of the generic closed form: its hypotheses hold for the tight measure. -/
example : LinearFormMeasure23 (15 * 10 ^ 55) 14 ∧ 15 * 10 ^ 55 ≤ 2 ^ 187 ∧ 127 ≤ 187 :=
  ⟨linearFormMeasure23_kappa14_tight, kappa14_tight_const_le, by norm_num⟩

/-- Non-vacuity of the small-`c` classifications: every listed solution occurs. -/
example : |(2 : ℤ) ^ 0 - 3 ^ 1| = 2 ∧ |(2 : ℤ) ^ 2 - 3 ^ 0| = 3 ∧
    |(2 : ℤ) ^ 2 - 3 ^ 2| = 5 ∧ |(2 : ℤ) ^ 3 - 3 ^ 1| = 5 ∧ |(2 : ℤ) ^ 5 - 3 ^ 3| = 5 ∧
    |(2 : ℤ) ^ 1 - 3 ^ 2| = 7 ∧ |(2 : ℤ) ^ 3 - 3 ^ 0| = 7 ∧ |(2 : ℤ) ^ 4 - 3 ^ 2| = 7 := by
  norm_num

/-- Non-vacuity of the classification: all four solutions occur. -/
example : |(2 : ℤ) ^ 1 - 3 ^ 0| = 1 ∧ |(2 : ℤ) ^ 2 - 3 ^ 1| = 1 ∧
    |(2 : ℤ) ^ 1 - 3 ^ 1| = 1 ∧ |(2 : ℤ) ^ 3 - 3 ^ 2| = 1 := by
  norm_num

end CollatzAnalytic.EffectivePillai23

#print axioms CollatzAnalytic.EffectivePillai23.pillai_gap_lower
#print axioms CollatzAnalytic.EffectivePillai23.pillai_effective_bound
#print axioms CollatzAnalytic.EffectivePillai23.pillai_effective_max_le
#print axioms CollatzAnalytic.EffectivePillai23.pillai_one_classification
#print axioms CollatzAnalytic.EffectivePillai23.pillai_effective_bound_tight
#print axioms CollatzAnalytic.EffectivePillai23.pillai_max_le_of_measure
#print axioms CollatzAnalytic.EffectivePillai23.pillai_effective_max_le_tight
#print axioms CollatzAnalytic.EffectivePillai23.pillaiSmallCheck_381
#print axioms CollatzAnalytic.EffectivePillai23.pillai_le_seven_classification
#print axioms CollatzAnalytic.EffectivePillai23.pillai_two_classification
#print axioms CollatzAnalytic.EffectivePillai23.pillai_three_classification
#print axioms CollatzAnalytic.EffectivePillai23.pillai_five_classification
#print axioms CollatzAnalytic.EffectivePillai23.pillai_seven_classification
#print axioms CollatzAnalytic.EffectivePillai23.pillai_four_six_no_solution
