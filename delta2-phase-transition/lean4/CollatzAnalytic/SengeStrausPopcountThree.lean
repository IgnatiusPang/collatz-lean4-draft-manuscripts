/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SengeStrausTwoTwo

/-!
# Phase 74 Track C: Unconditional `{2, 3, ∞}` Closure of `popcount(3^x) ≤ 3`

Combines `2`-adic Lifting-The-Exponent (`v₂(3^x - 1) ≤ log₂(4x)`), `∞` top-digit size bounds,
and `EffectivePillai23.pillai_effective_bound_tight` (`15 * 10^55`, `κ = 14`) to close every
three-bit power of three unconditionally without any new axioms:

* `two_pow_dvd_three_pow_sub_one_le`: `1 ≤ x → 2 ^ b ∣ 3 ^ x - 1 → 2 ^ b ≤ 4 * x` (sharp, with
  `> 2^27` attainment witness `x = 2 ^ 28, b = 30`).
* `three_bits_eq_pow_three`: `1 ≤ b → b < a → 2 ^ a + 2 ^ b + 1 = 3 ^ x → a = 6 ∧ b = 4 ∧ x = 4`
  (reduces `a ≤ 325, b ≤ 10` by `pillai_effective_bound_tight` + LTE, closed on `x < 325` by
  a pure-kernel `by decide` certificate `checkRange_325_ok`).
* `popcount_three_pow_le_three_iff`: `popcount (3 ^ x) ≤ 3 ↔ x ∈ [0, 1, 2, 4]`.
* `popcount_two_mul_three_pow_le_three_iff`: `popcount (2 * 3 ^ x) ≤ 3 ↔ x ∈ [0, 1, 2, 4]`.
* `senge_straus_popcount_three_base3Sum_one_iff`:
  `popcount n ≤ 3 ∧ base3Sum n ≤ 1 ↔ n ∈ [0, 1, 3, 9, 81]`.
* `three_two_lsb_clamp`: `(B₂, B₃) = (3, 2)` solutions `2^a + 2^b + 2^c = 3^x + 3^y` (`c < b < a`,
  `y < x`) force `1 ≤ c ∧ c ≤ 2`.
* `(2, 4)` foil: `foil_24_popcount_le_three_unbounded` (`∀ N, ∃ k, N < 4^k ∧ popcount (4^k) ≤ 3`).
-/

namespace CollatzAnalytic.SengeStrausPopcountThree

open CollatzAnalytic.EffectivePillai23
open CollatzAnalytic.SengeStrausTwoTwo

/-! ## 1. Elementary `2`-adic LTE bound on `3 ^ x - 1` -/

private theorem three_pow_odd_val (x : ℕ) : 3 ^ x % 2 = 1 := by
  induction x with
  | zero => norm_num
  | succ x ih => rw [pow_succ]; omega

theorem three_pow_odd_mod_eight (k : ℕ) : 3 ^ (2 * k + 1) % 8 = 3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h : 3 ^ (2 * (k + 1) + 1) = 3 ^ (2 * k + 1) * 9 := by
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; norm_num
    rw [h]; omega

theorem three_pow_even_mod_four (k : ℕ) : 3 ^ (2 * k) % 4 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h : 3 ^ (2 * (k + 1)) = 3 ^ (2 * k) * 9 := by
      rw [mul_add, pow_add]; norm_num
    rw [h]; omega

/-- **Sharp `2`-adic LTE bound for `3^x - 1`:** `2^b ∣ 3^x - 1` with `1 ≤ x` forces `2^b ≤ 4 * x`. -/
theorem two_pow_dvd_three_pow_sub_one_le :
    ∀ x b : ℕ, 1 ≤ x → 2 ^ b ∣ 3 ^ x - 1 → 2 ^ b ≤ 4 * x := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro b hx hdvd
    have h3pos : 1 ≤ 3 ^ x := Nat.one_le_pow x 3 (by norm_num)
    rcases Nat.mod_two_eq_zero_or_one x with hxeven | hxodd
    · obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
      have hy_pos : 1 ≤ y := by omega
      have hy_lt : y < 2 * y := by omega
      have h3ypos : 1 ≤ 3 ^ y := Nat.one_le_pow y 3 (by norm_num)
      have hfac : 3 ^ (2 * y) - 1 = (3 ^ y - 1) * (3 ^ y + 1) := by
        have hsq : 3 ^ (2 * y) = 3 ^ y * 3 ^ y := by rw [two_mul, pow_add]
        zify [h3pos, h3ypos] at hsq ⊢
        linear_combination hsq
      rw [hfac] at hdvd
      rcases Nat.mod_two_eq_zero_or_one y with hyeven | hyodd
      · obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k := ⟨y / 2, by omega⟩
        have hmod4 := three_pow_even_mod_four k
        obtain ⟨w, hw⟩ : ∃ w, 3 ^ (2 * k) + 1 = 2 * w := ⟨(3 ^ (2 * k) + 1) / 2, by omega⟩
        have hw_odd : w % 2 = 1 := by omega
        rcases b with _ | b'
        · rw [pow_zero]; omega
        · have hdvd' : 2 ^ (b' + 1) ∣ 2 * ((3 ^ (2 * k) - 1) * w) := by
            rw [hw, mul_left_comm (3 ^ (2 * k) - 1) 2 w] at hdvd
            exact hdvd
          have hdvd_b' : 2 ^ b' ∣ (3 ^ (2 * k) - 1) * w := by
            obtain ⟨t, ht⟩ := hdvd'
            refine ⟨t, ?_⟩
            rw [pow_succ', mul_assoc] at ht
            exact Nat.eq_of_mul_eq_mul_left (by decide) ht
          have hcop : Nat.Coprime (2 ^ b') w :=
            Nat.Coprime.pow_left b' (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hw_odd))
          have hsub : 2 ^ b' ∣ 3 ^ (2 * k) - 1 := hcop.dvd_of_dvd_mul_right hdvd_b'
          have hih := ih (2 * k) hy_lt b' hy_pos hsub
          rw [pow_succ']
          omega
      · obtain ⟨k, rfl⟩ : ∃ k, y = 2 * k + 1 := ⟨y / 2, by omega⟩
        have hmod8 := three_pow_odd_mod_eight k
        obtain ⟨u, hu⟩ : ∃ u, 3 ^ (2 * k + 1) - 1 = 2 * u :=
          ⟨(3 ^ (2 * k + 1) - 1) / 2, by omega⟩
        obtain ⟨v, hv⟩ : ∃ v, 3 ^ (2 * k + 1) + 1 = 4 * v :=
          ⟨(3 ^ (2 * k + 1) + 1) / 4, by omega⟩
        have hu_odd : u % 2 = 1 := by omega
        have hv_odd : v % 2 = 1 := by omega
        have huv_odd : (u * v) % 2 = 1 := by rw [Nat.mul_mod, hu_odd, hv_odd]
        have hdvd8 : 2 ^ b ∣ 8 * (u * v) := by
          rw [hu, hv, show (2 * u) * (4 * v) = 8 * (u * v) by ring] at hdvd
          exact hdvd
        have hcop : Nat.Coprime (2 ^ b) (u * v) :=
          Nat.Coprime.pow_left b (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr huv_odd))
        have hdvd8' : 2 ^ b ∣ 8 := hcop.dvd_of_dvd_mul_right hdvd8
        have hle8 : 2 ^ b ≤ 8 := Nat.le_of_dvd (by decide) hdvd8'
        omega
    · obtain ⟨k, rfl⟩ : ∃ k, x = 2 * k + 1 := ⟨x / 2, by omega⟩
      have hmod8 := three_pow_odd_mod_eight k
      have hb_lt2 : b < 2 := by
        by_contra hb2
        have hb2' : 2 ≤ b := by omega
        have h4dvd : (4 : ℕ) ∣ 2 ^ b := by simpa using Nat.pow_dvd_pow 2 hb2'
        have h4 : 4 ∣ 3 ^ (2 * k + 1) - 1 := h4dvd.trans hdvd
        omega
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · norm_num; omega
      · norm_num; omega

/-- Sharpness witness above `2^27`: at `x = 2 ^ 28`, `2 ^ 30 ∣ 3 ^ (2 ^ 28) - 1` and
`2 ^ 30 = 4 * (2 ^ 28)`. -/
private theorem two_pow_add_two_dvd_three_pow_two_pow :
    ∀ r : ℕ, 1 ≤ r → 2 ^ (r + 2) ∣ 3 ^ (2 ^ r) - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have hpow : 3 ^ (2 ^ (r + 1)) = 3 ^ (2 ^ r) * 3 ^ (2 ^ r) := by
      rw [pow_succ, mul_two, pow_add]
    have h3pos : 1 ≤ 3 ^ (2 ^ r) := Nat.one_le_pow _ 3 (by norm_num)
    have h3sqpos : 1 ≤ 3 ^ (2 ^ (r + 1)) := Nat.one_le_pow _ 3 (by norm_num)
    have hfac : 3 ^ (2 ^ (r + 1)) - 1 = (3 ^ (2 ^ r) - 1) * (3 ^ (2 ^ r) + 1) := by
      zify [h3pos, h3sqpos] at hpow ⊢
      linear_combination hpow
    have hodd : 3 ^ (2 ^ r) % 2 = 1 := three_pow_odd_val _
    have h2 : 2 ∣ 3 ^ (2 ^ r) + 1 := ⟨(3 ^ (2 ^ r) + 1) / 2, by omega⟩
    rw [hfac, show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ]
    exact Nat.mul_dvd_mul ih h2

theorem two_pow_30_dvd_three_pow_two_pow_28_sub_one :
    ∃ x b : ℕ, 2 ^ 27 < x ∧ 2 ^ b ∣ 3 ^ x - 1 ∧ 2 ^ b = 4 * x :=
  ⟨2 ^ 28, 30, by norm_num, two_pow_add_two_dvd_three_pow_two_pow 28 (by decide), by norm_num⟩

/-! ## 2. `{2, 3, ∞}` Pillai + LTE cascade for `2 ^ a + 2 ^ b + 1 = 3 ^ x` -/

private theorem two_pow_succ_le_three_pow {a : ℕ} (ha : 2 ≤ a) : 2 ^ (a + 1) ≤ 3 ^ a := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    omega

private theorem lin_lt_two_pow_pop3 : ∀ L : ℕ, 9 ≤ L → 15 * L + 205 < 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

theorem three_bits_eq_pow_three_bounds {a b x : ℕ} (hb : 1 ≤ b) (hab : b < a)
    (h : 2 ^ a + 2 ^ b + 1 = 3 ^ x) :
    a ≤ 325 ∧ x ≤ 324 ∧ b ≤ 10 := by
  have ha2 : 2 ≤ a := by omega
  have hpow2 : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by decide) hab
  have hx_lt_a : x < a := by
    by_contra hxge
    have hle : a ≤ x := by omega
    have h3a : 3 ^ a ≤ 3 ^ x := Nat.pow_le_pow_right (by decide) hle
    have h2a1 : 2 ^ (a + 1) ≤ 3 ^ a := two_pow_succ_le_three_pow ha2
    have h2b : 2 ≤ 2 ^ b := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb
      simpa using this
    have hb_le : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) hab
    rw [pow_succ'] at h2a1 hb_le
    omega
  have hx1 : 1 ≤ x := by
    rcases Nat.eq_zero_or_pos x with rfl | hxp
    · have hp : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      have hpb : 2 ≤ 2 ^ b := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hb
        simpa using this
      norm_num at h
    · exact hxp
  have hdvd : 2 ^ b ∣ 3 ^ x - 1 := by
    refine ⟨2 ^ (a - b) + 1, ?_⟩
    have ha_split : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by
      rw [← pow_add]; congr 1; omega
    have h3eq : 3 ^ x = 2 ^ b * (2 ^ (a - b) + 1) + 1 := by
      rw [← h, ha_split]; ring
    exact Nat.sub_eq_of_eq_add h3eq
  have hlte : 2 ^ b ≤ 4 * x := two_pow_dvd_three_pow_sub_one_le x b hx1 hdvd
  have hgap_small : 2 ^ b + 1 ≤ 4 * a := by omega
  have habs : |(2 : ℤ) ^ a - 3 ^ x| = ↑(2 ^ b + 1) := by
    have hz : (2 : ℤ) ^ a + (2 : ℤ) ^ b + 1 = (3 : ℤ) ^ x := by exact_mod_cast h
    have heq : (2 : ℤ) ^ a - (3 : ℤ) ^ x = -(((2 ^ b + 1 : ℕ) : ℤ)) := by
      push_cast; linarith
    rw [heq, abs_neg, Nat.abs_cast]
    push_cast; rfl
  have hpil := (pillai_effective_bound_tight (2 ^ b + 1) (by omega) a x habs).1
  set L := Nat.log 2 a
  have ha0 : a ≠ 0 := by omega
  have hpow_le : 2 ^ L ≤ a := Nat.pow_log_le_self 2 ha0
  have halt : a < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) a
  have h4a_lt : 4 * a < 2 ^ (L + 3) := by
    rw [show L + 3 = (L + 1) + 2 by omega, pow_add]
    omega
  have hc1 : 2 ^ b + 1 ≤ 2 ^ (L + 3) := le_trans hgap_small h4a_lt.le
  have hc2 : 15 * 10 ^ 55 * a ^ 14 + 1 ≤ 2 ^ (14 * L + 202) := by
    have hpoly := poly_le_two_pow kappa14_tight_const_le a
    have hexp : 187 + 1 + 14 * (L + 1) = 14 * L + 202 := by omega
    simpa [L, hexp] using hpoly
  have h2a_le : 2 ^ a ≤ 2 ^ (15 * L + 205) := by
    calc 2 ^ a ≤ (2 ^ b + 1) * (15 * 10 ^ 55 * a ^ 14 + 1) := hpil
      _ ≤ 2 ^ (L + 3) * 2 ^ (14 * L + 202) := Nat.mul_le_mul hc1 hc2
      _ = 2 ^ (15 * L + 205) := by
        rw [← pow_add, show L + 3 + (14 * L + 202) = 15 * L + 205 by omega]
  have ha_le : a ≤ 15 * L + 205 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h2a_le
  have hL_le8 : L ≤ 8 := by
    by_contra hL9
    have hlt := lin_lt_two_pow_pop3 L (by omega)
    omega
  have ha_le325 : a ≤ 325 := by omega
  have hx_le324 : x ≤ 324 := by omega
  have hb_le10 : b ≤ 10 := by
    by_contra hb11
    have h2b11 : 2 ^ 11 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at h2b11
    omega
  exact ⟨ha_le325, hx_le324, hb_le10⟩

/-! ## 3. Pure-kernel `by decide` closure of `x ≤ 324` (`zero ofReduceBool`) -/

/-- Bounded halving extractor for pure-kernel `decide` verification. -/
def fastOdd : ℕ → ℕ → ℕ
  | 0, x => x
  | fuel + 1, x => if 0 < x ∧ x % 2 = 0 then fastOdd fuel (x / 2) else x

private theorem fastOdd_two_pow_mul_odd (f b u : ℕ) (hb : b ≤ f) (hu : u % 2 = 1) :
    fastOdd f (2 ^ b * u) = u := by
  induction b generalizing f with
  | zero =>
    rw [pow_zero, one_mul]
    cases f with
    | zero => rfl
    | succ f' =>
      simp only [fastOdd]
      have hne : ¬ (0 < u ∧ u % 2 = 0) := by omega
      simp [hne]
  | succ b ih =>
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hu_pos : 0 < u := by omega
    have h2pos : 0 < 2 ^ (b + 1) * u := Nat.mul_pos Nat.one_le_two_pow hu_pos
    have h2ev : (2 ^ (b + 1) * u) % 2 = 0 := by
      rw [pow_succ', mul_assoc]
      exact Nat.mul_mod_right 2 _
    have hdiv : (2 ^ (b + 1) * u) / 2 = 2 ^ b * u := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    simp only [fastOdd, h2pos, h2ev, and_self, ↓reduceIte, hdiv]
    exact ih f' (by omega)

/-- Incremental `p3 = 3^x` checker on `0 ≤ x < 325`: verifies no `x ≠ 4` has `3^x = 2^a + 2^b + 1`
(`1 ≤ b < a`, `b ≤ 10`, `a ≤ 325`). -/
def checkStep (x p3 : ℕ) : Bool :=
  if x == 4 then true
  else
    let q := fastOdd 11 (p3 - 1)
    !(Nat.ble 2 q && fastOdd 326 (q - 1) == 1)

def checkRange : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, x, p3 => checkStep x p3 && checkRange fuel (x + 1) (p3 * 3)

private theorem checkRange_sound (fuel start x : ℕ) (hx : start ≤ x) (hx_lt : x < start + fuel)
    (hc : checkRange fuel start (3 ^ start) = true) : checkStep x (3 ^ x) = true := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    simp only [checkRange, Bool.and_eq_true] at hc
    rcases Nat.eq_or_lt_of_le hx with rfl | hlt
    · exact hc.1
    · have hc2 := hc.2
      rw [← pow_succ] at hc2
      exact ih (start + 1) (by omega) (by omega) hc2

set_option maxRecDepth 200000 in
/-- Pure-kernel `by decide` certificate over `0 ≤ x < 325` (zero `ofReduceBool`). -/
theorem checkRange_325_ok : checkRange 325 0 1 = true := by decide

/-- **Complete three-bit power-of-three theorem (unconditional):**
the unique solution to `2 ^ a + 2 ^ b + 1 = 3 ^ x` with `1 ≤ b < a` is `64 + 16 + 1 = 81`. -/
theorem three_bits_eq_pow_three {a b x : ℕ} (hb : 1 ≤ b) (hab : b < a)
    (h : 2 ^ a + 2 ^ b + 1 = 3 ^ x) : a = 6 ∧ b = 4 ∧ x = 4 := by
  obtain ⟨ha325, hx324, hb10⟩ := three_bits_eq_pow_three_bounds hb hab h
  have hx_eq4 : x = 4 := by
    by_contra hne4
    have hstep := checkRange_sound 325 0 x (Nat.zero_le x) (by omega) checkRange_325_ok
    have hne4b : (x == 4) = false := beq_false_of_ne hne4
    have hfac : 3 ^ x - 1 = 2 ^ b * (2 ^ (a - b) + 1) := by
      have ha_split : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by rw [← pow_add]; congr 1; omega
      have h3eq : 3 ^ x = 2 ^ b * (2 ^ (a - b) + 1) + 1 := by
        rw [← h, ha_split]; ring
      exact Nat.sub_eq_of_eq_add h3eq
    have hu_odd : (2 ^ (a - b) + 1) % 2 = 1 := by
      obtain ⟨d, hd⟩ : ∃ d, a - b = d + 1 := ⟨a - b - 1, by omega⟩
      rw [hd, pow_succ']; omega
    have hq : fastOdd 11 (3 ^ x - 1) = 2 ^ (a - b) + 1 := by
      rw [hfac]
      exact fastOdd_two_pow_mul_odd 11 b (2 ^ (a - b) + 1) (by omega) hu_odd
    have hq_ge2 : 2 ≤ 2 ^ (a - b) + 1 := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ a - b)
      omega
    have hq1 : fastOdd 326 ((2 ^ (a - b) + 1) - 1) = 1 := by
      rw [Nat.add_sub_cancel, show 2 ^ (a - b) = 2 ^ (a - b) * 1 from (mul_one _).symm]
      exact fastOdd_two_pow_mul_odd 326 (a - b) 1 (by omega) (by decide)
    have hble : Nat.ble 2 (2 ^ (a - b) + 1) = true := Nat.ble_eq.mpr hq_ge2
    simp only [checkStep, hne4b, Bool.false_eq_true, ↓reduceIte, hq, hble, hq1, beq_self_eq_true,
      Bool.and_self, Bool.not_true] at hstep
  subst hx_eq4
  have h80 : 2 ^ a + 2 ^ b = 80 := by norm_num at h; omega
  have ha_le6 : a ≤ 6 := by
    by_contra ha7
    have h128 : 2 ^ 7 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    have hpb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    norm_num at h128; omega
  have ha_vals : a = 6 ∧ b = 4 := by
    rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6) with rfl | rfl | rfl | rfl | rfl <;>
      rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5) with rfl | rfl | rfl | rfl | rfl <;>
      norm_num at h80
    exact ⟨rfl, rfl⟩
  exact ⟨ha_vals.1, ha_vals.2, rfl⟩

/-! ## 4. Headline digit-function classifications, `(3, 2)` LSB clamp, and `(2, 4)` foil -/

private theorem popcount_odd_le_three {n : ℕ} (hodd : n % 2 = 1)
    (hp : CollatzLean.popcount n ≤ 3) :
    n = 1 ∨ (∃ a : ℕ, 1 ≤ a ∧ n = 2 ^ a + 1) ∨
      ∃ a b : ℕ, 1 ≤ b ∧ b < a ∧ n = 2 ^ a + 2 ^ b + 1 := by
  have hn_pos : 0 < n := by omega
  have hstep := CollatzLean.popcount_step n hn_pos
  have hdiv_le2 : CollatzLean.popcount (n / 2) ≤ 2 := by omega
  rcases Nat.eq_zero_or_pos (n / 2) with h0 | hdiv_pos
  · left; omega
  · right
    rcases isBinarySparseTwo_of_popcount_le_two hdiv_pos.ne' hdiv_le2 with ⟨k, hk⟩ | ⟨k, j, hjk, hk⟩
    · left
      refine ⟨k + 1, by omega, ?_⟩
      rw [pow_succ']; omega
    · right
      refine ⟨k + 1, j + 1, by omega, by omega, ?_⟩
      rw [pow_succ', pow_succ']; omega

/-- **Complete `{2, 3, ∞}` classification of `popcount (3^x) ≤ 3`:**
the only powers of `3` with at most three binary `1`-bits are `1, 3, 9, 81`. -/
theorem popcount_three_pow_le_three_iff (x : ℕ) :
    CollatzLean.popcount (3 ^ x) ≤ 3 ↔ x ∈ ([0, 1, 2, 4] : List ℕ) := by
  constructor
  · intro hp
    rcases popcount_odd_le_three (three_pow_odd_val x) hp with
      h1 | ⟨a, _, ha⟩ | ⟨a, b, hb, hab, habx⟩
    · rcases Nat.eq_zero_or_pos x with rfl | hxp
      · decide
      · have h3ge : 3 ≤ 3 ^ x := by
          have := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hxp
          simpa using this
        omega
    · have h21 := three_pow_eq_two_pow_add_one ha
      rcases h21 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    · obtain ⟨_, _, rfl⟩ := three_bits_eq_pow_three hb hab habx.symm
      decide
  · intro hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide

/-- Multiplying by `2` preserves `popcount`, so `popcount (2 * 3^x) ≤ 3 ↔ x ∈ [0, 1, 2, 4]`. -/
theorem popcount_two_mul_three_pow_le_three_iff (x : ℕ) :
    CollatzLean.popcount (2 * 3 ^ x) ≤ 3 ↔ x ∈ ([0, 1, 2, 4] : List ℕ) := by
  rw [CollatzLean.popcount_mul_two, popcount_three_pow_le_three_iff]

private theorem base3Sum_eq_zero_iff (n : ℕ) : CollatzLean.base3Sum n = 0 ↔ n = 0 := by
  constructor
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro h
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rfl
      · have hstep := CollatzLean.base3Sum_step hn
        have hn3 : n % 3 = 0 := by omega
        have hdiv : n / 3 = 0 := ih (n / 3) (by omega) (by omega)
        omega
  · rintro rfl; exact CollatzLean.base3Sum_zero

private theorem base3Sum_three_pow (k : ℕ) : CollatzLean.base3Sum (3 ^ k) = 1 := by
  induction k with
  | zero =>
    have h1 := CollatzLean.base3Sum_three_mul_add (n := 0) (r := 1) (by decide)
    simpa [CollatzLean.base3Sum_zero] using h1
  | succ k ih =>
    have hmul := CollatzLean.base3Sum_three_mul_add (n := 3 ^ k) (r := 0) (by decide)
    rw [pow_succ', add_zero] at *
    simpa [ih] using hmul

private theorem base3Sum_le_one_forms (n : ℕ) :
    n ≠ 0 → CollatzLean.base3Sum n ≤ 1 → ∃ x : ℕ, n = 3 ^ x := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hsum
    have hpos : 0 < n := Nat.pos_of_ne_zero hn
    have hstep := CollatzLean.base3Sum_step hpos
    rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h0 | h1 | h2
    · have hdiv_pos : n / 3 ≠ 0 := by omega
      obtain ⟨x, hx⟩ := ih (n / 3) (by omega) hdiv_pos (by omega)
      exact ⟨x + 1, by rw [pow_succ']; omega⟩
    · have hdiv_zero : n / 3 = 0 := (base3Sum_eq_zero_iff (n / 3)).1 (by omega)
      exact ⟨0, by rw [pow_zero]; omega⟩
    · omega

/-- **Extended Senge–Straus `(3, 1)` classification:**
`popcount n ≤ 3 ∧ base3Sum n ≤ 1 ↔ n ∈ [0, 1, 3, 9, 81]`. -/
theorem senge_straus_popcount_three_base3Sum_one_iff (n : ℕ) :
    (CollatzLean.popcount n ≤ 3 ∧ CollatzLean.base3Sum n ≤ 1) ↔
      n ∈ ([0, 1, 3, 9, 81] : List ℕ) := by
  constructor
  · rintro ⟨h2, h3⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · decide
    · obtain ⟨x, rfl⟩ := base3Sum_le_one_forms n hn.ne' h3
      have hx := (popcount_three_pow_le_three_iff x).1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
  · intro hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by rw [CollatzLean.base3Sum_zero]; omega⟩
    · have h0 := base3Sum_three_pow 0; norm_num at h0; exact ⟨by decide, by omega⟩
    · have h1 := base3Sum_three_pow 1; norm_num at h1; exact ⟨by decide, by omega⟩
    · have h2 := base3Sum_three_pow 2; norm_num at h2; exact ⟨by decide, by omega⟩
    · have h4 := base3Sum_three_pow 4; norm_num at h4; exact ⟨by decide, by omega⟩

/-- **LSB clamp for Senge–Straus `(B₂, B₃) = (3, 2)`:** any solution to
`2^a + 2^b + 2^c = 3^x + 3^y` (`c < b < a`, `y < x`) forces `1 ≤ c ∧ c ≤ 2`. -/
theorem three_two_lsb_clamp {a b c x y : ℕ} (hcb : c < b) (hba : b < a) (hyx : y < x)
    (h : 2 ^ a + 2 ^ b + 2 ^ c = 3 ^ x + 3 ^ y) : 1 ≤ c ∧ c ≤ 2 := by
  have hx_odd := three_pow_odd_val x
  have hy_odd := three_pow_odd_val y
  have h1c : 1 ≤ c := by
    by_contra hc0
    have hc_eq : c = 0 := by omega
    subst hc_eq
    have ha_ev : 2 ^ a % 2 = 0 := by
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [pow_succ']; omega
    have hb_ev : 2 ^ b % 2 = 0 := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [pow_succ']; omega
    norm_num at h; omega
  have hdvd : 2 ^ c ∣ 3 ^ (x - y) + 1 := by
    have ha_eq : 2 ^ a = 2 ^ c * 2 ^ (a - c) := by rw [← pow_add]; congr 1; omega
    have hb_eq : 2 ^ b = 2 ^ c * 2 ^ (b - c) := by rw [← pow_add]; congr 1; omega
    have hx_eq : 3 ^ x = 3 ^ y * 3 ^ (x - y) := by rw [← pow_add]; congr 1; omega
    have hmul : 2 ^ c * (2 ^ (a - c) + 2 ^ (b - c) + 1) = 3 ^ y * (3 ^ (x - y) + 1) := by
      rw [mul_add, mul_add, mul_one, ← ha_eq, ← hb_eq, mul_add, mul_one, ← hx_eq]
      exact h
    have hcop : Nat.Coprime (2 ^ c) (3 ^ y) := Nat.Coprime.pow c y (by norm_num)
    exact hcop.dvd_of_dvd_mul_left ⟨2 ^ (a - c) + 2 ^ (b - c) + 1, hmul.symm⟩
  exact ⟨h1c, two_pow_dvd_three_pow_add_one hdvd⟩

/-- **Foil (`(2, 4)` base dependence):** `popcount (4 ^ k) = 1 ≤ 3` for all `k`, so the
`{2, 3, ∞}` finiteness theorem genuinely relies on `(2, 3)` multiplicative independence. -/
theorem foil_24_popcount_le_three_unbounded :
    ∀ N : ℕ, ∃ k : ℕ, N < 4 ^ k ∧ CollatzLean.popcount (4 ^ k) ≤ 3 := by
  intro N
  obtain ⟨n, hNn, _, ⟨k, rfl⟩, hpc⟩ := foil_24_single_digit_unbounded N
  exact ⟨k, hNn, by omega⟩

/-! ## 5. Non-vacuity witnesses (`> 2^27` where relevant, and positive instantiations) -/

example : CollatzLean.popcount (3 ^ 4) ≤ 3 ∧ CollatzLean.base3Sum (3 ^ 4) ≤ 1 := by
  exact (senge_straus_popcount_three_base3Sum_one_iff (3 ^ 4)).2 (by decide)

example : 1 ≤ 2 ∧ 2 ≤ 2 ∧ 2 ^ 4 + 2 ^ 3 + 2 ^ 2 = 3 ^ 3 + 3 ^ 0 :=
  ⟨(three_two_lsb_clamp (a := 4) (b := 3) (c := 2) (x := 3) (y := 0)
    (by decide) (by decide) (by decide) (by decide)).1,
   (three_two_lsb_clamp (a := 4) (b := 3) (c := 2) (x := 3) (y := 0)
    (by decide) (by decide) (by decide) (by decide)).2, by decide⟩

example : ∃ x b : ℕ, 2 ^ 27 < x ∧ 2 ^ b ∣ 3 ^ x - 1 ∧ 2 ^ b = 4 * x ∧ 2 ^ b ≤ 4 * x := by
  obtain ⟨x, b, hx, hdvd, heq⟩ := two_pow_30_dvd_three_pow_two_pow_28_sub_one
  exact ⟨x, b, hx, hdvd, heq, two_pow_dvd_three_pow_sub_one_le x b (by omega) hdvd⟩

end CollatzAnalytic.SengeStrausPopcountThree

#print axioms CollatzAnalytic.SengeStrausPopcountThree.two_pow_dvd_three_pow_sub_one_le
#print axioms CollatzAnalytic.SengeStrausPopcountThree.two_pow_30_dvd_three_pow_two_pow_28_sub_one
#print axioms CollatzAnalytic.SengeStrausPopcountThree.three_bits_eq_pow_three_bounds
#print axioms CollatzAnalytic.SengeStrausPopcountThree.checkRange_325_ok
#print axioms CollatzAnalytic.SengeStrausPopcountThree.three_bits_eq_pow_three
#print axioms CollatzAnalytic.SengeStrausPopcountThree.popcount_three_pow_le_three_iff
#print axioms CollatzAnalytic.SengeStrausPopcountThree.popcount_two_mul_three_pow_le_three_iff
#print axioms CollatzAnalytic.SengeStrausPopcountThree.senge_straus_popcount_three_base3Sum_one_iff
#print axioms CollatzAnalytic.SengeStrausPopcountThree.three_two_lsb_clamp
#print axioms CollatzAnalytic.SengeStrausPopcountThree.foil_24_popcount_le_three_unbounded
