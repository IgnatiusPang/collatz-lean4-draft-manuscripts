/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SumsetAvoidanceEquipartitionAndCarryWordCollapseBase

/-!
# Sumset-Avoidance `#615` Equipartition & Carry-Word Collapse (`SB #696` Core)

Unconditional, non-closing (`collatz_conjecture_closed = false`; zero `sorryAx`, zero
`Lean.ofReduceBool`, zero `maxHeartbeats` overrides; pure Mathlib + `#696` Base, zero
legacy `#613`/`#614`/`#689` hub imports) formalisation of Wall 1C (`DE-0509` / `DE-0511`):

1. Exact non-covariant LSB carry identities (`carryWordT_xor_identity`,
   `carryWordT_plus_one_eq`, `carryWordT_and_Q_mod_four_eq_three`).
2. Refined `S_L^{add}` avoidance (`c ≡ 1 mod 8 → {6} mod 8`, `c ≡ 5 mod 16 → {10, 14} mod 16`,
   and sharpness witness `c = 13 → {2, 6, 10, 14} mod 16`).
3. Delayed `k = 7` `u_y1` sumset-avoidance theorem (`ballotPrefix8Y1Set_card_and_avoids_zero`,
   `strict_ballot_prefix8_y1_mem_S7`, `uy1_odd_freq_equipartition_all_L_all_odd_c`).
4. Sharpness witness (`sumset_nonavoidance_sharpness_witness`) and principal bundle
   `sumset_avoidance_equipartition_and_carry_word_collapse_core`.
-/

namespace CollatzAnalytic.SumsetAvoidanceEquipartitionAndCarryWordCollapseCore

open scoped BigOperators
open CollatzAnalytic.SumsetAvoidanceEquipartitionAndCarryWordCollapseBase

/-! ## 1. Exact Non-Covariant Binary Carry-Word Identities -/
private lemma nat_testBit_eq_mod (n j : ℕ) : n.testBit j = ((n / 2 ^ j) % 2 == 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  rcases (show (n / 2 ^ j) % 2 = 0 ∨ (n / 2 ^ j) % 2 = 1 by omega) with h | h <;> simp [h]

private lemma testBit_add_two_pow_of_lt {a n j : ℕ} (ha : a < 2 ^ n) :
    (a + 2 ^ n).testBit j = if j < n then a.testBit j else decide (j = n) := by
  rw [nat_testBit_eq_mod, nat_testBit_eq_mod]
  by_cases hlt : j < n
  · simp only [hlt, ↓reduceIte]
    have hsplit : 2 ^ n = 2 ^ (n - j) * 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hlt.le]
    have hdiv : (a + 2 ^ n) / 2 ^ j = a / 2 ^ j + 2 ^ (n - j) := by
      rw [hsplit, Nat.add_mul_div_right _ _ (by positivity)]
    rw [hdiv, Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega)), add_zero, Nat.mod_mod]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : j = n
    · subst heq; rw [Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt ha]; simp
    · have hsum_lt : a + 2 ^ n < 2 ^ j :=
        calc a + 2 ^ n < 2 ^ n + 2 ^ n := Nat.add_lt_add_right ha _
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.div_eq_of_lt hsum_lt]; simp [heq]

private lemma carryBitT_eq_div (j x c : ℕ) :
    carryBitT j x c = (x % 2 ^ j + c % 2 ^ j) / 2 ^ j := by
  induction j with
  | zero => simp [carryBitT, Nat.mod_one]
  | succ j ih =>
      rw [carryBitT, ih, pow_succ, Nat.mod_mul, Nat.mod_mul]
      have h2j : 0 < 2 ^ j := by positivity
      have hsum : x % 2 ^ j + 2 ^ j * ((x / 2 ^ j) % 2) + (c % 2 ^ j + 2 ^ j * ((c / 2 ^ j) % 2)) =
          (x % 2 ^ j + c % 2 ^ j) + ((x / 2 ^ j) % 2 + (c / 2 ^ j) % 2) * 2 ^ j := by ring
      rw [hsum, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ h2j]
      congr 1; omega

private lemma carryBitT_le_one (j x c : ℕ) : carryBitT j x c ≤ 1 := by
  rw [carryBitT_eq_div]
  have hx := Nat.mod_lt x (show 0 < 2 ^ j by positivity)
  have hc := Nat.mod_lt c (show 0 < 2 ^ j by positivity)
  exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega))

private lemma carryWordT_lt_pow (L x c : ℕ) : carryWordT L x c < 2 ^ L := by
  induction L with
  | zero => simp [carryWordT]
  | succ L ih =>
      rw [carryWordT, pow_succ]; have hbit := carryBitT_le_one (L + 1) x c; nlinarith

private lemma testBit_carryWordT (L x c j : ℕ) :
    (carryWordT L x c).testBit j = (if j < L then carryBitT (j + 1) x c == 1 else false) := by
  induction L with
  | zero => simp [carryWordT]
  | succ L ih =>
      rw [carryWordT]
      have hlt := carryWordT_lt_pow L x c
      have hbit := carryBitT_le_one (L + 1) x c
      have hadd : (carryWordT L x c + carryBitT (L + 1) x c * 2 ^ L).testBit j =
          if j < L then (carryWordT L x c).testBit j
          else if j = L then carryBitT (L + 1) x c == 1 else false := by
        interval_cases hb : carryBitT (L + 1) x c
        · simp only [zero_mul, add_zero]
          split_ifs with h1 h2
          · rfl
          · subst h2; simpa using Nat.testBit_lt_two_pow hlt
          · exact Nat.testBit_lt_two_pow
              (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
        · simp only [one_mul, testBit_add_two_pow_of_lt hlt]
          split_ifs with h1 h2 <;> simp_all
      rw [hadd, ih]
      by_cases h1 : j < L
      · simp [h1, show j < L + 1 by omega]
      · by_cases h2 : j = L
        · subst h2; simp
        · simp [h1, h2, show ¬ j < L + 1 by omega]

/-- Exact non-covariant LSB carry identity: `x ^^^ c ^^^ (x + c) ≡ 2 T_L(x; c) (mod 2^L)`. -/
theorem carryWordT_xor_identity (L x c : ℕ) :
    ((x ^^^ c ^^^ ((x + c) % 2 ^ L)) % 2 ^ L) = (2 * carryWordT L x c) % 2 ^ L := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hj : j < L
  · simp only [hj, decide_true, Bool.true_and, Nat.testBit_xor, Nat.testBit_mod_two_pow]
    cases j with
    | zero =>
        simp only [Nat.testBit_zero]
        have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
        rw [show (2 * carryWordT L x c) % 2 = 0 by omega]
        rcases hx with hx | hx <;> rcases hc with hc | hc <;>
          simp [hx, hc, show (x + c) % 2 = (x % 2 + c % 2) % 2 by omega]
    | succ j =>
        have hshift : (2 * carryWordT L x c).testBit (j + 1) = (carryWordT L x c).testBit j := by
          rw [nat_testBit_eq_mod, nat_testBit_eq_mod, pow_succ', ← Nat.div_div_eq_div_mul,
            Nat.mul_div_cancel_left _ (by norm_num)]
        rw [hshift, testBit_carryWordT, ite_eq_left (by omega : j < L)]
        have hadd_bit : (x + c).testBit (j + 1) =
            xor (xor (x.testBit (j + 1)) (c.testBit (j + 1))) (carryBitT (j + 1) x c == 1) := by
          rw [carryBitT_eq_div, nat_testBit_eq_mod, nat_testBit_eq_mod, nat_testBit_eq_mod]
          have hdiv_add : (x + c) / 2 ^ (j + 1) =
              x / 2 ^ (j + 1) + c / 2 ^ (j + 1) +
                (x % 2 ^ (j + 1) + c % 2 ^ (j + 1)) / 2 ^ (j + 1) := by
            have h2p : 0 < 2 ^ (j + 1) := by positivity
            have hsplit : x + c = (x % 2 ^ (j + 1) + c % 2 ^ (j + 1)) +
                (x / 2 ^ (j + 1) + c / 2 ^ (j + 1)) * 2 ^ (j + 1) := by
              have hdx := Nat.mod_add_div x (2 ^ (j + 1))
              have hdc := Nat.mod_add_div c (2 ^ (j + 1)); linarith
            rw [hsplit, Nat.add_mul_div_right _ _ h2p]; omega
          rw [hdiv_add]
          set a := x / 2 ^ (j + 1); set b := c / 2 ^ (j + 1)
          set k := (x % 2 ^ (j + 1) + c % 2 ^ (j + 1)) / 2 ^ (j + 1)
          have hk : k ≤ 1 := by
            dsimp only [k]; rw [← carryBitT_eq_div]; exact carryBitT_le_one (j + 1) x c
          have hm : (a + b + k) % 2 = (a % 2 + b % 2 + k) % 2 := by omega
          rw [hm]; interval_cases k <;>
            rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha <;>
            rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hb | hb <;>
            simp [ha, hb]
        rw [hadd_bit]
        cases x.testBit (j + 1) <;> cases c.testBit (j + 1) <;>
          cases (carryBitT (j + 1) x c == 1) <;> rfl
  · simp [hj]

/-- Exact `c = 1` carry avalanche collapse: `T_L(x; 1) = (2^{v_2(x + 1)} - 1) % 2^L`. -/
theorem carryWordT_plus_one_eq (L x : ℕ) :
    carryWordT L x 1 = (2 ^ padicValNat 2 (x + 1) - 1) % 2 ^ L := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply Nat.eq_of_testBit_eq; intro j
  rw [testBit_carryWordT, Nat.testBit_mod_two_pow]
  by_cases hj : j < L
  · simp only [hj, ↓reduceIte, decide_true, Bool.true_and]
    have hcb : carryBitT (j + 1) x 1 = 1 ↔ 2 ^ (j + 1) ∣ (x + 1) := by
      have h2pos : 0 < 2 ^ (j + 1) := by positivity
      have h2ge2 : 2 ≤ 2 ^ (j + 1) := by
        simpa using Nat.pow_le_pow_right (n := 2) (by norm_num) (show 1 ≤ j + 1 by omega)
      rw [carryBitT_eq_div, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ (j + 1))]
      have hxlt := Nat.mod_lt x h2pos
      constructor
      · intro h
        have hge : 2 ^ (j + 1) ≤ x % 2 ^ (j + 1) + 1 := by
          by_contra hc; push Not at hc; rw [Nat.div_eq_of_lt hc] at h; omega
        have hdm := Nat.div_add_mod x (2 ^ (j + 1))
        exact ⟨x / 2 ^ (j + 1) + 1, by nlinarith⟩
      · rintro ⟨q, hq⟩
        have hqpos : 1 ≤ q := by
          by_contra h0
          have hq0 : q = 0 := by omega
          subst hq0; omega
        have hxm : x % 2 ^ (j + 1) = 2 ^ (j + 1) - 1 := by
          have heq : x = (2 ^ (j + 1) - 1) + 2 ^ (j + 1) * (q - 1) := by
            have hmul : 2 ^ (j + 1) * (q - 1) + 2 ^ (j + 1) = 2 ^ (j + 1) * q := by
              cases q with | zero => omega | succ q' => simp [mul_add]
            omega
          rw [heq, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega : 2 ^ (j + 1) - 1 < 2 ^ (j + 1))]
        rw [hxm, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ (j + 1)), Nat.div_self h2pos]
    have hpow_dvd : 2 ^ (j + 1) ∣ (x + 1) ↔ j < padicValNat 2 (x + 1) := by
      rw [Nat.padicValNat_def, multiplicity_dvd_iff_le (by omega : x + 1 ≠ 0)]; omega
    rw [Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, hcb, hpow_dvd]
  · simp [hj]

/-- Exact `mod 4` carry locking: `T_L(x; c) % 4 = 3` (`c ≡ 1 mod 4`) and
`Q_L(x; c) % 4 = 3` (all odd `c`) whenever `x ≡ 3 mod 4` and `L ≥ 2`. -/
theorem carryWordT_and_Q_mod_four_eq_three (L x c : ℕ) (hL : 2 ≤ L) (hx : x % 4 = 3) :
    (c % 4 = 1 → carryWordT L x c % 4 = 3) ∧
    (c % 2 = 1 → ternaryCarryWordQ L x c % 4 = 3) := by
  have hT_stab : ∀ k : ℕ, 2 ≤ k → carryWordT k x c % 4 = carryWordT 2 x c % 4 := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
        by_cases hk2 : k < 2
        · have hk1 : k = 1 := by omega
          subst hk1; rfl
        · have h4 : 4 ∣ 2 ^ k := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)
          rw [carryWordT, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h4,
            mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod, ih (by omega)]
  have hQ_stab : ∀ k : ℕ, 2 ≤ k → ternaryCarryWordQ k x c % 4 = ternaryCarryWordQ 2 x c % 4 := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
        by_cases hk2 : k < 2
        · have hk1 : k = 1 := by omega
          subst hk1; rfl
        · rw [ternaryCarryWordQ]
          have h4 : 4 ∣ 2 ^ k := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact pow_dvd_pow 2 (by omega)
          split_ifs
          · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h4, add_zero, Nat.mod_mod, ih (by omega)]
          · rw [add_zero, ih (by omega)]
  constructor
  · intro hc; rw [hT_stab L hL]
    simp [carryWordT, carryBitT, show x % 2 = 1 by omega, show (x / 2) % 2 = 1 by omega,
      show c % 2 = 1 by omega, show (c / 2) % 2 = 0 by omega]
  · intro hc; rw [hQ_stab L hL]
    rcases (show (c / 2) % 2 = 0 ∨ (c / 2) % 2 = 1 by omega) with h | h <;>
      simp [ternaryCarryWordQ, carryStateQ, show x % 2 = 1 by omega,
        show (x / 2) % 2 = 1 by omega, hc, h]

/-- Refined `S_L^{add}` avoidance (`c ≡ 1 mod 8 → {6} mod 8`, `c ≡ 5 mod 16 → {10, 14} mod 16`)
plus sharpness witness `c = 13 → {2, 6, 10, 14} mod 16` where `2 + 14 ≡ 0 mod 16`. -/
theorem sAddWord_mod8_and_mod16_avoidance (L x c : ℕ) (hL : 4 ≤ L) (hx : x % 4 = 3) :
    (c % 8 = 1 → sAddWord L x c % 8 = 6) ∧
    (c % 16 = 5 → sAddWord L x c % 16 = 10 ∨ sAddWord L x c % 16 = 14) ∧
    (∀ y ∈ ({2, 6, 10, 14} : Finset ℕ), ∃ u : ℕ, u % 4 = 3 ∧ u < 16 ∧ sAddWord 4 u 13 % 16 = y) := by
  have hT_mod : ∀ m k : ℕ, m ≤ k → carryWordT k x c % 2 ^ m = carryWordT m x c % 2 ^ m := by
    intro m k hmk; induction k with
    | zero =>
        have hm0 : m = 0 := by omega
        subst hm0; rfl
    | succ k ih =>
        by_cases h : m = k + 1
        · subst h; rfl
        · rw [carryWordT, Nat.add_mod, Nat.mul_mod,
            Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : m ≤ k)),
            mul_zero, Nat.zero_mod, add_zero, Nat.mod_mod, ih (by omega)]
  have hs_mod : ∀ m : ℕ, m ≤ L → sAddWord L x c % 2 ^ m = (x + carryWordT m x c) % 2 ^ m := by
    intro m hm
    rw [sAddWord, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hm), Nat.add_mod, hT_mod m L hm, ← Nat.add_mod]
  constructor
  · intro hc; rw [show (8 : ℕ) = 2 ^ 3 by norm_num, hs_mod 3 (by omega)]
    rcases (show (x / 4) % 2 = 0 ∨ (x / 4) % 2 = 1 by omega) with h | h <;>
      simp [carryWordT, carryBitT, show x % 2 = 1 by omega, show (x / 2) % 2 = 1 by omega, h,
        show c % 2 = 1 by omega, show (c / 2) % 2 = 0 by omega, show (c / 4) % 2 = 0 by omega] <;> omega
  constructor
  · intro hc; rw [show (16 : ℕ) = 2 ^ 4 by norm_num, hs_mod 4 hL]
    rcases (show (x / 4) % 2 = 0 ∨ (x / 4) % 2 = 1 by omega) with h2 | h2 <;>
      rcases (show (x / 8) % 2 = 0 ∨ (x / 8) % 2 = 1 by omega) with h3 | h3 <;>
      simp [carryWordT, carryBitT, show x % 2 = 1 by omega, show (x / 2) % 2 = 1 by omega, h2, h3,
        show c % 2 = 1 by omega, show (c / 2) % 2 = 0 by omega,
        show (c / 4) % 2 = 1 by omega, show (c / 8) % 2 = 0 by omega] <;> omega
  · intro y hy
    fin_cases hy
    · exact ⟨3, by norm_num, by norm_num, by decide⟩
    · exact ⟨7, by norm_num, by norm_num, by decide⟩
    · exact ⟨11, by norm_num, by norm_num, by decide⟩
    · exact ⟨15, by norm_num, by norm_num, by decide⟩

/-! ## 2. Delayed `k = 7` `u_y1` Sumset-Avoidance Theorem -/
private def ballotPrefix8Y1NatList : List ℕ :=
  [9, 27, 31, 39, 41, 47, 55, 63, 71, 79, 91, 95, 103, 105, 107, 111, 121, 123, 127]
private lemma ballotPrefix8Y1NatList_avoids_zero :
    ballotPrefix8Y1NatList.all (fun a =>
      ballotPrefix8Y1NatList.all (fun b => decide ((a + b) % 128 ≠ 0))) = true := by decide

/-- Exact kernel check: the `19`-element prefix-8 set `S_7` avoids `0` in `S_7 + S_7 mod 128`. -/
theorem ballotPrefix8Y1Set_card_and_avoids_zero :
    ballotPrefix8Y1Set.card = 19 ∧ SumsetAvoidsZero 128 ballotPrefix8Y1Set := by
  refine ⟨by decide, fun a ha b hb h0 => ?_⟩
  have hmem : ∀ z ∈ ballotPrefix8Y1Set, z.val ∈ ballotPrefix8Y1NatList := by
    intro z hz
    simp only [ballotPrefix8Y1Set, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcheck := List.all_eq_true.mp
    (List.all_eq_true.mp ballotPrefix8Y1NatList_avoids_zero a.val (hmem a ha)) b.val (hmem b hb)
  exact decide_eq_true_iff.mp hcheck (by rw [← ZMod.val_add, h0, ZMod.val_zero])

private def onesMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => onesMask k m + if m.testBit k then 1 else 0
private def wordCMask : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => if m.testBit k then 3 * wordCMask k m + 2 ^ k else wordCMask k m
private def isStrictBallotMask (L m : ℕ) : Bool :=
  (List.range L).all fun i => decide (2 ^ (i + 1) < 3 ^ onesMask (i + 1) m)
private def prefix8Z8Mask (m : ℕ) : ℕ :=
  ((256 - wordCMask 8 m % 256) * (171 ^ onesMask 8 m % 256)) % 256
private def prefix8Y1Mask (m : ℕ) : ℕ :=
  ((3 * prefix8Z8Mask m + 1) / 2) % 128
private def ballotOkMask (m : ℕ) : Bool :=
  !isStrictBallotMask 8 m ||
    (prefix8Z8Mask m % 4 == 3 && ballotPrefix8Y1NatList.contains (prefix8Y1Mask m))

private lemma ballot_forces_mod4_eq_3 {m : ℕ} (h : isStrictBallotMask 8 m = true) :
    m % 4 = 3 := by
  have hall := List.all_eq_true.mp h
  have h1 := decide_eq_true_iff.mp (hall 0 (by decide))
  have h2 := decide_eq_true_iff.mp (hall 1 (by decide))
  simp only [onesMask, Nat.zero_add, Nat.testBit_zero] at h1 h2
  have hb0 : m % 2 = 1 := by by_contra hc; simp [show m % 2 = 0 by omega] at h1
  have hb1 : m.testBit 1 = true := by
    cases htb : m.testBit 1 with | false => simp [hb0, htb] at h2 | true => rfl
  rw [nat_testBit_eq_mod, beq_iff_eq] at hb1; omega

private lemma prefix8_shard0 :
    (List.range 32).all (fun k => ballotOkMask (3 + 4 * k)) = true := by decide

private lemma prefix8_shard1 :
    (List.range 32).all (fun k => ballotOkMask (3 + 4 * (k + 32))) = true := by decide

private lemma prefix8_all_ok {m : ℕ} (hm : m < 256) (hb : isStrictBallotMask 8 m = true) :
    prefix8Z8Mask m % 4 = 3 ∧ prefix8Y1Mask m ∈ ballotPrefix8Y1NatList := by
  have hmod := ballot_forces_mod4_eq_3 hb
  set k := m / 4
  have hok : ballotOkMask m = true := by
    rw [show m = 3 + 4 * k by omega]
    by_cases h32 : k < 32
    · exact List.all_eq_true.mp prefix8_shard0 k (List.mem_range.mpr h32)
    · simpa [show k - 32 + 32 = k by omega] using
        List.all_eq_true.mp prefix8_shard1 (k - 32) (List.mem_range.mpr (by omega))
  simp only [ballotOkMask, hb, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem] at hok
  exact hok

private def wordMask (L : ℕ) (w : Fin L → Bool) : ℕ :=
  (List.range 8).foldl (fun acc i => acc + if extFinWord w i then 2 ^ i else 0) 0

private lemma testBit_wordMask {L : ℕ} (w : Fin L → Bool) :
    wordMask L w < 256 ∧ ∀ i < 8, (wordMask L w).testBit i = extFinWord w i := by
  have haux : ∀ n : ℕ,
      (List.range n).foldl (fun acc j => acc + if extFinWord w j then 2 ^ j else 0) 0 < 2 ^ n ∧
      ∀ j < n,
        ((List.range n).foldl (fun acc r => acc + if extFinWord w r then 2 ^ r else 0) 0).testBit j =
          extFinWord w j := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
        obtain ⟨hlt, htb⟩ := ih
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        refine ⟨by rw [pow_succ]; split_ifs <;> omega, fun j hj => ?_⟩
        cases hb : extFinWord w n
        · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          by_cases hjn : j < n
          · exact htb j hjn
          · have hj_eq : j = n := by omega
            subst hj_eq; exact (Nat.testBit_lt_two_pow hlt).trans hb.symm
        · simp only [↓reduceIte, testBit_add_two_pow_of_lt hlt]
          by_cases hjn : j < n
          · simp only [hjn, ↓reduceIte]; exact htb j hjn
          · have hj_eq : j = n := by omega
            subst hj_eq; simp [hb]
  exact haux 8

private lemma onesMask_eq_prefixOnes {L : ℕ} (w : Fin L → Bool) (k : ℕ) (hk : k ≤ 8) :
    onesMask k (wordMask L w) = prefixOnes k (extFinWord w) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [onesMask, prefixOnes, ih (by omega), (testBit_wordMask w).2 k (by omega)]

private lemma wordCMask_eq_prefixWordC {L : ℕ} (w : Fin L → Bool) (k : ℕ) (hk : k ≤ 8) :
    wordCMask k (wordMask L w) = prefixWordC k (extFinWord w) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordCMask, prefixWordC, ih (by omega), (testBit_wordMask w).2 k (by omega)]

private lemma zPreimageC_one_prefix8_congr {L : ℕ} (hL : 8 ≤ L) (w : Fin L → Bool) :
    ZMod.castHom (pow_dvd_pow 2 hL) (ZMod 256) (zPreimageC L 1 w) =
      (prefix8Z8Mask (wordMask L w) : ZMod 256) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have h3unit : IsUnit ((3 ^ prefixOnes L (extFinWord w) : ℕ) : ZMod (2 ^ L)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((by decide : Nat.Coprime 3 2).pow _ _)
  have h3unit256 : IsUnit ((3 ^ prefixOnes L (extFinWord w) : ℕ) : ZMod 256) := by
    rw [show (256 : ℕ) = 2 ^ 8 by norm_num]
    exact (ZMod.isUnit_iff_coprime _ _).mpr ((by decide : Nat.Coprime 3 2).pow _ _)
  have hzL : ((3 ^ prefixOnes L (extFinWord w) : ℕ) : ZMod (2 ^ L)) * zPreimageC L 1 w =
      -((prefixWordC L (extFinWord w) : ℕ) : ZMod (2 ^ L)) := by
    simp only [zPreimageC, one_mul]
    rw [mul_comm _ ((_ : ZMod (2 ^ L))⁻¹), ← mul_assoc, ZMod.mul_inv_of_unit _ h3unit, one_mul]
  have hproj := congrArg (ZMod.castHom (pow_dvd_pow 2 hL) (ZMod 256)) hzL
  simp only [map_mul, map_neg, map_natCast] at hproj
  have hrel : ∀ k : ℕ, 8 ≤ k →
      ((3 ^ prefixOnes k (extFinWord w) : ℕ) : ZMod 256) *
        (prefix8Z8Mask (wordMask L w) : ZMod 256) =
      -((prefixWordC k (extFinWord w) : ℕ) : ZMod 256) := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
        by_cases hk8 : k = 7
        · subst hk8
          rw [prefix8Z8Mask, onesMask_eq_prefixOnes w 8 le_rfl, wordCMask_eq_prefixWordC w 8 le_rfl]
          have h171 : (3 : ZMod 256) * 171 = 1 := by decide
          have hpow : ((3 ^ prefixOnes 8 (extFinWord w) : ℕ) : ZMod 256) *
              ((171 ^ prefixOnes 8 (extFinWord w) % 256 : ℕ) : ZMod 256) = 1 := by
            rw [ZMod.natCast_mod]; push_cast; rw [← mul_pow, h171, one_pow]
          have hneg : ((256 - prefixWordC 8 (extFinWord w) % 256 : ℕ) : ZMod 256) =
              -((prefixWordC 8 (extFinWord w) : ℕ) : ZMod 256) := by
            rw [Nat.cast_sub (Nat.mod_lt _ (by norm_num)).le,
              show ((256 : ℕ) : ZMod 256) = 0 by decide, zero_sub, ZMod.natCast_mod]
          rw [ZMod.natCast_mod, Nat.cast_mul]
          calc ((3 ^ prefixOnes 8 (extFinWord w) : ℕ) : ZMod 256) *
                (((256 - prefixWordC 8 (extFinWord w) % 256 : ℕ) : ZMod 256) *
                  ((171 ^ prefixOnes 8 (extFinWord w) % 256 : ℕ) : ZMod 256))
              = ((256 - prefixWordC 8 (extFinWord w) % 256 : ℕ) : ZMod 256) *
                  (((3 ^ prefixOnes 8 (extFinWord w) : ℕ) : ZMod 256) *
                    ((171 ^ prefixOnes 8 (extFinWord w) % 256 : ℕ) : ZMod 256)) := by ring
            _ = -((prefixWordC 8 (extFinWord w) : ℕ) : ZMod 256) := by rw [hpow, mul_one, hneg]
        · have hih := ih (by omega)
          rw [prefixOnes, prefixWordC]
          cases extFinWord w k
          · simpa only [Bool.false_eq_true, ↓reduceIte, add_zero] using hih
          · simp only [↓reduceIte, pow_succ, Nat.cast_mul, Nat.cast_add]
            have h2k : ((2 ^ k : ℕ) : ZMod 256) = 0 :=
              (ZMod.natCast_eq_zero_iff _ _).mpr
                (by rw [show (256 : ℕ) = 2 ^ 8 by norm_num]; exact pow_dvd_pow 2 (by omega))
            rw [h2k, add_zero]; linear_combination (3 : ZMod 256) * hih
  exact h3unit256.mul_left_cancel (hproj.trans (hrel L hL).symm)

private lemma half_mod_128_mul {a c z : ℕ} (ha : a % 256 = (c * (3 * z + 1)) % 256)
    (hz : z % 4 = 3) : (a / 2) % 128 = (c * ((3 * z + 1) / 2)) % 128 := by
  have hhalf : 2 * ((3 * z + 1) / 2) = 3 * z + 1 := by omega
  have hdiv_eq : ∀ n : ℕ, (n / 2) % 128 = (n % 256) / 2 := fun n => by omega
  rw [hdiv_eq a, ha, ← hhalf,
    show c * (2 * ((3 * z + 1) / 2)) = 2 * (c * ((3 * z + 1) / 2)) by ring, ← hdiv_eq]
  rw [Nat.mul_div_cancel_left _ (by norm_num)]
  congr 1; rw [Nat.mul_div_cancel_left _ (by norm_num)]

/-- For every `L ≥ 8`, strict-ballot word `w`, and odd `c`:
`z_L^{(+1)}(w) % 4 = 3`, `v_2(3 z_L^{(+1)}(w) + 1) = 1`, and `u_y1(w) mod 128`
belongs to `ballotPrefix8Y1Set.image ((c : ZMod 128) * ·)`. -/
theorem strict_ballot_prefix8_y1_mem_S7
    {L : ℕ} (hL : 8 ≤ L) {w : Fin L → Bool} (hw : IsStrictBallotWord w)
    (c : ℕ) :
    (zPreimageC L 1 w).val % 4 = 3 ∧
    padicValNat 2 (3 * (zPreimageC L 1 w).val + 1) = 1 ∧
    ZMod.castHom (pow_dvd_pow 2 (by omega : 7 ≤ L)) (ZMod 128) (uY1Mod L c w) ∈
      ballotPrefix8Y1Set.image (fun x => (c : ZMod 128) * x) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set m := wordMask L w
  have hm_ballot : isStrictBallotMask 8 m = true := by
    rw [isStrictBallotMask, List.all_eq_true]
    intro i hi; rw [List.mem_range] at hi
    rw [decide_eq_true_iff, onesMask_eq_prefixOnes w (i + 1) (by omega)]
    exact hw (i + 1) (by omega) (by omega)
  have hcast := zPreimageC_one_prefix8_congr hL w
  set z8 := prefix8Z8Mask m
  have hz_mod256 : (zPreimageC L 1 w).val % 256 = z8 := by
    have hv := congrArg ZMod.val hcast
    rw [← ZMod.natCast_zmod_val (zPreimageC L 1 w), map_natCast, ZMod.val_natCast,
      ZMod.val_natCast_of_lt (show z8 < 256 from Nat.mod_lt _ (by norm_num))] at hv
    exact hv
  obtain ⟨hz8_mod4, hy1_nat_mem⟩ := prefix8_all_ok (testBit_wordMask w).1 hm_ballot
  have hz8_mod4' : z8 % 4 = 3 := hz8_mod4
  have hz_mod4 : (zPreimageC L 1 w).val % 4 = 3 := by omega
  have hv2 : padicValNat 2 (3 * (zPreimageC L 1 w).val + 1) = 1 := by
    set val := 3 * (zPreimageC L 1 w).val + 1
    rw [Nat.padicValNat_def]
    have h1 : 1 ≤ multiplicity 2 val :=
      (multiplicity_dvd_iff_le (by omega : val ≠ 0)).mp (by omega : 2 ^ 1 ∣ val)
    have h2 : ¬ 2 ≤ multiplicity 2 val := fun h =>
      (by omega : ¬ 4 ∣ val) ((multiplicity_dvd_iff_le (by omega : val ≠ 0)).mpr h)
    omega
  have hy1_zmod_mem : (prefix8Y1Mask m : ZMod 128) ∈ ballotPrefix8Y1Set := by
    have hmem : prefix8Y1Mask m ∈ ballotPrefix8Y1NatList := hy1_nat_mem
    simp only [ballotPrefix8Y1NatList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      simp [h, ballotPrefix8Y1Set]
  have hy1_eq : ZMod.castHom (pow_dvd_pow 2 (by omega : 7 ≤ L)) (ZMod 128) (uY1Mod L c w) =
      (c : ZMod 128) * (prefix8Y1Mask m : ZMod 128) := by
    rw [uY1Mod, map_natCast]
    have hmul : zPreimageC L c w = (c : ZMod (2 ^ L)) * zPreimageC L 1 w := by
      simp only [zPreimageC, Nat.cast_mul, one_mul, neg_mul, mul_neg, mul_assoc]
    have hzc_mod256 : (zPreimageC L c w).val % 256 = (c * z8) % 256 := by
      have hc_cast := congrArg (ZMod.castHom (pow_dvd_pow 2 hL) (ZMod 256)) hmul
      simp only [map_mul, map_natCast] at hc_cast; rw [hcast] at hc_cast
      have hv := congrArg ZMod.val hc_cast
      rw [← ZMod.natCast_zmod_val (zPreimageC L c w), map_natCast, ZMod.val_natCast,
        show (c : ZMod 256) * (z8 : ZMod 256) = ((c * z8 : ℕ) : ZMod 256) by push_cast; rfl,
        ZMod.val_natCast] at hv
      exact hv
    have h256_eq : (3 * (zPreimageC L c w).val + c) % 256 = (c * (3 * z8 + 1)) % 256 := by
      calc (3 * (zPreimageC L c w).val + c) % 256
          = (3 * ((zPreimageC L c w).val % 256) + c) % 256 := by omega
        _ = (3 * ((c * z8) % 256) + c) % 256 := by rw [hzc_mod256]
        _ = (c * (3 * z8 + 1)) % 256 := by
            rw [show c * (3 * z8 + 1) = 3 * (c * z8) + c by ring]; omega
    rw [prefix8Y1Mask, ← ZMod.natCast_mod, half_mod_128_mul h256_eq hz8_mod4,
      ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod]
  exact ⟨hz_mod4, hv2, by rw [hy1_eq]; exact Finset.mem_image_of_mem _ hy1_zmod_mem⟩

/-- Universal delayed `k = 7` odd-frequency Re/Im Parseval equipartition for every
`L ≥ 8`, every odd `c`, and every complex weight `f : ZMod (2 ^ L) → ℂ` supported
on `u_y1(C_L)`. -/
theorem uy1_odd_freq_equipartition_all_L_all_odd_c
    (L c : ℕ) (hL : 8 ≤ L) (hc : Odd c)
    (f : ZMod (2 ^ L) → ℂ)
    (hSupp : ∀ u : ZMod (2 ^ L), f u ≠ 0 →
      ∃ w : Fin L → Bool, IsStrictBallotWord w ∧ uY1Mod L c w = u) :
    haveI : NeZero (2 ^ L) := ⟨by positivity⟩
    let Rodd := Finset.univ.filter (fun r : ZMod (2 ^ L) => ¬ 2 ∣ r.val)
    (∑ r ∈ Rodd, (dftMod (2 ^ L) f r).re ^ 2 = ∑ r ∈ Rodd, (dftMod (2 ^ L) f r).im ^ 2) ∧
    (∑ r ∈ Rodd, (dftMod (2 ^ L) f r).re * (dftMod (2 ^ L) f r).im = 0) := by
  have : NeZero (2 ^ L) := ⟨by positivity⟩
  have hunit : IsUnit (c : ZMod 128) :=
    (ZMod.isUnit_iff_coprime c 128).mpr (by
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num]
      exact (Nat.coprime_two_right.mpr hc).pow_right 7)
  have hS_avoid : SumsetAvoidsZero 128 (ballotPrefix8Y1Set.image fun x => (c : ZMod 128) * x) := by
    rw [← hunit.unit_spec, sumsetAvoidsZero_mul_unit_iff]
    exact ballotPrefix8Y1Set_card_and_avoids_zero.2
  have hSupp' : ∀ u : ZMod (2 ^ L), f u ≠ 0 →
      ZMod.castHom (pow_dvd_pow 2 (by omega : 7 ≤ L)) (ZMod (2 ^ 7)) u ∈
        ballotPrefix8Y1Set.image (fun x => (c : ZMod 128) * x) := by
    intro u hu; rcases hSupp u hu with ⟨w, hw, rfl⟩
    exact (strict_ballot_prefix8_y1_mem_S7 hL hw c).2.2
  have heq := sumset_avoidance_re_im_equipartition 2 L 7 Nat.prime_two (by norm_num) (by omega)
    (ballotPrefix8Y1Set.image fun x => (c : ZMod 128) * x) hS_avoid f hSupp'
  exact ⟨heq.1, heq.2.1⟩

/-! ## 3. Sharpness Witness & Principal Bundle (`SB #696`) -/

private lemma sharpness_dft_eq (r : ZMod 8) :
    dftMod 8 (fun u : ZMod 8 => if u = 1 ∨ u = 7 then (1 : ℂ) else 0) r =
      ((2 * Real.cos (Real.pi * (r.val : ℝ) / 4) : ℝ) : ℂ) := by
  have hsum : dftMod 8 (fun u : ZMod 8 => if u = 1 ∨ u = 7 then (1 : ℂ) else 0) r =
      addCharMod 8 r + addCharMod 8 (r * 7) := by
    simp only [dftMod, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_add (1 : ZMod 8) (7 : ZMod 8) (by decide)]
    · simp
    · intro x _ h1; simp [h1.1, h1.2]
    · intro h; simp at h
    · intro h; simp at h
  have hneg : r * 7 = -r := by ring_nf; exact mul_neg_one r
  have harg : (r * 7).val = (8 - r.val) % 8 := by
    rw [hneg, ZMod.neg_val]; split_ifs with h
    · subst h; decide
    · exact (Nat.mod_eq_of_lt (by
        have hpos : 0 < r.val := Nat.pos_of_ne_zero (fun h0 => h ((ZMod.val_eq_zero r).mp h0))
        have hlt : r.val < 8 := ZMod.val_lt r
        omega)).symm
  rw [hsum, addCharMod, addCharMod, harg]
  by_cases hr : r = 0
  · subst hr; norm_num
  · have hpos : 0 < r.val := Nat.pos_of_ne_zero (fun h => hr ((ZMod.val_eq_zero r).mp h))
    have hlt : r.val < 8 := ZMod.val_lt r
    rw [Nat.mod_eq_of_lt (by omega : 8 - r.val < 8)]
    set θ : ℝ := Real.pi * (r.val : ℝ) / 4
    have he1 : 2 * ↑Real.pi * Complex.I * (r.val : ℂ) / (8 : ℕ) = (θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    have he2 : 2 * ↑Real.pi * Complex.I * ((8 - r.val : ℕ) : ℂ) / (8 : ℕ) =
        2 * ↑Real.pi * Complex.I - (θ : ℂ) * Complex.I := by
      rw [Nat.cast_sub hlt.le]; simp only [θ]; push_cast; ring
    rw [he1, he2, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div,
      ← Complex.exp_neg, ← neg_mul, ← Complex.two_cos]
    push_cast; rfl

/-- Sharpness witness: when `S = {1, 3} ⊆ ZMod 4` fails `SumsetAvoidsZero` (`1 + 3 = 0`),
`f = 1_{u=1} + 1_{u=7}` on `ZMod 8` breaks odd-frequency equipartition (`8 > 0`). -/
theorem sumset_nonavoidance_sharpness_witness :
    ¬ SumsetAvoidsZero 4 ({1, 3} : Finset (ZMod 4)) ∧
    let f : ZMod 8 → ℂ := fun u => if u = 1 ∨ u = 7 then 1 else 0
    let Rodd := Finset.univ.filter (fun r : ZMod 8 => ¬ 2 ∣ r.val)
    (∑ r ∈ Rodd, (dftMod 8 f r).re ^ 2 = 8) ∧
    (∑ r ∈ Rodd, (dftMod 8 f r).im ^ 2 = 0) := by
  refine ⟨fun h => h 1 (by decide) 3 (by decide) (by decide), ?_, ?_⟩
  · have hre : ∀ r : ZMod 8,
        (dftMod 8 (fun u : ZMod 8 => if u = 1 ∨ u = 7 then (1 : ℂ) else 0) r).re ^ 2 =
          4 * Real.cos (Real.pi * (r.val : ℝ) / 4) ^ 2 :=
      fun r => by rw [sharpness_dft_eq r, Complex.ofReal_re]; ring
    simp_rw [hre]
    rw [show Finset.univ.filter (fun r : ZMod 8 => ¬ 2 ∣ r.val) = {1, 3, 5, 7} by decide]
    have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h1 : Real.cos (Real.pi * 1 / 4) ^ 2 = 1 / 2 := by
      rw [show Real.pi * 1 / 4 = Real.pi / 4 by ring, Real.cos_pi_div_four, hsq2]
    have h3 : Real.cos (Real.pi * 3 / 4) ^ 2 = 1 / 2 := by
      rw [show Real.pi * 3 / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        neg_sq, Real.cos_pi_div_four, hsq2]
    have h5 : Real.cos (Real.pi * 5 / 4) ^ 2 = 1 / 2 := by
      rw [show Real.pi * 5 / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi,
        neg_sq, Real.cos_pi_div_four, hsq2]
    have h7 : Real.cos (Real.pi * 7 / 4) ^ 2 = 1 / 2 := by
      rw [show Real.pi * 7 / 4 = 2 * Real.pi - Real.pi / 4 by ring, Real.cos_two_pi_sub,
        Real.cos_pi_div_four, hsq2]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [show (1 : ZMod 8).val = 1 by decide, show (3 : ZMod 8).val = 3 by decide,
      show (5 : ZMod 8).val = 5 by decide, show (7 : ZMod 8).val = 7 by decide]
    norm_num [h1, h3, h5, h7, hsq2]
  · exact Finset.sum_eq_zero fun r _ => by rw [sharpness_dft_eq r, Complex.ofReal_im]; simp

/-- Principal `SB #696` bundle combining universal `p`-adic sumset-avoidance `#615`
equipartition, exact LSB carry-word collapse, refined `S_L^{add}` avoidance, universal
delayed `k = 7` `u_y1` odd-frequency equipartition, and the `S = {1, 3}` sharpness witness. -/
theorem sumset_avoidance_equipartition_and_carry_word_collapse_core :
    (∀ p M k : ℕ, ∀ hp : Nat.Prime p, 1 ≤ k → ∀ hkM : k < M,
      ∀ S : Finset (ZMod (p ^ k)),
      (haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩; SumsetAvoidsZero (p ^ k) S) →
      ∀ f : ZMod (p ^ M) → ℂ,
      (∀ u : ZMod (p ^ M), f u ≠ 0 →
        ZMod.castHom (pow_dvd_pow p hkM.le) (ZMod (p ^ k)) u ∈ S) →
      haveI : NeZero (p ^ M) := ⟨pow_ne_zero M hp.ne_zero⟩
      let Rprim := Finset.univ.filter (fun r : ZMod (p ^ M) => ¬ p ∣ r.val)
      (∑ r ∈ Rprim, (dftMod (p ^ M) f r).re ^ 2 = ∑ r ∈ Rprim, (dftMod (p ^ M) f r).im ^ 2) ∧
      (∑ r ∈ Rprim, (dftMod (p ^ M) f r).re * (dftMod (p ^ M) f r).im = 0) ∧
      (∑ r : ZMod (p ^ M), (dftMod (p ^ M) f r) ^ 2 = 0)) ∧
    (∀ L x c : ℕ, ((x ^^^ c ^^^ ((x + c) % 2 ^ L)) % 2 ^ L) = (2 * carryWordT L x c) % 2 ^ L) ∧
    (∀ L x : ℕ, carryWordT L x 1 = (2 ^ padicValNat 2 (x + 1) - 1) % 2 ^ L) ∧
    (∀ L x c : ℕ, 2 ≤ L → x % 4 = 3 →
      (c % 4 = 1 → carryWordT L x c % 4 = 3) ∧ (c % 2 = 1 → ternaryCarryWordQ L x c % 4 = 3)) ∧
    (∀ L x c : ℕ, 4 ≤ L → x % 4 = 3 →
      (c % 8 = 1 → sAddWord L x c % 8 = 6) ∧
      (c % 16 = 5 → sAddWord L x c % 16 = 10 ∨ sAddWord L x c % 16 = 14) ∧
      (∀ y ∈ ({2, 6, 10, 14} : Finset ℕ), ∃ u : ℕ, u % 4 = 3 ∧ u < 16 ∧ sAddWord 4 u 13 % 16 = y)) ∧
    (ballotPrefix8Y1Set.card = 19 ∧ SumsetAvoidsZero 128 ballotPrefix8Y1Set) ∧
    (∀ L c : ℕ, 8 ≤ L → Odd c → ∀ f : ZMod (2 ^ L) → ℂ,
      (∀ u : ZMod (2 ^ L), f u ≠ 0 → ∃ w : Fin L → Bool, IsStrictBallotWord w ∧ uY1Mod L c w = u) →
      haveI : NeZero (2 ^ L) := ⟨by positivity⟩
      let Rodd := Finset.univ.filter (fun r : ZMod (2 ^ L) => ¬ 2 ∣ r.val)
      (∑ r ∈ Rodd, (dftMod (2 ^ L) f r).re ^ 2 = ∑ r ∈ Rodd, (dftMod (2 ^ L) f r).im ^ 2) ∧
      (∑ r ∈ Rodd, (dftMod (2 ^ L) f r).re * (dftMod (2 ^ L) f r).im = 0)) ∧
    (¬ SumsetAvoidsZero 4 ({1, 3} : Finset (ZMod 4)) ∧
      let f : ZMod 8 → ℂ := fun u => if u = 1 ∨ u = 7 then 1 else 0
      let Rodd := Finset.univ.filter (fun r : ZMod 8 => ¬ 2 ∣ r.val)
      (∑ r ∈ Rodd, (dftMod 8 f r).re ^ 2 = 8) ∧
      (∑ r ∈ Rodd, (dftMod 8 f r).im ^ 2 = 0)) := by
  refine ⟨?_, carryWordT_xor_identity, carryWordT_plus_one_eq,
    carryWordT_and_Q_mod_four_eq_three, sAddWord_mod8_and_mod16_avoidance,
    ballotPrefix8Y1Set_card_and_avoids_zero, uy1_odd_freq_equipartition_all_L_all_odd_c,
    sumset_nonavoidance_sharpness_witness⟩
  intro p M k hp hk hkM S hAvoid f hSupp
  have hsq := sumset_avoidance_sq_zero_all_and_prim p M k hp hk hkM S hAvoid f hSupp
  have hre := sumset_avoidance_re_im_equipartition p M k hp hk hkM S hAvoid f hSupp
  exact ⟨hre.1, hre.2.1, hsq.1⟩

end CollatzAnalytic.SumsetAvoidanceEquipartitionAndCarryWordCollapseCore

/- APAF Bioinformatics | SumsetAvoidanceEquipartitionAndCarryWordCollapseCore.lean | Approved | 2026-12-27 -/
