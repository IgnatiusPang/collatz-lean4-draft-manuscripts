/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ThreeAdicLteAndMultDepBase
import CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase

/-!
# Exact `3`-Adic LTE & Universal `∀ r ≥ 1` Backward Run-Pair Cap (`#622` Base 1)

Upgrades `#611` Theorem 3A's backward `3`-adic Bugeaud-Laurent cap from `Odd r` to **every**
`r ≥ 1` (odd and even alike) with `0` extra axioms:
1. `padicValNat_three_four_pow_sub_one_eq`: `v_3(4^k - 1) = 1 + v_3(k)` for all `k ≥ 1`.
2. `three_adic_lte_two_pow_sub_one_even`: `v_3(2^r - 1) = 1 + v_3(r)` for all even `r ≥ 2`.
3. `run_pair_all_r_backward_three_adic_cap`: for every `u, r, u', q, q', H` with
   `2^(r + u') * q' = 3^u * q + (2^r - 1)` (`Odd q, Odd q', 1 ≤ u, 1 ≤ r, 1 ≤ H, q' < 3^H, 2^r < 3^H`),
   `u ≤ H + C_BL3 * H * (log (max ((r + u') / H) 4))^2`.
4. `foil3_c9_breaks_three_adic_lte_witness`: concrete `Foil 3` (`3x + 9`) run-pair witness
   (`x = 9 * 703 = 6327`) where `r = 1` is odd yet `9 ∣ q'`.

Honest scope: foundational base for `#622`; does **not** close the Collatz conjecture.
-/

namespace CollatzAnalytic.ThreeAdicLteAndAllRBackwardCapBase

noncomputable section

open CollatzAnalytic.ThreeAdicLteAndMultDepBase
open CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase

private lemma padicValNat_three_eq_of_dvd_not_pow {n k : ℕ} (hn : n ≠ 0)
    (hd : 3 ^ k ∣ n) (hnd : ¬ (3 ^ (k + 1) ∣ n)) : padicValNat 3 n = k := by
  have hge : k ≤ padicValNat 3 n := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 3 ≠ 1) hn).mp hd
  have hle : padicValNat 3 n ≤ k := padicValNat_three_le_of_not_pow_dvd hnd
  omega

/-- Exact `3`-adic Lifting-the-Exponent identity: `v_3(4^k - 1) = 1 + v_3(k)` for all `k ≥ 1`. -/
theorem padicValNat_three_four_pow_sub_one_eq {k : ℕ} (hk : 1 ≤ k) :
    padicValNat 3 (4 ^ k - 1) = 1 + padicValNat 3 k := by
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
        rw [hpow]; zify [h1a, h1a3]; ring
      have h3_dvd : 3 ∣ (a - 1) := by
        have : a % 3 = 1 := by dsimp only [a]; rw [Nat.pow_mod]; norm_num
        omega
      have hv_q : padicValNat 3 (a ^ 2 + a + 1) = 1 := by
        obtain ⟨q, hq⟩ := h3_dvd
        have ha_eq : a = 3 * q + 1 := by omega
        have hval : a ^ 2 + a + 1 = 9 * q ^ 2 + 9 * q + 3 := by rw [ha_eq]; ring
        exact padicValNat_three_eq_of_dvd_not_pow (by omega)
          (by rw [hval]; omega) (by rw [hval]; omega)
      rw [hfac, padicValNat_three_mul (by omega) (by omega), hv_q,
        padicValNat_three_mul (by decide : 3 ≠ 0) (by omega : k' ≠ 0),
        show padicValNat 3 3 = 1 by
          rw [Nat.padicValNat_def, ← Nat.factorization_def 3 Nat.prime_three,
            Nat.Prime.factorization_self Nat.prime_three]]
      have hih := ih k' (by omega) hk'_pos
      dsimp only [a] at *
      omega
    · have h4pos : 4 ≤ 4 ^ k := Nat.le_self_pow (by omega) 4
      have hm3 : (4 ^ k) % 3 = 1 := by rw [Nat.pow_mod]; norm_num
      have hm9 : (4 ^ k) % 9 = 4 ∨ (4 ^ k) % 9 = 7 := by
        have hmod3 : k % 3 = 1 ∨ k % 3 = 2 := by omega
        have hsplit : 4 ^ k = (4 ^ 3) ^ (k / 3) * 4 ^ (k % 3) := by
          rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        rw [hsplit, Nat.mul_mod, Nat.pow_mod, show (4 ^ 3) % 9 = 1 by decide, one_pow]
        rcases hmod3 with h | h <;> rw [h] <;> decide
      rw [padicValNat_three_eq_of_dvd_not_pow (by omega) (by omega : 3 ^ 1 ∣ 4 ^ k - 1)
            (by rcases hm9 with h | h <;> omega : ¬ (3 ^ 2 ∣ 4 ^ k - 1)),
          padicValNat_three_eq_zero_of_not_dvd h3]

/-- Exact `3`-adic Lifting-the-Exponent identity for even `r ≥ 2`: `v_3(2^r - 1) = 1 + v_3(r)`. -/
theorem three_adic_lte_two_pow_sub_one_even {r : ℕ} (hr : 2 ≤ r) (hev : 2 ∣ r) :
    padicValNat 3 (2 ^ r - 1) = 1 + padicValNat 3 r := by
  obtain ⟨k, rfl⟩ := hev
  rw [show 2 ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num,
    padicValNat_three_four_pow_sub_one_eq (by omega : 1 ≤ k),
    padicValNat_three_mul (by decide : 2 ≠ 0) (by omega : k ≠ 0),
    padicValNat_three_eq_zero_of_not_dvd (by decide : ¬ (3 ∣ 2)), zero_add]

/-- **Universal `∀ r ≥ 1` Backward `3`-Adic Run-Pair Cap (`0` Axioms):**
Extends `#611` Theorem 3A from `Odd r` to **every** `r ≥ 1` (odd and even alike) by factoring
out `3 ^ padicValNat 3 (2 ^ r - 1)` before invoking `#607`'s `3`-adic Bugeaud-Laurent bound. -/
theorem run_pair_all_r_backward_three_adic_cap {u r u' q q' H : ℕ}
    (_hu : 1 ≤ u) (hr : 1 ≤ r) (hq_odd : Odd q) (_hq'_odd : Odd q')
    (hrec : 2 ^ (r + u') * q' = 3 ^ u * q + (2 ^ r - 1))
    (hH : 1 ≤ H) (hq'_lt : q' < 3 ^ H) (hr_lt : 2 ^ r < 3 ^ H) :
    (u : ℝ) ≤ (H : ℝ) +
      (C_BL3 : ℝ) * (H : ℝ) * (Real.log (max (((r + u' : ℕ) : ℝ) / (H : ℝ)) 4)) ^ 2 := by
  set s := padicValNat 3 (2 ^ r - 1)
  have h2r_ge2 : 2 ≤ 2 ^ r := Nat.le_self_pow (by omega) 2
  have hs_dvd_2r : 3 ^ s ∣ 2 ^ r - 1 := pow_three_padicValNat_dvd (2 ^ r - 1)
  have hs_lt_H : s < H := by
    have hle := Nat.le_of_dvd (by omega : 0 < 2 ^ r - 1) hs_dvd_2r
    have hlt : 3 ^ s < 3 ^ H := lt_of_le_of_lt hle (lt_of_le_of_lt (Nat.sub_le _ _) hr_lt)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hlt
  by_cases hu_le : u ≤ s
  · have : (u : ℝ) ≤ (H : ℝ) := by exact_mod_cast (hu_le.trans hs_lt_H.le)
    linarith [show (0 : ℝ) ≤ (C_BL3 : ℝ) * (H : ℝ) *
      (Real.log (max (((r + u' : ℕ) : ℝ) / (H : ℝ)) 4)) ^ 2 by positivity]
  have hs_lt_u : s < u := by omega
  have h3s_dvd_u : 3 ^ s ∣ 3 ^ u * q :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hs_lt_u.le) q
  have h3s_dvd_q' : 3 ^ s ∣ q' := by
    have hsum : 3 ^ s ∣ 2 ^ (r + u') * q' := by rw [hrec]; exact dvd_add h3s_dvd_u hs_dvd_2r
    have hcop : Nat.Coprime (3 ^ s) (2 ^ (r + u')) := (by decide : Nat.Coprime 3 2).pow s (r + u')
    exact hcop.dvd_of_dvd_mul_left hsum
  set b := q' / 3 ^ s
  set a := (2 ^ r - 1) / 3 ^ s
  have hb_mul : 3 ^ s * b = q' := Nat.mul_div_cancel' h3s_dvd_q'
  have ha_mul : 3 ^ s * a = 2 ^ r - 1 := Nat.mul_div_cancel' hs_dvd_2r
  have hq'_pos : 1 ≤ q' := by rcases _hq'_odd with ⟨k, rfl⟩; omega
  have hq_pos : 1 ≤ q := by rcases hq_odd with ⟨k, rfl⟩; omega
  have h3s_pos : 0 < 3 ^ s := pow_pos (by decide) s
  have hnd_a : ¬ (3 ∣ a) := by
    intro h3a
    obtain ⟨t, ht⟩ := h3a
    have hpow : 3 ^ (s + 1) ∣ 2 ^ r - 1 := ⟨t, by rw [← ha_mul, ht, pow_succ]; ring⟩
    have hle : s + 1 ≤ s := by
      change s + 1 ≤ padicValNat 3 (2 ^ r - 1)
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 3 ≠ 1) (by omega)).mp hpow
    omega
  have hred : 2 ^ (r + u') * b = 3 ^ (u - s) * q + a := by
    refine Nat.eq_of_mul_eq_mul_left h3s_pos ?_
    calc 3 ^ s * (2 ^ (r + u') * b) = 2 ^ (r + u') * (3 ^ s * b) := by ring
      _ = 2 ^ (r + u') * q' := by rw [hb_mul]
      _ = 3 ^ u * q + (2 ^ r - 1) := hrec
      _ = 3 ^ s * 3 ^ (u - s) * q + 3 ^ s * a := by
          rw [← pow_add, show s + (u - s) = u by omega, ha_mul]
      _ = 3 ^ s * (3 ^ (u - s) * q + a) := by ring
  have hnd_b : ¬ (3 ∣ b) := by
    intro h3b
    have h1 : 3 ∣ 3 ^ (u - s) * q := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) q
    have h2 : 3 ∣ 3 ^ (u - s) * q + a := by rw [← hred]; exact dvd_mul_of_dvd_right h3b _
    exact hnd_a ((Nat.dvd_add_right h1).mp h2)
  have hne : (2 : ℤ) ^ (r + u') * (b : ℤ) ≠ (a : ℤ) := by
    intro heq
    have hnat : 2 ^ (r + u') * b = a := by exact_mod_cast heq
    have h0 : 3 ^ (u - s) * q = 0 := by omega
    have hpos : 1 ≤ 3 ^ (u - s) * q := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hq_pos
    omega
  have hb_lt : (b : ℤ).natAbs < 3 ^ H := by
    rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt (Nat.div_le_self q' (3 ^ s)) hq'_lt
  have ha_lt : (a : ℤ).natAbs < 3 ^ H := by
    rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt (Nat.div_le_self (2 ^ r - 1) (3 ^ s)) (lt_of_le_of_lt (Nat.sub_le _ _) hr_lt)
  have hbl := unconditional_bugeaud_laurent_three_adic_ratio_bound
    (e := r + u') (H := H) (b := (b : ℤ)) (a := (a : ℤ))
    (fun h => hnd_b (Int.natCast_dvd_natCast.mp h))
    (fun h => hnd_a (Int.natCast_dvd_natCast.mp h)) hH hb_lt ha_lt hne
  have hdiff : ((2 : ℤ) ^ (r + u') * (b : ℤ) - (a : ℤ)).natAbs = 3 ^ (u - s) * q := by
    have hz : (2 : ℤ) ^ (r + u') * (b : ℤ) - (a : ℤ) = ((3 ^ (u - s) * q : ℕ) : ℤ) := by
      have h1 : (2 : ℤ) ^ (r + u') * (b : ℤ) = ((3 ^ (u - s) * q : ℕ) : ℤ) + (a : ℤ) := by exact_mod_cast hred
      linarith
    rw [hz, Int.natAbs_natCast]
  have hval_ge : u - s ≤ padicValNat 3 (3 ^ (u - s) * q) := by
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide : 3 ≠ 1)
      (by exact Nat.ne_of_gt (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) hq_pos))).mp
      (dvd_mul_right _ _)
  rw [hdiff] at hbl
  have hus_r : ((u - s : ℕ) : ℝ) ≤ (C_BL3 : ℝ) * (H : ℝ) *
      (Real.log (max (((r + u' : ℕ) : ℝ) / (H : ℝ)) 4)) ^ 2 :=
    (by exact_mod_cast hval_ge : ((u - s : ℕ) : ℝ) ≤ _).trans hbl
  have hcast_u : (u : ℝ) = (s : ℝ) + ((u - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hs_lt_u.le]; ring
  have hs_le_H : (s : ℝ) ≤ (H : ℝ) := by exact_mod_cast hs_lt_H.le
  linarith

/-- Concrete `Foil 3` (`3x + 9`) run-pair witness (`x = 9 * 703 = 6327`, `u = 6, r = 1, q = 99`):
`r = 1` is odd yet `9 ∣ q'` (breaking the primitive `c = 1` `3`-adic parity lock). -/
theorem foil3_c9_breaks_three_adic_lte_witness :
    ∃ u r u' q q' : ℕ,
      1 ≤ u ∧ 1 ≤ r ∧ Odd q ∧ Odd q' ∧ Odd r ∧ 9 ∣ q' ∧
      2 ^ (r + u') * q' = 3 ^ u * q + 9 * (2 ^ r - 1) :=
  ⟨6, 1, 1, 99, 18045, by norm_num, by norm_num, ⟨49, rfl⟩, ⟨9022, rfl⟩, ⟨0, rfl⟩,
    by decide, by norm_num⟩

end

end CollatzAnalytic.ThreeAdicLteAndAllRBackwardCapBase

/- APAF Bioinformatics | ThreeAdicLteAndAllRBackwardCapBase.lean | Approved | 2026-12-23 -/
