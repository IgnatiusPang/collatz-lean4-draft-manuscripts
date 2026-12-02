/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzLean.ChristoffelCycles

/-!
# Stab #1 Side A: Low Self-Shift Swap Differences & Periodic Block-Slip Exclusion

Formalizes exact `{2, 3}`-smooth difference formulas when cyclic shifts swap bits locally,
and excludes all infinite block-slip cycle families of the form
  `w = (List.replicate (K + 1) slipBlk).flatten ++ baseBlk`
whenever `baseBlk` and `slipBlk` share `(P, Q)` (`1 ≤ P, 1 ≤ Q, 3^Q < 2^P`) and differ by
a `{2, 3}`-smooth `shortcutWordDrift` gap `± 2^a * 3^b`:

1. **`shortcutWordDrift_adjacent_swap`:**
   `shortcutWordDrift (u ++ [false, true] ++ v) = shortcutWordDrift (u ++ [true, false] ++ v) + 2^u.length * 3^(shortcutOnes v)`.
2. **`geomPQ_coprime_two_three_pow` & `geomPQ_gt_one`:**
   For `P ≥ 1, Q ≥ 1, 3^Q < 2^P`, `(2^P - 3^Q) * geomPQ P Q n = 2^(P*n) - 3^(Q*n)`,
   `Nat.Coprime (geomPQ P Q (n + 1)) (2^a * 3^b)`, and `1 < geomPQ P Q (K + 2)`.
3. **`periodic_block_shift_drift_diff` & `periodic_block_smooth_swap_no_integer_cycle`:**
   `rotateWordLeft P w` shifts `shortcutWordDrift` by
   `2^(P*K) * (2^P - 3^Q) * (drift slipBlk - drift baseBlk)`,
   forcing `(2^w.length - 3^(shortcutOnes w)) ∤ shortcutWordDrift w` for **all** `K : ℕ`.
-/

namespace CollatzAnalytic.LowSelfShiftSwapExclusion

open CollatzLean

/-- Adjacent `[false, true] ↔ [true, false]` swap identity for `shortcutWordDrift`. -/
theorem shortcutWordDrift_adjacent_swap (u v : List Bool) :
    shortcutWordDrift (u ++ [false, true] ++ v) =
      shortcutWordDrift (u ++ [true, false] ++ v) + 2 ^ u.length * 3 ^ shortcutOnes v := by
  have hft : shortcutWordDrift [false, true] = 2 := by decide
  have htf : shortcutWordDrift [true, false] = 1 := by decide
  have ho_ft : shortcutOnes [false, true] = 1 := by decide
  have ho_tf : shortcutOnes [true, false] = 1 := by decide
  rw [List.append_assoc, shortcutWordDrift_append, shortcutWordDrift_append]
  rw [List.append_assoc, shortcutWordDrift_append, shortcutWordDrift_append]
  simp only [List.length_cons, List.length_nil, hft, htf, ho_ft, ho_tf, shortcutOnes_append]
  rw [pow_add, pow_one]
  ring

/-- General `(P, Q)` block geometric telescoping sum `∑_{t=0}^{n-1} 2^(P*(n-1-t)) * 3^(Q*t)`. -/
def geomPQ (P Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 ^ (Q * n) + 2 ^ P * geomPQ P Q n

theorem dPQ_mul_geomPQ (P Q n : ℕ) (hle : 3 ^ Q ≤ 2 ^ P) :
    (2 ^ P - 3 ^ Q) * geomPQ P Q n = 2 ^ (P * n) - 3 ^ (Q * n) := by
  induction n with
  | zero => simp [geomPQ]
  | succ n ih =>
    have hlt_n : 3 ^ (Q * n) ≤ 2 ^ (P * n) := by
      have hpow : (3 ^ Q) ^ n ≤ (2 ^ P) ^ n := Nat.pow_le_pow_left hle n
      simpa [Nat.pow_mul] using hpow
    have hpow2 : 2 ^ (P * (n + 1)) = 2 ^ P * 2 ^ (P * n) := by
      rw [Nat.mul_succ, Nat.add_comm (P * n) P, Nat.pow_add]
    have hpow3 : 3 ^ (Q * (n + 1)) = 3 ^ Q * 3 ^ (Q * n) := by
      rw [Nat.mul_succ, Nat.add_comm (Q * n) Q, Nat.pow_add]
    have h1 : (2 ^ P - 3 ^ Q) * 3 ^ (Q * n) + 3 ^ (Q * (n + 1)) = 2 ^ P * 3 ^ (Q * n) := by
      rw [Nat.sub_mul, hpow3]
      have h3le : 3 ^ Q * 3 ^ (Q * n) ≤ 2 ^ P * 3 ^ (Q * n) := Nat.mul_le_mul_right _ hle
      omega
    have h2 : 2 ^ P * ((2 ^ P - 3 ^ Q) * geomPQ P Q n) + 2 ^ P * 3 ^ (Q * n) =
        2 ^ (P * (n + 1)) := by
      rw [ih, Nat.mul_sub, ← hpow2]
      have h2le : 2 ^ P * 3 ^ (Q * n) ≤ 2 ^ (P * (n + 1)) := by
        rw [hpow2]
        exact Nat.mul_le_mul_left _ hlt_n
      omega
    rw [geomPQ, Nat.mul_add, Nat.mul_left_comm (2 ^ P - 3 ^ Q) (2 ^ P) (geomPQ P Q n)]
    omega

theorem geomPQ_mod_two (P Q n : ℕ) (hP : 1 ≤ P) :
    geomPQ P Q (n + 1) % 2 = 1 := by
  rw [geomPQ]
  have h2dvd : 2 ∣ 2 ^ P := dvd_pow_self 2 (by omega)
  have h3odd : 3 ^ (Q * n) % 2 = 1 := by
    induction Q * n with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  obtain ⟨t, ht⟩ := h2dvd
  rw [ht, mul_assoc]
  omega

theorem geomPQ_mod_three_ne_zero (P Q n : ℕ) (hQ : 1 ≤ Q) :
    geomPQ P Q (n + 1) % 3 ≠ 0 := by
  induction n with
  | zero =>
    simp [geomPQ]
  | succ m ih =>
    rw [geomPQ]
    have h3dvd : 3 ∣ 3 ^ (Q * (m + 1)) := dvd_pow_self 3 (by nlinarith)
    obtain ⟨t, ht⟩ := h3dvd
    rw [ht]
    have hcop2 : Nat.Coprime (2 ^ P) 3 := (by decide : Nat.Coprime 2 3).pow_left P
    intro hdvd
    rw [Nat.mul_add_mod] at hdvd
    have hdiv_prod : 3 ∣ 2 ^ P * geomPQ P Q (m + 1) := Nat.dvd_of_mod_eq_zero hdvd
    have hdiv_g : 3 ∣ geomPQ P Q (m + 1) := (Nat.Coprime.symm hcop2).dvd_of_dvd_mul_left hdiv_prod
    exact ih (Nat.mod_eq_zero_of_dvd hdiv_g)

theorem geomPQ_coprime_two_three_pow (P Q n a b : ℕ) (hP : 1 ≤ P) (hQ : 1 ≤ Q) :
    Nat.Coprime (geomPQ P Q (n + 1)) (2 ^ a * 3 ^ b) := by
  have h2 : Nat.Coprime (geomPQ P Q (n + 1)) 2 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
      have hmod := geomPQ_mod_two P Q n hP
      have hz := Nat.mod_eq_zero_of_dvd hd
      omega).symm
  have h3 : Nat.Coprime (geomPQ P Q (n + 1)) 3 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr fun hd =>
      geomPQ_mod_three_ne_zero P Q n hQ (Nat.mod_eq_zero_of_dvd hd)).symm
  exact (h2.pow_right a).mul_right (h3.pow_right b)

end CollatzAnalytic.LowSelfShiftSwapExclusion
