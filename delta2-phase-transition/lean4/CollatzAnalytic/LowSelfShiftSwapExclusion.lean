/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.ChristoffelCycles
import CollatzAnalytic.SturmianDiscrepancyCycles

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
open CollatzAnalytic.SturmianDiscrepancyCycles

/-- Adjacent `[false, true] ↔ [true, false]` swap identity for `shortcutWordDrift`. -/
-- [Manuscript: Section 3, Theorem 3.2(2) (thm:sync-closure)]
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

theorem geomPQ_gt_one (P Q n : ℕ) (hP : 1 ≤ P) :
    1 < geomPQ P Q (n + 2) := by
  have h1 : 1 ≤ geomPQ P Q (n + 1) := by
    have hmod := geomPQ_mod_two P Q n hP
    omega
  have h2P : 2 ≤ 2 ^ P := by
    calc (2 : ℕ) = 2 ^ 1 := by decide
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by decide) hP
  have h3pos : 1 ≤ 3 ^ (Q * (n + 1)) := Nat.one_le_pow _ 3 (by decide)
  rw [geomPQ]
  nlinarith

theorem replicate_flatten_length (P n : ℕ) (blk : List Bool) (hlen : blk.length = P) :
    (List.replicate n blk).flatten.length = P * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.length_append, hlen, ih]
    ring

theorem replicate_flatten_shortcutOnes (Q n : ℕ) (blk : List Bool) (ho : shortcutOnes blk = Q) :
    shortcutOnes (List.replicate n blk).flatten = Q * n := by
  induction n with
  | zero => simp [shortcutOnes]
  | succ n ih =>
    simp only [List.replicate_succ, List.flatten_cons, shortcutOnes_append, ho, ih]
    ring

theorem shortcutWordDrift_replicate_flatten (P Q K : ℕ) (blk : List Bool)
    (hlen : blk.length = P) (ho : shortcutOnes blk = Q) :
    shortcutWordDrift (List.replicate K blk).flatten = shortcutWordDrift blk * geomPQ P Q K := by
  induction K with
  | zero => simp [shortcutWordDrift, geomPQ]
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons, shortcutWordDrift_append,
      replicate_flatten_shortcutOnes Q k blk ho, hlen, ih, geomPQ]
    ring

private theorem replicate_append_rotate (P K : ℕ) (slipBlk baseBlk : List Bool)
    (hlen : slipBlk.length = P) :
    rotateWordLeft P ((List.replicate (K + 1) slipBlk).flatten ++ baseBlk) =
      (List.replicate K slipBlk).flatten ++ baseBlk ++ slipBlk := by
  have hrot_app : ∀ (u v : List Bool), rotateWordLeft u.length (u ++ v) = v ++ u := by
    intro u
    induction u with
    | nil => intro v; simp [rotateWordLeft]
    | cons x xs ihu =>
      intro v
      simp only [List.length_cons, rotateWordLeft, rotateWordLeft1, List.cons_append,
        List.append_assoc]
      simpa [List.append_assoc] using ihu (v ++ [x])
  simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
  rw [← hlen, hrot_app slipBlk ((List.replicate K slipBlk).flatten ++ baseBlk), List.append_assoc]

/-- Exact cyclic shift difference formula for `(slipBlk)^(K+1) ++ baseBlk` under `rotateWordLeft P`. -/
theorem periodic_block_shift_drift_diff (P Q K : ℕ) (baseBlk slipBlk : List Bool)
    (hle : 3 ^ Q ≤ 2 ^ P)
    (hbase_len : baseBlk.length = P) (hslip_len : slipBlk.length = P)
    (hbase_ones : shortcutOnes baseBlk = Q) (hslip_ones : shortcutOnes slipBlk = Q) :
    (shortcutWordDrift (rotateWordLeft P ((List.replicate (K + 1) slipBlk).flatten ++ baseBlk)) : ℤ) -
      (shortcutWordDrift ((List.replicate (K + 1) slipBlk).flatten ++ baseBlk) : ℤ) =
        (2 : ℤ) ^ (P * K) * ((2 : ℤ) ^ P - (3 : ℤ) ^ Q) *
          ((shortcutWordDrift slipBlk : ℤ) - (shortcutWordDrift baseBlk : ℤ)) := by
  rw [replicate_append_rotate P K slipBlk baseBlk hslip_len]
  set pref := (List.replicate K slipBlk).flatten
  have hplen : pref.length = P * K := replicate_flatten_length P K slipBlk hslip_len
  have hpones : shortcutOnes pref = Q * K := replicate_flatten_shortcutOnes Q K slipBlk hslip_ones
  have hpref_drift : shortcutWordDrift pref = shortcutWordDrift slipBlk * geomPQ P Q K :=
    shortcutWordDrift_replicate_flatten P Q K slipBlk hslip_len hslip_ones
  have hdg : ((2 : ℤ) ^ P - (3 : ℤ) ^ Q) * (geomPQ P Q K : ℤ) =
      (2 : ℤ) ^ (P * K) - (3 : ℤ) ^ (Q * K) := by
    have hnat := dPQ_mul_geomPQ P Q K hle
    have hle_k : 3 ^ (Q * K) ≤ 2 ^ (P * K) := by
      have hpow : (3 ^ Q) ^ K ≤ (2 ^ P) ^ K := Nat.pow_le_pow_left hle K
      simpa [Nat.pow_mul] using hpow
    zify [hle, hle_k] at hnat
    exact hnat
  have h1 : shortcutWordDrift (pref ++ baseBlk ++ slipBlk) =
      3 ^ Q * (3 ^ Q * shortcutWordDrift pref + 2 ^ (P * K) * shortcutWordDrift baseBlk) +
        2 ^ (P * K + P) * shortcutWordDrift slipBlk := by
    rw [shortcutWordDrift_append (pref ++ baseBlk) slipBlk, shortcutWordDrift_append pref baseBlk,
      List.length_append, hplen, hbase_len, hslip_ones, hbase_ones]
  have h2 : shortcutWordDrift ((List.replicate (K + 1) slipBlk).flatten ++ baseBlk) =
      3 ^ Q * (3 ^ (Q * K) * shortcutWordDrift slipBlk + 2 ^ P * shortcutWordDrift pref) +
        2 ^ (P + P * K) * shortcutWordDrift baseBlk := by
    have hsplit : (List.replicate (K + 1) slipBlk).flatten ++ baseBlk =
        (slipBlk ++ pref) ++ baseBlk := by
      simp [pref, List.replicate_succ, List.flatten_cons, List.append_assoc]
    rw [hsplit, shortcutWordDrift_append (slipBlk ++ pref) baseBlk,
      shortcutWordDrift_append slipBlk pref, List.length_append, hslip_len, hplen, hpones, hbase_ones]
  rw [h1, h2]
  have hprefZ : ((2 : ℤ) ^ P - (3 : ℤ) ^ Q) * (shortcutWordDrift pref : ℤ) =
      ((2 : ℤ) ^ (P * K) - (3 : ℤ) ^ (Q * K)) * (shortcutWordDrift slipBlk : ℤ) := by
    rw [hpref_drift]
    push_cast
    calc
      ((2 : ℤ) ^ P - (3 : ℤ) ^ Q) * ((shortcutWordDrift slipBlk : ℤ) * (geomPQ P Q K : ℤ))
          = (shortcutWordDrift slipBlk : ℤ) * (((2 : ℤ) ^ P - (3 : ℤ) ^ Q) * (geomPQ P Q K : ℤ)) := by ring
      _ = (shortcutWordDrift slipBlk : ℤ) * ((2 : ℤ) ^ (P * K) - (3 : ℤ) ^ (Q * K)) := by rw [hdg]
      _ = ((2 : ℤ) ^ (P * K) - (3 : ℤ) ^ (Q * K)) * (shortcutWordDrift slipBlk : ℤ) := by ring
  push_cast
  have hp2a : (2 : ℤ) ^ (P * K + P) = (2 : ℤ) ^ (P * K) * (2 : ℤ) ^ P := by rw [pow_add]
  have hp2b : (2 : ℤ) ^ (P + P * K) = (2 : ℤ) ^ P * (2 : ℤ) ^ (P * K) := by rw [pow_add]
  rw [hp2a, hp2b]
  have hsub : (3 : ℤ) ^ Q * ((3 : ℤ) ^ Q * (shortcutWordDrift pref : ℤ)) -
      (3 : ℤ) ^ Q * ((2 : ℤ) ^ P * (shortcutWordDrift pref : ℤ)) =
      -((3 : ℤ) ^ Q * (((2 : ℤ) ^ P - (3 : ℤ) ^ Q) * (shortcutWordDrift pref : ℤ))) := by ring
  calc
    (3 : ℤ) ^ Q * ((3 : ℤ) ^ Q * ↑(shortcutWordDrift pref) + (2 : ℤ) ^ (P * K) * ↑(shortcutWordDrift baseBlk)) +
        (2 : ℤ) ^ (P * K) * (2 : ℤ) ^ P * ↑(shortcutWordDrift slipBlk) -
      ((3 : ℤ) ^ Q * ((3 : ℤ) ^ (Q * K) * ↑(shortcutWordDrift slipBlk) + (2 : ℤ) ^ P * ↑(shortcutWordDrift pref)) +
        (2 : ℤ) ^ P * (2 : ℤ) ^ (P * K) * ↑(shortcutWordDrift baseBlk))
        = ((3 : ℤ) ^ Q * ((3 : ℤ) ^ Q * ↑(shortcutWordDrift pref)) -
            (3 : ℤ) ^ Q * ((2 : ℤ) ^ P * ↑(shortcutWordDrift pref))) +
          (3 : ℤ) ^ Q * (2 : ℤ) ^ (P * K) * ↑(shortcutWordDrift baseBlk) +
          (2 : ℤ) ^ (P * K) * (2 : ℤ) ^ P * ↑(shortcutWordDrift slipBlk) -
          (3 : ℤ) ^ Q * ((3 : ℤ) ^ (Q * K) * ↑(shortcutWordDrift slipBlk)) -
          (2 : ℤ) ^ P * (2 : ℤ) ^ (P * K) * ↑(shortcutWordDrift baseBlk) := by ring
    _ = -((3 : ℤ) ^ Q * (((2 : ℤ) ^ P - (3 : ℤ) ^ Q) * ↑(shortcutWordDrift pref))) +
          (3 : ℤ) ^ Q * (2 : ℤ) ^ (P * K) * ↑(shortcutWordDrift baseBlk) +
          (2 : ℤ) ^ (P * K) * (2 : ℤ) ^ P * ↑(shortcutWordDrift slipBlk) -
          (3 : ℤ) ^ Q * ((3 : ℤ) ^ (Q * K) * ↑(shortcutWordDrift slipBlk)) -
          (2 : ℤ) ^ P * (2 : ℤ) ^ (P * K) * ↑(shortcutWordDrift baseBlk) := by rw [hsub]
    _ = -((3 : ℤ) ^ Q * (((2 : ℤ) ^ (P * K) - (3 : ℤ) ^ (Q * K)) * ↑(shortcutWordDrift slipBlk))) +
          (3 : ℤ) ^ Q * (2 : ℤ) ^ (P * K) * ↑(shortcutWordDrift baseBlk) +
          (2 : ℤ) ^ (P * K) * (2 : ℤ) ^ P * ↑(shortcutWordDrift slipBlk) -
          (3 : ℤ) ^ Q * ((3 : ℤ) ^ (Q * K) * ↑(shortcutWordDrift slipBlk)) -
          (2 : ℤ) ^ P * (2 : ℤ) ^ (P * K) * ↑(shortcutWordDrift baseBlk) := by rw [hprefZ]
    _ = (2 : ℤ) ^ (P * K) * ((2 : ℤ) ^ P - (3 : ℤ) ^ Q) *
          (↑(shortcutWordDrift slipBlk) - ↑(shortcutWordDrift baseBlk)) := by ring

private theorem dvd_rotateWordLeft_P_of_dvd {P Q : ℕ} (u v : List Bool)
    (hu_len : u.length = P) (hu_ones : shortcutOnes u = Q)
    (hle : 3 ^ (Q + shortcutOnes v) ≤ 2 ^ (P + v.length)) :
    let w := u ++ v
    let D := 2 ^ w.length - 3 ^ shortcutOnes w
    D ∣ shortcutWordDrift w → D ∣ shortcutWordDrift (v ++ u) := by
  intro w D hdiv
  have hS : w.length = P + v.length := by simp [w, List.length_append, hu_len]
  have hA : shortcutOnes w = Q + shortcutOnes v := by simp [w, shortcutOnes_append, hu_ones]
  have hrot : shortcutWordDrift (v ++ u) =
      3 ^ Q * shortcutWordDrift v + 2 ^ v.length * shortcutWordDrift u := by
    rw [shortcutWordDrift_append, hu_ones]
  have hw_eq : shortcutWordDrift w =
      3 ^ shortcutOnes v * shortcutWordDrift u + 2 ^ P * shortcutWordDrift v := by
    dsimp [w]
    rw [shortcutWordDrift_append, hu_len]
  have hrelZ : (2 : ℤ) ^ P * (shortcutWordDrift (v ++ u) : ℤ) -
      (3 : ℤ) ^ Q * (shortcutWordDrift w : ℤ) =
      (D : ℤ) * (shortcutWordDrift u : ℤ) := by
    have hD_Z : (D : ℤ) = (2 : ℤ) ^ (P + v.length) - (3 : ℤ) ^ (Q + shortcutOnes v) := by
      dsimp [D]
      rw [hS, hA, Int.ofNat_sub hle]
      push_cast
      rfl
    rw [hrot, hw_eq, hD_Z]
    push_cast
    have h2 : (2 : ℤ) ^ (P + v.length) = (2 : ℤ) ^ P * (2 : ℤ) ^ v.length := by rw [pow_add]
    have h3 : (3 : ℤ) ^ (Q + shortcutOnes v) = (3 : ℤ) ^ Q * (3 : ℤ) ^ shortcutOnes v := by rw [pow_add]
    rw [h2, h3]
    ring
  have hdvdZ : (D : ℤ) ∣ (2 : ℤ) ^ P * (shortcutWordDrift (v ++ u) : ℤ) := by
    have hd1 : (D : ℤ) ∣ (3 : ℤ) ^ Q * (shortcutWordDrift w : ℤ) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hdiv) _
    have hd2 : (D : ℤ) ∣ (D : ℤ) * (shortcutWordDrift u : ℤ) := dvd_mul_right _ _
    have hsum : (D : ℤ) ∣ (D : ℤ) * (shortcutWordDrift u : ℤ) + (3 : ℤ) ^ Q * (shortcutWordDrift w : ℤ) :=
      dvd_add hd2 hd1
    have heq : (2 : ℤ) ^ P * (shortcutWordDrift (v ++ u) : ℤ) =
        (D : ℤ) * (shortcutWordDrift u : ℤ) + (3 : ℤ) ^ Q * (shortcutWordDrift w : ℤ) := by linarith
    rwa [heq]
  have hdvd_nat : D ∣ 2 ^ P * shortcutWordDrift (v ++ u) := Int.natCast_dvd.mp hdvdZ
  -- Show D is odd (`S ≥ P`? Wait: if `P = 0` then `2^P = 1`; if `P ≥ 1` & `v.length`... Actually `D = 2^S - 3^A` has gcd with 2 = 1 whenever `1 ≤ P + v.length` and `1 ≤ ...`, or if `D` is even? Wait: `3^(Q + ones v)` is ALWAYS odd! So if `P ≥ 1`, `2^(P + v.length)` is even, hence `D` is odd!)
  cases P with
  | zero =>
    simpa using hdvd_nat
  | succ p =>
    have h3odd : 3 ^ (Q + shortcutOnes v) % 2 = 1 := by
      induction (Q + shortcutOnes v) with
      | zero => decide
      | succ k ih => rw [pow_succ]; omega
    have h2even : 2 ∣ 2 ^ ((p + 1) + v.length) := dvd_pow_self 2 (by omega)
    have hDodd : D % 2 = 1 := by
      dsimp [D]
      rw [hS, hA]
      omega
    have hcop : Nat.Coprime D (2 ^ (p + 1)) :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hd => by
        have := Nat.mod_eq_zero_of_dvd hd
        omega).symm.pow_right (p + 1)
    exact hcop.dvd_of_dvd_mul_left hdvd_nat

/-- **Unconditional Infinite Periodic-Slip Exclusion (`periodic_block_smooth_swap_no_integer_cycle`):**
for any base block `baseBlk` and slipped block `slipBlk` of shared `(P, Q)` (`P ≥ 1, Q ≥ 1, 3^Q < 2^P`)
whose `shortcutWordDrift` values differ by a pure `{2, 3}`-smooth factor `2^a * 3^b`, **none**
of the infinite slip words `w_K = slipBlk^(K + 1) ++ baseBlk` (`K : ℕ`) can ever satisfy
`cycleDen w_K ∣ shortcutWordDrift w_K`. -/
theorem periodic_block_smooth_swap_no_integer_cycle (P Q a b : ℕ)
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hlt : 3 ^ Q < 2 ^ P)
    (baseBlk slipBlk : List Bool)
    (hbase_len : baseBlk.length = P) (hslip_len : slipBlk.length = P)
    (hbase_ones : shortcutOnes baseBlk = Q) (hslip_ones : shortcutOnes slipBlk = Q)
    (hdiff : shortcutWordDrift baseBlk = shortcutWordDrift slipBlk + 2 ^ a * 3 ^ b ∨
      shortcutWordDrift slipBlk = shortcutWordDrift baseBlk + 2 ^ a * 3 ^ b) :
    ∀ K : ℕ, ¬ (cycleDen ((List.replicate (K + 1) slipBlk).flatten ++ baseBlk) ∣
      shortcutWordDrift ((List.replicate (K + 1) slipBlk).flatten ++ baseBlk)) := by
  intro K hdvd
  set w := (List.replicate (K + 1) slipBlk).flatten ++ baseBlk
  have hw_len : w.length = P * (K + 2) := by
    dsimp [w]
    rw [List.length_append, replicate_flatten_length P (K + 1) slipBlk hslip_len, hbase_len]
    ring
  have hw_ones : shortcutOnes w = Q * (K + 2) := by
    dsimp [w]
    rw [shortcutOnes_append, replicate_flatten_shortcutOnes Q (K + 1) slipBlk hslip_ones, hbase_ones]
    ring
  have hle_full : 3 ^ (Q * (K + 2)) ≤ 2 ^ (P * (K + 2)) := by
    have hpow : (3 ^ Q) ^ (K + 2) ≤ (2 ^ P) ^ (K + 2) := Nat.pow_le_pow_left hlt.le (K + 2)
    simpa [Nat.pow_mul] using hpow
  have hD_eq : cycleDen w = (2 ^ P - 3 ^ Q) * geomPQ P Q (K + 2) := by
    unfold cycleDen
    rw [hw_len, hw_ones, dPQ_mul_geomPQ P Q (K + 2) hlt.le]
  have hsplit_w : w = slipBlk ++ ((List.replicate K slipBlk).flatten ++ baseBlk) := by
    dsimp [w]
    simp [List.replicate_succ, List.flatten_cons, List.append_assoc]
  have hrot_eq : rotateWordLeft P w = (List.replicate K slipBlk).flatten ++ baseBlk ++ slipBlk :=
    replicate_append_rotate P K slipBlk baseBlk hslip_len
  have hrot_dvd : cycleDen w ∣ shortcutWordDrift (rotateWordLeft P w) := by
    have hlen_tail : ((List.replicate K slipBlk).flatten ++ baseBlk).length = P * (K + 1) := by
      rw [List.length_append, replicate_flatten_length P K slipBlk hslip_len, hbase_len]
      ring
    have hones_tail : shortcutOnes ((List.replicate K slipBlk).flatten ++ baseBlk) = Q * (K + 1) := by
      rw [shortcutOnes_append, replicate_flatten_shortcutOnes Q K slipBlk hslip_ones, hbase_ones]
      ring
    have hrot_dvd_0 := dvd_rotateWordLeft_P_of_dvd (P := P) (Q := Q)
      slipBlk ((List.replicate K slipBlk).flatten ++ baseBlk) hslip_len hslip_ones
      (by
        rw [hlen_tail, hones_tail, show P + P * (K + 1) = P * (K + 2) by ring,
          show Q + Q * (K + 1) = Q * (K + 2) by ring]
        exact hle_full)
    rw [hrot_eq]
    rw [hsplit_w] at hdvd ⊢
    exact hrot_dvd_0 hdvd
  have hdiffZ := periodic_block_shift_drift_diff P Q K baseBlk slipBlk hlt.le hbase_len hslip_len
    hbase_ones hslip_ones
  have hdvdZ : (cycleDen w : ℤ) ∣
      ((shortcutWordDrift (rotateWordLeft P w) : ℤ) - (shortcutWordDrift w : ℤ)) :=
    dvd_sub (Int.natCast_dvd_natCast.mpr hrot_dvd) (Int.natCast_dvd_natCast.mpr hdvd)
  rw [hdiffZ] at hdvdZ
  have hcast_dpq : ((2 ^ P - 3 ^ Q : ℕ) : ℤ) = (2 : ℤ) ^ P - (3 : ℤ) ^ Q := Int.ofNat_sub hlt.le
  have hrhs_eq : (2 : ℤ) ^ (P * K) * ((2 : ℤ) ^ P - (3 : ℤ) ^ Q) * ((2 ^ a * 3 ^ b : ℕ) : ℤ) =
      (((2 ^ P - 3 ^ Q) * (2 ^ (P * K + a) * 3 ^ b) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_mul, hcast_dpq]
    push_cast
    rw [pow_add]
    ring
  have hdvd_nat_diff : cycleDen w ∣ (2 ^ P - 3 ^ Q) * (2 ^ (P * K + a) * 3 ^ b) := by
    have hdvd_Z_pos : (cycleDen w : ℤ) ∣ (((2 ^ P - 3 ^ Q) * (2 ^ (P * K + a) * 3 ^ b) : ℕ) : ℤ) := by
      rcases hdiff with h1 | h2
      · have hlt' : (shortcutWordDrift slipBlk : ℤ) - (shortcutWordDrift baseBlk : ℤ) =
            -((2 ^ a * 3 ^ b : ℕ) : ℤ) := by
          zify; linarith
        rw [hlt'] at hdvdZ
        have hneg : (cycleDen w : ℤ) ∣ -((2 : ℤ) ^ (P * K) * ((2 : ℤ) ^ P - (3 : ℤ) ^ Q) *
            ((2 ^ a * 3 ^ b : ℕ) : ℤ)) := by
          simpa [mul_neg] using hdvdZ
        exact hrhs_eq ▸ dvd_neg.mp hneg
      · have hgt' : (shortcutWordDrift slipBlk : ℤ) - (shortcutWordDrift baseBlk : ℤ) =
            ((2 ^ a * 3 ^ b : ℕ) : ℤ) := by
          zify; linarith
        rw [hgt', hrhs_eq] at hdvdZ
        exact hdvdZ
    exact Int.natCast_dvd.mp hdvd_Z_pos
  rw [hD_eq] at hdvd_nat_diff
  have hdpq_pos_nat : 0 < 2 ^ P - 3 ^ Q := Nat.sub_pos_of_lt hlt
  have hg_dvd : geomPQ P Q (K + 2) ∣ 2 ^ (P * K + a) * 3 ^ b :=
    (Nat.mul_dvd_mul_iff_left hdpq_pos_nat).mp hdvd_nat_diff
  have hcop : Nat.Coprime (geomPQ P Q (K + 2)) (2 ^ (P * K + a) * 3 ^ b) :=
    geomPQ_coprime_two_three_pow P Q (K + 1) (P * K + a) b hP hQ
  have hg_eq1 : geomPQ P Q (K + 2) = 1 := by
    have hgcd := Nat.dvd_gcd (dvd_refl _) hg_dvd
    rw [hcop] at hgcd
    exact Nat.dvd_one.mp hgcd
  have hg_gt1 : 1 < geomPQ P Q (K + 2) := geomPQ_gt_one P Q K hP
  omega

/-- Non-vacuity (`> 2^27`) & 5-foil contrast:
exercises `geomPQ_gt_one` & `geomPQ_coprime_two_three_pow` on `(P=81, Q=51)` above `2^27`,
while showing Foil #1 (`3n-1` at `5`: `2^3 < 3^2`), Foil #2 (`ghostWord28`: `D = 2^28 - 9 > 2^27, D ∤ 5`),
Foil #3 (`5n+1` at `13`: `2^7 - 5^3 = 3`), and Foil #5 (`3n+13` at `211`: `2^8 - 3^5 = 13`). -/
example :
    (2 ^ 27 < 2 ^ 81 - 3 ^ 51) ∧
    (1 < geomPQ 81 51 2) ∧
    Nat.Coprime (geomPQ 81 51 2) (2 ^ 45 * 3 ^ 22) ∧
    (2 ^ 3 < 3 ^ 2) ∧
    ((2 : ℤ) ^ 27 < (2 : ℤ) ^ 28 - 9) ∧
    (2 ^ 7 - 5 ^ 3 = 3) ∧
    (2 ^ 8 - 3 ^ 5 = 13) := by
  refine ⟨by decide, geomPQ_gt_one 81 51 0 (by decide),
    geomPQ_coprime_two_three_pow 81 51 1 45 22 (by decide) (by decide),
    by decide, by norm_num, by decide, by decide⟩

end CollatzAnalytic.LowSelfShiftSwapExclusion

#print axioms CollatzAnalytic.LowSelfShiftSwapExclusion.shortcutWordDrift_adjacent_swap
#print axioms CollatzAnalytic.LowSelfShiftSwapExclusion.dPQ_mul_geomPQ
#print axioms CollatzAnalytic.LowSelfShiftSwapExclusion.geomPQ_coprime_two_three_pow
#print axioms CollatzAnalytic.LowSelfShiftSwapExclusion.periodic_block_shift_drift_diff
#print axioms CollatzAnalytic.LowSelfShiftSwapExclusion.periodic_block_smooth_swap_no_integer_cycle
