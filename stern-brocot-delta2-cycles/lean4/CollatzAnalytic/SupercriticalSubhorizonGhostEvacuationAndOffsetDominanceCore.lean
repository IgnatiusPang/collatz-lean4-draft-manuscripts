/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore

/-!
# Sub-Horizon Supercritical Ghost Evacuation & Offset-Scale Dominance (`#580`)

Establishes two unconditional (`0`-premise) stepping stones across Units 2 and 3 of the Wall 1
framework (`#572`, `#574`, `#577`):

1. **Rung B (`3^b` Trailing-Ones Cancellation & Sub-Horizon Supercritical Ghost Evacuation):**
   For any word ending in `1^b` on `[S₀, S₀ + b)`, `zeroWordC (S₀ + b) w = 3^b * zeroWordC S₀ w`.
   Cancelling `3^b` against `3^m = 3^(m₀ + b)` removes the exponential weight dependence on `b`,
   unconditionally evacuating:
   - every sub-horizon (`1 ≤ S ≤ 21 * B`, `m₀ + b = m`) supercritical trailing-`1` ghost obeying
     `3^m₀ * 2^(B + 1) + zeroWordC S₀ w < 2^S`, and
   - every sub-horizon (`S = u + r + b ≤ 20 * B`, `u r b ≥ 1`) supercritical `singleZeroRunWord u r`
     ghost from `[0, 2^(B + 1))` with **zero** cap on weight `m = u + b` (`D = 3^m - 2^S` up to
     `3^(20*B - 1) ≫ 2^(20*B)`), paired with an unconditional `11 * B < m₀` head-weight floor on
     every `ballotWitnessFinset (2^B) (2^(B+1)) (21*B)` last-zero split `S₀`.
2. **Rung C (Universal `3x + c` Shifted-Defect Identity, Offset Dominance, & Foil 1b Cycles):**
   Proves for every odd offset `c : ℤ` (`c % 2 = 1`) the exact shifted telescoping law
   `2^L * (iterOffsetShortcut c L x₀ + c) = 3^(onesTotal L w) * (x₀ + c) + c * zeroWordC L w`,
   exposes non-homogeneous positive-offset dominance on `[0, 2^(B+1))`, and certifies the exact
   all-`B` growing-offset cycles (`Foil 1b`): `3x - k` at `5*k` (`IsStrictBallotWord L` forever)
   and `3x + 5*k` at `19*k` (period-`5` positive forward-minimum cycle).
-/

namespace CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore

open scoped BigOperators Classical
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.PuncturedShellLagariasUnificationCore
open CollatzAnalytic.RationalGhostShellAccumulationCore
open CollatzAnalytic.RationalGhostTopologicalDensityCore
open CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore

/-! ## 1. Rung B: Trailing-Ones Cancellation & Sub-Horizon Supercritical Ghost Evacuation -/

/-- Whenever `w` is constantly `true` on `[S₀, S₀ + b)`, `onesTotal (S₀ + b) w = onesTotal S₀ w + b`
and `zeroWordC (S₀ + b) w = 3 ^ b * zeroWordC S₀ w`. -/
theorem trailing_ones_onesTotal_and_zeroWordC (S₀ b : ℕ) (w : ℕ → Bool)
    (htrue : ∀ j : ℕ, S₀ ≤ j → j < S₀ + b → w j = true) :
    onesTotal (S₀ + b) w = onesTotal S₀ w + b ∧
      zeroWordC (S₀ + b) w = 3 ^ b * zeroWordC S₀ w := by
  induction b with
  | zero =>
      simp
  | succ b ih =>
      have hsub : ∀ j : ℕ, S₀ ≤ j → j < S₀ + b → w j = true := fun j hj1 hj2 =>
        htrue j hj1 (by omega)
      obtain ⟨ih_ones, ih_zero⟩ := ih hsub
      have hsb : w (S₀ + b) = true := htrue (S₀ + b) (by omega) (by omega)
      rw [show S₀ + (b + 1) = (S₀ + b) + 1 by ring]
      rw [onesTotal_succ, zeroWordC, hsb]
      simp only [↓reduceIte, ih_ones, ih_zero]
      refine ⟨by ring, ?_⟩
      rw [pow_succ']
      ring

/-- Exact trailing-ones cancellation for arbitrary supercritical `2`-adic congruence witnesses:
when `w` ends in `1^b` on `[S₀, S₀ + b)` with `S = S₀ + b ≤ 21 * B` and `2 ^ S + D = 3 ^ (m₀ + b)`,
every witness `z` obeying `3 ^ m₀ * 2 ^ (B + 1) + zeroWordC S₀ w < 2 ^ S` is forced above
`2 ^ (B + 1)`. Note `b` is completely unbounded, covering supercritical `D` past `2 ^ (20 * B)`. -/
theorem supercritical_trailing_ones_ghost_evacuates_target_shell {B S₀ b D z : ℕ}
    {w : ℕ → Bool} (_hS_pos : 1 ≤ S₀ + b) (hS_le : S₀ + b ≤ 21 * B)
    (htrue : ∀ j : ℕ, S₀ ≤ j → j < S₀ + b → w j = true)
    (hD_eq : 2 ^ (S₀ + b) + D = 3 ^ (onesTotal S₀ w + b))
    (hhead : 3 ^ onesTotal S₀ w * 2 ^ (B + 1) + zeroWordC S₀ w < 2 ^ (S₀ + b))
    (hdvd : 2 ^ (21 * B) ∣ D * z + wordC (S₀ + b) w) :
    2 ^ (B + 1) ≤ z := by
  set S := S₀ + b
  set m₀ := onesTotal S₀ w
  obtain ⟨hones, hzero⟩ := trailing_ones_onesTotal_and_zeroWordC S₀ b w htrue
  have hdef := wordC_add_two_pow_eq_three_pow_add_zeroWordC S w
  rw [hones, hzero] at hdef
  have hdef' : wordC S w + 2 ^ S = 3 ^ (m₀ + b) + 3 ^ b * zeroWordC S₀ w := hdef
  have hsum : 3 ^ b * (3 ^ m₀ * (z + 1) + zeroWordC S₀ w) =
      (D * z + wordC S w) + 2 ^ S * (z + 1) := by
    have hpow : 3 ^ (m₀ + b) = 3 ^ b * 3 ^ m₀ := by rw [pow_add]; ring
    have hC : wordC S w = D + 3 ^ b * zeroWordC S₀ w := by linarith
    rw [hC]
    calc
      3 ^ b * (3 ^ m₀ * (z + 1) + zeroWordC S₀ w)
          = (3 ^ b * 3 ^ m₀) * z + (3 ^ b * 3 ^ m₀) + 3 ^ b * zeroWordC S₀ w := by ring
      _ = (2 ^ S + D) * z + (2 ^ S + D) + 3 ^ b * zeroWordC S₀ w := by rw [← hpow, ← hD_eq]
      _ = D * z + (D + 3 ^ b * zeroWordC S₀ w) + 2 ^ S * (z + 1) := by ring
  have h2S_dvd_21B : 2 ^ S ∣ 2 ^ (21 * B) := Nat.pow_dvd_pow 2 hS_le
  have h2S_dvd_sum : 2 ^ S ∣ 3 ^ b * (3 ^ m₀ * (z + 1) + zeroWordC S₀ w) := by
    rw [hsum]
    exact dvd_add (dvd_trans h2S_dvd_21B hdvd) (dvd_mul_right _ _)
  have hcop : Nat.Coprime (2 ^ S) (3 ^ b) := by
    simpa using (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow S b
  have h2S_dvd_core : 2 ^ S ∣ 3 ^ m₀ * (z + 1) + zeroWordC S₀ w :=
    hcop.dvd_of_dvd_mul_left h2S_dvd_sum
  have hcore_pos : 0 < 3 ^ m₀ * (z + 1) + zeroWordC S₀ w :=
    Nat.add_pos_left (Nat.mul_pos (Nat.one_le_pow m₀ 3 (by decide)) (Nat.succ_pos z)) _
  have h2S_le_core : 2 ^ S ≤ 3 ^ m₀ * (z + 1) + zeroWordC S₀ w :=
    Nat.le_of_dvd hcore_pos h2S_dvd_core
  by_contra hlt
  have hz1 : z + 1 ≤ 2 ^ (B + 1) := by omega
  have hmul_le : 3 ^ m₀ * (z + 1) ≤ 3 ^ m₀ * 2 ^ (B + 1) := Nat.mul_le_mul_left _ hz1
  omega

private lemma six_pow_lt_eight_pow (n : ℕ) (hn : 1 ≤ n) : 6 ^ n < 2 ^ (3 * n) := by
  have h8 : 2 ^ (3 * n) = 8 ^ n := by rw [pow_mul]; norm_num
  rw [h8]
  exact Nat.pow_lt_pow_left (by decide : 6 < 8) (by omega)

private lemma singleZeroRun_small_subhorizon_evacuation {B u r b D z : ℕ}
    (hB : 2 ≤ B) (hu : 1 ≤ u) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hS_le : u + r + b ≤ 3 * B + 3)
    (hD_eq : 2 ^ (u + r + b) + D = 3 ^ (u + b)) (hD : 1 ≤ D)
    (hdvd : 2 ^ (21 * B) ∣ D * z + wordC (u + r + b) (singleZeroRunWord u r)) :
    2 ^ (B + 1) ≤ z := by
  set S := u + r + b
  set m := u + b
  set w := singleZeroRunWord u r
  set C := wordC S w
  have hw0 : w 0 = true := by
    simp [w, singleZeroRunWord]
    exact Or.inl hu
  have hC_pos : 1 ≤ C := wordC_ge_one_of_w_zero hw0 S (by omega)
  have hS_pos : 1 ≤ S := by omega
  obtain ⟨hm_eval, hz_eval, _⟩ := singleZeroRunWord_eval_and_strictBallot u r b
  have hbal := wordC_add_two_pow_eq_three_pow_add_zeroWordC S w
  dsimp [S, w] at hm_eval hbal
  rw [hm_eval] at hbal
  have hz_lt : zeroWordC (u + r + b) (singleZeroRunWord u r) < 2 ^ (u + r) * 3 ^ b := by
    have h2u : 1 ≤ 2 ^ u * 3 ^ b := Nat.succ_le_of_lt (by positivity)
    linarith
  have hD_lt : D < 3 ^ m := by
    have h2pow_pos : 1 ≤ 2 ^ (u + r + b) := Nat.one_le_pow _ _ (by decide)
    change D < 3 ^ (u + b)
    linarith
  have hC_lt : C < 3 ^ m + 2 ^ (u + r) * 3 ^ b := by
    have h2pow_pos : 1 ≤ 2 ^ (u + r + b) := Nat.one_le_pow _ _ (by decide)
    change wordC (u + r + b) (singleZeroRunWord u r) < 3 ^ (u + b) + 2 ^ (u + r) * 3 ^ b
    linarith
  have h3b_le_3m : 3 ^ b ≤ 3 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
  have h2ur_le_2S : 2 ^ (u + r) ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
  have h2ur3b_le : 2 ^ (u + r) * 3 ^ b ≤ 2 ^ S * 3 ^ m := Nat.mul_le_mul h2ur_le_2S h3b_le_3m
  have h3m_le_4 : 3 ^ m ≤ 2 ^ (6 * B + 6) := by
    have h3_le_4 : 3 ^ m ≤ 4 ^ (3 * B + 3) := by
      calc
        3 ^ m ≤ 3 ^ (3 * B + 3) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 4 ^ (3 * B + 3) := Nat.pow_le_pow_left (by decide : 3 ≤ 4) _
    have h4_eq : 4 ^ (3 * B + 3) = 2 ^ (6 * B + 6) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      ring_nf
    linarith
  have hrem_lt : 2 ^ (B + 1) + 1 + 2 ^ S < 2 ^ (3 * B + 4) := by
    have h2B1 : 2 ^ (B + 1) + 1 < 2 ^ (3 * B + 3) := by
      have hpow : 2 ^ (B + 1) < 2 ^ (3 * B + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
      have h21 : 1 ≤ 2 ^ (3 * B + 2) := Nat.one_le_pow _ _ (by decide)
      rw [show 3 * B + 3 = (3 * B + 2) + 1 by ring, pow_succ']
      omega
    have h2S_le : 2 ^ S ≤ 2 ^ (3 * B + 3) := Nat.pow_le_pow_right (by decide) hS_le
    rw [show 3 * B + 4 = (3 * B + 3) + 1 by ring, pow_succ']
    omega
  have hbound : D * 2 ^ (B + 1) + C < 2 ^ (21 * B) := by
    have h21 : 9 * B + 10 ≤ 21 * B := by omega
    have hpow21 : 2 ^ (9 * B + 10) ≤ 2 ^ (21 * B) := Nat.pow_le_pow_right (by decide) h21
    calc
      D * 2 ^ (B + 1) + C
          < 3 ^ m * 2 ^ (B + 1) + (3 ^ m + 2 ^ S * 3 ^ m) := by
              have hmul : D * 2 ^ (B + 1) < 3 ^ m * 2 ^ (B + 1) :=
                Nat.mul_lt_mul_of_pos_right hD_lt (by positivity)
              omega
      _ = 3 ^ m * (2 ^ (B + 1) + 1 + 2 ^ S) := by ring
      _ < 2 ^ (6 * B + 6) * 2 ^ (3 * B + 4) :=
            Nat.mul_lt_mul_of_le_of_lt' h3m_le_4 hrem_lt (by positivity)
      _ = 2 ^ (9 * B + 10) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ (21 * B) := hpow21
  exact (fixed_rational_ghost_evacuates_target_shell D C B z hD hC_pos hbound).1 hdvd

/-- **Universal Sub-Horizon `singleZeroRunWord` Supercritical Ghost Evacuation (`∀ B ≥ 2`):**
For EVERY `B ≥ 2` and EVERY supercritical `singleZeroRunWord u r` ghost (`1 ≤ u, r, b`,
`S = u + r + b ≤ 20 * B`, `2 ^ S + D = 3 ^ (u + b)` with `1 ≤ D`), zero congruence witnesses exist
in `[0, 2 ^ (B + 1))` regardless of how close `m = u + b` gets to `20 * B - 1`
(`D` up to `3 ^ (20 * B - 1) ≫ 2 ^ (20 * B)`). -/
theorem singleZeroRun_subhorizon_supercritical_evacuates_target_shell {B u r b D z : ℕ}
    (hB : 2 ≤ B) (hu : 1 ≤ u) (hr : 1 ≤ r) (hb : 1 ≤ b)
    (hS_le : u + r + b ≤ 20 * B)
    (hD_eq : 2 ^ (u + r + b) + D = 3 ^ (u + b)) (hD : 1 ≤ D)
    (hdvd : 2 ^ (21 * B) ∣ D * z + wordC (u + r + b) (singleZeroRunWord u r)) :
    2 ^ (B + 1) ≤ z := by
  by_cases hu_hi : B + 2 ≤ u
  · set S := u + r + b
    set m := u + b
    set w := singleZeroRunWord u r
    have hS_ge_B2 : B + 2 ≤ S := by omega
    have hS_le_21B : S ≤ 21 * B := by omega
    obtain ⟨hm_eval, hz_eval, _⟩ := singleZeroRunWord_eval_and_strictBallot u r b
    have h2u_dvd_zc : 2 ^ u ∣ zeroWordC S w := by
      have hz_eq : zeroWordC S w = 2 ^ u * ((2 ^ r - 1) * 3 ^ b) := by
        have hr_pow : (2 : ℤ) ^ (u + r) = (2 : ℤ) ^ u * (2 : ℤ) ^ r := by rw [← pow_add]
        have hr1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
        zify [hr1] at hz_eval ⊢
        rw [hr_pow] at hz_eval
        linarith
      exact ⟨(2 ^ r - 1) * 3 ^ b, hz_eq⟩
    have h2B2_dvd_zc : 2 ^ (B + 2) ∣ zeroWordC S w :=
      dvd_trans (Nat.pow_dvd_pow 2 hu_hi) h2u_dvd_zc
    have h2B2_dvd_2S : 2 ^ (B + 2) ∣ 2 ^ S := Nat.pow_dvd_pow 2 hS_ge_B2
    have h2B2_dvd_21B : 2 ^ (B + 2) ∣ 2 ^ (21 * B) := Nat.pow_dvd_pow 2 (by omega)
    have hdef := wordC_add_two_pow_eq_three_pow_add_zeroWordC S w
    dsimp [S, w] at hm_eval hdef
    rw [hm_eval] at hdef
    have hDz : D * z + 2 ^ S * z = 3 ^ m * z := by
      rw [← add_mul, add_comm D, hD_eq]
    have hsum : 3 ^ m * (z + 1) + zeroWordC S w =
        (D * z + wordC S w) + 2 ^ S * (z + 1) := by
      have hDeq : 2 ^ S + D = 3 ^ m := hD_eq
      dsimp [m] at hDeq hDz ⊢
      linarith
    have h2B2_dvd_rhs : 2 ^ (B + 2) ∣ (D * z + wordC S w) + 2 ^ S * (z + 1) :=
      dvd_add (dvd_trans h2B2_dvd_21B hdvd) (dvd_mul_of_dvd_left h2B2_dvd_2S _)
    rw [← hsum] at h2B2_dvd_rhs
    have h2B2_dvd_mul : 2 ^ (B + 2) ∣ 3 ^ m * (z + 1) :=
      (Nat.dvd_add_left h2B2_dvd_zc).mp h2B2_dvd_rhs
    have hcop : Nat.Coprime (2 ^ (B + 2)) (3 ^ m) := by
      simpa using (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow (B + 2) m
    have hge_z1 : 2 ^ (B + 2) ≤ z + 1 := Nat.le_of_dvd (Nat.succ_pos z) (hcop.dvd_of_dvd_mul_left h2B2_dvd_mul)
    rw [pow_succ'] at hge_z1
    have h2B1_pos : 1 ≤ 2 ^ (B + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  · by_cases hS_big : 3 * B + 4 ≤ u + r + b
    · set S₀ := u + r
      set w := singleZeroRunWord u r
      have htrue : ∀ j : ℕ, S₀ ≤ j → j < S₀ + b → w j = true := fun j hj1 _ => by
        simp [w, singleZeroRunWord, show u + r ≤ j from hj1]
      have hm₀ : onesTotal S₀ w = u := by
        have h1 := (singleZeroRunWord_eval_and_strictBallot u r 0).1
        simpa [S₀, w] using h1
      have hz₀ : zeroWordC S₀ w + 2 ^ u = 2 ^ (u + r) := by
        have h1 := (singleZeroRunWord_eval_and_strictBallot u r 0).2.1
        simpa [S₀, w] using h1
      have hu_le : u ≤ B + 1 := by omega
      have h6_lt : 3 ^ u * 2 ^ (B + 1) < 2 ^ (S₀ + b - 1) := by
        have h3u : 3 ^ u * 2 ^ (B + 1) ≤ 6 ^ (B + 1) := by
          rw [show (6 : ℕ) = 3 * 2 by decide, mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hu_le)
        have h68 := six_pow_lt_eight_pow (B + 1) (by omega)
        have h8_le : 2 ^ (3 * (B + 1)) ≤ 2 ^ (S₀ + b - 1) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        exact lt_of_le_of_lt h3u (lt_of_lt_of_le h68 h8_le)
      have hz0_lt : zeroWordC S₀ w < 2 ^ (S₀ + b - 1) := by
        have h2u_pos : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by decide)
        have hS0_le : S₀ ≤ S₀ + b - 1 := by omega
        have hpow_le : 2 ^ S₀ ≤ 2 ^ (S₀ + b - 1) := Nat.pow_le_pow_right (by decide) hS0_le
        have hz0' : zeroWordC S₀ w + 2 ^ u = 2 ^ S₀ := hz₀
        omega
      have hhead : 3 ^ onesTotal S₀ w * 2 ^ (B + 1) + zeroWordC S₀ w < 2 ^ (S₀ + b) := by
        have h2pow : 2 ^ (S₀ + b) = 2 * 2 ^ (S₀ + b - 1) := by
          conv_lhs => rw [show S₀ + b = (S₀ + b - 1) + 1 by omega, pow_succ']
        rw [hm₀]
        omega
      have hD_eq' : 2 ^ (S₀ + b) + D = 3 ^ (onesTotal S₀ w + b) := by
        rw [hm₀, show S₀ + b = u + r + b by ring]
        exact hD_eq
      exact supercritical_trailing_ones_ghost_evacuates_target_shell (by omega) (by omega) htrue
        hD_eq' hhead (by simpa [Nat.add_assoc] using hdvd)
    · exact singleZeroRun_small_subhorizon_evacuation hB hu hr hb (by omega) hD_eq hD hdvd

private lemma target_shell_rem_lt_two_pow {B : ℕ} (hB : 2 ≤ B) :
    2 ^ (B + 1) + 11 * B < 2 ^ (3 * B) := by
  induction B, hB using Nat.le_induction with
  | base => decide
  | succ B hB ih =>
      have h2B : 2 * (2 ^ (B + 1) + 11 * B) < 2 * 2 ^ (3 * B) := by omega
      have h11 : 11 * (B + 1) ≤ 22 * B := by omega
      have h23 : 2 * 2 ^ (3 * B) ≤ 2 ^ (3 * (B + 1)) := by
        rw [show 3 * (B + 1) = 3 * B + 3 by ring, pow_add]
        omega
      calc
        2 ^ (B + 1 + 1) + 11 * (B + 1) = 2 * 2 ^ (B + 1) + 11 * (B + 1) := by rw [pow_succ']
        _ ≤ 2 * (2 ^ (B + 1) + 11 * B) := by omega
        _ < 2 * 2 ^ (3 * B) := h2B
        _ ≤ 2 ^ (3 * (B + 1)) := h23

/-- **Target-Shell Witness Last-Zero Head-Weight Floor (`∀ B ≥ 2`):**
For every `x₀ ∈ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B)` (`B ≥ 2`) and any split
`S₀ ≤ 21 * B` whose suffix `[S₀, 21 * B)` is all `1`s, cancelling `3 ^ (21 * B - S₀)` forces
`2 ^ (21 * B) ≤ 3 ^ m₀ * (x₀ + 1) + zeroWordC S₀ w` and strictly `11 * B < m₀`. -/
theorem target_shell_witness_last_zero_head_weight_floor {B x₀ S₀ : ℕ} (hB : 2 ≤ B)
    (hx_mem : x₀ ∈ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B))
    (hS0_le : S₀ ≤ 21 * B)
    (htrue : ∀ j : ℕ, S₀ ≤ j → j < 21 * B → (iterShortcut j x₀ % 2 == 1) = true) :
    let w : ℕ → Bool := fun k => (iterShortcut k x₀ % 2 == 1)
    2 ^ (21 * B) ≤ 3 ^ onesTotal S₀ w * (x₀ + 1) + zeroWordC S₀ w ∧ 11 * B < onesTotal S₀ w := by
  intro w
  rw [ballotWitnessFinset, Finset.mem_filter, Finset.mem_Ico] at hx_mem
  rcases hx_mem with ⟨⟨hx_lo, hx_hi⟩, hw_strict⟩
  set L := 21 * B
  set b := L - S₀
  have hLb : S₀ + b = L := Nat.add_sub_cancel' hS0_le
  have htrue' : ∀ j : ℕ, S₀ ≤ j → j < S₀ + b → w j = true := fun j hj1 hj2 =>
    htrue j hj1 (by omega)
  obtain ⟨hones, hzero⟩ := trailing_ones_onesTotal_and_zeroWordC S₀ b w htrue'
  rw [hLb] at hones hzero
  have hdvd : 2 ^ L ∣ 3 ^ onesTotal L w * x₀ + wordC L w := iterShortcut_wordC_two_pow_dvd L x₀
  have hdef' : wordC L w + 2 ^ L = 3 ^ (onesTotal S₀ w + b) + 3 ^ b * zeroWordC S₀ w := by
    rw [← hones, ← hzero]
    exact wordC_add_two_pow_eq_three_pow_add_zeroWordC L w
  have hsum : 3 ^ b * (3 ^ onesTotal S₀ w * (x₀ + 1) + zeroWordC S₀ w) =
      (3 ^ onesTotal L w * x₀ + wordC L w) + 2 ^ L := by
    rw [hones]
    rw [pow_add] at hdef' ⊢
    linarith
  have h2L_dvd_rhs : 2 ^ L ∣ (3 ^ onesTotal L w * x₀ + wordC L w) + 2 ^ L :=
    dvd_add hdvd dvd_rfl
  rw [← hsum] at h2L_dvd_rhs
  have hcop : Nat.Coprime (2 ^ L) (3 ^ b) := by
    simpa using (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow L b
  have h2L_dvd_core : 2 ^ L ∣ 3 ^ onesTotal S₀ w * (x₀ + 1) + zeroWordC S₀ w :=
    hcop.dvd_of_dvd_mul_left h2L_dvd_rhs
  have hcore_pos : 0 < 3 ^ onesTotal S₀ w * (x₀ + 1) + zeroWordC S₀ w :=
    Nat.add_pos_left (Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.succ_pos x₀)) _
  have h2L_le_core : 2 ^ L ≤ 3 ^ onesTotal S₀ w * (x₀ + 1) + zeroWordC S₀ w :=
    Nat.le_of_dvd hcore_pos h2L_dvd_core
  refine ⟨h2L_le_core, ?_⟩
  by_contra hnot
  have hm₀_le : onesTotal S₀ w ≤ 11 * B := by omega
  rcases Nat.eq_zero_or_pos S₀ with rfl | hS0_pos
  · have hz0 : zeroWordC 0 w = 0 := rfl
    have ho0 : onesTotal 0 w = 0 := rfl
    rw [hz0, ho0, pow_zero, one_mul, add_zero] at h2L_le_core
    have h21_lt : B + 1 < 21 * B := by omega
    have hpow_lt : 2 ^ (B + 1) < 2 ^ L := Nat.pow_lt_pow_right (by decide) h21_lt
    omega
  · have hw_strict_word : IsStrictBallotWord L w :=
      (isBallotCongruenceWitness_iff_isStrictBallotWord L x₀).mp hw_strict
    have hw_S0 : IsStrictBallotWord S₀ w := fun t ht1 htS => hw_strict_word t ht1 (le_trans htS hS0_le)
    have h3z : 3 * zeroWordC S₀ w < onesTotal S₀ w * 3 ^ onesTotal S₀ w :=
      strictBallotWord_three_mul_zeroWordC_lt hS0_pos hw_S0
    have hz_le : zeroWordC S₀ w ≤ 11 * B * 3 ^ onesTotal S₀ w := by nlinarith
    have h3m_le : 3 ^ onesTotal S₀ w ≤ 2 ^ (18 * B) := by
      have h3_11 : 3 ^ 11 ≤ 2 ^ 18 := by decide
      calc
        3 ^ onesTotal S₀ w ≤ 3 ^ (11 * B) := Nat.pow_le_pow_right (by decide) hm₀_le
        _ = (3 ^ 11) ^ B := by rw [pow_mul]
        _ ≤ (2 ^ 18) ^ B := Nat.pow_le_pow_left h3_11 B
        _ = 2 ^ (18 * B) := by rw [← pow_mul]
    have hx1_le : x₀ + 1 ≤ 2 ^ (B + 1) := by omega
    have hcore_lt : 3 ^ onesTotal S₀ w * (x₀ + 1) + zeroWordC S₀ w < 2 ^ L := by
      calc
        3 ^ onesTotal S₀ w * (x₀ + 1) + zeroWordC S₀ w
            ≤ 3 ^ onesTotal S₀ w * 2 ^ (B + 1) + 11 * B * 3 ^ onesTotal S₀ w := by
                exact Nat.add_le_add (Nat.mul_le_mul_left _ hx1_le) hz_le
        _ = 3 ^ onesTotal S₀ w * (2 ^ (B + 1) + 11 * B) := by ring
        _ < 2 ^ (18 * B) * 2 ^ (3 * B) :=
              Nat.mul_lt_mul_of_le_of_lt' h3m_le (target_shell_rem_lt_two_pow hB) (by positivity)
        _ = 2 ^ L := by rw [← pow_add]; simp [L]; ring_nf
    omega

/-! ## 2. Rung C: Universal `3x + c` Shifted-Defect Identity & Foil 1b Growing-Offset Cycles -/

/-- Generalized `3x + c` shortcut step on integers (`c : ℤ`). -/
def offsetShortcutStep (c y : ℤ) : ℤ :=
  if y % 2 = 1 then (3 * y + c) / 2 else y / 2

/-- `L`-step iteration of `offsetShortcutStep c`. -/
def iterOffsetShortcut (c : ℤ) : ℕ → ℤ → ℤ
  | 0, x => x
  | L + 1, x => offsetShortcutStep c (iterOffsetShortcut c L x)

/-- Parity word along the `3x + c` integer orbit from `x₀`. -/
def offsetWord (c x₀ : ℤ) (k : ℕ) : Bool :=
  (iterOffsetShortcut c k x₀ % 2 == 1)

/-- **Universal `3x + c` Shifted-Defect Telescoping Identity (`∀ c odd ∈ ℤ`, `∀ L`, `∀ x₀`):**
`2 ^ L * (iterOffsetShortcut c L x₀ + c) = 3 ^ (onesTotal L w) * (x₀ + c) + c * zeroWordC L w`. -/
theorem iterOffsetShortcut_add_offset_block_eq {c : ℤ} (hc : c % 2 = 1) (L : ℕ) (x₀ : ℤ) :
    2 ^ L * (iterOffsetShortcut c L x₀ + c) =
      3 ^ onesTotal L (offsetWord c x₀) * (x₀ + c) + c * (zeroWordC L (offsetWord c x₀) : ℤ) := by
  induction L with
  | zero =>
      simp [iterOffsetShortcut, onesTotal, zeroWordC]
  | succ L ih =>
      set y := iterOffsetShortcut c L x₀
      rw [onesTotal_succ, zeroWordC, iterOffsetShortcut]
      by_cases hodd : y % 2 = 1
      · have hwt : offsetWord c x₀ L = true := by
          simp [offsetWord, y, hodd]
        have hs : 2 * (offsetShortcutStep c y + c) = 3 * (y + c) := by
          unfold offsetShortcutStep
          simp only [hodd, ↓reduceIte]
          omega
        simp only [hwt, ↓reduceIte]
        calc
          (2 : ℤ) ^ (L + 1) * (offsetShortcutStep c y + c)
              = (2 : ℤ) ^ L * (2 * (offsetShortcutStep c y + c)) := by rw [pow_succ]; ring
          _ = (2 : ℤ) ^ L * (3 * (y + c)) := by rw [hs]
          _ = 3 * ((2 : ℤ) ^ L * (y + c)) := by ring
          _ = 3 * (3 ^ onesTotal L (offsetWord c x₀) * (x₀ + c) +
                c * (zeroWordC L (offsetWord c x₀) : ℤ)) := by rw [ih]
          _ = 3 ^ (onesTotal L (offsetWord c x₀) + 1) * (x₀ + c) +
                c * (3 * (zeroWordC L (offsetWord c x₀) : ℤ)) := by rw [pow_succ]; ring
          _ = 3 ^ (onesTotal L (offsetWord c x₀) + 1) * (x₀ + c) +
                c * ((3 * zeroWordC L (offsetWord c x₀) : ℕ) : ℤ) := by push_cast; rfl
      · have hev : y % 2 = 0 := by omega
        have hwf : offsetWord c x₀ L = false := by
          simp [offsetWord, y, hev]
        have hs : 2 * (offsetShortcutStep c y + c) = (y + c) + c := by
          unfold offsetShortcutStep
          simp only [hodd, ↓reduceIte]
          omega
        simp only [hwf, Bool.false_eq_true, ↓reduceIte, add_zero]
        calc
          (2 : ℤ) ^ (L + 1) * (offsetShortcutStep c y + c)
              = (2 : ℤ) ^ L * (2 * (offsetShortcutStep c y + c)) := by rw [pow_succ]; ring
          _ = (2 : ℤ) ^ L * ((y + c) + c) := by rw [hs]
          _ = (2 : ℤ) ^ L * (y + c) + c * (2 : ℤ) ^ L := by ring
          _ = (3 ^ onesTotal L (offsetWord c x₀) * (x₀ + c) +
                c * (zeroWordC L (offsetWord c x₀) : ℤ)) + c * (2 : ℤ) ^ L := by rw [ih]
          _ = 3 ^ onesTotal L (offsetWord c x₀) * (x₀ + c) +
                c * ((zeroWordC L (offsetWord c x₀) + 2 ^ L : ℕ) : ℤ) := by push_cast; ring

/-- **Positive-Offset Archimedean Dominance Bound (Rung C):**
For any positive odd offset `c : ℕ` (`1 ≤ c`, `c % 2 = 1`), any `B ≥ 2`, any `x₀ : ℕ`, and any split
`S₀ ≤ 21 * B` with all-`true` suffix on `[S₀, 21 * B)` under `iterOffsetShortcut (c : ℤ)`,
cancelling `3 ^ (21 * B - S₀)` forces `2 ^ (21 * B) ≤ 3 ^ m₀ * (x₀ + c) + c * zeroWordC S₀ w`,
explicitly showing how `c ≪ 2^B` strengthens the head-weight constraint vs. growing `c ≍ 2^B`. -/
theorem positive_offset_archimedean_dominance_head_weight_bound {B c x₀ S₀ : ℕ}
    (hc_pos : 1 ≤ c) (hc_odd : c % 2 = 1) (hS0_le : S₀ ≤ 21 * B)
    (htrue : ∀ j : ℕ, S₀ ≤ j → j < 21 * B → offsetWord (c : ℤ) (x₀ : ℤ) j = true) :
    2 ^ (21 * B) ≤
      3 ^ onesTotal S₀ (offsetWord (c : ℤ) (x₀ : ℤ)) * (x₀ + c) +
        c * zeroWordC S₀ (offsetWord (c : ℤ) (x₀ : ℤ)) := by
  set L := 21 * B
  set b := L - S₀
  set w := offsetWord (c : ℤ) (x₀ : ℤ)
  have hLb : S₀ + b = L := Nat.add_sub_cancel' hS0_le
  have htrue' : ∀ j : ℕ, S₀ ≤ j → j < S₀ + b → w j = true := fun j hj1 hj2 =>
    htrue j hj1 (by omega)
  obtain ⟨hones, hzero⟩ := trailing_ones_onesTotal_and_zeroWordC S₀ b w htrue'
  rw [hLb] at hones hzero
  have htel := iterOffsetShortcut_add_offset_block_eq (by exact_mod_cast hc_odd : (c : ℤ) % 2 = 1) L (x₀ : ℤ)
  have hy_nonneg : ∀ t : ℕ, (0 : ℤ) ≤ iterOffsetShortcut (c : ℤ) t (x₀ : ℤ) := by
    intro t
    induction t with
    | zero => exact Int.natCast_nonneg x₀
    | succ t iht =>
        rw [iterOffsetShortcut, offsetShortcutStep]
        split_ifs <;> omega
  have hpos_rhs : (0 : ℤ) < 2 ^ L * (iterOffsetShortcut (c : ℤ) L (x₀ : ℤ) + c) := by
    have h1 : (0 : ℤ) < (c : ℤ) := by exact_mod_cast hc_pos
    have h2 : (0 : ℤ) ≤ iterOffsetShortcut (c : ℤ) L (x₀ : ℤ) := hy_nonneg L
    have h3 : (0 : ℤ) < (2 : ℤ) ^ L := by positivity
    nlinarith
  have hdvd_z : ((2 ^ L : ℕ) : ℤ) ∣
      ((3 ^ b : ℕ) : ℤ) * ((3 ^ onesTotal S₀ w * (x₀ + c) + c * zeroWordC S₀ w : ℕ) : ℤ) := by
    refine ⟨iterOffsetShortcut (c : ℤ) L (x₀ : ℤ) + c, ?_⟩
    push_cast
    have htel' : (2 : ℤ) ^ L * (iterOffsetShortcut (c : ℤ) L (x₀ : ℤ) + c) =
        (3 : ℤ) ^ (onesTotal S₀ w + b) * ((x₀ : ℤ) + c) + c * ((3 ^ b * zeroWordC S₀ w : ℕ) : ℤ) := by
      simpa [w, hones, hzero] using htel
    rw [htel', pow_add]
    push_cast
    ring
  have hdvd_nat : 2 ^ L ∣ 3 ^ b * (3 ^ onesTotal S₀ w * (x₀ + c) + c * zeroWordC S₀ w) :=
    Int.ofNat_dvd.mp hdvd_z
  have hcop : Nat.Coprime (2 ^ L) (3 ^ b) := by
    simpa using (Nat.coprime_two_left.mpr (by decide : Odd 3)).pow L b
  have hdvd_core : 2 ^ L ∣ 3 ^ onesTotal S₀ w * (x₀ + c) + c * zeroWordC S₀ w :=
    hcop.dvd_of_dvd_mul_left hdvd_nat
  have hcore_pos : 0 < 3 ^ onesTotal S₀ w * (x₀ + c) + c * zeroWordC S₀ w := by
    have h1 : 1 ≤ 3 ^ onesTotal S₀ w := Nat.one_le_pow _ _ (by decide)
    nlinarith
  exact Nat.le_of_dvd hcore_pos hdvd_core

private lemma minus_k_5k_mod3_steps {k : ℕ} (hk : k % 2 = 1) :
    ∀ q r : ℕ, r < 3 →
      iterOffsetShortcut (-(k : ℤ)) (3 * q + r) (5 * k) =
        iterOffsetShortcut (-(k : ℤ)) r (5 * k) := by
  have hc0 : iterOffsetShortcut (-(k : ℤ)) 3 (5 * k) = (5 * k : ℤ) := by
    have h1 : (5 * k : ℤ) % 2 = 1 := by omega
    have h2 : (7 * k : ℤ) % 2 = 1 := by omega
    have h3 : (10 * k : ℤ) % 2 = 0 := by omega
    have hs0 : offsetShortcutStep (-(k : ℤ)) (5 * k) = 7 * k := by
      unfold offsetShortcutStep; simp only [h1, ↓reduceIte]; omega
    have hs1 : offsetShortcutStep (-(k : ℤ)) (7 * k) = 10 * k := by
      unfold offsetShortcutStep; simp only [h2, ↓reduceIte]; omega
    have hs2 : offsetShortcutStep (-(k : ℤ)) (10 * k) = 5 * k := by
      unfold offsetShortcutStep; simp only [h3]; norm_num; omega
    simp [iterOffsetShortcut, hs0, hs1, hs2]
  have hperiod : ∀ t : ℕ, iterOffsetShortcut (-(k : ℤ)) (t + 3) (5 * k) =
      iterOffsetShortcut (-(k : ℤ)) t (5 * k) := by
    intro t
    induction t with
    | zero => simpa [iterOffsetShortcut] using hc0
    | succ t ih =>
        rw [show (t + 1) + 3 = (t + 3) + 1 by ring, iterOffsetShortcut, ih]
        rfl
  intro q
  induction q with
  | zero => intro r _; simp
  | succ q ih =>
      intro r hr
      rw [show 3 * (q + 1) + r = (3 * q + r) + 3 by ring, hperiod (3 * q + r)]
      exact ih r hr

private lemma onesTotal_period3_two_ones (w : ℕ → Bool)
    (hw0 : ∀ q, w (3 * q) = true) (hw1 : ∀ q, w (3 * q + 1) = true) (hw2 : ∀ q, w (3 * q + 2) = false) :
    ∀ t : ℕ, onesTotal t w = 2 * (t / 3) + min (t % 3) 2 := by
  intro t
  induction t with
  | zero => simp [onesTotal]
  | succ t ih =>
      rw [onesTotal_succ, ih]
      have hdiv : t = 3 * (t / 3) + (t % 3) := (Nat.div_add_mod t 3).symm
      have hmod_lt : t % 3 < 3 := Nat.mod_lt t (by decide)
      rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with h0 | h1 | h2
      · have hwt : w t = true := by rw [hdiv, h0, add_zero]; exact hw0 (t / 3)
        rw [hwt]
        simp only [↓reduceIte]
        have hq : (t + 1) / 3 = t / 3 := by omega
        have hr : (t + 1) % 3 = 1 := by omega
        rw [hq, hr, h0]; norm_num
      · have hwt : w t = true := by rw [hdiv, h1]; exact hw1 (t / 3)
        rw [hwt]
        simp only [↓reduceIte]
        have hq : (t + 1) / 3 = t / 3 := by omega
        have hr : (t + 1) % 3 = 2 := by omega
        rw [hq, hr, h1]; norm_num
      · have hwf : w t = false := by rw [hdiv, h2]; exact hw2 (t / 3)
        rw [hwf]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hq : (t + 1) / 3 = t / 3 + 1 := by omega
        have hr : (t + 1) % 3 = 0 := by omega
        rw [hq, hr, h2]; norm_num; ring

/-- **Foil 1b Growing-Offset Strict-Ballot Infinite Cycle (`3x - k` at `5*k`, `∀ k odd`):**
For every odd `k : ℕ`, `5 * k` is a period-`3` cycle under `3x - k` that stays inside
`IsStrictBallotWord L` for **all** `L ≥ 1` (`B ≥ 3`), firing against any scale-invariant ballot bound. -/
theorem growing_offset_foil1b_minus_k_strict_ballot_forever {k : ℕ} (hk : k % 2 = 1) :
    iterOffsetShortcut (-(k : ℤ)) 3 (5 * k) = 5 * k ∧
      ∀ L : ℕ, 1 ≤ L → IsStrictBallotWord L (offsetWord (-(k : ℤ)) (5 * k)) := by
  have hcyc3 : iterOffsetShortcut (-(k : ℤ)) 3 (5 * k) = 5 * k := by
    have h := minus_k_5k_mod3_steps hk 1 0 (by decide)
    simpa [iterOffsetShortcut] using h
  refine ⟨hcyc3, fun _L _hL t ht1 _htL => ?_⟩
  have hw0 : ∀ q, offsetWord (-(k : ℤ)) (5 * k) (3 * q) = true := fun q => by
    rw [offsetWord, show 3 * q = 3 * q + 0 by ring, minus_k_5k_mod3_steps hk q 0 (by decide)]
    have h5 : (5 * (k : ℤ)) % 2 = 1 := by omega
    simp [iterOffsetShortcut, h5]
  have hw1 : ∀ q, offsetWord (-(k : ℤ)) (5 * k) (3 * q + 1) = true := fun q => by
    rw [offsetWord, minus_k_5k_mod3_steps hk q 1 (by decide)]
    have h5 : (5 * (k : ℤ)) % 2 = 1 := by omega
    have hs0 : offsetShortcutStep (-(k : ℤ)) (5 * k) = 7 * k := by
      unfold offsetShortcutStep; simp only [h5, ↓reduceIte]; omega
    have h7 : (7 * (k : ℤ)) % 2 = 1 := by omega
    simp [iterOffsetShortcut, hs0, h7]
  have hw2 : ∀ q, offsetWord (-(k : ℤ)) (5 * k) (3 * q + 2) = false := fun q => by
    rw [offsetWord, minus_k_5k_mod3_steps hk q 2 (by decide)]
    have h5 : (5 * (k : ℤ)) % 2 = 1 := by omega
    have hs0 : offsetShortcutStep (-(k : ℤ)) (5 * k) = 7 * k := by
      unfold offsetShortcutStep; simp only [h5, ↓reduceIte]; omega
    have h7 : (7 * (k : ℤ)) % 2 = 1 := by omega
    have hs1 : offsetShortcutStep (-(k : ℤ)) (7 * k) = 10 * k := by
      unfold offsetShortcutStep; simp only [h7, ↓reduceIte]; omega
    have h10 : (10 * (k : ℤ)) % 2 = 0 := by omega
    simp [iterOffsetShortcut, hs0, hs1, h10]
  rw [onesTotal_period3_two_ones _ hw0 hw1 hw2 t]
  set q := t / 3
  set r := t % 3
  have ht_eq : t = 3 * q + r := (Nat.div_add_mod t 3).symm
  have hr_lt : r < 3 := Nat.mod_lt t (by decide)
  have h89 : 2 ^ (3 * q) ≤ 3 ^ (2 * q) := by
    rw [pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide : 8 ≤ 9) q
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with h0 | h1 | h2
  · have hq1 : 1 ≤ q := by omega
    rw [ht_eq, h0, add_zero, min_eq_left (by decide : 0 ≤ 2), add_zero, pow_mul, pow_mul]
    exact Nat.pow_lt_pow_left (by decide : 8 < 9) (by omega)
  · rw [ht_eq, h1, min_eq_left (by omega : 1 ≤ 2), pow_add, pow_add]
    have hq_pos : 0 < 3 ^ (2 * q) := by positivity
    nlinarith
  · rw [ht_eq, h2, min_eq_left (by omega : 2 ≤ 2), pow_add, pow_add]
    have hq_pos : 0 < 3 ^ (2 * q) := by positivity
    nlinarith

/-- **Foil 1b Growing-Offset Positive Forward-Minimum Cycle (`3x + 5k` at `19*k`, `∀ k odd`):**
For every odd `k : ℕ`, `19 * k` is a period-`5` positive forward-minimum cycle under `3x + 5k`,
supplying cycles at arbitrary scale `[2^B, 2^(B+1))` (`B ≥ 5`) with zero low-height localisation. -/
theorem growing_offset_foil1b_plus_5k_forward_min_cycle {k : ℕ} (hk : k % 2 = 1) :
    iterOffsetShortcut ((5 * k : ℕ) : ℤ) 5 (19 * k) = 19 * k ∧
      ∀ t : ℕ, (19 * k : ℤ) ≤ iterOffsetShortcut ((5 * k : ℕ) : ℤ) t (19 * k) := by
  set c : ℤ := ((5 * k : ℕ) : ℤ)
  have h19 : (19 * (k : ℤ)) % 2 = 1 := by omega
  have h31 : (31 * (k : ℤ)) % 2 = 1 := by omega
  have h49 : (49 * (k : ℤ)) % 2 = 1 := by omega
  have h76 : (76 * (k : ℤ)) % 2 ≠ 1 := by omega
  have h38 : (38 * (k : ℤ)) % 2 ≠ 1 := by omega
  have hs0 : offsetShortcutStep c (19 * k) = 31 * k := by
    unfold offsetShortcutStep; simp only [h19, ↓reduceIte]; dsimp [c]; omega
  have hs1 : offsetShortcutStep c (31 * k) = 49 * k := by
    unfold offsetShortcutStep; simp only [h31, ↓reduceIte]; dsimp [c]; omega
  have hs2 : offsetShortcutStep c (49 * k) = 76 * k := by
    unfold offsetShortcutStep; simp only [h49, ↓reduceIte]; dsimp [c]; omega
  have hs3 : offsetShortcutStep c (76 * k) = 38 * k := by
    unfold offsetShortcutStep; simp only [h76, ↓reduceIte]; omega
  have hs4 : offsetShortcutStep c (38 * k) = 19 * k := by
    unfold offsetShortcutStep; simp only [h38, ↓reduceIte]; omega
  have hcyc5 : iterOffsetShortcut c 5 (19 * k) = 19 * k := by
    simp [iterOffsetShortcut, hs0, hs1, hs2, hs3, hs4]
  have hperiod : ∀ t : ℕ, iterOffsetShortcut c (t + 5) (19 * k) = iterOffsetShortcut c t (19 * k) := by
    intro t
    induction t with
    | zero => simpa [iterOffsetShortcut] using hcyc5
    | succ t ih =>
        rw [show (t + 1) + 5 = (t + 5) + 1 by ring, iterOffsetShortcut, ih]
        rfl
  have hmod5 : ∀ q r : ℕ, r < 5 →
      iterOffsetShortcut c (5 * q + r) (19 * k) = iterOffsetShortcut c r (19 * k) := by
    intro q
    induction q with
    | zero => intro r _; simp
    | succ q ih =>
        intro r hr
        rw [show 5 * (q + 1) + r = (5 * q + r) + 5 by ring, hperiod (5 * q + r)]
        exact ih r hr
  refine ⟨hcyc5, fun t => ?_⟩
  have ht_eq : t = 5 * (t / 5) + (t % 5) := (Nat.div_add_mod t 5).symm
  have hr_lt : t % 5 < 5 := Nat.mod_lt t (by decide)
  rw [ht_eq, hmod5 (t / 5) (t % 5) hr_lt]
  rcases (by omega : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4) with
    h0 | h1 | h2 | h3 | h4
  · rw [h0]; simp [iterOffsetShortcut]
  · rw [h1]; simp [iterOffsetShortcut, hs0]; omega
  · rw [h2]; simp [iterOffsetShortcut, hs0, hs1]; omega
  · rw [h3]; simp [iterOffsetShortcut, hs0, hs1, hs2]; omega
  · rw [h4]; simp [iterOffsetShortcut, hs0, hs1, hs2, hs3]; omega

/-! ## 3. Principal Declaration `#580` -/

/-- **Principal Declaration `#580`:** Unconditional (`0`-premise) Sub-Horizon Supercritical Ghost
Evacuation & `3x + c` Offset-Scale Dominance Theorem:
1. Sub-horizon (`S ≤ 21 * B`) supercritical trailing-`1` ghosts evacuate `[0, 2^(B+1))` cleanly via
   `3^b` cancellation whenever `3^m₀ * 2^(B+1) + zeroWordC S₀ w < 2^S` (arbitrary `b`).
2. Every sub-horizon (`u + r + b ≤ 20 * B`) supercritical `singleZeroRunWord u r` ghost evacuates
   `[0, 2^(B+1))` uniformly for all `B ≥ 2` with zero weight cap on `m = u + b`.
3. Every target-shell witness `x₀ ∈ ballotWitnessFinset (2^B) (2^(B+1)) (21*B)` with suffix `1`s
   from `S₀` satisfies `2^(21*B) ≤ 3^m₀ * (x₀ + 1) + zeroWordC S₀ w` and `11 * B < m₀`.
4. Every odd offset `c : ℤ` obeys the exact shifted telescoping identity
   `2^L * (iterOffsetShortcut c L x₀ + c) = 3^m * (x₀ + c) + c * zeroWordC L w`, positive odd `c`
   obeys the non-homogeneous Archimedean dominance bound, and growing-offset Foil 1b families
   `3x - k` (`5*k`) and `3x + 5*k` (`19*k`) produce infinite strict-ballot and forward-min cycles
   for every odd `k`. -/
theorem supercritical_subhorizon_ghost_evacuation_and_offset_dominance :
    (∀ {B S₀ b D z : ℕ} {w : ℕ → Bool}, 1 ≤ S₀ + b → S₀ + b ≤ 21 * B →
      (∀ j : ℕ, S₀ ≤ j → j < S₀ + b → w j = true) →
      2 ^ (S₀ + b) + D = 3 ^ (onesTotal S₀ w + b) →
      3 ^ onesTotal S₀ w * 2 ^ (B + 1) + zeroWordC S₀ w < 2 ^ (S₀ + b) →
      2 ^ (21 * B) ∣ D * z + wordC (S₀ + b) w → 2 ^ (B + 1) ≤ z) ∧
    (∀ {B u r b D z : ℕ}, 2 ≤ B → 1 ≤ u → 1 ≤ r → 1 ≤ b → u + r + b ≤ 20 * B →
      2 ^ (u + r + b) + D = 3 ^ (u + b) → 1 ≤ D →
      2 ^ (21 * B) ∣ D * z + wordC (u + r + b) (singleZeroRunWord u r) →
      2 ^ (B + 1) ≤ z) ∧
    (∀ {B x₀ S₀ : ℕ}, 2 ≤ B → x₀ ∈ ballotWitnessFinset (2 ^ B) (2 ^ (B + 1)) (21 * B) →
      S₀ ≤ 21 * B → (∀ j : ℕ, S₀ ≤ j → j < 21 * B → (iterShortcut j x₀ % 2 == 1) = true) →
      2 ^ (21 * B) ≤
          3 ^ onesTotal S₀ (fun k => (iterShortcut k x₀ % 2 == 1)) * (x₀ + 1) +
            zeroWordC S₀ (fun k => (iterShortcut k x₀ % 2 == 1)) ∧
        11 * B < onesTotal S₀ (fun k => (iterShortcut k x₀ % 2 == 1))) ∧
    ((∀ {c : ℤ} (_hc : c % 2 = 1) (L : ℕ) (x₀ : ℤ),
        2 ^ L * (iterOffsetShortcut c L x₀ + c) =
          3 ^ onesTotal L (offsetWord c x₀) * (x₀ + c) + c * (zeroWordC L (offsetWord c x₀) : ℤ)) ∧
      (∀ {B c x₀ S₀ : ℕ}, 1 ≤ c → c % 2 = 1 → S₀ ≤ 21 * B →
        (∀ j : ℕ, S₀ ≤ j → j < 21 * B → offsetWord (c : ℤ) (x₀ : ℤ) j = true) →
        2 ^ (21 * B) ≤
          3 ^ onesTotal S₀ (offsetWord (c : ℤ) (x₀ : ℤ)) * (x₀ + c) +
            c * zeroWordC S₀ (offsetWord (c : ℤ) (x₀ : ℤ))) ∧
      (∀ {k : ℕ}, k % 2 = 1 →
        iterOffsetShortcut (-(k : ℤ)) 3 (5 * k) = 5 * k ∧
          ∀ L : ℕ, 1 ≤ L → IsStrictBallotWord L (offsetWord (-(k : ℤ)) (5 * k))) ∧
      (∀ {k : ℕ}, k % 2 = 1 →
        iterOffsetShortcut ((5 * k : ℕ) : ℤ) 5 (19 * k) = 19 * k ∧
          ∀ t : ℕ, (19 * k : ℤ) ≤ iterOffsetShortcut ((5 * k : ℕ) : ℤ) t (19 * k))) :=
  ⟨fun hSp hSl ht hD hh hd => supercritical_trailing_ones_ghost_evacuates_target_shell hSp hSl ht hD hh hd,
   fun hB hu hr hb hS hD hDp hd => singleZeroRun_subhorizon_supercritical_evacuates_target_shell hB hu hr hb hS hD hDp hd,
   fun hB hm hS ht => target_shell_witness_last_zero_head_weight_floor hB hm hS ht,
   ⟨fun hc L x0 => iterOffsetShortcut_add_offset_block_eq hc L x0,
    fun hcp hco hS ht => positive_offset_archimedean_dominance_head_weight_bound hcp hco hS ht,
    fun hk => growing_offset_foil1b_minus_k_strict_ballot_forever hk,
    fun hk => growing_offset_foil1b_plus_5k_forward_min_cycle hk⟩⟩

end CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore

-- APAF Bioinformatics | SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore.lean | Approved | 2026-12-18
