/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.RunTranspositionChristoffelReduction
import CollatzAnalytic.AdjacentSwapEffectiveFiniteness

/-!
# Campaign 14 Track 14A Part 2: Effective Finiteness for Single-Run Christoffel Transpositions

Couples `RunTranspositionChristoffelReduction` (`0 1^b ↔ 1^b 0` and `0^a 1 ↔ 1 0^a`) with the
dual `(2^m2, 3^m3)` valuation pinch and reusable Bezout-Padé engine in
`AdjacentSwapEffectiveFiniteness` (`bezout_pade_four_corner_contradiction`):
- `abs_pow2_sub_pow3_ne_one_of_four_le`: elementary 2-adic/mod-8 proof that `|2^r - 3^k| ≠ 1`
  for all `r ≥ 4` (closing even zero-runs `2^a - 1` cleanly alongside `r ≤ 3` Bezout bounds);
- `one_run_transposition_dual_pinch_and_effective_finiteness`: proves dual `2`-adic strip and
  unconditional effective finiteness `∀ b ≥ 1, ∃ S₀, ∀ S ≥ S₀` (under `2^S < 2 * 3^A`, which holds
  for every non-trivial Collatz cycle) for both `1^b 0 → 0 1^b` and `0 1^b → 1^b 0`;
- `zero_run_transposition_dual_pinch_and_effective_finiteness`: proves dual `2`-adic strip (`r ≥ 4`)
  and unconditional effective finiteness `∀ a ≥ 1, ∃ S₀, ∀ S ≥ S₀` (for both odd and even `a`,
  under `2^S < 2 * 3^A`) for both `1 0^a → 0^a 1` and `0^a 1 → 1 0^a`.
-/

namespace CollatzAnalytic.RunTranspositionEffectiveFiniteness

open Real
open CollatzLean
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.ChristoffelClosedFormModD
open CollatzAnalytic.AdjacentSwapChristoffelReduction
open CollatzAnalytic.SturmianSwapTwoThreeValuationSieve
open CollatzAnalytic.RunTranspositionChristoffelReduction
open CollatzAnalytic.AdjacentSwapEffectiveFiniteness

/-! ## 1. `2`-Adic Strip Companions for Single `1`-Runs & `0`-Runs -/

/-- Dual `2`-adic stripped companion for `1`-run transpositions `1^b 0 ↔ 0 1^b`. -/
def sturmianOneRunYTilde2 (A S c r A_r jStar b : ℕ) (ε : ℤ) : ℤ :=
  let m2 := min (mechPos A S c jStar) (S - r)
  (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ (mechPos A S c jStar - m2) +
    ε * ((2 : ℤ) ^ (S - r - m2) * (3 : ℤ) ^ A_r - (2 : ℤ) ^ (S - m2)) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b)

/-- Dual `2`-adic stripped companion for `0`-run transpositions `1 0^a ↔ 0^a 1`. -/
def sturmianZeroRunYTilde2 (A S c r A_r jStar a : ℕ) (ε : ℤ) : ℤ :=
  let m2 := min (mechPos A S c jStar) (S - r)
  (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ (mechPos A S c jStar - m2) +
    ε * ((2 : ℤ) ^ (S - r - m2) * (3 : ℤ) ^ A_r - (2 : ℤ) ^ (S - m2)) * ((2 : ℤ) ^ a - 1)

private lemma sturmianOneRunYTilde2_eq (A S c r A_r jStar b : ℕ) (_hr : r ≤ S) (ε : ℤ) :
    let m2 := min (mechPos A S c jStar) (S - r)
    sturmianOneRunY A S c r A_r jStar b ε -
      (ε * ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
      (2 : ℤ) ^ m2 * sturmianOneRunYTilde2 A S c r A_r jStar b ε := by
  intro m2
  have hm2_sj : m2 ≤ mechPos A S c jStar := min_le_left _ _
  have hm2_Sr : m2 ≤ S - r := min_le_right _ _
  have hm2_S : m2 ≤ S := le_trans hm2_Sr (Nat.sub_le S r)
  have h1 : (2 : ℤ) ^ m2 * (2 : ℤ) ^ (mechPos A S c jStar - m2) = (2 : ℤ) ^ mechPos A S c jStar := by
    rw [← pow_add, Nat.add_sub_cancel' hm2_sj]
  have h2 : (2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - r - m2) = (2 : ℤ) ^ (S - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hm2_Sr]
  have h3 : (2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2) = (2 : ℤ) ^ S := by
    rw [← pow_add, Nat.add_sub_cancel' hm2_S]
  dsimp only [sturmianOneRunY, sturmianOneRunYTilde2]
  calc (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
        ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b) -
        (ε * ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A)
      = (3 : ℤ) ^ (A + b - 1 - jStar) * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (mechPos A S c jStar - m2)) +
          ε * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - r - m2) * (3 : ℤ) ^ A_r -
            (2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2)) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b) := by
          rw [h1, h2, h3]; ring
    _ = (2 : ℤ) ^ m2 * ((3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ (mechPos A S c jStar - m2) +
          ε * ((2 : ℤ) ^ (S - r - m2) * (3 : ℤ) ^ A_r - (2 : ℤ) ^ (S - m2)) *
            ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) := by ring

private lemma sturmianZeroRunYTilde2_eq (A S c r A_r jStar a : ℕ) (_hr : r ≤ S) (ε : ℤ) :
    let m2 := min (mechPos A S c jStar) (S - r)
    sturmianZeroRunY A S c r A_r jStar a ε -
      (ε * ((2 : ℤ) ^ a - 1)) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
      (2 : ℤ) ^ m2 * sturmianZeroRunYTilde2 A S c r A_r jStar a ε := by
  intro m2
  have hm2_sj : m2 ≤ mechPos A S c jStar := min_le_left _ _
  have hm2_Sr : m2 ≤ S - r := min_le_right _ _
  have hm2_S : m2 ≤ S := le_trans hm2_Sr (Nat.sub_le S r)
  have h1 : (2 : ℤ) ^ m2 * (2 : ℤ) ^ (mechPos A S c jStar - m2) = (2 : ℤ) ^ mechPos A S c jStar := by
    rw [← pow_add, Nat.add_sub_cancel' hm2_sj]
  have h2 : (2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - r - m2) = (2 : ℤ) ^ (S - r) := by
    rw [← pow_add, Nat.add_sub_cancel' hm2_Sr]
  have h3 : (2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2) = (2 : ℤ) ^ S := by
    rw [← pow_add, Nat.add_sub_cancel' hm2_S]
  dsimp only [sturmianZeroRunY, sturmianZeroRunYTilde2]
  calc (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
        ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * ((2 : ℤ) ^ a - 1) -
        (ε * ((2 : ℤ) ^ a - 1)) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A)
      = (3 : ℤ) ^ (A - jStar) * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (mechPos A S c jStar - m2)) +
          ε * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - r - m2) * (3 : ℤ) ^ A_r -
            (2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2)) * ((2 : ℤ) ^ a - 1) := by rw [h1, h2, h3]; ring
    _ = (2 : ℤ) ^ m2 * ((3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ (mechPos A S c jStar - m2) +
          ε * ((2 : ℤ) ^ (S - r - m2) * (3 : ℤ) ^ A_r - (2 : ℤ) ^ (S - m2)) *
            ((2 : ℤ) ^ a - 1)) := by ring

private lemma run_log_thresholds (b : ℕ) (hb : 1 ≤ b) (k : ℕ) (hk : 420 + 16 * b ≤ k) :
    15 * 10 ^ 55 * (28 * k + 424 + 4 * b) ^ 15 < 2 ^ k ∧
      3 * (14 * k + 211 + 2 * b) + 3 < 2 ^ k := by
  have hk_low : 16 * b ≤ k := by omega
  have hstep_lin : 30 * 28 ≤ 28 * (420 + 16 * b) + (424 + 4 * b) := by omega
  have hpade : 15 * 10 ^ 55 * (28 * k + (424 + 4 * b)) ^ 15 < 2 ^ k := by
    refine pow2_ge_linear_pade_of_base 28 (424 + 4 * b) (15 * 10 ^ 55) (420 + 16 * b)
      (by decide) hstep_lin ?_ k hk
    have hlin_b : 28 * (420 + 16 * b) + (424 + 4 * b) < 2 ^ 14 * 2 ^ b := by
      have h2b_ge : b + 1 ≤ 2 ^ b := by
        induction b with
        | zero => omega
        | succ m _ =>
          have h1 : m + 1 < 2 ^ (m + 1) := Nat.lt_pow_self (by decide : 1 < 2)
          omega
      have hmul : 2 ^ 14 * (b + 1) ≤ 2 ^ 14 * 2 ^ b := Nat.mul_le_mul_left _ h2b_ge
      have hsmall : 28 * (420 + 16 * b) + (424 + 4 * b) < 2 ^ 14 * (b + 1) := by omega
      exact lt_of_lt_of_le hsmall hmul
    have hpow_b : (28 * (420 + 16 * b) + (424 + 4 * b)) ^ 15 < 2 ^ (210 + 15 * b) := by
      calc (28 * (420 + 16 * b) + (424 + 4 * b)) ^ 15 < (2 ^ 14 * 2 ^ b) ^ 15 :=
            Nat.pow_lt_pow_left hlin_b (by decide)
        _ = (2 ^ (14 + b)) ^ 15 := by rw [← pow_add]
        _ = 2 ^ (210 + 15 * b) := by rw [← pow_mul]; congr 1; ring
    have h15 : 15 * 10 ^ 55 < 2 ^ 187 := by decide
    have h1 : 15 * 10 ^ 55 * (28 * (420 + 16 * b) + (424 + 4 * b)) ^ 15 <
        2 ^ 187 * (28 * (420 + 16 * b) + (424 + 4 * b)) ^ 15 :=
      Nat.mul_lt_mul_of_pos_right h15 (by positivity)
    have h2 : 2 ^ 187 * (28 * (420 + 16 * b) + (424 + 4 * b)) ^ 15 < 2 ^ 187 * 2 ^ (210 + 15 * b) :=
      Nat.mul_lt_mul_of_pos_left hpow_b (by positivity)
    have h3 : 2 ^ 187 * 2 ^ (210 + 15 * b) < 2 ^ (420 + 16 * b) := by
      rw [← pow_add]
      exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    exact lt_trans h1 (lt_trans h2 h3)
  have hpade' : 15 * 10 ^ 55 * (28 * k + 424 + 4 * b) ^ 15 < 2 ^ k := by
    simpa [Nat.add_assoc] using hpade
  have hlin : 3 * (14 * k + 211 + 2 * b) + 3 < 2 ^ k := by
    have hpow : 2 * (28 * k + 424 + 4 * b) ≤ 15 * 10 ^ 55 * (28 * k + 424 + 4 * b) ^ 15 := by
      have h1 : 2 ≤ 15 * 10 ^ 55 := by decide
      have h2 := Nat.pow_le_pow_right (by clear hpade'; omega : 1 ≤ 28 * k + 424 + 4 * b) (by decide : 1 ≤ 15)
      rw [pow_one] at h2
      exact Nat.mul_le_mul h1 h2
    have h3L : 3 * (14 * k + 211 + 2 * b) + 3 ≤ 2 * (28 * k + 424 + 4 * b) := by
      clear hpade' hpow; omega
    exact lt_of_le_of_lt (h3L.trans hpow) hpade'
  exact ⟨hpade', hlin⟩

private lemma run_scale_le_of_pow (A S b m2 : ℕ) (M : ℝ) (hM : 0 ≤ M) (hM_pow : M ≤ 8 * (3 : ℝ) ^ b)
    (hA : 2 ≤ A) (hAS : A < S) (hlt : 3 ^ A < 2 ^ S)
    (h2m2 : (2 : ℝ) ^ m2 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) ≤ M * (2 : ℝ) ^ S) :
    m2 ≤ 14 * Nat.log 2 S + 211 + 2 * b := by
  have hp := pow2_le_pade_scale A S m2 M hM hA hAS hlt h2m2
  have h3b_4 : 3 ^ b ≤ 2 ^ (2 * b) := by
    calc 3 ^ b ≤ 4 ^ b := Nat.pow_le_pow_left (by decide : 3 ≤ 4) b
      _ = 2 ^ (2 * b) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm]
  have hnat : 2 ^ m2 ≤ 240 * 10 ^ 55 * 2 ^ (2 * b) * S ^ 14 := by
    have hR : (2 : ℝ) ^ m2 ≤ (240 * 10 ^ 55 : ℝ) * (3 : ℝ) ^ b * (S : ℝ) ^ 14 := by
      have hS14 : (0 : ℝ) ≤ (S : ℝ) ^ 14 := by positivity
      have hm := mul_le_mul_of_nonneg_right hM_pow hS14
      nlinarith
    have hN1 : 2 ^ m2 ≤ 240 * 10 ^ 55 * 3 ^ b * S ^ 14 := by exact_mod_cast hR
    have hN2 : 240 * 10 ^ 55 * 3 ^ b * S ^ 14 ≤ 240 * 10 ^ 55 * 2 ^ (2 * b) * S ^ 14 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3b_4)
    exact hN1.trans hN2
  have hS_lt : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
  have h14 : S ^ 14 < 2 ^ (14 * Nat.log 2 S + 14) := by
    calc S ^ 14 < (2 ^ (Nat.log 2 S + 1)) ^ 14 := Nat.pow_lt_pow_left hS_lt (by decide)
      _ = 2 ^ (14 * Nat.log 2 S + 14) := by rw [← pow_mul]; congr 1; ring
  have h240 : 240 * 10 ^ 55 < 2 ^ 191 := by decide
  have htot : 2 ^ m2 < 2 ^ (14 * Nat.log 2 S + 211 + 2 * b) := by
    calc 2 ^ m2 ≤ 240 * 10 ^ 55 * 2 ^ (2 * b) * S ^ 14 := hnat
      _ < 2 ^ 191 * 2 ^ (2 * b) * 2 ^ (14 * Nat.log 2 S + 14) := by
          have h2b_pos : 0 < 2 ^ (2 * b) := Nat.pow_pos (by decide)
          have hS14_pos : 0 < S ^ 14 := Nat.pow_pos (by omega)
          have h1 : 240 * 10 ^ 55 * 2 ^ (2 * b) * S ^ 14 <
              (2 ^ 191 * 2 ^ (2 * b)) * S ^ 14 :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h240 h2b_pos) hS14_pos
          have h2 : 2 ^ 191 * 2 ^ (2 * b) * S ^ 14 < 2 ^ 191 * 2 ^ (2 * b) * 2 ^ (14 * Nat.log 2 S + 14) :=
            Nat.mul_lt_mul_of_pos_left h14 (Nat.mul_pos (Nat.pow_pos (by decide)) h2b_pos)
          exact lt_trans h1 h2
      _ = 2 ^ (14 * Nat.log 2 S + 205 + 2 * b) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ 2 ^ (14 * Nat.log 2 S + 211 + 2 * b) := Nat.pow_le_pow_right (by decide) (by omega)
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp htot)

private lemma run_m3_bound_of_pade (A S len m3 : ℕ) (M : ℝ)
    (hM_pow : M ≤ 180 * 10 ^ 55 * (3 : ℝ) ^ len) (Y : ℤ)
    (hA : 2 ≤ A) (hAS : A < S) (hlt : 3 ^ A < 2 ^ S) (hneY : Y ≠ 0)
    (h3m_dvd : (3 : ℤ) ^ m3 ∣ Y) (hdvdY : (2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ Y)
    (hpadeY : (|Y| : ℝ) ≤ M * (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ)) :
    m3 ≤ 9 * Nat.log 2 S + 130 + len := by
  have hD_pos : (0 : ℝ) < ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
  have hleZ : (3 : ℤ) ^ m3 * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ≤ |Y| := by
    have h3m_nat : 3 ^ m3 ∣ Y.natAbs := Int.natCast_dvd.mp h3m_dvd
    have hD_cast : ((2 ^ S - 3 ^ A : ℕ) : ℤ) = (2 : ℤ) ^ S - (3 : ℤ) ^ A := by zify [hlt.le]
    have hdvd_nat : 2 ^ S - 3 ^ A ∣ Y.natAbs := Int.natCast_dvd.mp (by rwa [hD_cast])
    have hcop3 := coprime_diff_smooth (by omega) (by omega) hlt m3 0
    rw [pow_zero, mul_one] at hcop3
    have hle_abs := Nat.le_of_dvd (Int.natAbs_pos.mpr hneY)
      (hcop3.symm.mul_dvd_of_dvd_of_dvd h3m_nat hdvd_nat)
    have hR : ((3 ^ m3 * (2 ^ S - 3 ^ A) : ℕ) : ℤ) ≤ (Y.natAbs : ℤ) := by exact_mod_cast hle_abs
    rw [Int.natCast_natAbs] at hR
    simpa [hD_cast] using hR
  have h3R : (3 : ℝ) ^ m3 ≤ (180 * 10 ^ 55 : ℝ) * (3 : ℝ) ^ len * (S : ℝ) ^ 14 := by
    have h1 : (3 : ℝ) ^ m3 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) ≤ (|Y| : ℝ) := by
      have hD_cast : ((2 ^ S - 3 ^ A : ℕ) : ℝ) = ((2 : ℤ) ^ S - (3 : ℤ) ^ A : ℝ) := by
        have hsub : (2 ^ S - 3 ^ A : ℕ) + 3 ^ A = 2 ^ S := Nat.sub_add_cancel hlt.le
        have hR : ((2 ^ S - 3 ^ A : ℕ) : ℝ) + (3 : ℝ) ^ A = (2 : ℝ) ^ S := by exact_mod_cast hsub
        push_cast; linarith
      rw [hD_cast]; exact_mod_cast hleZ
    have hS14_D : (0 : ℝ) ≤ (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by positivity
    have hM_mul : M * (S : ℝ) ^ 14 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) ≤
        ((180 * 10 ^ 55 : ℝ) * (3 : ℝ) ^ len * (S : ℝ) ^ 14) * ((2 ^ S - 3 ^ A : ℕ) : ℝ) := by
      have h1' := mul_le_mul_of_nonneg_right hM_pow hS14_D
      linarith
    exact le_of_mul_le_mul_right (h1.trans (hpadeY.trans hM_mul)) hD_pos
  have h3m_nat : 3 ^ m3 ≤ 180 * 10 ^ 55 * 3 ^ len * S ^ 14 := by exact_mod_cast h3R
  have hS_lt : S < 2 ^ (Nat.log 2 S + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) S
  have h14 : S ^ 14 < (2 ^ 14) ^ (Nat.log 2 S + 1) := by
    calc S ^ 14 < (2 ^ (Nat.log 2 S + 1)) ^ 14 := Nat.pow_lt_pow_left hS_lt (by decide)
      _ = (2 ^ 14) ^ (Nat.log 2 S + 1) := by rw [← pow_mul, mul_comm, pow_mul]
  have h214 : 2 ^ 14 < 3 ^ 9 := by decide
  have hS14 : S ^ 14 < 3 ^ (9 * Nat.log 2 S + 9) := by
    have hp := Nat.pow_lt_pow_left h214 (Nat.succ_ne_zero (Nat.log 2 S))
    have h9 : (3 ^ 9) ^ (Nat.log 2 S + 1) = 3 ^ (9 * Nat.log 2 S + 9) := by rw [← pow_mul, mul_add, mul_one]
    exact h14.trans (hp.trans_eq h9)
  have h180 : 180 * 10 ^ 55 < 3 ^ 121 := by decide
  have htot : 3 ^ m3 < 3 ^ (9 * Nat.log 2 S + 130 + len) := by
    have h3l_pos : 0 < 3 ^ len := Nat.pow_pos (by decide)
    have hS14_pos : 0 < S ^ 14 := Nat.pow_pos (by omega)
    have h1 : 180 * 10 ^ 55 * 3 ^ len * S ^ 14 < 3 ^ 121 * 3 ^ len * S ^ 14 :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h180 h3l_pos) hS14_pos
    have h2 : 3 ^ 121 * 3 ^ len * S ^ 14 < 3 ^ 121 * 3 ^ len * 3 ^ (9 * Nat.log 2 S + 9) :=
      Nat.mul_lt_mul_of_pos_left hS14 (Nat.mul_pos (Nat.pow_pos (by decide)) h3l_pos)
    have h3 : 3 ^ 121 * 3 ^ len * 3 ^ (9 * Nat.log 2 S + 9) = 3 ^ (9 * Nat.log 2 S + 130 + len) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    exact lt_of_le_of_lt h3m_nat (lt_trans h1 (lt_of_lt_of_eq h2 h3))
  exact le_of_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp htot)

private lemma run_m2_bound_of_ytilde (A S len m2 : ℕ) (MZ : ℤ)
    (hMZ_nn : 0 ≤ MZ) (hMZ_pow : (MZ : ℝ) ≤ 8 * (3 : ℝ) ^ len) (Y Y2 : ℤ)
    (hA : 2 ≤ A) (hAS : A < S) (hlt : 3 ^ A < 2 ^ S) (hm2_le_S : m2 ≤ S)
    (hne2 : Y2 ≠ 0) (hiff2 : ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ Y) ↔ ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ Y2))
    (hlt8 : |Y2| < MZ * (2 : ℤ) ^ (S - m2)) (hdvdY : (2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ Y) :
    m2 ≤ 14 * Nat.log 2 S + 211 + 2 * len := by
  have hdvd2 := hiff2.mp hdvdY
  have hle_D := Int.le_abs_of_dvd hne2 hdvd2
  have h2m2_D : (2 : ℤ) ^ m2 * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) ≤ MZ * (2 : ℤ) ^ S := by
    have hmul := mul_le_mul_of_nonneg_left (le_trans hle_D hlt8.le) (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m2)
    have hpow : (2 : ℤ) ^ m2 * (MZ * (2 : ℤ) ^ (S - m2)) = MZ * (2 : ℤ) ^ S := by
      calc (2 : ℤ) ^ m2 * (MZ * (2 : ℤ) ^ (S - m2))
          = MZ * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2)) := by ring
        _ = MZ * (2 : ℤ) ^ S := by rw [← pow_add, Nat.add_sub_cancel' hm2_le_S]
    linarith
  have h2m2_R : (2 : ℝ) ^ m2 * ((2 ^ S - 3 ^ A : ℕ) : ℝ) ≤ (MZ : ℝ) * (2 : ℝ) ^ S := by
    have hD_cast : ((2 ^ S - 3 ^ A : ℕ) : ℝ) = ((2 : ℤ) ^ S - (3 : ℤ) ^ A : ℝ) := by
      have hsub : (2 ^ S - 3 ^ A : ℕ) + 3 ^ A = 2 ^ S := Nat.sub_add_cancel hlt.le
      have hR : ((2 ^ S - 3 ^ A : ℕ) : ℝ) + (3 : ℝ) ^ A = (2 : ℝ) ^ S := by exact_mod_cast hsub
      push_cast; linarith
    rw [hD_cast]; exact_mod_cast h2m2_D
  exact run_scale_le_of_pow A S len m2 (MZ : ℝ) (by exact_mod_cast hMZ_nn) hMZ_pow hA hAS hlt h2m2_R

private lemma run_diff_lt_two_pow2 (A S r A_r : ℕ)
    (hlt : 3 ^ A < 2 ^ S) (h2Sr_Ar : 2 ^ (S - r) * 3 ^ A_r < 2 ^ (S + 1)) :
    |(2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A| < 2 * (2 : ℤ) ^ S := by
  have h1 : (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r < 2 * (2 : ℤ) ^ S := by
    have : ((2 ^ (S - r) * 3 ^ A_r : ℕ) : ℤ) < ((2 ^ (S + 1) : ℕ) : ℤ) := Int.ofNat_lt.mpr h2Sr_Ar
    simpa [pow_succ'] using this
  have h2 : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by exact_mod_cast hlt
  rw [abs_lt]; constructor <;> linarith [show (0 : ℤ) < (2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r by positivity,
    show (0 : ℤ) < (3 : ℤ) ^ A by positivity]

private lemma run_S_pow_setup (A S len : ℕ)
    (hS_big : (2 ^ (210 + 8 * len)) ^ 2 ≤ S) (_hA : 2 ≤ A) (_hAS : A < S)
    (hnosub : 2 ^ S < 2 * 3 ^ A) :
    420 + 16 * len ≤ Nat.log 2 S ∧ 2 ^ Nat.log 2 S ≤ S ∧ len + 1 ≤ S ∧ len ≤ A := by
  have hS_le_2A : S ≤ 2 * A := by
    have h34 : 3 ^ A < 4 ^ A := Nat.pow_lt_pow_left (by decide) (by omega)
    have h2S : 2 ^ S < 2 ^ (2 * A + 1) := by
      calc 2 ^ S < 2 * 3 ^ A := hnosub
        _ < 2 * 4 ^ A := by omega
        _ = 2 ^ (2 * A + 1) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, mul_comm 2 A, pow_succ']
    have hltS : S < 2 * A + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2S
    omega
  have hk_ge : 420 + 16 * len ≤ Nat.log 2 S := by
    have h1 : Nat.log 2 ((2 ^ (210 + 8 * len)) ^ 2) ≤ Nat.log 2 S := Nat.log_mono_right hS_big
    rw [← pow_mul, Nat.log_pow (by decide : 1 < 2)] at h1
    omega
  have h2k_le_S : 2 ^ Nat.log 2 S ≤ S := Nat.pow_log_le_self 2 (by
    have h1 : 1 ≤ 2 ^ (210 + 8 * len) := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ (2 ^ (210 + 8 * len)) ^ 2 := Nat.one_le_pow _ _ h1
    omega)
  have hlog_lt : Nat.log 2 S < 2 ^ Nat.log 2 S := Nat.lt_pow_self (by decide : 1 < 2)
  exact ⟨hk_ge, h2k_le_S, by omega, by omega⟩

/-! ## 2. Unconditional Effective Finiteness for Single `1`-Runs & `0`-Runs -/

/-- **Principal Declaration 3 (`one_run_transposition_dual_pinch_and_effective_finiteness`):**
1. Dual `2`-adic strip for `sturmianOneRunY` (`sturmianOneRunYTilde2 ≠ 0`, exact `mod-D`
   divisibility `↔`, and `|sturmianOneRunYTilde2| < 8 * 3^b * 2^(S - m2)`);
2. Unconditional effective finiteness: for EVERY fixed `1`-run length `b ≥ 1`, there exists `S₀`
   such that for all `S ≥ S₀` and every valid non-subconvergent triple (`2^S < 2 * 3^A`),
   neither `1^b 0 → 0 1^b` (`rotPrefixRight S b wc`) nor `0 1^b → 1^b 0` (`rotPrefixLeft S b wc`)
   admits `(2^S - 3^A) ∣ wordC S w_rot`. -/
theorem one_run_transposition_dual_pinch_and_effective_finiteness :
    (∀ (A S c r jStar b : ℕ) (ε : ℤ),
      2 ≤ A → A < S → c ≤ S - 2 → Nat.Coprime A S → 3 ^ A < 2 ^ S →
      r < S → (r * A) % S = S - 1 → jStar < A → (jStar * S + c) % A = A - 1 →
      1 ≤ b → b ≤ A → b + 1 ≤ S → ε = 1 ∨ ε = -1 →
      let A_r := (r * A + 1) / S
      let m2 := min (mechPos A S c jStar) (S - r)
      sturmianOneRunY A S c r A_r jStar b ε -
          (ε * ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
        (2 : ℤ) ^ m2 * sturmianOneRunYTilde2 A S c r A_r jStar b ε ∧
      sturmianOneRunYTilde2 A S c r A_r jStar b ε ≠ 0 ∧
      (((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianOneRunY A S c r A_r jStar b ε) ↔
        ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianOneRunYTilde2 A S c r A_r jStar b ε)) ∧
      |sturmianOneRunYTilde2 A S c r A_r jStar b ε| < 8 * (3 : ℤ) ^ b * (2 : ℤ) ^ (S - m2)) ∧
    (∀ b : ℕ, 1 ≤ b → ∃ S₀ : ℕ, ∀ (A S c : ℕ), S₀ ≤ S → 2 ≤ A → A < S → c ≤ S - 2 →
      Nat.Coprime A S → 3 ^ A < 2 ^ S → 2 ^ S < 2 * 3 ^ A →
      let wc : ℕ → Bool := fun k => decide (isMechOne A S c (k % S))
      (((∀ i < b, wc i = true) ∧ wc b = false) →
        ¬ ((2 ^ S - 3 ^ A) ∣ wordC S (rotPrefixRight S b wc))) ∧
      ((wc 0 = false ∧ (∀ i : ℕ, 1 ≤ i → i ≤ b → wc i = true)) →
        ¬ ((2 ^ S - 3 ^ A) ∣ wordC S (rotPrefixLeft S b wc)))) := by
  have hstrip : ∀ (A S c r jStar b : ℕ) (ε : ℤ),
      2 ≤ A → A < S → c ≤ S - 2 → Nat.Coprime A S → 3 ^ A < 2 ^ S →
      r < S → (r * A) % S = S - 1 → jStar < A → (jStar * S + c) % A = A - 1 →
      1 ≤ b → b ≤ A → b + 1 ≤ S → ε = 1 ∨ ε = -1 →
      let A_r := (r * A + 1) / S
      let m2 := min (mechPos A S c jStar) (S - r)
      sturmianOneRunY A S c r A_r jStar b ε -
          (ε * ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
        (2 : ℤ) ^ m2 * sturmianOneRunYTilde2 A S c r A_r jStar b ε ∧
      sturmianOneRunYTilde2 A S c r A_r jStar b ε ≠ 0 ∧
      (((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianOneRunY A S c r A_r jStar b ε) ↔
        ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianOneRunYTilde2 A S c r A_r jStar b ε)) ∧
      |sturmianOneRunYTilde2 A S c r A_r jStar b ε| < 8 * (3 : ℤ) ^ b * (2 : ℤ) ^ (S - m2) := by
    intro A S c r jStar b ε hA hAS hc hcop hlt hr hrm hjStar hjStar_mod hb hbA hbS hε A_r m2
    have hrun := (run_transposition_christoffel_three_term_reduction_and_pade_cap A S c r jStar
      hA hAS hc hcop hlt hr hrm hjStar hjStar_mod).1 b hb hbA hbS
    obtain ⟨_, h3_dvd, hpade_1r⟩ := hrun.1 ε hε
    obtain ⟨r', hr'_lt, hr'_mod, _, _, hAr'_pos, hAr'_le, _, hpow_fn⟩ :=
      stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
    obtain ⟨_, _, hr'_uniq⟩ := exists_unique_carry_index (by omega : 1 ≤ S) hcop.symm
    have hr_eq : r = r' :=
      (hr'_uniq.2 r (Finset.mem_range.mpr hr) hrm).trans
        (hr'_uniq.2 r' (Finset.mem_range.mpr hr'_lt) hr'_mod).symm
    subst hr_eq
    have heq := sturmianOneRunYTilde2_eq A S c r A_r jStar b hr.le ε
    have hne : sturmianOneRunYTilde2 A S c r A_r jStar b ε ≠ 0 := by
      intro hz
      dsimp only at heq
      rw [hz, mul_zero] at heq
      have hY_eq : sturmianOneRunY A S c r A_r jStar b ε =
          (ε * ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) := sub_eq_zero.mp heq
      have hm3_pos : 1 ≤ min (A + b - 1 - jStar) A_r := by
        have : 1 ≤ A + b - 1 - jStar := by omega
        exact le_min this hAr'_pos
      have h3_Y : (3 : ℤ) ∣ sturmianOneRunY A S c r A_r jStar b ε := by
        have h31 : (3 : ℤ) ∣ (3 : ℤ) ^ min (A + b - 1 - jStar) A_r := by
          rw [show min (A + b - 1 - jStar) A_r = (min (A + b - 1 - jStar) A_r - 1) + 1 by omega, pow_succ']
          exact dvd_mul_right _ _
        exact dvd_trans h31 h3_dvd
      rw [hY_eq] at h3_Y
      have h3_fac : (3 : ℤ) ∣ (((3 : ℤ) ^ b - (2 : ℤ) ^ b) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A)) := by
        rcases h3_Y with ⟨q, hq⟩
        rcases hε with rfl | rfl
        · exact ⟨q, by linarith⟩
        · exact ⟨-q, by linarith⟩
      have hp3 : Prime (3 : ℤ) := Int.prime_three
      rcases hp3.dvd_or_dvd h3_fac with h3_f | h3_D
      · have h3_3b : (3 : ℤ) ∣ (3 : ℤ) ^ b := by
          rw [show b = (b - 1) + 1 by omega, pow_succ']; exact dvd_mul_right _ _
        have h3_2b : (3 : ℤ) ∣ (2 : ℤ) ^ b := by
          rcases h3_f with ⟨q1, hq1⟩; rcases h3_3b with ⟨q2, hq2⟩; exact ⟨q2 - q1, by linarith⟩
        exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mp
          (Nat.Coprime.pow_right b (by decide : Nat.Coprime 3 2)) (Int.natCast_dvd_natCast.mp h3_2b)
      · have h3_3A : (3 : ℤ) ∣ (3 : ℤ) ^ A := by
          rw [show A = (A - 1) + 1 by omega, pow_succ']; exact dvd_mul_right _ _
        have h3_2S : (3 : ℤ) ∣ (2 : ℤ) ^ S := by
          rcases h3_D with ⟨q1, hq1⟩; rcases h3_3A with ⟨q2, hq2⟩; exact ⟨q1 + q2, by linarith⟩
        exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mp
          (Nat.Coprime.pow_right S (by decide : Nat.Coprime 3 2)) (Int.natCast_dvd_natCast.mp h3_2S)
    have hiff := smooth_strip_two_sub_three_dvd_iff A S m2 hlt
      (sturmianOneRunY A S c r A_r jStar b ε)
      (sturmianOneRunYTilde2 A S c r A_r jStar b ε)
      (ε * ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) heq
    have hm2_le_S : m2 ≤ S := le_trans (min_le_right _ _) (Nat.sub_le S r)
    have hY_lt7 : |sturmianOneRunYTilde2 A S c r A_r jStar b ε| < 8 * (3 : ℤ) ^ b * (2 : ℤ) ^ (S - m2) := by
      have h2Sr_Ar := (hpow_fn hlt).1
      have ht1_le : (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar < 4 * (2 : ℤ) ^ S :=
        run_mechTerm_lt_four_pow2 A S c jStar hA hAS hc hlt hjStar
      have hterm1_b : (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar ≤
          (3 : ℤ) ^ b * (4 * (2 : ℤ) ^ S) := by
        rw [show A + b - 1 - jStar = (b - 1) + (A - jStar) by omega, pow_add, mul_assoc]
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) ht1_le.le (by positivity) (by positivity)
      have hdiff_2S : |(2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A| < 2 * (2 : ℤ) ^ S :=
        run_diff_lt_two_pow2 A S r A_r hlt h2Sr_Ar
      have hdiff_b : |(3 : ℤ) ^ b - (2 : ℤ) ^ b| ≤ (3 : ℤ) ^ b := by
        have h23 : (2 : ℤ) ^ b ≤ (3 : ℤ) ^ b := pow_le_pow_left₀ (by norm_num) (by norm_num) b
        have h2p : (0 : ℤ) ≤ (2 : ℤ) ^ b := by positivity
        rw [abs_of_nonneg (by linarith)]; linarith
      have heps_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
      have hY_abs : |sturmianOneRunY A S c r A_r jStar b ε| < (3 : ℤ) ^ b * (6 * (2 : ℤ) ^ S) := by
        have h1_nn : (0 : ℤ) ≤ (3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar := by positivity
        have htri := abs_add_le
          ((3 : ℤ) ^ (A + b - 1 - jStar) * (2 : ℤ) ^ mechPos A S c jStar)
          (ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * ((3 : ℤ) ^ b - (2 : ℤ) ^ b))
        rw [abs_of_nonneg h1_nn, abs_mul, abs_mul, heps_abs, one_mul] at htri
        have hmul_b : |((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A)| * |(3 : ℤ) ^ b - (2 : ℤ) ^ b| <
            (2 * (2 : ℤ) ^ S) * (3 : ℤ) ^ b := by
          by_cases hb0 : (3 : ℤ) ^ b - (2 : ℤ) ^ b = 0
          · have h23 : (2 : ℤ) ^ b < (3 : ℤ) ^ b := pow_lt_pow_left₀ (by norm_num) (by positivity) (by omega)
            linarith
          · have hpos_b : 0 < |(3 : ℤ) ^ b - (2 : ℤ) ^ b| := abs_pos.mpr hb0
            have h1 := mul_lt_mul_of_pos_right hdiff_2S hpos_b
            have h2 := mul_le_mul_of_nonneg_left hdiff_b (by positivity : (0 : ℤ) ≤ 2 * (2 : ℤ) ^ S)
            linarith
        dsimp only [sturmianOneRunY]
        linarith
      have hD_lt : |(2 : ℤ) ^ S - (3 : ℤ) ^ A| < (2 : ℤ) ^ S := by
        have h1 : (0 : ℤ) < (3 : ℤ) ^ A := by positivity
        have h2 : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by exact_mod_cast hlt
        rw [abs_of_pos (by linarith)]; linarith
      have htri2 := abs_sub (sturmianOneRunY A S c r A_r jStar b ε)
        ((ε * ((3 : ℤ) ^ b - (2 : ℤ) ^ b)) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A))
      dsimp only at heq
      rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ m2), abs_mul,
        abs_mul, heps_abs, one_mul] at htri2
      have hterm_D : |(3 : ℤ) ^ b - (2 : ℤ) ^ b| * |(2 : ℤ) ^ S - (3 : ℤ) ^ A| < (3 : ℤ) ^ b * (2 : ℤ) ^ S :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdiff_b (abs_nonneg _))
          (mul_lt_mul_of_pos_left hD_lt (by positivity))
      have h2S_eq : (2 : ℤ) ^ m2 * (8 * (3 : ℤ) ^ b * (2 : ℤ) ^ (S - m2)) =
          8 * (3 : ℤ) ^ b * (2 : ℤ) ^ S := by
        calc (2 : ℤ) ^ m2 * (8 * (3 : ℤ) ^ b * (2 : ℤ) ^ (S - m2))
            = 8 * (3 : ℤ) ^ b * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2)) := by ring
          _ = 8 * (3 : ℤ) ^ b * (2 : ℤ) ^ S := by rw [← pow_add, Nat.add_sub_cancel' hm2_le_S]
      have hlt_mul : (2 : ℤ) ^ m2 * |sturmianOneRunYTilde2 A S c r A_r jStar b ε| <
          (2 : ℤ) ^ m2 * (8 * (3 : ℤ) ^ b * (2 : ℤ) ^ (S - m2)) := by
        have h3bp : (0 : ℤ) < (3 : ℤ) ^ b * (2 : ℤ) ^ S := by positivity
        linarith
      exact lt_of_mul_lt_mul_left hlt_mul (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m2)
    exact ⟨heq, hne, hiff, hY_lt7⟩
  refine ⟨hstrip, ?_⟩
  intro b hb
  refine ⟨(2 ^ (210 + 8 * b)) ^ 2, ?_⟩
  intro A S c hS_big hA hAS hc hcop hlt hnosub wc
  obtain ⟨hk_ge, h2k_le_S, hbS, hbA⟩ := run_S_pow_setup A S b hS_big hA hAS hnosub
  obtain ⟨r, hr, hrm, _⟩ := stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
  obtain ⟨⟨jStar, hjStar, hjStar_mod, _⟩, _⟩ :=
    christoffelC_general_shift_add_monomial A S c (by omega) hAS hc hcop
  have close_one : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianOneRunY A S c r ((r * A + 1) / S) jStar b ε) → False := by
    intro ε hε hdvdY
    have hrun := (run_transposition_christoffel_three_term_reduction_and_pade_cap A S c r jStar
      hA hAS hc hcop hlt hr hrm hjStar hjStar_mod).1 b hb hbA hbS
    obtain ⟨hneY, h3m_dvd, hpadeY⟩ := hrun.1 ε hε
    obtain ⟨_, hne2, hiff2, hlt8⟩ :=
      hstrip A S c r jStar b ε hA hAS hc hcop hlt hr hrm hjStar hjStar_mod hb hbA hbS hε
    set A_r := (r * A + 1) / S
    set m2 := min (mechPos A S c jStar) (S - r)
    set m3_b := min (A + b - 1 - jStar) A_r
    have hm3_bound : m3_b ≤ 9 * Nat.log 2 S + 130 + b :=
      run_m3_bound_of_pade A S b m3_b (180 * 10 ^ 55 * (3 : ℝ) ^ b) le_rfl
        (sturmianOneRunY A S c r A_r jStar b ε) hA hAS hlt hneY h3m_dvd hdvdY hpadeY
    have hm2_bound : m2 ≤ 14 * Nat.log 2 S + 211 + 2 * b :=
      run_m2_bound_of_ytilde A S b m2 (8 * (3 : ℤ) ^ b) (by positivity) (by push_cast; rfl)
        (sturmianOneRunY A S c r A_r jStar b ε) (sturmianOneRunYTilde2 A S c r A_r jStar b ε)
        hA hAS hlt (le_trans (min_le_right _ _) (Nat.sub_le S r)) hne2 hiff2 hlt8 hdvdY
    set k := Nat.log 2 S
    have h2k_le_S : 2 ^ k ≤ S := Nat.pow_log_le_self 2 (by
      have h1 : 1 ≤ 2 ^ (420 + 16 * b) := Nat.one_le_pow _ _ (by decide)
      omega)
    obtain ⟨hpade_ind, hlin_ind⟩ := run_log_thresholds b hb k hk_ge
    set L := 14 * k + 211 + 2 * b
    have hL_eq : 2 * L + 2 = 28 * k + 424 + 4 * b := by dsimp [L]; omega
    have hm3_sub : min (A - jStar) A_r ≤ L := by
      have : min (A - jStar) A_r ≤ m3_b := min_le_min (by omega) le_rfl
      omega
    exact bezout_pade_four_corner_contradiction A S c r jStar L hA hAS hc hcop hlt hnosub
      hr hrm hjStar hjStar_mod hm3_sub hm2_bound
      ⟨by rw [hL_eq]; exact lt_of_lt_of_le hpade_ind h2k_le_S, lt_of_lt_of_le hlin_ind h2k_le_S⟩
  constructor
  · intro hhead hdvd
    have hiff := ((run_transposition_christoffel_three_term_reduction_and_pade_cap A S c r jStar
      hA hAS hc hcop hlt hr hrm hjStar hjStar_mod).1 b hb hbA hbS).2.1 hhead
    exact close_one 1 (Or.inl rfl) (hiff.mp hdvd)
  · intro hhead hdvd
    have hiff := ((run_transposition_christoffel_three_term_reduction_and_pade_cap A S c r jStar
      hA hAS hc hcop hlt hr hrm hjStar hjStar_mod).1 b hb hbA hbS).2.2 hhead
    exact close_one (-1) (Or.inr rfl) (hiff.mp hdvd)

/-- **Principal Declaration 4 (`zero_run_transposition_dual_pinch_and_effective_finiteness`):**
1. Dual `2`-adic strip for `sturmianZeroRunY` for all `r ≥ 4` (`sturmianZeroRunYTilde2 ≠ 0` via
   `abs_pow2_sub_pow3_ne_one_of_four_le`, exact `mod-D` equivalence, `< 8 * 2^a * 2^(S - m2)`);
2. Unconditional effective finiteness: for EVERY fixed `0`-run length `a ≥ 1` (odd or even!),
   there exists `S₀` such that for all `S ≥ S₀` and every valid non-subconvergent triple
   (`2^S < 2 * 3^A`), neither `1 0^a → 0^a 1` (`rotPrefixLeft S a wc`) nor `0^a 1 → 1 0^a`
   (`rotPrefixRight S a wc`) admits `(2^S - 3^A) ∣ wordC S w_rot`. -/
theorem zero_run_transposition_dual_pinch_and_effective_finiteness :
    (∀ (A S c r jStar a : ℕ) (ε : ℤ),
      2 ≤ A → A < S → c ≤ S - 2 → Nat.Coprime A S → 3 ^ A < 2 ^ S →
      r < S → 4 ≤ r → (r * A) % S = S - 1 → jStar < A → (jStar * S + c) % A = A - 1 →
      1 ≤ a → a + 1 ≤ S → ε = 1 ∨ ε = -1 →
      let A_r := (r * A + 1) / S
      let m2 := min (mechPos A S c jStar) (S - r)
      sturmianZeroRunY A S c r A_r jStar a ε -
          (ε * ((2 : ℤ) ^ a - 1)) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
        (2 : ℤ) ^ m2 * sturmianZeroRunYTilde2 A S c r A_r jStar a ε ∧
      sturmianZeroRunYTilde2 A S c r A_r jStar a ε ≠ 0 ∧
      (((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianZeroRunY A S c r A_r jStar a ε) ↔
        ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianZeroRunYTilde2 A S c r A_r jStar a ε)) ∧
      |sturmianZeroRunYTilde2 A S c r A_r jStar a ε| < 8 * (2 : ℤ) ^ a * (2 : ℤ) ^ (S - m2)) ∧
    (∀ a : ℕ, 1 ≤ a → ∃ S₀ : ℕ, ∀ (A S c : ℕ), S₀ ≤ S → 2 ≤ A → A < S → c ≤ S - 2 →
      Nat.Coprime A S → 3 ^ A < 2 ^ S → 2 ^ S < 2 * 3 ^ A →
      let wc : ℕ → Bool := fun k => decide (isMechOne A S c (k % S))
      ((wc 0 = true ∧ (∀ i : ℕ, 1 ≤ i → i ≤ a → wc i = false)) →
        ¬ ((2 ^ S - 3 ^ A) ∣ wordC S (rotPrefixLeft S a wc))) ∧
      (((∀ i < a, wc i = false) ∧ wc a = true) →
        ¬ ((2 ^ S - 3 ^ A) ∣ wordC S (rotPrefixRight S a wc)))) := by
  have hstrip : ∀ (A S c r jStar a : ℕ) (ε : ℤ),
      2 ≤ A → A < S → c ≤ S - 2 → Nat.Coprime A S → 3 ^ A < 2 ^ S →
      r < S → 4 ≤ r → (r * A) % S = S - 1 → jStar < A → (jStar * S + c) % A = A - 1 →
      1 ≤ a → a + 1 ≤ S → ε = 1 ∨ ε = -1 →
      let A_r := (r * A + 1) / S
      let m2 := min (mechPos A S c jStar) (S - r)
      sturmianZeroRunY A S c r A_r jStar a ε -
          (ε * ((2 : ℤ) ^ a - 1)) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) =
        (2 : ℤ) ^ m2 * sturmianZeroRunYTilde2 A S c r A_r jStar a ε ∧
      sturmianZeroRunYTilde2 A S c r A_r jStar a ε ≠ 0 ∧
      (((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianZeroRunY A S c r A_r jStar a ε) ↔
        ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianZeroRunYTilde2 A S c r A_r jStar a ε)) ∧
      |sturmianZeroRunYTilde2 A S c r A_r jStar a ε| < 8 * (2 : ℤ) ^ a * (2 : ℤ) ^ (S - m2) := by
    intro A S c r jStar a ε hA hAS hc hcop hlt hr hr4 hrm hjStar hjStar_mod ha haS hε A_r m2
    obtain ⟨r', hr'_lt, hr'_mod, hSAr', hr'_pos, hAr'_pos, hAr'_le, _, hpow_fn⟩ :=
      stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
    obtain ⟨_, _, hr'_uniq⟩ := exists_unique_carry_index (by omega : 1 ≤ S) hcop.symm
    have hr_eq : r = r' :=
      (hr'_uniq.2 r (Finset.mem_range.mpr hr) hrm).trans
        (hr'_uniq.2 r' (Finset.mem_range.mpr hr'_lt) hr'_mod).symm
    subst hr_eq
    have heq := sturmianZeroRunYTilde2_eq A S c r A_r jStar a hr.le ε
    have hne : sturmianZeroRunYTilde2 A S c r A_r jStar a ε ≠ 0 := by
      intro hz
      dsimp only at heq
      rw [hz, mul_zero] at heq
      have heq0 : (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar +
          ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (2 : ℤ) ^ S) * ((2 : ℤ) ^ a - 1) = 0 := by
        have hsub : sturmianZeroRunY A S c r A_r jStar a ε -
            (ε * ((2 : ℤ) ^ a - 1)) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A) = 0 := heq
        dsimp only [sturmianZeroRunY] at hsub
        linarith
      have hpow_fac : (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar =
          ε * ((2 : ℤ) ^ (S - r)) * ((2 : ℤ) ^ r - (3 : ℤ) ^ A_r) * ((2 : ℤ) ^ a - 1) := by
        have h2S : (2 : ℤ) ^ (S - r) * (2 : ℤ) ^ r = (2 : ℤ) ^ S := by
          rw [← pow_add, Nat.sub_add_cancel hr.le]
        calc (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar
            = -(ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (2 : ℤ) ^ S) * ((2 : ℤ) ^ a - 1)) :=
                eq_neg_of_add_eq_zero_left heq0
          _ = ε * ((2 : ℤ) ^ (S - r)) * ((2 : ℤ) ^ r - (3 : ℤ) ^ A_r) * ((2 : ℤ) ^ a - 1) := by
              rw [← h2S]; ring
      have hnot2_cat : ¬ ((2 : ℤ) ∣ (2 : ℤ) ^ r - (3 : ℤ) ^ A_r) := by
        intro ⟨t, ht⟩
        have h3eq : ((3 ^ A_r : ℕ) : ℤ) = (2 : ℤ) ^ r - 2 * t := by push_cast; linarith
        have hr1 : 1 ≤ r := by omega
        have h2_3 : (2 : ℤ) ∣ ((3 ^ A_r : ℕ) : ℤ) :=
          ⟨(2 : ℤ) ^ (r - 1) - t, by
            have h2r : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by
              rw [show (2 : ℤ) ^ r = (2 : ℤ) ^ ((r - 1) + 1) by rw [Nat.sub_add_cancel hr1], pow_succ]
              ring
            rw [h3eq, h2r]; ring⟩
        exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mp
          (Nat.Coprime.pow_right A_r (by decide : Nat.Coprime 2 3))
          (Int.natCast_dvd_natCast.mp h2_3)
      have hcat_dvd : (2 : ℤ) ^ r - (3 : ℤ) ^ A_r ∣ (3 : ℤ) ^ (A - jStar) := by
        have hd_lhs : (2 : ℤ) ^ r - (3 : ℤ) ^ A_r ∣
            (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar := by
          rw [hpow_fac]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dvd_rfl _) _
        have hnot2_nat : ¬ (2 ∣ ((2 : ℤ) ^ r - (3 : ℤ) ^ A_r).natAbs) := by
          intro h2n; exact hnot2_cat (Int.natCast_dvd.mpr h2n)
        have hcop_n : Nat.Coprime ((2 : ℤ) ^ r - (3 : ℤ) ^ A_r).natAbs (2 ^ mechPos A S c jStar) :=
          ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr hnot2_nat).symm.pow_right _
        have hcop_cat_2 : IsCoprime ((2 : ℤ) ^ r - (3 : ℤ) ^ A_r) ((2 : ℤ) ^ mechPos A S c jStar) := by
          simpa using Int.isCoprime_iff_nat_coprime.mpr hcop_n
        exact hcop_cat_2.dvd_of_dvd_mul_right hd_lhs
      have hpow3_nat : ((2 : ℤ) ^ r - (3 : ℤ) ^ A_r).natAbs ∣ 3 ^ (A - jStar) := by
        have : ((2 : ℤ) ^ r - (3 : ℤ) ^ A_r).natAbs ∣ ((3 : ℤ) ^ (A - jStar)).natAbs :=
          Int.natAbs_dvd_natAbs.mpr hcat_dvd
        simpa using this
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hpow3_nat
      have hk0 : k = 0 := by
        by_contra hk_ne
        have h3dvd : (3 : ℤ) ∣ (2 : ℤ) ^ r - (3 : ℤ) ^ A_r := by
          have h3_dvd_n : 3 ∣ 3 ^ k := dvd_pow_self 3 hk_ne
          rw [← hk] at h3_dvd_n
          exact Int.natCast_dvd.mpr h3_dvd_n
        have h3_3Ar : (3 : ℤ) ∣ (3 : ℤ) ^ A_r := by
          rw [show A_r = (A_r - 1) + 1 by omega, pow_succ']; exact dvd_mul_right _ _
        have h3_2r : (3 : ℤ) ∣ (2 : ℤ) ^ r := by
          rcases h3dvd with ⟨q1, hq1⟩; rcases h3_3Ar with ⟨q2, hq2⟩; exact ⟨q1 + q2, by linarith⟩
        exact (Nat.Prime.coprime_iff_not_dvd (by decide)).mp
          (Nat.Coprime.pow_right r (by decide : Nat.Coprime 3 2)) (Int.natCast_dvd_natCast.mp h3_2r)
      rw [hk0, pow_zero] at hk
      have hnot := abs_pow2_sub_pow3_ne_one_of_four_le r A_r hr4
      rcases Int.natAbs_eq_iff.mp hk with h | h
      · exact hnot.1 (by simpa using h)
      · exact hnot.2 (by simpa using h)
    have hiff := smooth_strip_two_sub_three_dvd_iff A S m2 hlt
      (sturmianZeroRunY A S c r A_r jStar a ε)
      (sturmianZeroRunYTilde2 A S c r A_r jStar a ε)
      (ε * ((2 : ℤ) ^ a - 1)) heq
    have hm2_le_S : m2 ≤ S := le_trans (min_le_right _ _) (Nat.sub_le S r)
    have hY_lt8 : |sturmianZeroRunYTilde2 A S c r A_r jStar a ε| < 8 * (2 : ℤ) ^ a * (2 : ℤ) ^ (S - m2) := by
      have h2Sr_Ar := (hpow_fn hlt).1
      have ht1_le : (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar < 4 * (2 : ℤ) ^ S :=
        run_mechTerm_lt_four_pow2 A S c jStar hA hAS hc hlt hjStar
      have hdiff_2S : |(2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A| < 2 * (2 : ℤ) ^ S :=
        run_diff_lt_two_pow2 A S r A_r hlt h2Sr_Ar
      have hdiff_a : |(2 : ℤ) ^ a - 1| ≤ (2 : ℤ) ^ a := by
        have h1a : (1 : ℤ) ≤ (2 : ℤ) ^ a := by exact_mod_cast Nat.one_le_pow a 2 (by decide)
        rw [abs_of_nonneg (by linarith)]; linarith
      have heps_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
      have hY_abs : |sturmianZeroRunY A S c r A_r jStar a ε| < (2 : ℤ) ^ a * (6 * (2 : ℤ) ^ S) := by
        have h1_nn : (0 : ℤ) ≤ (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar := by positivity
        have h1_le_2a : (1 : ℤ) ≤ (2 : ℤ) ^ a := by exact_mod_cast Nat.one_le_pow a 2 (by decide)
        have ht1_a : (3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar < (2 : ℤ) ^ a * (4 * (2 : ℤ) ^ S) := by
          exact lt_of_lt_of_le ht1_le (le_mul_of_one_le_left (by positivity) h1_le_2a)
        have htri := abs_add_le
          ((3 : ℤ) ^ (A - jStar) * (2 : ℤ) ^ mechPos A S c jStar)
          (ε * ((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A) * ((2 : ℤ) ^ a - 1))
        rw [abs_of_nonneg h1_nn, abs_mul, abs_mul, heps_abs, one_mul] at htri
        have hmul_a : |((2 : ℤ) ^ (S - r) * (3 : ℤ) ^ A_r - (3 : ℤ) ^ A)| * |(2 : ℤ) ^ a - 1| ≤
            (2 * (2 : ℤ) ^ S) * (2 : ℤ) ^ a :=
          mul_le_mul hdiff_2S.le hdiff_a (abs_nonneg _) (by positivity)
        dsimp only [sturmianZeroRunY]
        linarith
      have hD_lt : |(2 : ℤ) ^ S - (3 : ℤ) ^ A| < (2 : ℤ) ^ S := by
        have h1 : (0 : ℤ) < (3 : ℤ) ^ A := by positivity
        have h2 : (3 : ℤ) ^ A < (2 : ℤ) ^ S := by exact_mod_cast hlt
        rw [abs_of_pos (by linarith)]; linarith
      have htri2 := abs_sub (sturmianZeroRunY A S c r A_r jStar a ε)
        ((ε * ((2 : ℤ) ^ a - 1)) * ((2 : ℤ) ^ S - (3 : ℤ) ^ A))
      dsimp only at heq
      rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < (2 : ℤ) ^ m2), abs_mul,
        abs_mul, heps_abs, one_mul] at htri2
      have hterm_D : |(2 : ℤ) ^ a - 1| * |(2 : ℤ) ^ S - (3 : ℤ) ^ A| < (2 : ℤ) ^ a * (2 : ℤ) ^ S :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdiff_a (abs_nonneg _))
          (mul_lt_mul_of_pos_left hD_lt (by positivity))
      have h2S_eq : (2 : ℤ) ^ m2 * (8 * (2 : ℤ) ^ a * (2 : ℤ) ^ (S - m2)) =
          8 * (2 : ℤ) ^ a * (2 : ℤ) ^ S := by
        calc (2 : ℤ) ^ m2 * (8 * (2 : ℤ) ^ a * (2 : ℤ) ^ (S - m2))
            = 8 * (2 : ℤ) ^ a * ((2 : ℤ) ^ m2 * (2 : ℤ) ^ (S - m2)) := by ring
          _ = 8 * (2 : ℤ) ^ a * (2 : ℤ) ^ S := by rw [← pow_add, Nat.add_sub_cancel' hm2_le_S]
      have hlt_mul : (2 : ℤ) ^ m2 * |sturmianZeroRunYTilde2 A S c r A_r jStar a ε| <
          (2 : ℤ) ^ m2 * (8 * (2 : ℤ) ^ a * (2 : ℤ) ^ (S - m2)) := by
        have h2ap : (0 : ℤ) < (2 : ℤ) ^ a * (2 : ℤ) ^ S := by positivity
        linarith
      exact lt_of_mul_lt_mul_left hlt_mul (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m2)
    exact ⟨heq, hne, hiff, hY_lt8⟩
  refine ⟨hstrip, ?_⟩
  intro a ha
  refine ⟨(2 ^ (210 + 8 * a)) ^ 2, ?_⟩
  intro A S c hS_big hA hAS hc hcop hlt hnosub wc
  obtain ⟨hk_ge, h2k_le_S, haS, _⟩ := run_S_pow_setup A S a hS_big hA hAS hnosub
  obtain ⟨r, hr, hrm, _⟩ := stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
  obtain ⟨⟨jStar, hjStar, hjStar_mod, _⟩, _⟩ :=
    christoffelC_general_shift_add_monomial A S c (by omega) hAS hc hcop
  have close_zero : ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      sturmianZeroRunY A S c r ((r * A + 1) / S) jStar a ε ≠ 0 →
      ((2 : ℤ) ^ S - (3 : ℤ) ^ A ∣ sturmianZeroRunY A S c r ((r * A + 1) / S) jStar a ε) → False := by
    intro ε hε hneY hdvdY
    set k := Nat.log 2 S
    have h2k_le_S : 2 ^ k ≤ S := Nat.pow_log_le_self 2 (by
      have : 1 ≤ 2 ^ (420 + 16 * a) := Nat.one_le_pow _ _ (by decide)
      omega)
    obtain ⟨hpade_ind, hlin_ind⟩ := run_log_thresholds a ha k hk_ge
    set L := 14 * k + 211 + 2 * a
    have hL_eq : 2 * L + 2 = 28 * k + 424 + 4 * a := by dsimp [L]; omega
    by_cases hr4 : 4 ≤ r
    · have hrun := (run_transposition_christoffel_three_term_reduction_and_pade_cap A S c r jStar
        hA hAS hc hcop hlt hr hrm hjStar hjStar_mod).2 a ha haS
      obtain ⟨h3m_dvd, hpadeY⟩ := hrun.1 ε hε
      obtain ⟨_, hne2, hiff2, hlt8⟩ :=
        hstrip A S c r jStar a ε hA hAS hc hcop hlt hr hr4 hrm hjStar hjStar_mod ha haS hε
      set A_r := (r * A + 1) / S
      set m2 := min (mechPos A S c jStar) (S - r)
      set m3 := min (A - jStar) A_r
      have hm3_bound : m3 ≤ 9 * Nat.log 2 S + 130 + a :=
        run_m3_bound_of_pade A S a m3 (180 * 10 ^ 55 * (2 : ℝ) ^ a)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) a) (by norm_num))
          (sturmianZeroRunY A S c r A_r jStar a ε) hA hAS hlt hneY h3m_dvd hdvdY hpadeY
      have hM_le : ((8 * (2 : ℤ) ^ a : ℤ) : ℝ) ≤ 8 * (3 : ℝ) ^ a := by
        push_cast
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) a) (by norm_num)
      have hm2_bound : m2 ≤ 14 * Nat.log 2 S + 211 + 2 * a :=
        run_m2_bound_of_ytilde A S a m2 (8 * (2 : ℤ) ^ a) (by positivity) hM_le
          (sturmianZeroRunY A S c r A_r jStar a ε) (sturmianZeroRunYTilde2 A S c r A_r jStar a ε)
          hA hAS hlt (le_trans (min_le_right _ _) (Nat.sub_le S r)) hne2 hiff2 hlt8 hdvdY
      exact bezout_pade_four_corner_contradiction A S c r jStar L hA hAS hc hcop hlt hnosub
        hr hrm hjStar hjStar_mod (le_trans hm3_bound (by dsimp [L]; omega)) hm2_bound
        ⟨by rw [hL_eq]; exact lt_of_lt_of_le hpade_ind h2k_le_S, lt_of_lt_of_le hlin_ind h2k_le_S⟩
    · have hr_le3 : r ≤ 3 := by omega
      obtain ⟨r', hr'_lt, hr'_mod, hSAr', hr'_pos, _, hAr'_le, _, _⟩ :=
        stern_brocot_parent_bezout_and_power_bound A S (by omega) hAS hcop
      obtain ⟨_, _, hr'_uniq⟩ := exists_unique_carry_index (by omega : 1 ≤ S) hcop.symm
      have hr_eq : r = r' :=
        (hr'_uniq.2 r (Finset.mem_range.mpr hr) hrm).trans
          (hr'_uniq.2 r' (Finset.mem_range.mpr hr'_lt) hr'_mod).symm
      subst hr_eq
      set A_r := (r * A + 1) / S
      have hAr_le_r : A_r ≤ r := by
        have hmul : A_r * S ≤ r * S := by
          calc A_r * S = S * A_r := mul_comm A_r S
            _ = r * A + 1 := hSAr'
            _ ≤ r * (S - 1) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left r (by omega)) 1
            _ = r * S - r + 1 := by rw [Nat.mul_sub_left_distrib, Nat.mul_one]
            _ ≤ r * S := by
                have : r ≤ r * S := Nat.le_mul_of_pos_right r (by omega)
                omega
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      have hbezZ : (r : ℤ) * (A : ℤ) = (A_r : ℤ) * (S : ℤ) + (-1 : ℤ) := by
        have hZ : (S : ℤ) * (A_r : ℤ) = (r : ℤ) * (A : ℤ) + 1 := by exact_mod_cast hSAr'
        linarith
      have hS_r : 15 * 10 ^ 55 * (r + 2) ^ 15 < S := by
        have hpow : (r + 2) ^ 15 ≤ (2 * L + 2) ^ 15 := Nat.pow_le_pow_left (by dsimp [L]; omega) 15
        have hmul : 15 * 10 ^ 55 * (r + 2) ^ 15 ≤ 15 * 10 ^ 55 * (2 * L + 2) ^ 15 :=
          Nat.mul_le_mul_left _ hpow
        have hbig : 15 * 10 ^ 55 * (2 * L + 2) ^ 15 < S := by
          rw [hL_eq]; exact lt_of_lt_of_le hpade_ind h2k_le_S
        omega
      exact bezout_small_pair_contradiction A S r A_r (-1) hAS hlt hnosub hr'_pos hAr_le_r
        (Or.inr rfl) hbezZ hS_r
  constructor
  · intro hhead hdvd
    have hrun := ((run_transposition_christoffel_three_term_reduction_and_pade_cap A S c r jStar
      hA hAS hc hcop hlt hr hrm hjStar hjStar_mod).2 a ha haS).2.1 hhead
    exact close_zero 1 (Or.inl rfl) hrun.2 (hrun.1.mp hdvd)
  · intro hhead hdvd
    have hrun := ((run_transposition_christoffel_three_term_reduction_and_pade_cap A S c r jStar
      hA hAS hc hcop hlt hr hrm hjStar hjStar_mod).2 a ha haS).2.2 hhead
    exact close_zero (-1) (Or.inr rfl) hrun.2 (hrun.1.mp hdvd)

end CollatzAnalytic.RunTranspositionEffectiveFiniteness

/- APAF Bioinformatics | RunTranspositionEffectiveFiniteness.lean | Approved | 2026-12-07 -/
