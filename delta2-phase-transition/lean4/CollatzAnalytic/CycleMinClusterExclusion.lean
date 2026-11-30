/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.BoundedOnesRunsFour
import CollatzAnalytic.SengeStrausPopcountThree
import CollatzAnalytic.TightConstantCompanions
import CollatzAnalytic.TwoSwapCutRotation
import CollatzLean.GenAffineStepOddD

/-!
# Phase 75 Track 2: Single-Minimum (`x_min`) `2`-Cluster Exclusion (`∀ m ≥ 1`)

Relaxes Track 1's all-vertex run bound to a **single-vertex complexity hypothesis at the cycle
minimum `x_min`**:
  `twoClusterVal r g0 q := 2 ^ (r + g0) * (2 ^ q - 1) + (2 ^ r - 1)` (`onesRuns = 2`, odd).

Main results:
1. **Universal Bernoulli Cycle-Minimum Size Law (closes the open Lean item from `B-40`):**
   * `cycle_min_gap_mul_le`: `(2 ^ S - 3 ^ A) * (3 * x_min + 1) ≤ A * 2 ^ S` for every
     `S`-periodic positive Collatz cycle (`3 ^ A < 2 ^ S`, `∀ k, x_min ≤ x k`).
   * `cycle_min_tight_archimedean_clamp`: `3 * x_min + 1 ≤ A * (15 * 10 ^ 55 * S ^ 14 + 1)`
     via `TightConstantCompanions.three_pow_le_gap_mul_tight`.
2. **`2`-Adic LTE + Isolated-Evolution Drop & Cycle Exclusions (`∀ m ≥ 1`):**
   * `iterSyracuse_twoCluster_before_collision`: exact `r`-step formula whenever `b < g0`
     (`2 ^ b ∣ 3 ^ r - 1`, odd quotient; `4 * r < 2 ^ g0` suffices by
     `SengeStrausPopcountThree.two_pow_dvd_three_pow_sub_one_le`).
   * `no_syracuse_cycle_min_twoCluster_r_one`: **all** `r = 1` `2`-cluster minima (`∀ g0 ≥ 1, q ≥ 1, p ≥ 1`)
     drop strictly in `1` Syracuse step.
   * `no_syracuse_cycle_min_twoCluster_lte_contracting`: whenever `3 ^ r < 2 ^ (r + b)` and `b < g0`,
     `iterSyracuse r x_min < x_min`; includes explicit closures `(r = 2, g0 ≥ 2)`, `(r = 4, g0 ≥ 3)`,
     `(r = 8, g0 ≥ 5)` across all `q ≥ 1, p ≥ 1`.
   * `twoCluster_cycle_min_log_clamp`: `2 ^ (r + g0 + q - 1) ≤ A * (15 * 10 ^ 55 * S ^ 14 + 1)`.
3. **5-Case Foils & `> 2^27` Witness:** `3n - 1` (`5`), `5n + 1` (`13, 17`), and `3n + 13` (`131`)
   all have `2`-cluster cycle minima; non-vacuity witness `twoClusterVal 8 6 20 > 2^27`.
-/

namespace CollatzAnalytic.CycleMinClusterExclusion

open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BoundedOnesRunsCycle
open CollatzAnalytic.SengeStrausPopcountThree
open CollatzAnalytic.TightConstantCompanions

/-! ## 1. Universal Bernoulli cycle-minimum clamp (`∀ m ≥ 1`) -/

private theorem col_step_min_ineq {b : Bool} {xk xk1 x_min : ℕ}
    (hx : x_min ≤ xk) (hs : IsCollatzStep b xk xk1) :
    (if b then 2 * x_min * xk1 ≤ (3 * x_min + 1) * xk else 2 * xk1 = xk) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    unfold IsCollatzStep at hs
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    exact hs.2
  · simp only [↓reduceIte]
    unfold IsCollatzStep at hs
    simp only [↓reduceIte] at hs
    have h2 : 2 * xk1 = 3 * xk + 1 := hs.2
    calc 2 * x_min * xk1 = x_min * (2 * xk1) := by ring
      _ = x_min * (3 * xk + 1) := by rw [h2]
      _ = 3 * x_min * xk + x_min := by ring
      _ ≤ 3 * x_min * xk + xk := Nat.add_le_add_left hx _
      _ = (3 * x_min + 1) * xk := by ring

private theorem col_block_min_pow_le (w : ℕ → Bool) (x : ℕ → ℕ) (x_min : ℕ)
    (hmin : ∀ k, x_min ≤ x k) (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) :
    ∀ n : ℕ, 2 ^ n * x_min ^ onesTotal n w * x n ≤ (3 * x_min + 1) ^ onesTotal n w * x 0 := by
  intro n
  induction n with
  | zero => simp [onesTotal]
  | succ n ih =>
    cases hw : w n
    · have hA : onesTotal (n + 1) w = onesTotal n w := by
        rw [onesTotal_succ, hw]; simp
      have h2 : 2 * x (n + 1) = x n := by
        have hs := col_step_min_ineq (hmin n) (hstep n)
        simpa [hw] using hs
      rw [hA, pow_succ]
      calc 2 ^ n * 2 * x_min ^ onesTotal n w * x (n + 1)
          = 2 ^ n * x_min ^ onesTotal n w * (2 * x (n + 1)) := by ring
        _ = 2 ^ n * x_min ^ onesTotal n w * x n := by rw [h2]
        _ ≤ (3 * x_min + 1) ^ onesTotal n w * x 0 := ih
    · have hA : onesTotal (n + 1) w = onesTotal n w + 1 := by
        rw [onesTotal_succ, hw]; simp
      have h2 : 2 * x_min * x (n + 1) ≤ (3 * x_min + 1) * x n := by
        have hs := col_step_min_ineq (hmin n) (hstep n)
        simpa [hw] using hs
      rw [hA, pow_succ, pow_succ, pow_succ]
      calc (2 ^ n * 2) * (x_min ^ onesTotal n w * x_min) * x (n + 1)
          = (2 ^ n * x_min ^ onesTotal n w) * (2 * x_min * x (n + 1)) := by ring
        _ ≤ (2 ^ n * x_min ^ onesTotal n w) * ((3 * x_min + 1) * x n) :=
            Nat.mul_le_mul_left _ h2
        _ = (3 * x_min + 1) * (2 ^ n * x_min ^ onesTotal n w * x n) := by ring
        _ ≤ (3 * x_min + 1) * ((3 * x_min + 1) ^ onesTotal n w * x 0) :=
            Nat.mul_le_mul_left _ ih
        _ = (3 * x_min + 1) ^ onesTotal n w * (3 * x_min + 1) * x 0 := by ring

private theorem int_bernoulli_lower (M A : ℕ) (hM : 1 ≤ M) (hA : 1 ≤ A) :
    ((M : ℤ) - A) * (M : ℤ) ^ (A - 1) ≤ ((M - 1 : ℕ) : ℤ) ^ A := by
  induction A, hA using Nat.le_induction with
  | base =>
    have hsub : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
    simp [hsub]
  | succ A hA ih =>
    have hsub : ((M - 1 : ℕ) : ℤ) = (M : ℤ) - 1 := by omega
    have hM1 : (0 : ℤ) ≤ ((M - 1 : ℕ) : ℤ) := by positivity
    have hpowA : (0 : ℤ) ≤ (M : ℤ) ^ (A - 1) := by positivity
    have h1 : (((M - 1 : ℕ) : ℤ) * (((M : ℤ) - A) * (M : ℤ) ^ (A - 1))) ≤
        ((M - 1 : ℕ) : ℤ) * ((M - 1 : ℕ) : ℤ) ^ A :=
      mul_le_mul_of_nonneg_left ih hM1
    have hexp : (M : ℤ) * (M : ℤ) ^ (A - 1) = (M : ℤ) ^ A := by
      rw [← pow_succ']; congr 1; omega
    have hdiff : ((M : ℤ) - ((A + 1 : ℕ) : ℤ)) * (M : ℤ) ^ A ≤
        ((M - 1 : ℕ) : ℤ) * (((M : ℤ) - A) * (M : ℤ) ^ (A - 1)) := by
      rw [hsub]
      calc ((M : ℤ) - ((A : ℤ) + 1)) * (M : ℤ) ^ A
          = ((M : ℤ) ^ 2 - ((A : ℤ) + 1) * (M : ℤ)) * (M : ℤ) ^ (A - 1) := by
              rw [← hexp]; ring
        _ ≤ ((M : ℤ) ^ 2 - ((A : ℤ) + 1) * (M : ℤ) + (A : ℤ)) * (M : ℤ) ^ (A - 1) := by
              have : (0 : ℤ) ≤ (A : ℤ) * (M : ℤ) ^ (A - 1) := by positivity
              linarith
        _ = ((M : ℤ) - 1) * (((M : ℤ) - (A : ℤ)) * (M : ℤ) ^ (A - 1)) := by ring
    have hrhs : ((M - 1 : ℕ) : ℤ) * ((M - 1 : ℕ) : ℤ) ^ A = ((M - 1 : ℕ) : ℤ) ^ (A + 1) := by
      rw [pow_succ']
    have hsimp : (A + 1 - 1 : ℕ) = A := Nat.succ_sub_one A
    rw [hsimp]
    exact hdiff.trans (h1.trans hrhs.le)

/-- **Universal Bernoulli cycle-minimum clamp (`∀ m ≥ 1`):**
on any `S`-periodic positive Collatz cycle `(x, w)` (`3 ^ A < 2 ^ S`) with minimum `x_min`,
`(2 ^ S - 3 ^ A) * (3 * x_min + 1) ≤ A * 2 ^ S`. -/
theorem cycle_min_gap_mul_le {S : ℕ} (w : ℕ → Bool) (x : ℕ → ℕ) (x_min : ℕ)
    (hx_per : ∀ k, x (k + S) = x k) (hmin : ∀ k, x_min ≤ x k) (hmin_pos : 1 ≤ x_min)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) (hratio : 3 ^ onesTotal S w < 2 ^ S) :
    (2 ^ S - 3 ^ onesTotal S w) * (3 * x_min + 1) ≤ onesTotal S w * 2 ^ S := by
  set A := onesTotal S w
  have hxS : x S = x 0 := by simpa using hx_per 0
  have h0_pos : 0 < x 0 := lt_of_lt_of_le (by omega) (hmin 0)
  have hblk := col_block_min_pow_le w x x_min hmin hstep S
  rw [hxS] at hblk
  have hpow_le : 2 ^ S * x_min ^ A ≤ (3 * x_min + 1) ^ A :=
    Nat.le_of_mul_le_mul_right hblk h0_pos
  rcases Nat.eq_zero_or_pos A with hA0 | hA
  · have h2S : 2 ^ S ≤ 1 := by simpa [hA0] using hpow_le
    have h1 : 1 < 2 ^ S := by simpa [A, hA0] using hratio
    omega
  · have hbern := int_bernoulli_lower (3 * x_min + 1) A (by omega) hA
    have hsub : 3 * x_min + 1 - 1 = 3 * x_min := by omega
    rw [hsub] at hbern
    have hpow_z : ((2 : ℤ) ^ S) * (x_min : ℤ) ^ A ≤ (3 * (x_min : ℤ) + 1) ^ A := by
      exact_mod_cast hpow_le
    have h3x : (3 * (x_min : ℤ)) ^ A = (3 : ℤ) ^ A * (x_min : ℤ) ^ A := by ring
    push_cast at hbern
    rw [h3x] at hbern
    have hmul_2S : ((2 : ℤ) ^ S) * (((3 * (x_min : ℤ) + 1) - (A : ℤ)) *
        (3 * (x_min : ℤ) + 1) ^ (A - 1)) ≤ ((2 : ℤ) ^ S) * ((3 : ℤ) ^ A * (x_min : ℤ) ^ A) :=
      mul_le_mul_of_nonneg_left hbern (by positivity)
    have hmul_3A : ((3 : ℤ) ^ A) * ((2 : ℤ) ^ S * (x_min : ℤ) ^ A) ≤
        ((3 : ℤ) ^ A) * (3 * (x_min : ℤ) + 1) ^ A :=
      mul_le_mul_of_nonneg_left hpow_z (by positivity)
    have hexp_M : (3 * (x_min : ℤ) + 1) ^ A =
        (3 * (x_min : ℤ) + 1) * (3 * (x_min : ℤ) + 1) ^ (A - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hcomb : (((2 : ℤ) ^ S - (3 : ℤ) ^ A) * (3 * (x_min : ℤ) + 1) -
        (A : ℤ) * (2 : ℤ) ^ S) * (3 * (x_min : ℤ) + 1) ^ (A - 1) ≤ 0 := by
      have hre : ((2 : ℤ) ^ S) * ((3 : ℤ) ^ A * (x_min : ℤ) ^ A) =
          ((3 : ℤ) ^ A) * ((2 : ℤ) ^ S * (x_min : ℤ) ^ A) := by ring
      have hmid := hmul_2S.trans (hre ▸ hmul_3A)
      rw [hexp_M] at hmid
      linarith
    have hpos_M : (0 : ℤ) < (3 * (x_min : ℤ) + 1) ^ (A - 1) := by positivity
    have hdiv_z : ((2 : ℤ) ^ S - (3 : ℤ) ^ A) * (3 * (x_min : ℤ) + 1) ≤ (A : ℤ) * (2 : ℤ) ^ S := by
      nlinarith
    have hcast : (((2 ^ S - 3 ^ A) * (3 * x_min + 1) : ℕ) : ℤ) ≤ ((A * 2 ^ S : ℕ) : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub hratio.le]
      push_cast
      exact hdiv_z
    exact_mod_cast hcast

/-- **Tight `κ = 14` cycle-minimum ceiling (`∀ m ≥ 1`):**
`3 * x_min + 1 ≤ A * (15 * 10 ^ 55 * S ^ 14 + 1)` on every periodic Collatz cycle (`S ≥ 1`). -/
theorem cycle_min_tight_archimedean_clamp {S : ℕ} (w : ℕ → Bool) (x : ℕ → ℕ) (x_min : ℕ)
    (hx_per : ∀ k, x (k + S) = x k) (hmin : ∀ k, x_min ≤ x k) (hmin_pos : 1 ≤ x_min)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1))) (hratio : 3 ^ onesTotal S w < 2 ^ S) :
    3 * x_min + 1 ≤ onesTotal S w * (15 * 10 ^ 55 * S ^ 14 + 1) := by
  set A := onesTotal S w
  set D := 2 ^ S - 3 ^ A
  have hD : 1 ≤ D := by omega
  have hbern := cycle_min_gap_mul_le w x x_min hx_per hmin hmin_pos hstep hratio
  have hrhin := three_pow_le_gap_mul_tight A S hratio
  have h2S : 2 ^ S ≤ D * (15 * 10 ^ 55 * S ^ 14 + 1) := by
    calc 2 ^ S = D + 3 ^ A := (Nat.sub_add_cancel hratio.le).symm
      _ ≤ D + D * (15 * 10 ^ 55 * S ^ 14) := Nat.add_le_add_left hrhin D
      _ = D * (15 * 10 ^ 55 * S ^ 14 + 1) := by ring
  have hmul : D * (3 * x_min + 1) ≤ D * (A * (15 * 10 ^ 55 * S ^ 14 + 1)) := by
    calc D * (3 * x_min + 1) ≤ A * 2 ^ S := hbern
      _ ≤ A * (D * (15 * 10 ^ 55 * S ^ 14 + 1)) := Nat.mul_le_mul_left A h2S
      _ = D * (A * (15 * 10 ^ 55 * S ^ 14 + 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hD

/-! ## 2. `2`-Cluster integer carrier & exact `r`-step isolated LTE evolution -/

/-- Odd `2`-cluster integer `2 ^ (r + g0) * (2 ^ q - 1) + (2 ^ r - 1)` (`onesRuns = 2` for
`r, g0, q ≥ 1`). -/
def twoClusterVal (r g0 q : ℕ) : ℕ :=
  2 ^ (r + g0) * (2 ^ q - 1) + (2 ^ r - 1)

theorem twoClusterVal_odd {r g0 q : ℕ} (hr : 1 ≤ r) (_hg0 : 1 ≤ g0) :
    twoClusterVal r g0 q % 2 = 1 := by
  unfold twoClusterVal
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have hpow1 : 1 ≤ 2 ^ r' := Nat.one_le_two_pow
  have h2r_pos : 1 ≤ 2 ^ (r' + 1) := Nat.one_le_two_pow
  have hev : 2 ^ (r' + 1 + g0) % 2 = 0 := by
    rw [show r' + 1 + g0 = (r' + g0) + 1 by omega, pow_succ]; omega
  have h2r : (2 ^ (r' + 1) - 1) % 2 = 1 := by
    rw [show 2 ^ (r' + 1) = 2 * 2 ^ r' by rw [pow_succ]; ring]; omega
  rw [Nat.add_mod, Nat.mul_mod, hev, h2r]
  simp

theorem twoClusterVal_onesRuns {r g0 q : ℕ} (hr : 1 ≤ r) (hg0 : 1 ≤ g0) (hq : 1 ≤ q) :
    onesRuns (twoClusterVal r g0 q) = 2 := by
  unfold twoClusterVal
  have hev : (2 ^ g0 * (2 ^ q - 1)) % 2 = 0 := by
    obtain ⟨g', rfl⟩ : ∃ g', g0 = g' + 1 := ⟨g0 - 1, by omega⟩
    rw [show 2 ^ (g' + 1) * (2 ^ q - 1) = 2 * (2 ^ g' * (2 ^ q - 1)) by rw [pow_succ]; ring]
    exact Nat.mul_mod_right 2 _
  have h1 : onesRuns (2 ^ q - 1) = 1 := by
    have hp : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    have he : 2 ^ q - 1 = 2 ^ q * 0 + (2 ^ q - 1) := by omega
    rw [he, onesRuns_append_ones_even q 0 hq (by decide), onesRuns_zero]
  rw [Nat.pow_add, mul_assoc, onesRuns_append_ones_even r (2 ^ g0 * (2 ^ q - 1)) hr hev,
    onesRuns_two_pow_mul, h1]

theorem twoClusterVal_lower {r g0 q : ℕ} (hr : 1 ≤ r) (hg0 : 1 ≤ g0) (hq : 1 ≤ q) :
    2 ^ (r + g0 + q - 1) ≤ twoClusterVal r g0 q := by
  unfold twoClusterVal
  have hqpow : 2 ^ (q - 1) ≤ 2 ^ q - 1 := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    rw [pow_succ]; simp; have := @Nat.one_le_two_pow q'; omega
  have h1 : 2 ^ (r + g0 + q - 1) = 2 ^ (r + g0) * 2 ^ (q - 1) := by
    rw [← pow_add]; congr 1; omega
  have hmul : 2 ^ (r + g0) * 2 ^ (q - 1) ≤ 2 ^ (r + g0) * (2 ^ q - 1) :=
    Nat.mul_le_mul_left _ hqpow
  omega

private theorem syracuseStep_two_pow_mul_sub_one (j U : ℕ) (hU : U % 2 = 1) :
    syracuseStep (2 ^ (j + 2) * U - 1) = 2 ^ (j + 1) * (3 * U) - 1 := by
  have hpos : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
  have hU1 : 1 ≤ U := by omega
  have hmul1 : 1 ≤ 2 ^ (j + 1) * (3 * U) := Nat.mul_pos hpos (by omega)
  have hmul2 : 1 ≤ 2 ^ (j + 2) * U := Nat.mul_pos Nat.one_le_two_pow hU1
  have hpow : (2 : ℤ) ^ (j + 2) = 2 * (2 : ℤ) ^ (j + 1) := by
    exact_mod_cast (show 2 ^ (j + 2) = 2 * 2 ^ (j + 1) by rw [pow_succ]; ring)
  have hev : (2 ^ (j + 1) * (3 * U)) % 2 = 0 := by
    rw [show 2 ^ (j + 1) * (3 * U) = 2 * (2 ^ j * (3 * U)) by rw [pow_succ]; ring]
    exact Nat.mul_mod_right 2 _
  apply syracuseStep_eq_of_factor _ 1 (2 ^ (j + 1) * (3 * U) - 1)
  · zify [hmul1, hmul2]; rw [hpow]; ring
  · omega

private theorem iterSyracuse_two_pow_mul_sub_one :
    ∀ (k U : ℕ), U % 2 = 1 →
      iterSyracuse k (2 ^ (k + 1) * U - 1) = 2 * (3 ^ k * U) - 1 := by
  intro k
  induction k with
  | zero => intro U _; simp [iterSyracuse]
  | succ k ih =>
    intro U hU
    have hU3 : (3 * U) % 2 = 1 := by omega
    change iterSyracuse k (syracuseStep (2 ^ (k + 2) * U - 1)) = _
    rw [syracuseStep_two_pow_mul_sub_one k U hU]
    have hih := ih (3 * U) hU3
    rw [show 3 ^ (k + 1) * U = 3 ^ k * (3 * U) by ring]
    exact hih

/-- **Exact `r`-step isolated LTE formula on a `2`-cluster (`b < g0`):**
writing `U = 2 ^ g0 * (2 ^ q - 1) + 1`, if `2 ^ b ∣ 3 ^ r - 1` with odd quotient `(3 ^ r - 1) / 2 ^ b`
and `b < g0` (automatic whenever `4 * r < 2 ^ g0` by `two_pow_dvd_three_pow_sub_one_le`), then
`iterSyracuse r (twoClusterVal r g0 q) = 3 ^ r * 2 ^ (g0 - b) * (2 ^ q - 1) + (3 ^ r - 1) / 2 ^ b`. -/
theorem iterSyracuse_twoCluster_before_collision {r g0 q b : ℕ}
    (hr : 1 ≤ r) (hb : 1 ≤ b) (hbg : b < g0)
    (hdvd : 2 ^ b ∣ 3 ^ r - 1) (hq_odd : ((3 ^ r - 1) / 2 ^ b) % 2 = 1) :
    iterSyracuse r (twoClusterVal r g0 q) =
      3 ^ r * 2 ^ (g0 - b) * (2 ^ q - 1) + (3 ^ r - 1) / 2 ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  let U := 2 ^ g0 * (2 ^ q - 1) + 1
  have hg0_pos : 1 ≤ g0 := by omega
  have hU_odd : U % 2 = 1 := by
    obtain ⟨g', rfl⟩ : ∃ g', g0 = g' + 1 := ⟨g0 - 1, by omega⟩
    have hev : (2 ^ (g' + 1) * (2 ^ q - 1)) % 2 = 0 := by
      rw [show 2 ^ (g' + 1) * (2 ^ q - 1) = 2 * (2 ^ g' * (2 ^ q - 1)) by rw [pow_succ]; ring]
      exact Nat.mul_mod_right 2 _
    dsimp [U]; omega
  have hrew : twoClusterVal (k + 1) g0 q = 2 ^ (k + 1) * U - 1 := by
    unfold twoClusterVal
    have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    dsimp [U]
    rw [Nat.pow_add, mul_assoc, mul_add, mul_one]
    omega
  rw [hrew, iterSyracuse_add k 1 _, iterSyracuse_two_pow_mul_sub_one k U hU_odd]
  change syracuseStep (2 * (3 ^ k * U) - 1) = _
  have h3U_pos : 1 ≤ 3 ^ k * U := Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (by omega)
  have h3r_pos : 1 ≤ 3 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
  have hdiv_eq : 2 ^ b * ((3 ^ (k + 1) - 1) / 2 ^ b) = 3 ^ (k + 1) - 1 :=
    Nat.mul_div_cancel' hdvd
  have hsplit_g : 2 ^ g0 = 2 ^ b * 2 ^ (g0 - b) := by rw [← pow_add]; congr 1; omega
  have hfact : 3 * (2 * (3 ^ k * U) - 1) + 1 =
      2 ^ (b + 1) * (3 ^ (k + 1) * 2 ^ (g0 - b) * (2 ^ q - 1) + (3 ^ (k + 1) - 1) / 2 ^ b) := by
    have hmul3 : 3 * (2 * (3 ^ k * U) - 1) + 1 = 2 * (3 ^ (k + 1) * U - 1) := by
      have hu1 : 1 ≤ 3 ^ (k + 1) * U := Nat.mul_pos h3r_pos (by omega)
      have h2u : 1 ≤ 2 * (3 ^ k * U) := by omega
      have h3pow : (3 : ℤ) ^ (k + 1) = 3 * (3 : ℤ) ^ k := by
        exact_mod_cast (show 3 ^ (k + 1) = 3 * 3 ^ k by rw [pow_succ]; ring)
      zify [h2u, hu1]; rw [h3pow]; ring
    have h2b1 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; ring
    rw [hmul3]
    dsimp [U]
    rw [mul_add, mul_one, Nat.add_sub_assoc h3r_pos, hsplit_g, h2b1]
    calc 2 * (3 ^ (k + 1) * (2 ^ b * 2 ^ (g0 - b) * (2 ^ q - 1)) + (3 ^ (k + 1) - 1))
        = 2 * (2 ^ b * (3 ^ (k + 1) * 2 ^ (g0 - b) * (2 ^ q - 1)) +
            2 ^ b * ((3 ^ (k + 1) - 1) / 2 ^ b)) := by rw [hdiv_eq]; ring
      _ = 2 * 2 ^ b * (3 ^ (k + 1) * 2 ^ (g0 - b) * (2 ^ q - 1) + (3 ^ (k + 1) - 1) / 2 ^ b) := by
            ring
  have hco_odd : (3 ^ (k + 1) * 2 ^ (g0 - b) * (2 ^ q - 1) + (3 ^ (k + 1) - 1) / 2 ^ b) % 2 = 1 := by
    obtain ⟨d, hd⟩ : ∃ d, g0 - b = d + 1 := ⟨g0 - b - 1, by omega⟩
    have hev : (3 ^ (k + 1) * 2 ^ (g0 - b) * (2 ^ q - 1)) % 2 = 0 := by
      rw [hd, show 3 ^ (k + 1) * 2 ^ (d + 1) * (2 ^ q - 1) =
        2 * (3 ^ (k + 1) * 2 ^ d * (2 ^ q - 1)) by rw [pow_succ]; ring]
      exact Nat.mul_mod_right 2 _
    omega
  exact syracuseStep_eq_of_factor _ (b + 1)
    (3 ^ (k + 1) * 2 ^ (g0 - b) * (2 ^ q - 1) + (3 ^ (k + 1) - 1) / 2 ^ b) hfact hco_odd

/-! ## 3. Unconditional `∀ m` `2`-cluster minimum exclusions -/

/-- **All `g0 ≥ 1, q ≥ 1`:** every `r = 1` `2`-cluster drops strictly in `1` Syracuse step. -/
theorem twoCluster_r_one_strict_drop (g0 q : ℕ) (hg0 : 1 ≤ g0) (hq : 1 ≤ q) :
    syracuseStep (twoClusterVal 1 g0 q) < twoClusterVal 1 g0 q := by
  by_cases hg2 : 2 ≤ g0
  · obtain ⟨g', rfl⟩ : ∃ g', g0 = g' + 2 := ⟨g0 - 2, by omega⟩
    have hpow : 2 ^ (1 + (g' + 2)) = 4 * 2 ^ (g' + 1) := by
      rw [show 1 + (g' + 2) = (g' + 1) + 2 by omega, pow_add]; norm_num; ring
    have hpow2 : 2 ^ (g' + 1) = 2 * 2 ^ g' := by rw [pow_succ]; ring
    have hev : (3 * 2 ^ (g' + 1) * (2 ^ q - 1)) % 2 = 0 := by
      rw [show 3 * 2 ^ (g' + 1) * (2 ^ q - 1) = 2 * (3 * 2 ^ g' * (2 ^ q - 1)) by rw [hpow2]; ring]
      exact Nat.mul_mod_right 2 _
    have hstep : syracuseStep (twoClusterVal 1 (g' + 2) q) =
        3 * 2 ^ (g' + 1) * (2 ^ q - 1) + 1 := by
      apply syracuseStep_eq_of_factor _ 2 (3 * 2 ^ (g' + 1) * (2 ^ q - 1) + 1)
      · unfold twoClusterVal; rw [hpow]; ring
      · omega
    rw [hstep]
    unfold twoClusterVal
    have hq_pos : 1 ≤ 2 ^ q - 1 := by
      have : 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
      omega
    have hpow_pos : 1 ≤ 2 ^ (g' + 1) := Nat.one_le_two_pow
    rw [hpow, show 2 ^ 1 - 1 = 1 from rfl, show 4 * 2 ^ (g' + 1) * (2 ^ q - 1) =
      3 * 2 ^ (g' + 1) * (2 ^ q - 1) + 2 ^ (g' + 1) * (2 ^ q - 1) by ring]
    have hprod : 1 ≤ 2 ^ (g' + 1) * (2 ^ q - 1) := Nat.mul_pos hpow_pos hq_pos
    omega
  · have hg1 : g0 = 1 := by omega
    subst hg1
    rcases (by omega : q = 1 ∨ q = 2 ∨ 3 ≤ q) with rfl | rfl | hq3
    · have hs : syracuseStep (twoClusterVal 1 1 1) = 1 :=
        syracuseStep_eq_of_factor _ 4 1 (by decide) (by decide)
      rw [hs]; decide
    · have hs : syracuseStep (twoClusterVal 1 1 2) = 5 :=
        syracuseStep_eq_of_factor _ 3 5 (by decide) (by decide)
      rw [hs]; decide
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 3 := ⟨q - 3, by omega⟩
      have hp1 : 1 ≤ 2 ^ q' := Nat.one_le_two_pow
      have hpow_q3 : 2 ^ (q' + 3) = 8 * 2 ^ q' := by rw [pow_add]; norm_num; ring
      have hpow_q5 : 2 ^ (1 + 1) * (2 ^ (q' + 3) - 1) + (2 ^ 1 - 1) = 2 ^ (q' + 5) - 3 := by
        have h1 : 4 ≤ 2 ^ (q' + 3) := by rw [hpow_q3]; omega
        have h53 : 2 ^ (q' + 5) = 4 * 2 ^ (q' + 3) := by
          rw [show q' + 5 = (q' + 3) + 2 by omega, pow_add]; norm_num; ring
        rw [h53]; omega
      have hx : twoClusterVal 1 1 (q' + 3) = 2 ^ (q' + 5) - 3 := by
        unfold twoClusterVal; exact hpow_q5
      have hpow52 : 2 ^ (q' + 5) = 8 * 2 ^ (q' + 2) := by
        rw [show q' + 5 = (q' + 2) + 3 by omega, pow_add]; norm_num; ring
      have hpow2 : 2 ^ (q' + 2) = 4 * 2 ^ q' := by rw [pow_add]; norm_num; ring
      have h1 : 3 ≤ 2 ^ (q' + 5) := by rw [hpow52, hpow2]; omega
      have h2 : 1 ≤ 3 * 2 ^ (q' + 2) := by rw [hpow2]; omega
      have hstep : syracuseStep (twoClusterVal 1 1 (q' + 3)) = 3 * 2 ^ (q' + 2) - 1 := by
        rw [hx]
        apply syracuseStep_eq_of_factor _ 3 (3 * 2 ^ (q' + 2) - 1)
        · have h52z : (2 : ℤ) ^ (q' + 5) = 8 * (2 : ℤ) ^ (q' + 2) := by exact_mod_cast hpow52
          zify [h1, h2]; rw [h52z]; ring
        · have hev : (3 * 2 ^ (q' + 2)) % 2 = 0 := by
            rw [show 3 * 2 ^ (q' + 2) = 2 * (3 * 2 ^ (q' + 1)) by rw [pow_succ]; ring]
            exact Nat.mul_mod_right 2 _
          omega
      rw [hstep, hx, hpow52]
      have h4 : 4 ≤ 2 ^ (q' + 2) := by rw [hpow2]; omega
      omega

/-- **Track 2 (`r = 1`, `∀ m ≥ 1`):** no nontrivial periodic Syracuse cycle has minimum
`twoClusterVal 1 g0 q` (`∀ g0 ≥ 1, q ≥ 1, p ≥ 1`). -/
theorem no_syracuse_cycle_min_twoCluster_r_one (g0 q p : ℕ) (hg0 : 1 ≤ g0) (hq : 1 ≤ q)
    (_hp : 1 ≤ p) (_hcyc : iterSyracuse p (twoClusterVal 1 g0 q) = twoClusterVal 1 g0 q)
    (hmin : ∀ k, twoClusterVal 1 g0 q ≤ iterSyracuse k (twoClusterVal 1 g0 q)) : False := by
  have hdrop := twoCluster_r_one_strict_drop g0 q hg0 hq
  have h1 := hmin 1
  change twoClusterVal 1 g0 q ≤ syracuseStep (twoClusterVal 1 g0 q) at h1
  omega

/-- **General LTE-contracting `2`-cluster drop (`∀ m ≥ 1`):**
whenever `3 ^ r < 2 ^ (r + b)` and `2 ^ b ∣ 3 ^ r - 1` (`1 ≤ b < g0`), `iterSyracuse r x_min < x_min`,
excluding `twoClusterVal r g0 q` as a cycle minimum for all `q ≥ 1, p ≥ 1`. -/
theorem twoCluster_lte_contracting_drop {r g0 q b : ℕ}
    (hr : 1 ≤ r) (hb : 1 ≤ b) (hbg : b < g0)
    (hdvd : 2 ^ b ∣ 3 ^ r - 1) (hq_odd : ((3 ^ r - 1) / 2 ^ b) % 2 = 1)
    (hlt : 3 ^ r < 2 ^ (r + b)) (hq : 1 ≤ q) :
    iterSyracuse r (twoClusterVal r g0 q) < twoClusterVal r g0 q := by
  rw [iterSyracuse_twoCluster_before_collision hr hb hbg hdvd hq_odd]
  unfold twoClusterVal
  have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have h3r_pos : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
  have hq1 : 1 ≤ 2 ^ q - 1 := by
    have : 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
    omega
  have hsplit_main : 2 ^ (r + g0) = 2 ^ (r + b) * 2 ^ (g0 - b) := by
    rw [← pow_add]; congr 1; omega
  have hdiv_le : (3 ^ r - 1) / 2 ^ b ≤ 2 ^ r - 1 := by
    have hmul_lt : 3 ^ r - 1 < 2 ^ (r + b) := by omega
    have hpow_mul : 2 ^ (r + b) = 2 ^ b * 2 ^ r := by rw [add_comm, pow_add]
    have hmul_div : 2 ^ b * ((3 ^ r - 1) / 2 ^ b) = 3 ^ r - 1 := Nat.mul_div_cancel' hdvd
    rw [hpow_mul] at hmul_lt
    have hq_lt : (3 ^ r - 1) / 2 ^ b < 2 ^ r := by nlinarith
    omega
  have hgb_pos : 1 ≤ 2 ^ (g0 - b) := Nat.one_le_two_pow
  have hmain_lt : 3 ^ r * 2 ^ (g0 - b) * (2 ^ q - 1) < 2 ^ (r + g0) * (2 ^ q - 1) := by
    rw [hsplit_main]
    have hmul1 : 3 ^ r * (2 ^ (g0 - b) * (2 ^ q - 1)) <
        2 ^ (r + b) * (2 ^ (g0 - b) * (2 ^ q - 1)) :=
      Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos hgb_pos hq1)
    linarith
  omega

private theorem oddPart_le_self (m : ℕ) : oddPart m ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [oddPart]
    split
    · exact le_trans (ih (m / 2) (by omega)) (by omega)
    · exact le_refl m

private theorem oddPart_two_pow_mul_le (v m : ℕ) :
    oddPart (2 ^ v * m) ≤ m := by
  rw [oddPart_two_pow_mul_any_62]
  exact oddPart_le_self m

/-- **Complete LTE-contracting exclusions (`r = 2, g0 ≥ 2`; `r = 4, g0 ≥ 3`; `r = 8, g0 ≥ 5`):**
none can be the minimum of any periodic Syracuse cycle (`∀ m ≥ 1`, `∀ q ≥ 1, p ≥ 1`). -/
theorem no_syracuse_cycle_min_twoCluster_r2 (g0 q p : ℕ) (hg0 : 2 ≤ g0) (hq : 1 ≤ q)
    (_hp : 1 ≤ p) (_hcyc : iterSyracuse p (twoClusterVal 2 g0 q) = twoClusterVal 2 g0 q)
    (hmin : ∀ k, twoClusterVal 2 g0 q ≤ iterSyracuse k (twoClusterVal 2 g0 q)) : False := by
  by_cases hg4 : 4 ≤ g0
  · have hdrop := twoCluster_lte_contracting_drop (r := 2) (g0 := g0) (q := q) (b := 3)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) hq
    have h2 := hmin 2
    omega
  · rcases (by omega : g0 = 2 ∨ g0 = 3) with rfl | rfl
    · have h1 : iterSyracuse 2 (twoClusterVal 2 2 q) = 9 * (2 ^ q - 1) + 2 := by
        rw [iterSyracuse_add 1 1 _]
        unfold twoClusterVal
        have hstep1 : syracuseStep (2 ^ (2 + 2) * (2 ^ q - 1) + (2 ^ 2 - 1)) =
            3 * 2 ^ 3 * (2 ^ q - 1) + 5 := by
          apply syracuseStep_eq_of_factor _ 1 (3 * 2 ^ 3 * (2 ^ q - 1) + 5)
          · ring
          · omega
        have hstep2 : syracuseStep (3 * 2 ^ 3 * (2 ^ q - 1) + 5) = 9 * (2 ^ q - 1) + 2 := by
          apply syracuseStep_eq_of_factor _ 3 (9 * (2 ^ q - 1) + 2)
          · ring
          · have hq1 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
            have hq2 : 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
            have hq_even : 2 ^ q % 2 = 0 := by
              obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
              rw [pow_succ]; omega
            omega
        change syracuseStep (syracuseStep _) = _
        rw [hstep1, hstep2]
      have h2 := hmin 2
      rw [h1] at h2
      unfold twoClusterVal at h2
      have hq_pos : 1 ≤ 2 ^ q - 1 := by
        have : 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
        omega
      norm_num at h2
      omega
    · have h1 : iterSyracuse 2 (twoClusterVal 2 3 q) ≤ 9 * (2 ^ q - 1) + 1 := by
        rw [iterSyracuse_add 1 1 _]
        unfold twoClusterVal
        have hstep1 : syracuseStep (2 ^ (2 + 3) * (2 ^ q - 1) + (2 ^ 2 - 1)) =
            3 * 2 ^ 4 * (2 ^ q - 1) + 5 := by
          apply syracuseStep_eq_of_factor _ 1 (3 * 2 ^ 4 * (2 ^ q - 1) + 5)
          · ring
          · omega
        change syracuseStep (syracuseStep _) ≤ _
        rw [hstep1]
        unfold syracuseStep
        rw [show 3 * (3 * 2 ^ 4 * (2 ^ q - 1) + 5) + 1 = 2 ^ 4 * (9 * (2 ^ q - 1) + 1) by ring]
        exact oddPart_two_pow_mul_le 4 (9 * (2 ^ q - 1) + 1)
      have h2 := hmin 2
      have hle : twoClusterVal 2 3 q ≤ 9 * (2 ^ q - 1) + 1 := le_trans h2 h1
      unfold twoClusterVal at hle
      have hq_pos : 1 ≤ 2 ^ q - 1 := by
        have : 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
        omega
      norm_num at hle
      omega

private theorem iterSyracuse_succ_of_two_pow_mul {r g0 q b M : ℕ}
    (hr : 1 ≤ r) (hg0 : 1 ≤ g0) (_hq : 1 ≤ q)
    (hfact : 3 * (2 * (3 ^ (r - 1) * (2 ^ g0 * (2 ^ q - 1) + 1)) - 1) + 1 = 2 ^ b * M) :
    iterSyracuse r (twoClusterVal r g0 q) ≤ M := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  let U := 2 ^ g0 * (2 ^ q - 1) + 1
  have hU_odd : U % 2 = 1 := by
    obtain ⟨g', rfl⟩ : ∃ g', g0 = g' + 1 := ⟨g0 - 1, by omega⟩
    have hev : (2 ^ (g' + 1) * (2 ^ q - 1)) % 2 = 0 := by
      rw [show 2 ^ (g' + 1) * (2 ^ q - 1) = 2 * (2 ^ g' * (2 ^ q - 1)) by rw [pow_succ]; ring]
      exact Nat.mul_mod_right 2 _
    dsimp [U]; omega
  have hrew : twoClusterVal (k + 1) g0 q = 2 ^ (k + 1) * U - 1 := by
    unfold twoClusterVal
    have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    dsimp [U]
    rw [Nat.pow_add, mul_assoc, mul_add, mul_one]
    omega
  rw [hrew, iterSyracuse_add k 1 _, iterSyracuse_two_pow_mul_sub_one k U hU_odd]
  change syracuseStep (2 * (3 ^ k * U) - 1) ≤ M
  unfold syracuseStep
  simp only [Nat.add_sub_cancel] at hfact
  rw [hfact]
  exact oddPart_two_pow_mul_le b M

theorem no_syracuse_cycle_min_twoCluster_r4 (g0 q p : ℕ) (hg0 : 3 ≤ g0) (hq : 1 ≤ q)
    (_hp : 1 ≤ p) (_hcyc : iterSyracuse p (twoClusterVal 4 g0 q) = twoClusterVal 4 g0 q)
    (hmin : ∀ k, twoClusterVal 4 g0 q ≤ iterSyracuse k (twoClusterVal 4 g0 q)) : False := by
  have hq_pow : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hq_pos : 1 ≤ 2 ^ q - 1 := by
    have : 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
    omega
  by_cases hg5 : 5 ≤ g0
  · have hdrop := twoCluster_lte_contracting_drop (r := 4) (g0 := g0) (q := q) (b := 4)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) hq
    have h4 := hmin 4
    omega
  · rcases (by omega : g0 = 3 ∨ g0 = 4) with rfl | rfl
    · have hle := iterSyracuse_succ_of_two_pow_mul (r := 4) (g0 := 3) (q := q)
        (b := 4) (M := 81 * (2 ^ q - 1) + 10) (by decide) (by decide) hq
        (by
          have h1 : 1 ≤ 2 * (3 ^ 3 * (2 ^ 3 * (2 ^ q - 1) + 1)) :=
            Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (by omega))
          zify [h1, hq_pow]; ring)
      have h4 := hmin 4
      have hlt : 81 * (2 ^ q - 1) + 10 < twoClusterVal 4 3 q := by
        unfold twoClusterVal; norm_num; omega
      omega
    · have hle := iterSyracuse_succ_of_two_pow_mul (r := 4) (g0 := 4) (q := q)
        (b := 5) (M := 81 * (2 ^ q - 1) + 5) (by decide) (by decide) hq
        (by
          have h1 : 1 ≤ 2 * (3 ^ 3 * (2 ^ 4 * (2 ^ q - 1) + 1)) :=
            Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (by omega))
          zify [h1, hq_pow]; ring)
      have h4 := hmin 4
      have hlt : 81 * (2 ^ q - 1) + 5 < twoClusterVal 4 4 q := by
        unfold twoClusterVal; norm_num; omega
      omega

theorem no_syracuse_cycle_min_twoCluster_r8 (g0 q p : ℕ) (hg0 : 5 ≤ g0) (hq : 1 ≤ q)
    (_hp : 1 ≤ p) (_hcyc : iterSyracuse p (twoClusterVal 8 g0 q) = twoClusterVal 8 g0 q)
    (hmin : ∀ k, twoClusterVal 8 g0 q ≤ iterSyracuse k (twoClusterVal 8 g0 q)) : False := by
  have hq_pow : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hq_pos : 1 ≤ 2 ^ q - 1 := by
    have : 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
    omega
  by_cases hg6 : 6 ≤ g0
  · have hdrop := twoCluster_lte_contracting_drop (r := 8) (g0 := g0) (q := q) (b := 5)
      (by decide) (by decide) (by omega) (by decide) (by decide) (by decide) hq
    have h8 := hmin 8
    omega
  · have hg5 : g0 = 5 := by omega
    subst hg5
    have hle := iterSyracuse_succ_of_two_pow_mul (r := 8) (g0 := 5) (q := q)
      (b := 6) (M := 6561 * (2 ^ q - 1) + 205) (by decide) (by decide) hq
      (by
        have h1 : 1 ≤ 2 * (3 ^ 7 * (2 ^ 5 * (2 ^ q - 1) + 1)) :=
          Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (by omega))
        zify [h1, hq_pow]; ring)
    have h8 := hmin 8
    have hlt : 6561 * (2 ^ q - 1) + 205 < twoClusterVal 8 5 q := by
      unfold twoClusterVal; norm_num; omega
    omega

/-- **Logarithmic `2`-cluster exponent clamp (`∀ m ≥ 1`):**
on any `S`-periodic positive Collatz cycle whose minimum equals `twoClusterVal r g0 q`,
`3 * 2 ^ (r + g0 + q - 1) + 1 ≤ A * (15 * 10 ^ 55 * S ^ 14 + 1)`. -/
theorem twoCluster_cycle_min_log_clamp {S r g0 q : ℕ} (w : ℕ → Bool) (x : ℕ → ℕ)
    (hr : 1 ≤ r) (hg0 : 1 ≤ g0) (hq : 1 ≤ q)
    (hx_per : ∀ k, x (k + S) = x k)
    (hmin : ∀ k, twoClusterVal r g0 q ≤ x k)
    (hstep : ∀ k, IsCollatzStep (w k) (x k) (x (k + 1)))
    (hratio : 3 ^ onesTotal S w < 2 ^ S) :
    3 * 2 ^ (r + g0 + q - 1) + 1 ≤ onesTotal S w * (15 * 10 ^ 55 * S ^ 14 + 1) := by
  have hpos : 1 ≤ twoClusterVal r g0 q := by
    have := twoClusterVal_lower hr hg0 hq
    have := @Nat.one_le_two_pow (r + g0 + q - 1)
    omega
  have hcl := cycle_min_tight_archimedean_clamp w x (twoClusterVal r g0 q) hx_per hmin hpos hstep hratio
  have hlo := twoClusterVal_lower hr hg0 hq
  omega

/-! ## 4. Machine-checked 5-case foils and `> 2^27` non-vacuity witness -/

private theorem genSyrStepD_eq_fastOdd {q dAbs : ℕ} {minus : Bool} {x : ℕ}
    (hlt : genNumD q dAbs minus x < 16384) :
    genSyrStepD q dAbs minus x = BoundedOnesRunsThree.fastOddPart 14 (genNumD q dAbs minus x) :=
  (BoundedOnesRunsThree.fastOddPart_eq 14 (genNumD q dAbs minus x) hlt).symm

/-- **Foils 1 & 3 & 5 break on `2`-cluster minima:**
* `3n - 1` (`5 = twoClusterVal 1 1 1`),
* `5n + 1` (`13 = twoClusterVal 1 1 2`, `17 = twoClusterVal 1 3 1`),
* `3n + 13` (`131 = twoClusterVal 2 5 1`, period `15`, minimum `131`). -/
theorem twoCluster_min_foils :
    (twoClusterVal 1 1 1 = 5 ∧ iterGenSyrD 3 1 true 2 5 = 5 ∧
      ∀ k, 5 ≤ iterGenSyrD 3 1 true k 5) ∧
    (twoClusterVal 1 1 2 = 13 ∧ iterGenSyrD 5 1 false 3 13 = 13 ∧
      ∀ k, 13 ≤ iterGenSyrD 5 1 false k 13) ∧
    (twoClusterVal 2 5 1 = 131 ∧ iterGenSyrD 3 13 false 15 131 = 131 ∧
      ∀ k, 131 ≤ iterGenSyrD 3 13 false k 131) := by
  have h5 : iterGenSyrD 3 1 true 2 5 = 5 ∧ ∀ k, 5 ≤ iterGenSyrD 3 1 true k 5 := by
    have hs1 : genSyrStepD 3 1 true 5 = 7 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have hs2 : genSyrStepD 3 1 true 7 = 5 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have hc : iterGenSyrD 3 1 true 2 5 = 5 := by
      change genSyrStepD 3 1 true (genSyrStepD 3 1 true 5) = 5; rw [hs1, hs2]
    refine ⟨hc, fun k => ?_⟩
    have hm : iterGenSyrD 3 1 true k 5 = iterGenSyrD 3 1 true (k % 2) 5 := by
      conv_lhs => rw [← Nat.div_add_mod k 2]
      rw [iterGenSyrD_add]
      have hp : ∀ t, iterGenSyrD 3 1 true (2 * t) 5 = 5 := by
        intro t; induction t with
        | zero => rfl
        | succ t ih => rw [Nat.mul_succ, iterGenSyrD_add, ih, hc]
      rw [hp]
    rw [hm]
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [h]; decide
    · rw [h]; change 5 ≤ genSyrStepD 3 1 true 5; rw [hs1]; decide
  have h13 : iterGenSyrD 5 1 false 3 13 = 13 ∧ ∀ k, 13 ≤ iterGenSyrD 5 1 false k 13 := by
    have hs1 : genSyrStepD 5 1 false 13 = 33 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have hs2 : genSyrStepD 5 1 false 33 = 83 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have hs3 : genSyrStepD 5 1 false 83 = 13 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have hc : iterGenSyrD 5 1 false 3 13 = 13 := by
      change genSyrStepD 5 1 false (genSyrStepD 5 1 false (genSyrStepD 5 1 false 13)) = 13
      rw [hs1, hs2, hs3]
    refine ⟨hc, fun k => ?_⟩
    have hm : iterGenSyrD 5 1 false k 13 = iterGenSyrD 5 1 false (k % 3) 13 := by
      conv_lhs => rw [← Nat.div_add_mod k 3]
      rw [iterGenSyrD_add]
      have hp : ∀ t, iterGenSyrD 5 1 false (3 * t) 13 = 13 := by
        intro t; induction t with
        | zero => rfl
        | succ t ih => rw [Nat.mul_succ, iterGenSyrD_add, ih, hc]
      rw [hp]
    rw [hm]
    have hlt : k % 3 < 3 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with h | h | h
    · rw [h]; decide
    · rw [h]; change 13 ≤ genSyrStepD 5 1 false 13; rw [hs1]; decide
    · rw [h]; change 13 ≤ genSyrStepD 5 1 false (genSyrStepD 5 1 false 13); rw [hs1, hs2]; decide
  have h131 : iterGenSyrD 3 13 false 15 131 = 131 ∧ ∀ k, 131 ≤ iterGenSyrD 3 13 false k 131 := by
    have s1 : genSyrStepD 3 13 false 131 = 203 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s2 : genSyrStepD 3 13 false 203 = 311 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s3 : genSyrStepD 3 13 false 311 = 473 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s4 : genSyrStepD 3 13 false 473 = 179 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s5 : genSyrStepD 3 13 false 179 = 275 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s6 : genSyrStepD 3 13 false 275 = 419 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s7 : genSyrStepD 3 13 false 419 = 635 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s8 : genSyrStepD 3 13 false 635 = 959 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s9 : genSyrStepD 3 13 false 959 = 1445 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s10 : genSyrStepD 3 13 false 1445 = 1087 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s11 : genSyrStepD 3 13 false 1087 = 1637 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s12 : genSyrStepD 3 13 false 1637 = 1231 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s13 : genSyrStepD 3 13 false 1231 = 1853 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s14 : genSyrStepD 3 13 false 1853 = 1393 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have s15 : genSyrStepD 3 13 false 1393 = 131 := by rw [genSyrStepD_eq_fastOdd (by decide)]; decide
    have hc : iterGenSyrD 3 13 false 15 131 = 131 := by
      show genSyrStepD 3 13 false (iterGenSyrD 3 13 false 14 131) = 131
      change genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        131)))))))))))))) = 131
      rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15]
    refine ⟨hc, fun k => ?_⟩
    have hm : iterGenSyrD 3 13 false k 131 = iterGenSyrD 3 13 false (k % 15) 131 := by
      conv_lhs => rw [← Nat.div_add_mod k 15]
      rw [iterGenSyrD_add]
      have hp : ∀ t, iterGenSyrD 3 13 false (15 * t) 131 = 131 := by
        intro t; induction t with
        | zero => rfl
        | succ t ih => rw [Nat.mul_succ, iterGenSyrD_add, ih, hc]
      rw [hp]
    rw [hm]
    have hlt : k % 15 < 15 := Nat.mod_lt k (by decide)
    rcases (by omega : k % 15 = 0 ∨ k % 15 = 1 ∨ k % 15 = 2 ∨ k % 15 = 3 ∨ k % 15 = 4 ∨
      k % 15 = 5 ∨ k % 15 = 6 ∨ k % 15 = 7 ∨ k % 15 = 8 ∨ k % 15 = 9 ∨ k % 15 = 10 ∨
      k % 15 = 11 ∨ k % 15 = 12 ∨ k % 15 = 13 ∨ k % 15 = 14) with
      h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [h]; decide
    · rw [h]; change 131 ≤ genSyrStepD 3 13 false 131; rw [s1]; decide
    · rw [h]; change 131 ≤ genSyrStepD 3 13 false (genSyrStepD 3 13 false 131); rw [s1, s2]; decide
    · rw [h]; change 131 ≤ iterGenSyrD 3 13 false 3 131
      change 131 ≤ genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false 131))
      rw [s1, s2, s3]; decide
    · rw [h]; change 131 ≤ genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false 131)))
      rw [s1, s2, s3, s4]; decide
    · rw [h]; change 131 ≤ genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false 131))))
      rw [s1, s2, s3, s4, s5]; decide
    · rw [h]; change 131 ≤ genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false 131)))))
      rw [s1, s2, s3, s4, s5, s6]; decide
    · rw [h]; change 131 ≤ genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false 131))))))
      rw [s1, s2, s3, s4, s5, s6, s7]; decide
    · rw [h]; change 131 ≤ genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false 131)))))))
      rw [s1, s2, s3, s4, s5, s6, s7, s8]; decide
    · rw [h]; change 131 ≤ genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false 131))))))))
      rw [s1, s2, s3, s4, s5, s6, s7, s8, s9]; decide
    · rw [h]; change 131 ≤ genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false 131)))))))))
      rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10]; decide
    · rw [h]; change 131 ≤ genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false 131))))))))))
      rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11]; decide
    · rw [h]; change 131 ≤ genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false 131)))))))))))
      rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12]; decide
    · rw [h]; change 131 ≤ genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false 131))))))))))))
      rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13]; decide
    · rw [h]; change 131 ≤ genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false (genSyrStepD 3 13 false
        (genSyrStepD 3 13 false (genSyrStepD 3 13 false 131)))))))))))))
      rw [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14]; decide
  exact ⟨⟨by decide, h5⟩, ⟨by decide, h13⟩, ⟨by decide, h131⟩⟩

/-- Non-vacuity above `2^27`: `twoClusterVal 8 6 20 = 17,179,853,055 > 2^27` has `onesRuns = 2`
and drops strictly below itself after `8` Syracuse steps. -/
theorem nonvacuous_twoCluster_above_two_pow_27 :
    let x := twoClusterVal 8 6 20
    2 ^ 27 < x ∧ x % 2 = 1 ∧ onesRuns x = 2 ∧ iterSyracuse 8 x < x := by
  intro x
  refine ⟨by unfold x twoClusterVal; norm_num, twoClusterVal_odd (by decide) (by decide),
    twoClusterVal_onesRuns (by decide) (by decide) (by decide), ?_⟩
  exact twoCluster_lte_contracting_drop (r := 8) (g0 := 6) (q := 20) (b := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

end CollatzAnalytic.CycleMinClusterExclusion

#print axioms CollatzAnalytic.CycleMinClusterExclusion.cycle_min_gap_mul_le
#print axioms CollatzAnalytic.CycleMinClusterExclusion.cycle_min_tight_archimedean_clamp
#print axioms CollatzAnalytic.CycleMinClusterExclusion.twoCluster_r_one_strict_drop
#print axioms CollatzAnalytic.CycleMinClusterExclusion.no_syracuse_cycle_min_twoCluster_r_one
#print axioms CollatzAnalytic.CycleMinClusterExclusion.twoCluster_lte_contracting_drop
#print axioms CollatzAnalytic.CycleMinClusterExclusion.no_syracuse_cycle_min_twoCluster_r2
#print axioms CollatzAnalytic.CycleMinClusterExclusion.no_syracuse_cycle_min_twoCluster_r4
#print axioms CollatzAnalytic.CycleMinClusterExclusion.no_syracuse_cycle_min_twoCluster_r8
#print axioms CollatzAnalytic.CycleMinClusterExclusion.twoCluster_cycle_min_log_clamp
#print axioms CollatzAnalytic.CycleMinClusterExclusion.twoCluster_min_foils
#print axioms CollatzAnalytic.CycleMinClusterExclusion.nonvacuous_twoCluster_above_two_pow_27