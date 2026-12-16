/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ZeroPremiseSubUnitOrbitSummabilityAndBallotHorizonCore
import CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore

/-!
# Exponential Ballot-Cone Horizon & Suffix-Minimum Repulsion (`Track 86A`, `#541`)

Upgrades Campaign 85's `#540` logarithmic ballot-cone horizon (`O(log u(N))`) to unconditional
power-of-`u(N)` (exponential in bit-length `B`) horizons with quantitative suffix-minimum
repulsion, unconditionally (`0` extra hypotheses) and under OpenAI Family `382`:

1. **`syrValleyHarmonicTail_sub_le_div_of_suffix_min`:**
   Zero-premise finite-slice valley-tail drop `V_N - V_{N + K} ≤ K / u(N)` at suffix minima.
2. **`elementary_full_block_ballot_horizon`:**
   Zero-Diophantine horizon `2 * K * 3^K < u(N) → 2^(ΔS_K(N)) < 3^K`.
3. **`unconditional_wu_exponential_ballot_horizon_and_repulsion`:**
   Unconditional Wu `κ = 9` polynomial-in-`u(N)` horizon `C_wu * K^10 < u(N)` forcing
   `2^(ΔS_K(N)) < 3^K` and repulsion `u(N) / (C_rep * K^9) < u(N + K) - u(N)`.
4. **`openai_382_quadratic_root_ballot_horizon_and_repulsion`:**
   Sharp OpenAI Family `382` square-root horizon `C_ε * K^(2 + ε) < u(N)` forcing
   `2^(ΔS_K(N)) < 3^K` and repulsion `u(N) / (C_rep_ε * K^(1 + ε)) < u(N + K) - u(N)`.
5. **`unconditional_exponential_ballot_horizon_and_suffix_minimum_repulsion` (`#541`):**
   Principal declaration bundling (2), (3), and (4).
-/

namespace CollatzAnalytic.ExponentialBallotHorizonAndSuffixRepulsionCore

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
open CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore
open CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore
open CollatzAnalytic.ZeroPremiseSubUnitOrbitSummabilityAndBallotHorizonCore
open CollatzAnalytic.TwoLogWuPadeKappa9

/-! ## 1. Suffix-Minimum Finite-Slice Harmonic Drop & Exponent Bounds (`0` Premises) -/

/-- Exact slice valley-tail cap `V_N - V_{N + K} ≤ K / u(N)` at every suffix minimum (`0` premises). -/
theorem syrValleyHarmonicTail_sub_le_div_of_suffix_min
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N K : ℕ)
    (hmin : ∀ M : ℕ, N < M → u N ≤ u M) :
    syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K) ≤ (K : ℝ) / (u N : ℝ) := by
  obtain ⟨_, _, C, hC_pos, hser, _⟩ :=
    zero_premise_sub_unit_orbit_power_summability_and_supercritical_tier3c_suite.2 hu
  have hsp := syrValleyHarmonicTail_split_range hu hC_pos hser N K
  have hdiff : syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K) =
      ∑ j ∈ Finset.range K,
        if 2 ≤ syrExp u hu (N + j) then (1 : ℝ) / (u (N + j + 1) : ℝ) else 0 := by linarith
  rw [hdiff]
  have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
  calc ∑ j ∈ Finset.range K,
        (if 2 ≤ syrExp u hu (N + j) then (1 : ℝ) / (u (N + j + 1) : ℝ) else 0)
      ≤ ∑ _j ∈ Finset.range K, (1 : ℝ) / (u N : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · have hle : (u N : ℝ) ≤ (u (N + j + 1) : ℝ) := by exact_mod_cast hmin (N + j + 1) (by omega)
          exact one_div_le_one_div_of_le huN_pos hle
        · positivity
    _ = (K : ℝ) / (u N : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Every Syracuse slice has `K ≤ syrDeltaS hu N K` (each step divides by at least `2`). -/
theorem syrDeltaS_ge_steps {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N K : ℕ) :
    K ≤ syrDeltaS hu N K := by
  unfold syrDeltaS
  calc K = ∑ _j ∈ Finset.range K, 1 := by simp
    _ ≤ ∑ j ∈ Finset.range K, syrExp u hu (N + j) :=
      Finset.sum_le_sum fun j _ => (hu.2.2 (N + j)).choose_spec.1

/-- Strict tail records (`u N + 2 ≤ u M`) satisfy `syrDeltaS hu N K < 3 * K` unconditionally. -/
theorem strict_tail_record_deltaS_lt_three_mul
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {N K : ℕ} (hK : 1 ≤ K)
    (hrec : ∀ M : ℕ, N < M → u N + 2 ≤ u M) :
    syrDeltaS hu N K < 3 * K := by
  obtain ⟨_, _, C, hC_pos, hser, _⟩ :=
    zero_premise_sub_unit_orbit_power_summability_and_supercritical_tier3c_suite.2 hu
  have htel := supercritical_finite_slice_valley_tail_telescoping hu hC_pos hser N K
  have hdrop := syrValleyHarmonicTail_sub_le_div_of_suffix_min hu N K
    fun M hM => le_trans (by omega : u N ≤ u N + 2) (hrec M hM)
  have huN3 : 3 ≤ u N := nonperiodic_syracuse_ge_three hu N
  have huN_le : u N + 1 ≤ u (N + K) + 1 := by
    have := hrec (N + K) (by omega); omega
  have hrat : (1 : ℝ) ≤ ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast huN_le)
  have hlog_nn : 0 ≤ Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) := Real.log_nonneg hrat
  have hdrop3 : (K : ℝ) / (u N : ℝ) ≤ (K : ℝ) / 3 :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) (by exact_mod_cast huN3)
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h; exact h
  have hl3 : Real.log 3 < 2 * Real.log 2 := log_three_lt_two_log_two
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKlog3 : (K : ℝ) * Real.log 3 < 2 * (K : ℝ) * Real.log 2 := by nlinarith
  have hK3_lt : (K : ℝ) / 3 < (K : ℝ) * Real.log 2 := by nlinarith
  have htel' : (syrDeltaS hu N K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
      Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ≤
      syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K) := htel
  have hlin : (syrDeltaS hu N K : ℝ) * Real.log 2 < ((3 * K : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    linarith [htel', hdrop, hdrop3, hlog_nn, hKlog3, hK3_lt]
  exact_mod_cast (lt_of_mul_lt_mul_right hlin (by linarith : 0 ≤ Real.log 2))

private lemma exp_le_one_add_two_mul_of_le_half {x : ℝ} (hx0 : 0 ≤ x) (hxh : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + 2 * x := by
  by_cases hz : x = 0
  · simp [hz]
  · have h1 : 1 - x < Real.exp (-x) := by linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hz)]
    have hpos : 0 < 1 - x := by linarith
    have hm := mul_le_mul_of_nonneg_left h1.le (Real.exp_pos x).le
    rw [mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    have hdiff : Real.exp x ≤ (1 - x)⁻¹ := by
      have hm2 := mul_le_mul_of_nonneg_right hm (inv_pos.mpr hpos).le
      rwa [mul_right_comm, mul_inv_cancel₀ hpos.ne', one_mul, one_mul] at hm2
    exact hdiff.trans (by rw [inv_eq_one_div, div_le_iff₀ hpos]; nlinarith)

private lemma two_pow_deltaS_sub_odd_ne_zero {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {N K : ℕ} (hK : 1 ≤ K) : 2 ^ syrDeltaS hu N K ≠ 3 ^ K := by
  have hΔ := syrDeltaS_ge_steps hu N K
  have hev : (2 ^ syrDeltaS hu N K) % 2 = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 (by omega))
  have hodd : (3 ^ K) % 2 = 1 := three_pow_mod_two K
  omega

/-- Elementary `3^K * (u N + 1) ≤ 2^(ΔS_K) * (u(N+K) + 1)` across `K` Syracuse steps. -/
theorem syr_three_pow_mul_le_two_pow_deltaS_mul {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (N K : ℕ) :
    3 ^ K * (u N + 1) ≤ 2 ^ syrDeltaS hu N K * (u (N + K) + 1) := by
  induction K with
  | zero => simp [syrDeltaS]
  | succ K ih =>
      obtain ⟨ha1, haeq⟩ := (hu.2.2 (N + K)).choose_spec
      have haeq' : 2 ^ syrExp u hu (N + K) * u (N + K + 1) = 3 * u (N + K) + 1 := haeq
      have h2a : 2 ≤ 2 ^ syrExp u hu (N + K) :=
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ syrExp u hu (N + K) := Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha1
      have hstep : 3 * (u (N + K) + 1) ≤ 2 ^ syrExp u hu (N + K) * (u (N + K + 1) + 1) := by
        linarith only [haeq', h2a]
      have hΔS : syrDeltaS hu N (K + 1) = syrDeltaS hu N K + syrExp u hu (N + K) := by
        unfold syrDeltaS; rw [Finset.sum_range_succ]
      rw [hΔS, pow_add, pow_succ, show N + (K + 1) = N + K + 1 by omega]
      calc 3 ^ K * 3 * (u N + 1) = 3 * (3 ^ K * (u N + 1)) := by ring
        _ ≤ 3 * (2 ^ syrDeltaS hu N K * (u (N + K) + 1)) := Nat.mul_le_mul_left 3 ih
        _ = 2 ^ syrDeltaS hu N K * (3 * (u (N + K) + 1)) := by ring
        _ ≤ 2 ^ syrDeltaS hu N K * (2 ^ syrExp u hu (N + K) * (u (N + K + 1) + 1)) :=
            Nat.mul_le_mul_left _ hstep
        _ = 2 ^ (syrDeltaS hu N K + syrExp u hu (N + K)) * (u (N + K + 1) + 1) := by
            rw [pow_add, mul_assoc]

/-! ## 2. Elementary, Unconditional Wu `κ = 9`, & OpenAI `382` Exponential Ballot Horizons -/

/-- **Zero-Diophantine Full-Block Ballot Horizon:**
Every strict tail record `N` obeys `2^(ΔS_K(N)) < 3^K` whenever `2 * K * 3^K < u(N)`. -/
theorem elementary_full_block_ballot_horizon
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {N K : ℕ} (hK : 1 ≤ K)
    (hrec : ∀ M : ℕ, N < M → u N + 2 ≤ u M)
    (hbig : 2 * (K : ℝ) * (3 : ℝ) ^ K < (u N : ℝ)) :
    2 ^ syrDeltaS hu N K < 3 ^ K := by
  obtain ⟨_, _, C, hC_pos, hser, _⟩ :=
    zero_premise_sub_unit_orbit_power_summability_and_supercritical_tier3c_suite.2 hu
  have htel := supercritical_finite_slice_valley_tail_telescoping hu hC_pos hser N K
  have hdrop := syrValleyHarmonicTail_sub_le_div_of_suffix_min hu N K
    fun M hM => le_trans (by omega : u N ≤ u N + 2) (hrec M hM)
  have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
  have hV_nn : 0 ≤ syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K) := by
    have hsp := syrValleyHarmonicTail_split_range hu hC_pos hser N K
    have hsum : 0 ≤ ∑ j ∈ Finset.range K,
        if 2 ≤ syrExp u hu (N + j) then (1 : ℝ) / (u (N + j + 1) : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    linarith
  have h3K_ge3 : (3 : ℝ) ≤ (3 : ℝ) ^ K := by
    calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
      _ ≤ (3 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hK
  have h2K3_lt1 : 2 * (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) * (3 : ℝ) ^ K < 1 := by
    have hmul : 2 * ((K : ℝ) / (u N : ℝ)) * (3 : ℝ) ^ K < 1 := by
      rw [show 2 * ((K : ℝ) / (u N : ℝ)) * (3 : ℝ) ^ K = (2 * (K : ℝ) * (3 : ℝ) ^ K) / (u N : ℝ) by ring,
        div_lt_one huN_pos]
      exact hbig
    have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdrop (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity : 0 ≤ (3 : ℝ) ^ K)
    linarith
  have hV_half : syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K) ≤ 1 / 2 := by
    nlinarith
  have hexp_tel : ((2 : ℝ) ^ syrDeltaS hu N K / (3 : ℝ) ^ K) *
      (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ≤
      Real.exp (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) := by
    have he := Real.exp_le_exp.mpr htel
    have hlhs : Real.exp ((syrDeltaS hu N K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
        Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1))) =
        ((2 : ℝ) ^ syrDeltaS hu N K / (3 : ℝ) ^ K) *
        (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) := by
      rw [Real.exp_add, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by norm_num), Real.exp_log (by norm_num),
        Real.exp_log (by positivity)]
    exact hlhs ▸ he
  have hrat1 : (1 : ℝ) ≤ ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast (by have := hrec (N + K) (by omega); omega : u N + 1 ≤ u (N + K) + 1))
  have h2_le_exp3 : (2 : ℝ) ^ syrDeltaS hu N K ≤
      Real.exp (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) * (3 : ℝ) ^ K := by
    have h1 : (2 : ℝ) ^ syrDeltaS hu N K / (3 : ℝ) ^ K ≤
        Real.exp (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) :=
      (le_mul_of_one_le_right (by positivity) hrat1).trans hexp_tel
    exact (div_le_iff₀ (by positivity)).mp h1
  have h2_lt_add1 : (2 : ℝ) ^ syrDeltaS hu N K < (3 : ℝ) ^ K + 1 := by
    have hexp_le := exp_le_one_add_two_mul_of_le_half hV_nn hV_half
    have hm := mul_le_mul_of_nonneg_right hexp_le (by positivity : 0 ≤ (3 : ℝ) ^ K)
    linarith
  have hleN : 2 ^ syrDeltaS hu N K ≤ 3 ^ K := by
    have hltN : 2 ^ syrDeltaS hu N K < 3 ^ K + 1 := by exact_mod_cast h2_lt_add1
    omega
  exact lt_of_le_of_ne hleN (two_pow_deltaS_sub_odd_ne_zero hu hK)

private lemma repulsion_of_two_log_measure
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {N K : ℕ} (hK : 1 ≤ K)
    (hcone : 2 ^ syrDeltaS hu N K < 3 ^ K)
    {κ C_κ : ℝ} (hmeas : HasTwoLogMeasure κ C_κ) :
    (u N : ℝ) / ((2 : ℝ) ^ κ * C_κ * (K : ℝ) ^ κ) < (u (N + K) : ℝ) - (u N : ℝ) := by
  have hΔ_ge_K : K ≤ syrDeltaS hu N K := syrDeltaS_ge_steps hu N K
  have hΔ_lt_2K : syrDeltaS hu N K < 2 * K := by
    have h3_lt_4 : 3 ^ K < 2 ^ (2 * K) := by
      rw [pow_mul]
      exact Nat.pow_lt_pow_left (by decide : 3 < 2 ^ 2) (by omega)
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hcone.trans h3_lt_4)
  have hm := hmeas.2.2 (syrDeltaS hu N K) K (by omega) hΔ_ge_K
  have h3_gt : (2 : ℝ) ^ syrDeltaS hu N K < (3 : ℝ) ^ K := by exact_mod_cast hcone
  have hlog_pos : 0 < (K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2 := by
    have hl := Real.log_lt_log (by positivity) h3_gt
    rw [Real.log_pow, Real.log_pow] at hl
    linarith
  rw [abs_of_neg (by linarith : (syrDeltaS hu N K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 < 0)] at hm
  have hneg_eq : -((syrDeltaS hu N K : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) =
      (K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2 := by ring
  rw [hneg_eq] at hm
  have hΔ_pos : (0 : ℝ) < (syrDeltaS hu N K : ℝ) := by exact_mod_cast (by omega : 0 < syrDeltaS hu N K)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hCκ_pos : 0 < C_κ := hmeas.2.1
  have hpow_le : (syrDeltaS hu N K : ℝ) ^ κ ≤ (2 : ℝ) ^ κ * (K : ℝ) ^ κ := by
    have hltR : (syrDeltaS hu N K : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast hΔ_lt_2K.le
    calc (syrDeltaS hu N K : ℝ) ^ κ
        ≤ (2 * (K : ℝ)) ^ κ := Real.rpow_le_rpow hΔ_pos.le hltR hmeas.1.le
      _ = (2 : ℝ) ^ κ * (K : ℝ) ^ κ := Real.mul_rpow (by norm_num) hK_pos.le
  have hm2 : 1 ≤ ((K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2) *
      ((2 : ℝ) ^ κ * C_κ * (K : ℝ) ^ κ) := by
    have hmul_le : C_κ * (syrDeltaS hu N K : ℝ) ^ κ ≤ (2 : ℝ) ^ κ * C_κ * (K : ℝ) ^ κ := by
      have := mul_le_mul_of_nonneg_left hpow_le hCκ_pos.le
      linarith
    exact hm.trans (mul_le_mul_of_nonneg_left hmul_le hlog_pos.le)
  have hexp_ge : 1 + ((K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2) ≤
      (3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K := by
    have he := Real.add_one_le_exp ((K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2)
    have hid : Real.exp ((K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2) =
        (3 : ℝ) ^ K / (2 : ℝ) ^ syrDeltaS hu N K := by
      rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
        Real.exp_log (by norm_num)]
    linarith
  have hrat_lb : 1 / ((2 : ℝ) ^ κ * C_κ * (K : ℝ) ^ κ) ≤
      ((3 : ℝ) ^ K - (2 : ℝ) ^ syrDeltaS hu N K) / (2 : ℝ) ^ syrDeltaS hu N K := by
    have hden_pos : 0 < (2 : ℝ) ^ κ * C_κ * (K : ℝ) ^ κ := by positivity
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ syrDeltaS hu N K := by positivity
    have h1 : 1 / ((2 : ℝ) ^ κ * C_κ * (K : ℝ) ^ κ) ≤
        (K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2 :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    have h2 : (K : ℝ) * Real.log 3 - (syrDeltaS hu N K : ℝ) * Real.log 2 ≤
        ((3 : ℝ) ^ K - (2 : ℝ) ^ syrDeltaS hu N K) / (2 : ℝ) ^ syrDeltaS hu N K := by
      rw [sub_div, div_self h2S_pos.ne']; linarith
    exact h1.trans h2
  have hsyr : (3 : ℝ) ^ K * ((u N : ℝ) + 1) ≤ (2 : ℝ) ^ syrDeltaS hu N K * ((u (N + K) : ℝ) + 1) := by
    exact_mod_cast syr_three_pow_mul_le_two_pow_deltaS_mul hu N K
  have hdiff_le : ((u N : ℝ) + 1) * (((3 : ℝ) ^ K - (2 : ℝ) ^ syrDeltaS hu N K) /
      (2 : ℝ) ^ syrDeltaS hu N K) ≤ (u (N + K) : ℝ) - (u N : ℝ) := by
    have h2S_pos : (0 : ℝ) < (2 : ℝ) ^ syrDeltaS hu N K := by positivity
    rw [mul_div_assoc', div_le_iff₀ h2S_pos]
    linarith
  have huN_lt : (u N : ℝ) / ((2 : ℝ) ^ κ * C_κ * (K : ℝ) ^ κ) <
      ((u N : ℝ) + 1) * (1 / ((2 : ℝ) ^ κ * C_κ * (K : ℝ) ^ κ)) := by
    have hden_pos : 0 < (2 : ℝ) ^ κ * C_κ * (K : ℝ) ^ κ := by positivity
    rw [show ((u N : ℝ) + 1) * (1 / ((2 : ℝ) ^ κ * C_κ * (K : ℝ) ^ κ)) =
        ((u N : ℝ) + 1) / ((2 : ℝ) ^ κ * C_κ * (K : ℝ) ^ κ) by ring]
    exact div_lt_div_of_pos_right (by linarith) hden_pos
  exact huN_lt.trans_le ((mul_le_mul_of_nonneg_left hrat_lb (by positivity)).trans hdiff_le)

/-- **Unconditional Wu `κ = 9` Exponential Ballot Horizon & Repulsion (`0` Premises):**
For every strict suffix minimum `u(N)` (`∀ M > N, u N + 2 ≤ u M`) and every `1 ≤ K` with
`C_wu * K^10 < u(N)`, the ballot cone holds (`2^(ΔS_K(N)) < 3^K`) and `u(N + K) - u(N) > u(N) / (C_rep * K^9)`. -/
theorem unconditional_wu_exponential_ballot_horizon_and_repulsion :
    ∃ C_wu C_rep : ℝ, 0 < C_wu ∧ 0 < C_rep ∧
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {N K : ℕ},
        1 ≤ K → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
        C_wu * (K : ℝ) ^ (10 : ℕ) < (u N : ℝ) →
        2 ^ syrDeltaS hu N K < 3 ^ K ∧
        (u N : ℝ) / (C_rep * (K : ℝ) ^ (9 : ℕ)) < (u (N + K) : ℝ) - (u N : ℝ) := by
  obtain ⟨C₉, hC9_pos, hser_bd⟩ := supercritical_cone_exit_wu_kappa9_and_openai_period_horizons.1
  obtain ⟨C₉_m, hmeas9⟩ := linear_form_two_log_kappa9_unconditional
  let C_wu : ℝ := C₉ * (3 : ℝ) ^ (9 : ℕ)
  let C_rep : ℝ := (2 : ℝ) ^ (9 : ℕ) * C₉_m
  have hCwu_pos : 0 < C_wu := by dsimp [C_wu]; positivity
  have hCrep_pos : 0 < C_rep := by have := hmeas9.2.1; dsimp [C_rep]; positivity
  refine ⟨C_wu, C_rep, hCwu_pos, hCrep_pos, fun {u} hu {N K} hK hrec hbig => ?_⟩
  obtain ⟨_, _, C1, hC1_pos, hser1, _⟩ :=
    zero_premise_sub_unit_orbit_power_summability_and_supercritical_tier3c_suite.2 hu
  have hcone : 2 ^ syrDeltaS hu N K < 3 ^ K := by
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hexit
    · exact two_pow_deltaS_sub_odd_ne_zero hu hK heq.symm
    · have h1 := hser_bd hu hC1_pos hser1 hK hrec hexit
      change (1 : ℝ) ≤ C₉ * (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) *
        (syrDeltaS hu N K : ℝ) ^ (9 : ℕ) at h1
      have hΔ3 : (syrDeltaS hu N K : ℝ) ^ (9 : ℕ) ≤ ((3 * K : ℕ) : ℝ) ^ (9 : ℕ) := by
        exact_mod_cast Nat.pow_le_pow_left (strict_tail_record_deltaS_lt_three_mul hu hK hrec).le 9
      have hdrop := syrValleyHarmonicTail_sub_le_div_of_suffix_min hu N K
        fun M hM => le_trans (by omega : u N ≤ u N + 2) (hrec M hM)
      have hV_nn : 0 ≤ syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K) := by
        have hsp := syrValleyHarmonicTail_split_range hu hC1_pos hser1 N K
        have hs := Finset.sum_nonneg (s := Finset.range K)
          (f := fun j => if 2 ≤ syrExp u hu (N + j) then (1 : ℝ) / (u (N + j + 1) : ℝ) else 0)
          fun _ _ => by split_ifs <;> positivity
        linarith
      have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
      have hbd1 : (1 : ℝ) ≤ C₉ * ((K : ℝ) / (u N : ℝ)) * (((3 * K : ℕ) : ℝ) ^ (9 : ℕ)) := by
        have hm1 : C₉ * (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) *
            (syrDeltaS hu N K : ℝ) ^ (9 : ℕ) ≤
            C₉ * ((K : ℝ) / (u N : ℝ)) * (((3 * K : ℕ) : ℝ) ^ (9 : ℕ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdrop hC9_pos.le) hΔ3 (by positivity) (by positivity)
        exact h1.trans hm1
      have h3K9 : C₉ * ((K : ℝ) / (u N : ℝ)) * (((3 * K : ℕ) : ℝ) ^ (9 : ℕ)) =
          (C_wu * (K : ℝ) ^ (10 : ℕ)) / (u N : ℝ) := by
        push_cast; dsimp [C_wu]; ring
      rw [h3K9, one_le_div huN_pos] at hbd1
      linarith
  have hrep := repulsion_of_two_log_measure hu hK hcone hmeas9
  rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast] at hrep
  refine ⟨hcone, ?_⟩
  simpa [C_rep, mul_assoc] using hrep

/-- **OpenAI Family `382` Sharp `K^(2 + ε)` Ballot Horizon & Repulsion:**
Under `OpenAILogTwoDivLogThreeExponentTwo`, every `ε > 0` lifts the horizon to `C_ε * K^(2 + ε) < u(N)`
and repulsion to `u(N) / (C_rep_ε * K^(1 + ε)) < u(N + K) - u(N)`. -/
theorem openai_382_quadratic_root_ballot_horizon_and_repulsion
    (h_ai : OpenAILogTwoDivLogThreeExponentTwo) (ε : ℝ) (hε : 0 < ε) :
    ∃ C_wu C_rep : ℝ, 0 < C_wu ∧ 0 < C_rep ∧
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {N K : ℕ},
        1 ≤ K → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
        C_wu * (K : ℝ) ^ (2 + ε) < (u N : ℝ) →
        2 ^ syrDeltaS hu N K < 3 ^ K ∧
        (u N : ℝ) / (C_rep * (K : ℝ) ^ (1 + ε)) < (u (N + K) : ℝ) - (u N : ℝ) := by
  obtain ⟨C_ε, hCε_pos, hser_bd⟩ := supercritical_cone_exit_wu_kappa9_and_openai_period_horizons.2 h_ai ε hε
  have hmu := openai_period_exponent_two_iff_two_three_log_exponent_two.mp h_ai
  obtain ⟨C_m, hCm_pos, hmeas_ε⟩ :=
    ConstantBandSliceExtinctionCore.irrationality_exponent_two_implies_hasTwoLogMeasure_one_add_eps hmu ε hε
  let C_wu : ℝ := C_ε * (3 : ℝ) ^ (1 + ε)
  let C_rep : ℝ := (2 : ℝ) ^ (1 + ε) * C_m
  have hCwu_pos : 0 < C_wu := by dsimp [C_wu]; positivity
  have hCrep_pos : 0 < C_rep := by dsimp [C_rep]; positivity
  refine ⟨C_wu, C_rep, hCwu_pos, hCrep_pos, fun {u} hu {N K} hK hrec hbig => ?_⟩
  obtain ⟨_, _, C1, hC1_pos, hser1, _⟩ :=
    zero_premise_sub_unit_orbit_power_summability_and_supercritical_tier3c_suite.2 hu
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hcone : 2 ^ syrDeltaS hu N K < 3 ^ K := by
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hexit
    · exact two_pow_deltaS_sub_odd_ne_zero hu hK heq.symm
    · have h1 := hser_bd hu hC1_pos hser1 hK hrec hexit
      change (1 : ℝ) ≤ C_ε * (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) *
        (syrDeltaS hu N K : ℝ) ^ (1 + ε) at h1
      have hΔ3 : (syrDeltaS hu N K : ℝ) ^ (1 + ε) ≤ (3 : ℝ) ^ (1 + ε) * (K : ℝ) ^ (1 + ε) := by
        have hltR : (syrDeltaS hu N K : ℝ) ≤ 3 * (K : ℝ) := by
          exact_mod_cast (strict_tail_record_deltaS_lt_three_mul hu hK hrec).le
        calc (syrDeltaS hu N K : ℝ) ^ (1 + ε)
            ≤ (3 * (K : ℝ)) ^ (1 + ε) := Real.rpow_le_rpow (Nat.cast_nonneg _) hltR (by linarith)
          _ = (3 : ℝ) ^ (1 + ε) * (K : ℝ) ^ (1 + ε) := Real.mul_rpow (by norm_num) hK_pos.le
      have hdrop := syrValleyHarmonicTail_sub_le_div_of_suffix_min hu N K
        fun M hM => le_trans (by omega : u N ≤ u N + 2) (hrec M hM)
      have hV_nn : 0 ≤ syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K) := by
        have hsp := syrValleyHarmonicTail_split_range hu hC1_pos hser1 N K
        have hs := Finset.sum_nonneg (s := Finset.range K)
          (f := fun j => if 2 ≤ syrExp u hu (N + j) then (1 : ℝ) / (u (N + j + 1) : ℝ) else 0)
          fun _ _ => by split_ifs <;> positivity
        linarith
      have huN_pos : (0 : ℝ) < (u N : ℝ) := by exact_mod_cast (hu.1 N).1
      have hbd1 : (1 : ℝ) ≤ C_ε * ((K : ℝ) / (u N : ℝ)) * ((3 : ℝ) ^ (1 + ε) * (K : ℝ) ^ (1 + ε)) := by
        have hm1 : C_ε * (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) *
            (syrDeltaS hu N K : ℝ) ^ (1 + ε) ≤
            C_ε * ((K : ℝ) / (u N : ℝ)) * ((3 : ℝ) ^ (1 + ε) * (K : ℝ) ^ (1 + ε)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdrop hCε_pos.le) hΔ3 (by positivity) (by positivity)
        exact h1.trans hm1
      have hK_pow : (K : ℝ) * (K : ℝ) ^ (1 + ε) = (K : ℝ) ^ (2 + ε) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (K : ℝ)]
        rw [← Real.rpow_add hK_pos]
        congr 1; ring
      have hrew : C_ε * ((K : ℝ) / (u N : ℝ)) * ((3 : ℝ) ^ (1 + ε) * (K : ℝ) ^ (1 + ε)) =
          (C_wu * (K : ℝ) ^ (2 + ε)) / (u N : ℝ) := by
        calc C_ε * ((K : ℝ) / (u N : ℝ)) * ((3 : ℝ) ^ (1 + ε) * (K : ℝ) ^ (1 + ε))
            = (C_ε * (3 : ℝ) ^ (1 + ε) * ((K : ℝ) * (K : ℝ) ^ (1 + ε))) / (u N : ℝ) := by ring
          _ = (C_wu * (K : ℝ) ^ (2 + ε)) / (u N : ℝ) := by rw [hK_pow]
      rw [hrew, one_le_div huN_pos] at hbd1
      linarith
  have hrep := repulsion_of_two_log_measure hu hK hcone hmeas_ε
  exact ⟨hcone, by simpa [C_rep, mul_assoc] using hrep⟩

/-- **Principal Declaration `#541` (`Track 86A`: Exponential Ballot-Cone Horizon & Suffix-Minimum Repulsion):**
Zero-premise combination of:
1. Zero-Diophantine horizon `2 * K * 3^K < u(N) → 2^(ΔS_K(N)) < 3^K`.
2. Unconditional Wu `κ = 9` polynomial horizon `C_wu * K^10 < u(N) → 2^(ΔS_K(N)) < 3^K`
   with repulsion `u(N) / (C_rep * K^9) < u(N + K) - u(N)`.
3. Conditional OpenAI Family `382` horizon `C_ε * K^(2 + ε) < u(N)` with repulsion
   `u(N) / (C_rep_ε * K^(1 + ε)) < u(N + K) - u(N)`. -/
theorem unconditional_exponential_ballot_horizon_and_suffix_minimum_repulsion :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {N K : ℕ},
      1 ≤ K → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
      2 * (K : ℝ) * (3 : ℝ) ^ K < (u N : ℝ) → 2 ^ syrDeltaS hu N K < 3 ^ K) ∧
    (∃ C_wu C_rep : ℝ, 0 < C_wu ∧ 0 < C_rep ∧
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {N K : ℕ},
        1 ≤ K → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
        C_wu * (K : ℝ) ^ (10 : ℕ) < (u N : ℝ) →
        2 ^ syrDeltaS hu N K < 3 ^ K ∧
        (u N : ℝ) / (C_rep * (K : ℝ) ^ (9 : ℕ)) < (u (N + K) : ℝ) - (u N : ℝ)) ∧
    (OpenAILogTwoDivLogThreeExponentTwo → ∀ ε : ℝ, 0 < ε →
      ∃ C_wu C_rep : ℝ, 0 < C_wu ∧ 0 < C_rep ∧
        ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {N K : ℕ},
          1 ≤ K → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
          C_wu * (K : ℝ) ^ (2 + ε) < (u N : ℝ) →
          2 ^ syrDeltaS hu N K < 3 ^ K ∧
          (u N : ℝ) / (C_rep * (K : ℝ) ^ (1 + ε)) < (u (N + K) : ℝ) - (u N : ℝ)) :=
  ⟨fun hu _ _ hK hrec hbig => elementary_full_block_ballot_horizon hu hK hrec hbig,
   unconditional_wu_exponential_ballot_horizon_and_repulsion,
   openai_382_quadratic_root_ballot_horizon_and_repulsion⟩

end CollatzAnalytic.ExponentialBallotHorizonAndSuffixRepulsionCore

-- APAF Bioinformatics | ExponentialBallotHorizonAndSuffixRepulsionCore.lean | Approved | 2026-12-17
