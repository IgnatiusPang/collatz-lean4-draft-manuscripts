/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SupercriticalEternalConeDifferenceCapAndSubspaceCore
import CollatzAnalytic.TwoLogWuPadeKappa9
import CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore

/-!
# Supercritical Joint Starvation, Finite-Slice Cone-Exit Telescoping, & Wu `κ = 9` Exit Horizon (`Track 62B`, `#441`)

Advances `Tier 3C` inside the convergent supercritical regime `∑_{t=1}^N 1/u(t) ≤ C`:

1. **`supercritical_two_sided_log_growth_starvation_law` (`0` extra premises):**
   Converts `#435`'s ratio sandwich into the sharp two-sided logarithmic inequality
   `0 < log((u(N+K)+1)/(u N + 1)) - (K * log 3 - ΔS_K * log 2) < syrValleyHarmonicTail u hu N`
   (`K ≥ v₂(u N + 1)`), proving the exact joint asymptotic law
   `lim_{K → ∞} (log(u K + 1) / K + (S_K / K) * log 2) = log 3`.
2. **`supercritical_finite_slice_valley_tail_telescoping` (`0` extra premises):**
   Telescopes 1-step logarithmic increments across `[N, N + K)` to prove
   `ΔS_K * log 2 - K * log 3 + log((u(N+K)+1)/(u N + 1)) ≤ syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)`
   and `(ΔS_K * log 2 - K * log 3) + log(1 + 2 / (u N + 1)) ≤ V_N - V_{N + K}` on cone exits.
3. **`supercritical_cone_exit_wu_kappa9_and_openai_period_horizons` (`0` extra premises for `κ = 9`):**
   Chains unconditional Wu (`κ = 9`) and OpenAI Family 382 (`κ = 1 + ε`) with slice telescoping
   to prove `1 ≤ C₉ * (V_N - V_{N+K}) * (ΔS_K)^9` (and `1 ≤ C_ε * (V_N - V_{N+K}) * (ΔS_K)^(1 + ε)`).
4. **`de0146_unfiltered_shifted_diff_subunity_abc_cert` (`#441`):**
   Certifies `DE-0146` against naive `EffectiveABC` on unfiltered shifted supercritical differences
   along `u₀ = 27, N = 2` (`K = 5` and `K = 7`: `c < rad(a b c)`).
-/

namespace CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore
open CollatzAnalytic.ConstantGapValleyABCRadicalAndF3SeparationCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.SupercriticalBallotConeDichotomyAndEffectiveABCCore
open CollatzAnalytic.SupercriticalEternalConeDifferenceCapAndSubspaceCore
open CollatzAnalytic.OpenAIComparatorEffectiveABCAndPeriodExponentBridgeCore

/-! ## 1. Exact Supercritical Two-Sided Logarithmic Sandwich & Joint Growth-Starvation Limit -/

private lemma syr_two_sided_ratio_sandwich_of_v2 {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hC : 0 < C) (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
    (N K : ℕ) (hK : padicValNat 2 (u N + 1) ≤ K) :
    let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
    (3 : ℝ) ^ K / (2 : ℝ) ^ ΔS < ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) ∧
    ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) <
      Real.exp (syrValleyHarmonicTail u hu N) * ((3 : ℝ) ^ K / (2 : ℝ) ^ ΔS) := by
  intro ΔS
  have hcap := supercritical_valley_tail_difference_exponential_cap hu hC hser N K hK
  have huN_pos : (0 : ℝ) < (u N : ℝ) + 1 := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ ΔS := by positivity
  have hlt_nat : 3 ^ K * (u N + 1) < 2 ^ ΔS * (u (N + K) + 1) := by
    have := hcap.1; dsimp [ΔS] at *; omega
  have hlt_R : (3 : ℝ) ^ K * ((u N : ℝ) + 1) < (2 : ℝ) ^ ΔS * ((u (N + K) : ℝ) + 1) := by
    exact_mod_cast hlt_nat
  have hlo : (3 : ℝ) ^ K / (2 : ℝ) ^ ΔS < ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) := by
    rw [div_lt_div_iff₀ h2_pos huN_pos]; linarith only [hlt_R]
  have hD_eq : (2 : ℝ) ^ ΔS * ((u (N + K) : ℝ) + 1) - (3 : ℝ) ^ K * ((u N : ℝ) + 1) =
      ((2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sub hlt_nat.le]; push_cast; rfl
  have hhi_num : (2 : ℝ) ^ ΔS * ((u (N + K) : ℝ) + 1) <
      Real.exp (syrValleyHarmonicTail u hu N) * (3 : ℝ) ^ K * ((u N : ℝ) + 1) := by
    have h3 := hcap.2.2; dsimp only [ΔS] at h3 ⊢; linarith only [hD_eq, h3]
  have hhi : ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) <
      Real.exp (syrValleyHarmonicTail u hu N) * ((3 : ℝ) ^ K / (2 : ℝ) ^ ΔS) := by
    have hid : Real.exp (syrValleyHarmonicTail u hu N) * ((3 : ℝ) ^ K / (2 : ℝ) ^ ΔS) =
        (Real.exp (syrValleyHarmonicTail u hu N) * (3 : ℝ) ^ K) / (2 : ℝ) ^ ΔS := by ring
    rw [hid, div_lt_div_iff₀ huN_pos h2_pos]; linarith only [hhi_num]
  exact ⟨hlo, hhi⟩

/-- **Supercritical Two-Sided Log Growth-Starvation Law (`0` Extra Premises, `Track 62B`, `#441`):**
Under `∑_{t=1}^N 1/u(t) ≤ C`, every `K ≥ v₂(u N + 1)` obeys
`0 < log((u(N+K)+1)/(u N + 1)) - (K * log 3 - ΔS_K * log 2) < syrValleyHarmonicTail u hu N`,
forcing `lim_{K → ∞} (log(u K + 1) / K + (S_K / K) * log 2) = log 3`. -/
theorem supercritical_two_sided_log_growth_starvation_law
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) :
    (∀ (N K : ℕ), padicValNat 2 (u N + 1) ≤ K →
      let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
      0 < Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) -
          ((K : ℝ) * Real.log 3 - (ΔS : ℝ) * Real.log 2) ∧
      Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) -
          ((K : ℝ) * Real.log 3 - (ΔS : ℝ) * Real.log 2) < syrValleyHarmonicTail u hu N) ∧
    (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      |Real.log ((u K : ℝ) + 1) / (K : ℝ) +
          ((∑ i ∈ Finset.range K, syrExp u hu i : ℕ) : ℝ) * Real.log 2 / (K : ℝ) - Real.log 3| < ε) := by
  have hpoint : ∀ (N K : ℕ), padicValNat 2 (u N + 1) ≤ K →
      let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
      0 < Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) -
          ((K : ℝ) * Real.log 3 - (ΔS : ℝ) * Real.log 2) ∧
      Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) -
          ((K : ℝ) * Real.log 3 - (ΔS : ℝ) * Real.log 2) < syrValleyHarmonicTail u hu N := by
    intro N K hK ΔS
    have hsand := syr_two_sided_ratio_sandwich_of_v2 hu hC hser N K hK
    dsimp only [ΔS] at hsand
    have hlo_log := Real.log_lt_log (by positivity) hsand.1
    have hhi_log := Real.log_lt_log (by positivity) hsand.2
    have h32_log : Real.log ((3 : ℝ) ^ K / (2 : ℝ) ^ ΔS) = (K : ℝ) * Real.log 3 - (ΔS : ℝ) * Real.log 2 := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hexp_log : Real.log (Real.exp (syrValleyHarmonicTail u hu N) * ((3 : ℝ) ^ K / (2 : ℝ) ^ ΔS)) =
        syrValleyHarmonicTail u hu N + ((K : ℝ) * Real.log 3 - (ΔS : ℝ) * Real.log 2) := by
      rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, h32_log]
    rw [h32_log] at hlo_log
    rw [hexp_log] at hhi_log
    exact ⟨by linarith only [hlo_log], by linarith only [hhi_log]⟩
  refine ⟨hpoint, fun ε hε => ?_⟩
  let K_v := padicValNat 2 (u 0 + 1)
  let B_const : ℝ := Real.log ((u 0 : ℝ) + 1) + syrValleyHarmonicTail u hu 0
  have htail_nn : 0 ≤ syrValleyHarmonicTail u hu 0 :=
    tsum_nonneg fun k => by split_ifs <;> positivity
  have hu0_ge1 : (1 : ℝ) ≤ (u 0 : ℝ) + 1 := by linarith [(Nat.cast_nonneg (u 0) : (0 : ℝ) ≤ u 0)]
  have hB_nn : 0 ≤ B_const := add_nonneg (Real.log_nonneg hu0_ge1) htail_nn
  obtain ⟨K₁, hK1⟩ := exists_nat_gt (B_const / ε)
  refine ⟨max (max K_v K₁) 1, le_max_right _ _, fun K hK => ?_⟩
  have hKv_le : K_v ≤ K := (le_max_left _ _).trans ((le_max_left _ _).trans hK)
  have hK1_le : K₁ ≤ K := (le_max_right _ _).trans ((le_max_left _ _).trans hK)
  have hK_pos_nat : 1 ≤ K := (le_max_right _ _).trans hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos_nat
  have hpt := hpoint 0 K hKv_le
  simp only [zero_add] at hpt
  have hlog_div : Real.log (((u K : ℝ) + 1) / ((u 0 : ℝ) + 1)) =
      Real.log ((u K : ℝ) + 1) - Real.log ((u 0 : ℝ) + 1) :=
    Real.log_div (by positivity) (by positivity)
  rw [hlog_div] at hpt
  set S0 : ℕ := ∑ x ∈ Finset.range K, syrExp u hu x
  change 0 < Real.log ((u K : ℝ) + 1) - Real.log ((u 0 : ℝ) + 1) -
      ((K : ℝ) * Real.log 3 - (S0 : ℝ) * Real.log 2) ∧
    Real.log ((u K : ℝ) + 1) - Real.log ((u 0 : ℝ) + 1) -
      ((K : ℝ) * Real.log 3 - (S0 : ℝ) * Real.log 2) < syrValleyHarmonicTail u hu 0 at hpt
  have hu0_log_nn : 0 ≤ Real.log ((u 0 : ℝ) + 1) := Real.log_nonneg hu0_ge1
  have hdiff_lo : Real.log ((u 0 : ℝ) + 1) <
      (Real.log ((u K : ℝ) + 1) + (S0 : ℝ) * Real.log 2) - (K : ℝ) * Real.log 3 := by
    have h1 := hpt.1
    rw [← sub_pos]
    exact lt_of_lt_of_eq h1 (by ring)
  have hdiff_hi :
      (Real.log ((u K : ℝ) + 1) + (S0 : ℝ) * Real.log 2) - (K : ℝ) * Real.log 3 < B_const := by
    have h2 := hpt.2
    dsimp [B_const]
    exact lt_of_eq_of_lt (by ring) (add_lt_add_right h2 (Real.log ((u 0 : ℝ) + 1)))
  have habs_num : |Real.log ((u K : ℝ) + 1) + (S0 : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤ B_const := by
    rw [abs_le]
    refine ⟨?_, hdiff_hi.le⟩
    have : -B_const ≤ Real.log ((u 0 : ℝ) + 1) := by dsimp [B_const]; linarith only [hu0_log_nn, htail_nn]
    linarith only [this, hdiff_lo]
  have hrew : Real.log ((u K : ℝ) + 1) / (K : ℝ) +
      ((∑ i ∈ Finset.range K, syrExp u hu i : ℕ) : ℝ) * Real.log 2 / (K : ℝ) - Real.log 3 =
      (Real.log ((u K : ℝ) + 1) + (S0 : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3) / (K : ℝ) := by
    have hS0 : (∑ i ∈ Finset.range K, syrExp u hu i) = S0 := rfl
    rw [hS0]
    field_simp [hK_pos.ne']
  rw [hrew, abs_div, abs_of_pos hK_pos]
  have hK_gt : B_const / ε < (K : ℝ) := lt_of_lt_of_le hK1 (by exact_mod_cast hK1_le)
  have hB_lt_Kε : B_const < ε * (K : ℝ) := by
    have hm := (div_lt_iff₀ hε).mp hK_gt
    linarith only [hm]
  have hfin : B_const / (K : ℝ) < ε := (div_lt_iff₀ hK_pos).mpr hB_lt_Kε
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right habs_num hK_pos.le) hfin

/-! ## 2. Finite-Slice Cone-Exit Telescoping & Unconditional Wu `κ = 9` / OpenAI Period Horizons -/

private lemma syrValleyHarmonicTail_summable {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hC : 0 < C) (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
    (N : ℕ) :
    Summable (fun k : ℕ => if 2 ≤ syrExp u hu (N + k) then (1 : ℝ) / (u (N + k + 1) : ℝ) else 0) := by
  have hs := (syr_inv_summable hu hC hser).2 (N + 1)
  refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => ?_) hs
  rw [show N + 1 + k = N + k + 1 by omega]
  split_ifs
  · exact le_rfl
  · positivity

private lemma syrValleyHarmonicTail_split_range {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hC : 0 < C) (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
    (N K : ℕ) :
    syrValleyHarmonicTail u hu N =
      (∑ j ∈ Finset.range K, if 2 ≤ syrExp u hu (N + j) then (1 : ℝ) / (u (N + j + 1) : ℝ) else 0) +
      syrValleyHarmonicTail u hu (N + K) := by
  have hs := syrValleyHarmonicTail_summable hu hC hser N
  have hst := (hs.sum_add_tsum_nat_add K).symm
  unfold syrValleyHarmonicTail
  refine hst.trans ?_
  congr 1
  refine tsum_congr fun k => ?_
  rw [show N + (k + K) = (N + K) + k by omega]

private lemma syr_one_step_log_le_valley_term {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) :
    (syrExp u hu t : ℝ) * Real.log 2 - Real.log 3 +
        Real.log (((u (t + 1) : ℝ) + 1) / ((u t : ℝ) + 1)) ≤
      if 2 ≤ syrExp u hu t then (1 : ℝ) / (u (t + 1) : ℝ) else 0 := by
  have ha1 : 1 ≤ syrExp u hu t := (syrExp_spec hu t).1
  have hstep : (2 : ℝ) ^ syrExp u hu t * (u (t + 1) : ℝ) = 3 * (u t : ℝ) + 1 := by
    exact_mod_cast (syrExp_spec hu t).2
  have hut_pos : (0 : ℝ) < (u t : ℝ) + 1 := by positivity
  have hut1_pos : (0 : ℝ) < (u (t + 1) : ℝ) := by exact_mod_cast (hu.1 (t + 1)).1
  have hratio_pos : (0 : ℝ) < ((2 : ℝ) ^ syrExp u hu t / 3) * (((u (t + 1) : ℝ) + 1) / ((u t : ℝ) + 1)) := by
    positivity
  have hlog_eq : (syrExp u hu t : ℝ) * Real.log 2 - Real.log 3 +
        Real.log (((u (t + 1) : ℝ) + 1) / ((u t : ℝ) + 1)) =
      Real.log (((2 : ℝ) ^ syrExp u hu t / 3) * (((u (t + 1) : ℝ) + 1) / ((u t : ℝ) + 1))) := by
    have hdiv1 : Real.log ((2 : ℝ) ^ syrExp u hu t / 3) =
        (syrExp u hu t : ℝ) * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    rw [Real.log_mul (by positivity) (by positivity), hdiv1]
  rw [hlog_eq]
  have hdiff_id : ((2 : ℝ) ^ syrExp u hu t / 3) * (((u (t + 1) : ℝ) + 1) / ((u t : ℝ) + 1)) - 1 =
      ((2 : ℝ) ^ syrExp u hu t - 2) / (3 * ((u t : ℝ) + 1)) := by
    have hden_ne : 3 * ((u t : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hden_ne]
    linarith only [hstep]
  by_cases ha2 : 2 ≤ syrExp u hu t
  · simp only [ha2, ↓reduceIte]
    have hlog_le := Real.log_le_sub_one_of_pos hratio_pos
    rw [hdiff_id] at hlog_le
    have hden_gt : (2 : ℝ) ^ syrExp u hu t * (u (t + 1) : ℝ) ≤ 3 * ((u t : ℝ) + 1) := by
      linarith only [hstep]
    have hnum_le : (2 : ℝ) ^ syrExp u hu t - 2 ≤ (2 : ℝ) ^ syrExp u hu t := by linarith
    have hfrac_le : ((2 : ℝ) ^ syrExp u hu t - 2) / (3 * ((u t : ℝ) + 1)) ≤ (1 : ℝ) / (u (t + 1) : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hut1_pos]
      calc ((2 : ℝ) ^ syrExp u hu t - 2) * (u (t + 1) : ℝ)
          ≤ (2 : ℝ) ^ syrExp u hu t * (u (t + 1) : ℝ) :=
            mul_le_mul_of_nonneg_right hnum_le hut1_pos.le
        _ ≤ 1 * (3 * ((u t : ℝ) + 1)) := by linarith only [hden_gt]
    exact hlog_le.trans hfrac_le
  · have ha_eq1 : syrExp u hu t = 1 := by omega
    simp only [show ¬ (2 ≤ syrExp u hu t) by omega, ↓reduceIte]
    have hlog_le := Real.log_le_sub_one_of_pos hratio_pos
    rw [hdiff_id, ha_eq1] at hlog_le
    norm_num at hlog_le
    rw [ha_eq1, pow_one]
    exact hlog_le

/-- **Finite-Slice Supercritical Valley-Tail Telescoping (`0` Extra Premises, `Track 62B`, `#441`):**
Across every finite slice `[N, N + K)` of a harmonic-convergent non-periodic Syracuse orbit,
`ΔS_K * log 2 - K * log 3 + log((u(N+K)+1)/(u N + 1)) ≤ syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)`. -/
theorem supercritical_finite_slice_valley_tail_telescoping
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) (N K : ℕ) :
    let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
    (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
        Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ≤
      syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K) := by
  intro ΔS
  have htel_log : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, Real.log (((u (N + j + 1) : ℝ) + 1) / ((u (N + j) : ℝ) + 1)) =
        Real.log (((u (N + m) : ℝ) + 1) / ((u N : ℝ) + 1)) := fun m => by
    induction m with
    | zero => simp
    | succ s ih =>
        rw [Finset.sum_range_succ, ih, show N + (s + 1) = N + s + 1 by omega]
        have hmul : (((u (N + s) : ℝ) + 1) / ((u N : ℝ) + 1)) *
              (((u (N + s + 1) : ℝ) + 1) / ((u (N + s) : ℝ) + 1)) =
            ((u (N + s + 1) : ℝ) + 1) / ((u N : ℝ) + 1) := by
          have hns : (u (N + s) : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hns]
        rw [← Real.log_mul (by positivity) (by positivity), hmul]
  have hsum_step :
      ∑ j ∈ Finset.range K,
          ((syrExp u hu (N + j) : ℝ) * Real.log 2 - Real.log 3 +
            Real.log (((u (N + j + 1) : ℝ) + 1) / ((u (N + j) : ℝ) + 1))) ≤
        ∑ j ∈ Finset.range K,
          if 2 ≤ syrExp u hu (N + j) then (1 : ℝ) / (u (N + j + 1) : ℝ) else 0 :=
    Finset.sum_le_sum fun j _ => syr_one_step_log_le_valley_term hu (N + j)
  have hlhs_eq :
      ∑ j ∈ Finset.range K,
          ((syrExp u hu (N + j) : ℝ) * Real.log 2 - Real.log 3 +
            Real.log (((u (N + j + 1) : ℝ) + 1) / ((u (N + j) : ℝ) + 1))) =
        (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
          Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, htel_log K]
    push_cast [ΔS]
    ring
  have hrhs_eq :
      ∑ j ∈ Finset.range K,
          (if 2 ≤ syrExp u hu (N + j) then (1 : ℝ) / (u (N + j + 1) : ℝ) else 0) =
        syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K) := by
    have hs := syrValleyHarmonicTail_split_range hu hC hser N K
    linarith only [hs]
  linarith only [hsum_step, hlhs_eq, hrhs_eq]

private lemma cone_exit_linear_form_le_tail_diff {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (hC : 0 < C) (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
    {N K : ℕ} (hK1 : 1 ≤ K) (hrec : ∀ M : ℕ, N < M → u N + 2 ≤ u M)
    (hexit : 3 ^ K < 2 ^ (∑ j ∈ Finset.range K, syrExp u hu (N + j))) :
    let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
    K < ΔS ∧
    |(ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| ≤
      syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K) := by
  intro ΔS
  have h2K_lt_3K : 2 ^ K < 3 ^ K := by
    exact_mod_cast (Nat.pow_lt_pow_left (by decide : 2 < 3) (by omega : K ≠ 0))
  have h2_lt : 2 ^ K < 2 ^ ΔS := h2K_lt_3K.trans hexit
  have hK_lt_ΔS : K < ΔS := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2_lt
  have h3K_lt_R : (3 : ℝ) ^ K < (2 : ℝ) ^ ΔS := by exact_mod_cast hexit
  have hlin_pos : 0 < (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 := by
    have hl := Real.log_lt_log (by positivity) h3K_lt_R
    rw [Real.log_pow, Real.log_pow] at hl
    linarith only [hl]
  have hu_ge : u N + 2 ≤ u (N + K) := hrec (N + K) (by omega)
  have hrat1 : (1 : ℝ) ≤ ((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1) := by
    rw [one_le_div (by positivity)]
    exact_mod_cast (by omega : u N + 1 ≤ u (N + K) + 1)
  have hlog_nn : 0 ≤ Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) := Real.log_nonneg hrat1
  have htel := supercritical_finite_slice_valley_tail_telescoping hu hC hser N K
  dsimp only at htel
  rw [abs_of_pos hlin_pos]
  exact ⟨hK_lt_ΔS, by linarith only [htel, hlog_nn]⟩

/-- **Unconditional Wu `κ = 9` & OpenAI Family 382 Supercritical Cone-Exit Horizons (`Track 62B`, `#441`):**
1. Unconditionally (`0` extra premises): at every strict tail record `N` and cone-exit `K ≥ 1` (`3^K < 2^ΔS`),
   `1 ≤ C₉ * (V_N - V_{N + K}) * (ΔS : ℝ)^9`.
2. Under OpenAI Family 382 (`OpenAILogTwoDivLogThreeExponentTwo`): for every `ε > 0`,
   `1 ≤ C_ε * (V_N - V_{N + K}) * (ΔS : ℝ)^(1 + ε)`. -/
theorem supercritical_cone_exit_wu_kappa9_and_openai_period_horizons :
    (∃ C₉ : ℝ, 0 < C₉ ∧ ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
      {C : ℝ} (_hC : 0 < C) (_hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
      {N K : ℕ}, 1 ≤ K → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
      let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
      3 ^ K < 2 ^ ΔS →
      (1 : ℝ) ≤ C₉ * (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) * (ΔS : ℝ) ^ (9 : ℕ)) ∧
    (OpenAILogTwoDivLogThreeExponentTwo → ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
      {C : ℝ} (_hC : 0 < C) (_hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
      {N K : ℕ}, 1 ≤ K → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
      let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
      3 ^ K < 2 ^ ΔS →
      (1 : ℝ) ≤ C_ε * (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) * (ΔS : ℝ) ^ (1 + ε)) := by
  constructor
  · obtain ⟨C₉, _, hC9_pos, hC9⟩ := linear_form_two_log_kappa9_unconditional
    refine ⟨C₉, hC9_pos, fun {u} hu {C} hC hser {N K} hK1 hrec hexit => ?_⟩
    set ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
    obtain ⟨hK_lt, hbd⟩ := cone_exit_linear_form_le_tail_diff hu hC hser hK1 hrec hexit
    have hlf := hC9 ΔS K (by omega) hK_lt.le
    rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hlf
    have hmul : |(ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| * (C₉ * (ΔS : ℝ) ^ (9 : ℕ)) ≤
        (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) * (C₉ * (ΔS : ℝ) ^ (9 : ℕ)) :=
      mul_le_mul_of_nonneg_right hbd (by positivity)
    exact le_trans hlf (le_of_le_of_eq hmul (by ring))
  · intro h_ai ε hε
    have htwo := openai_period_exponent_two_iff_two_three_log_exponent_two.mp h_ai
    obtain ⟨C_ε, hCε_pos, hbd_two⟩ := htwo ε hε
    refine ⟨C_ε, hCε_pos, fun {u} hu {C} hC hser {N K} hK1 hrec hexit => ?_⟩
    set ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
    obtain ⟨hK_lt, hbd⟩ := cone_exit_linear_form_le_tail_diff hu hC hser hK1 hrec hexit
    have hlf := hbd_two ΔS K (by omega) hK_lt.le
    have hpow_nn : 0 ≤ (ΔS : ℝ) ^ (1 + ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hmul : |(ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3| * (C_ε * (ΔS : ℝ) ^ (1 + ε)) ≤
        (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) * (C_ε * (ΔS : ℝ) ^ (1 + ε)) :=
      mul_le_mul_of_nonneg_right hbd (mul_nonneg hCε_pos.le hpow_nn)
    exact le_trans hlf (le_of_le_of_eq hmul (by ring))

/-! ## 3. `DE-0146` Certificate & Principal `#441` -/

/-- **`DE-0146` Unfiltered Shifted Supercritical Difference `abc` Witness (`0` Premises, `#441`):**
For the trajectory `u₀ = 27` at `N = 2` (`u₂ = 31`), both shifted differences
`K = 5` (`(a, b, c) = (243, 1, 244)`, `rad = 366 > 244`) and
`K = 7` (`(a, b, c) = (2187, 757, 2944)`, `rad = 104466 > 2944`) have `abc` quality `q < 1`. -/
theorem de0146_unfiltered_shifted_diff_subunity_abc_cert :
    (243 + 1 = 244 ∧ Nat.Coprime 243 1 ∧ 244 < radNat (243 * 1 * 244)) ∧
    (2187 + 757 = 2944 ∧ Nat.Coprime 2187 757 ∧ 2944 < radNat (2187 * 757 * 2944)) := by
  have hrad_sub : ∀ {n : ℕ} {S : Finset ℕ}, n ≠ 0 →
      (∀ p ∈ S, p.Prime ∧ p ∣ n) → ∏ p ∈ S, p ≤ radNat n := by
    intro n S hn hS
    unfold radNat
    have hsub : S ⊆ n.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨(hS p hp).1, (hS p hp).2, hn⟩
    exact Finset.prod_le_prod_of_subset_of_one_le hsub fun p hp _ =>
      (Nat.prime_of_mem_primeFactors hp).one_lt.le
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, ⟨by norm_num, by norm_num, ?_⟩⟩
  · have hlb := hrad_sub (n := 243 * 1 * 244) (S := {2, 3, 61}) (by norm_num) (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩)
    have hprod : ∏ p ∈ ({2, 3, 61} : Finset ℕ), p = 366 := by norm_num
    omega
  · have hlb := hrad_sub (n := 2187 * 757 * 2944) (S := {2, 3, 757}) (by norm_num) (by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩)
    have hprod : ∏ p ∈ ({2, 3, 757} : Finset ℕ), p = 4542 := by norm_num
    omega

/-- **Principal Declaration `#441` (`Track 62B`: Supercritical Joint Growth-Starvation Law,
Finite-Slice Cone-Exit Telescoping, Wu `κ = 9` / OpenAI Period Horizons, & `DE-0146`):** -/
theorem supercritical_joint_starvation_cone_exit_telescoping_and_wu_horizon :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (_hC : 0 < C)
      (_hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C),
      (∀ (N K : ℕ), padicValNat 2 (u N + 1) ≤ K →
        let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
        0 < Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) -
            ((K : ℝ) * Real.log 3 - (ΔS : ℝ) * Real.log 2) ∧
        Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) -
            ((K : ℝ) * Real.log 3 - (ΔS : ℝ) * Real.log 2) < syrValleyHarmonicTail u hu N) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        |Real.log ((u K : ℝ) + 1) / (K : ℝ) +
            ((∑ i ∈ Finset.range K, syrExp u hu i : ℕ) : ℝ) * Real.log 2 / (K : ℝ) - Real.log 3| < ε)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (_hC : 0 < C)
      (_hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) (N K : ℕ),
      let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
      (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
          Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ≤
        syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧ ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
      {C : ℝ} (_hC : 0 < C) (_hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
      {N K : ℕ}, 1 ≤ K → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
      let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
      3 ^ K < 2 ^ ΔS →
      (1 : ℝ) ≤ C₉ * (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) * (ΔS : ℝ) ^ (9 : ℕ)) ∧
    (OpenAILogTwoDivLogThreeExponentTwo → ∀ ε : ℝ, 0 < ε → ∃ C_ε : ℝ, 0 < C_ε ∧
      ∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
      {C : ℝ} (_hC : 0 < C) (_hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)
      {N K : ℕ}, 1 ≤ K → (∀ M : ℕ, N < M → u N + 2 ≤ u M) →
      let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
      3 ^ K < 2 ^ ΔS →
      (1 : ℝ) ≤ C_ε * (syrValleyHarmonicTail u hu N - syrValleyHarmonicTail u hu (N + K)) * (ΔS : ℝ) ^ (1 + ε)) ∧
    ((243 + 1 = 244 ∧ Nat.Coprime 243 1 ∧ 244 < radNat (243 * 1 * 244)) ∧
     (2187 + 757 = 2944 ∧ Nat.Coprime 2187 757 ∧ 2944 < radNat (2187 * 757 * 2944))) :=
  ⟨fun {_u} hu {_C} hC hser => supercritical_two_sided_log_growth_starvation_law hu hC hser,
   fun {_u} hu {_C} hC hser N K => supercritical_finite_slice_valley_tail_telescoping hu hC hser N K,
   supercritical_cone_exit_wu_kappa9_and_openai_period_horizons.1,
   supercritical_cone_exit_wu_kappa9_and_openai_period_horizons.2,
   de0146_unfiltered_shifted_diff_subunity_abc_cert⟩

end CollatzAnalytic.SupercriticalConeExitTelescopingAndWuPeriodHorizonCore

-- APAF Bioinformatics | SupercriticalConeExitTelescopingAndWuPeriodHorizonCore.lean | Approved | 2026-12-16
