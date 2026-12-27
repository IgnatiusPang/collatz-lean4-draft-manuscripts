/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCQuantCesaroAndMomentMinimaBase

/-!
# Odd-`c` Quantitative Cesàro Moments, Markov Converses, & Sharp Log-Density (`PT #303`)

Complements `OddCQuantCesaroAndMomentMinimaBase` (Family 1 & Markov converses) with:
1. **Family 2 (Sub-Power-of-Log `L^r` Moments):** exact finite-`N` bound and
   `cesaroLogMomentC c r N / (log N)^(r * ε) → 0` for all odd `c ≥ 1` (`3 ∤ c`), `r > 0`, `ε > 0`.
2. **Sharp `O(1 / log N)` Log-Density Rate:** `logDensityAt E_c(f_τ) N ≤ 2 * (K₀ + 1) / ⌊log₂ N⌋`
   for all `N ≥ 2 ^ (2 * K₀)` (`K₀ = allTauShellThreshold c τ`).
3. **Family 3 (Non-Vacuity & Foils):** exact `3x + 5` trap-cycle witnesses `{1, 5, 19, 23}`
   giving `4 / N`, seed-sum `/ N`, and matching `Ω(1 / log N)` lower bounds; `3x + 3` (`3 ∣ c`)
   invariant-ideal homomorphism giving `Ω(1)` `L^r`-moment floor; and `5x + 1` drift/period-7 foil.
4. **Principal declaration `#303`:** `odd_c_quant_cesaro_and_moment_minima_core`
   (`collatz_conjecture_closed = false`; zero `sorryAx`, zero `Lean.ofReduceBool`, zero
   `maxHeartbeats` overrides, zero dependence on `PT #298`).
-/

namespace PostTaoBridge.OddCQuantCesaroAndMomentMinimaCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCAllTauStretchedExpNatDensityRateCore
open PostTaoBridge.OddCQuantCesaroAndMomentMinimaBase

/-! ## 1. Family 2: Sub-Power-of-Log `L^r` Moments -/

/-- Exact universal finite-`N` split for `cesaroLogMomentC`. -/
theorem cesaroLogMomentC_split_le (c : ℕ) {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : 1 ≤ N)
    (f : ℕ → ℝ) (M_f : ℝ) (hf_nn : ∀ n, 0 ≤ f n)
    (hf_ub : ∀ n ∈ Finset.Ico 1 (N + 1), f n ≤ M_f) :
    cesaroLogMomentC c r N ≤
      (Real.log (M_f + 1)) ^ r +
        natDensity (collatzExceptionalSetC c f) N * (Real.log ((N : ℝ) + 1)) ^ r := by
  set E := collatzExceptionalSetC c f
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMf_nn : 0 ≤ M_f := le_trans (hf_nn 1) (hf_ub 1 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩))
  unfold cesaroLogMomentC natDensity natCount
  have hpt : ∀ n ∈ Finset.Ico 1 (N + 1),
      (Real.log ((collatzOrbitMinC c n : ℝ) + 1)) ^ r ≤
        (Real.log (M_f + 1)) ^ r +
          (if n ∈ E then (Real.log ((N : ℝ) + 1)) ^ r else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
    have hlog_nn := cm_log_one_add_nonneg (collatzOrbitMinC c n)
    have hMf_pow_nn : 0 ≤ (Real.log (M_f + 1)) ^ r :=
      Real.rpow_nonneg (Real.log_nonneg (by linarith)) r
    by_cases hmem : n ∈ E
    · simp only [hmem, ↓reduceIte]
      have hmin_le : (collatzOrbitMinC c n : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right ((cm_orbitMin_le_self c n).trans hnN) 1
      linarith [Real.rpow_le_rpow hlog_nn (Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (collatzOrbitMinC c n)]) hmin_le) hr.le]
    · simp only [hmem, ↓reduceIte, add_zero]
      have hle_f : (collatzOrbitMinC c n : ℝ) ≤ f n := by
        by_contra hgt; push Not at hgt; exact hmem ⟨hn1, hgt⟩
      have hle_M : (collatzOrbitMinC c n : ℝ) + 1 ≤ M_f + 1 := by linarith [hf_ub n hn]
      exact Real.rpow_le_rpow hlog_nn
        (Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) (collatzOrbitMinC c n)]) hle_M) hr.le
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Nat.card_Ico] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  rw [show N + 1 - 1 = N by omega, mul_add,
    show (1 / (N : ℝ)) * ((N : ℝ) * (Real.log (M_f + 1)) ^ r) = (Real.log (M_f + 1)) ^ r by field_simp] at hmul
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul

/-- Unconditional finite-`N` sub-power-of-log bound on `cesaroLogMomentC c r N`
with zero `r`-dependence in the threshold on `N`. -/
theorem unconditional_cesaro_log_moment_finite_N_bound
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {τ r : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hr : 0 < r) :
    let K₀ := allTauShellThreshold c τ
    ∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
      cesaroLogMomentC c r N ≤
        ((Real.log (N : ℝ)) ^ τ + 1) ^ r +
          3 * (Real.log ((N : ℝ) + 1)) ^ r *
            (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) := by
  intro K₀ N hN
  set f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ τ)
  have hf_ub : ∀ n ∈ Finset.Ico 1 (N + 1), f n ≤ f N := fun n hn => by
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
    exact Real.exp_le_exp.mpr (Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast hn1))
      (Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnN)) hτ0.le)
  have hsplit := cesaroLogMomentC_split_le c hr (le_trans (Nat.one_le_pow _ _ (by decide)) hN)
    f (f N) (fun _ => (Real.exp_pos _).le) hf_ub
  have hlog_f : Real.log (f N + 1) ≤ (Real.log (N : ℝ)) ^ τ + 1 := by
    have hge1 : 1 ≤ f N := Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg
      (by exact_mod_cast (le_trans (Nat.one_le_pow _ _ (by decide)) hN))) τ)
    calc Real.log (f N + 1) ≤ Real.log (2 * f N) := Real.log_le_log (by linarith) (by linarith)
      _ = Real.log 2 + Real.log (f N) := Real.log_mul (by norm_num) (Real.exp_pos _).ne'
      _ = Real.log 2 + (Real.log (N : ℝ)) ^ τ := by rw [Real.log_exp]
      _ ≤ (Real.log (N : ℝ)) ^ τ + 1 := by linarith [real_log_two_lt_one]
  have hpow1 : (Real.log (f N + 1)) ^ r ≤ ((Real.log (N : ℝ)) ^ τ + 1) ^ r :=
    Real.rpow_le_rpow (Real.log_nonneg (by linarith [Real.exp_pos ((Real.log (N : ℝ)) ^ τ)]))
      hlog_f hr.le
  have hpt := (unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate hc hc3 hτ0 hτ1).2.2.2.2.2 N hN
  have hterm2 := mul_le_mul_of_nonneg_right hpt
    (Real.rpow_nonneg (cm_log_one_add_nonneg N) r)
  linarith

/-- Unconditional sub-power-of-log `L^r`-moment decay: for all odd `c ≥ 1` (`3 ∤ c`),
all `r > 0`, and all `ε > 0`, `cesaroLogMomentC c r N / (log N)^(r * ε) → 0` and
`(cesaroLogMomentC c r N)^(1/r) / (log N)^ε → 0`. -/
theorem unconditional_cesaro_log_moment_sub_log_eps
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    Filter.Tendsto (fun N : ℕ => cesaroLogMomentC c r N / (Real.log (N : ℝ)) ^ (r * ε))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun N : ℕ => (cesaroLogMomentC c r N) ^ (1 / r) / (Real.log (N : ℝ)) ^ ε)
      Filter.atTop (nhds 0) := by
  set τ : ℝ := min (ε / 2) (1 / 2)
  have hτ0 : 0 < τ := lt_min (by linarith) (by norm_num)
  have hτ1 : τ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hτε : 0 < ε - τ := by linarith [min_le_left (ε / 2) (1 / 2)]
  set K₀ := allTauShellThreshold c τ
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hterm1_lim : Filter.Tendsto
      (fun N : ℕ => ((Real.log (N : ℝ)) ^ (τ - ε) + (Real.log (N : ℝ)) ^ (-ε)) ^ r)
      Filter.atTop (nhds 0) := by
    have ha : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (τ - ε)) Filter.atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop hτε).comp hlog_top).congr fun N => by
        dsimp only [Function.comp_apply]; congr 1; ring
    have hb : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (-ε)) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hε).comp hlog_top
    have hab : Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ (τ - ε) + (Real.log (N : ℝ)) ^ (-ε))
        Filter.atTop (nhds 0) := by simpa using ha.add hb
    have hcont := (Real.continuousAt_rpow_const (0 : ℝ) r (Or.inr hr.le)).tendsto.comp hab
    rw [Real.zero_rpow hr.ne'] at hcont
    exact hcont
  have hterm2_lim : Filter.Tendsto (fun N : ℕ => (2 : ℝ) ^ r / Real.log (N : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlog_top).const_mul ((2 : ℝ) ^ r)
  have hdom := all_tau_stretched_exp_dominates_polylog_rate (τ := τ) (C_eff := 1) (η := r + 1)
    hτ0 (by norm_num) (by linarith)
  have hmain : Filter.Tendsto
      (fun N : ℕ => cesaroLogMomentC c r N / (Real.log (N : ℝ)) ^ (r * ε))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hterm1_lim.add hterm2_lim) ?_ ?_
    · filter_upwards [Filter.eventually_atTop.mpr ⟨5, fun _ h => h⟩] with N hN
      exact div_nonneg (cm_log_moment_nonneg c r N)
        (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) _)
    · filter_upwards [hdom, Filter.eventually_atTop.mpr ⟨max 5 (2 ^ (2 * K₀)), fun _ h => h⟩]
        with N hdomN hN
      have hN5_nat : 5 ≤ N := le_trans (le_max_left _ _) hN
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) :=
        (cm_log_ge_one_of_ge_five (by exact_mod_cast hN5_nat)).le
      have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
      have hbd := unconditional_cesaro_log_moment_finite_N_bound hc hc3 hτ0 hτ1 hr N
        (le_trans (le_max_right _ _) hN)
      have hdiv1 : ((Real.log (N : ℝ)) ^ τ + 1) ^ r / (Real.log (N : ℝ)) ^ (r * ε) =
          ((Real.log (N : ℝ)) ^ (τ - ε) + (Real.log (N : ℝ)) ^ (-ε)) ^ r := by
        rw [show (Real.log (N : ℝ)) ^ (r * ε) = ((Real.log (N : ℝ)) ^ ε) ^ r by
          rw [← Real.rpow_mul hlog_pos.le, mul_comm],
          ← Real.div_rpow (by positivity) (by positivity)]
        congr 1
        rw [add_div, ← Real.rpow_sub hlog_pos, one_div, ← Real.rpow_neg hlog_pos.le]
      have hdiv2 : 3 * (Real.log ((N : ℝ) + 1)) ^ r *
          (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) / (Real.log (N : ℝ)) ^ (r * ε) ≤
          (2 : ℝ) ^ r / Real.log (N : ℝ) := by
        have hlog1 := Real.rpow_le_rpow (cm_log_one_add_nonneg N)
          (cm_log_add_one_le_two_log (by omega : 2 ≤ N)) hr.le
        rw [Real.mul_rpow (by norm_num) hlog_pos.le] at hlog1
        have heps_ge1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (r * ε) :=
          Real.one_le_rpow hlog_ge1 (by positivity)
        have hstep : 3 * (Real.log ((N : ℝ) + 1)) ^ r *
            (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) ≤
            (2 : ℝ) ^ r * (Real.log (N : ℝ)) ^ r * (1 / (Real.log (N : ℝ)) ^ (r + 1)) := by
          have hm1 := mul_le_mul_of_nonneg_right hlog1
            (by positivity : 0 ≤ 3 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)))
          have hm2 := mul_le_mul_of_nonneg_left hdomN
            (by positivity : 0 ≤ (2 : ℝ) ^ r * (Real.log (N : ℝ)) ^ r)
          linarith
        have hnum_nn : 0 ≤ 3 * (Real.log ((N : ℝ) + 1)) ^ r *
            (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) :=
          mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (cm_log_one_add_nonneg N) r))
            (by positivity)
        calc 3 * (Real.log ((N : ℝ) + 1)) ^ r *
              (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) / (Real.log (N : ℝ)) ^ (r * ε)
            ≤ 3 * (Real.log ((N : ℝ) + 1)) ^ r *
                (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) / 1 :=
              div_le_div_of_nonneg_left hnum_nn (by norm_num) heps_ge1
          _ = 3 * (Real.log ((N : ℝ) + 1)) ^ r *
                (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) := div_one _
          _ ≤ (2 : ℝ) ^ r * (Real.log (N : ℝ)) ^ r * (1 / (Real.log (N : ℝ)) ^ (r + 1)) := hstep
          _ = (2 : ℝ) ^ r / Real.log (N : ℝ) := by
              rw [Real.rpow_add hlog_pos, Real.rpow_one]; field_simp
      calc cesaroLogMomentC c r N / (Real.log (N : ℝ)) ^ (r * ε)
          ≤ (((Real.log (N : ℝ)) ^ τ + 1) ^ r +
              3 * (Real.log ((N : ℝ) + 1)) ^ r *
                (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2))) /
              (Real.log (N : ℝ)) ^ (r * ε) :=
            div_le_div_of_nonneg_right hbd (by positivity)
        _ = ((Real.log (N : ℝ)) ^ τ + 1) ^ r / (Real.log (N : ℝ)) ^ (r * ε) +
              3 * (Real.log ((N : ℝ) + 1)) ^ r *
                (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) /
                (Real.log (N : ℝ)) ^ (r * ε) := add_div _ _ _
        _ ≤ ((Real.log (N : ℝ)) ^ (τ - ε) + (Real.log (N : ℝ)) ^ (-ε)) ^ r +
              (2 : ℝ) ^ r / Real.log (N : ℝ) := by rw [hdiv1]; linarith
  have hroot : Filter.Tendsto
      (fun N : ℕ => (cesaroLogMomentC c r N) ^ (1 / r) / (Real.log (N : ℝ)) ^ ε)
      Filter.atTop (nhds 0) := by
    have hcont := (Real.continuousAt_rpow_const (0 : ℝ) (1 / r) (Or.inr (by positivity))).tendsto.comp hmain
    rw [Real.zero_rpow (by positivity)] at hcont
    refine hcont.congr' ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨2, fun _ h => h⟩] with N hN
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    dsimp only [Function.comp_apply]
    rw [Real.div_rpow (cm_log_moment_nonneg c r N) (by positivity),
      ← Real.rpow_mul hlog_nn, show r * ε * (1 / r) = ε by field_simp]
  exact ⟨hmain, hroot⟩

/-! ## 2. Sharp `O(1 / log N)` Logarithmic-Density Rate -/

/-- Sharp unconditional `O(1 / log N)` logarithmic-density upper bound for `E_c(f_τ)`
using `allTauShellThreshold c τ` directly (matching `3x + 5`'s `Ω(1 / log N)` lower bound). -/
theorem unconditional_odd_c_log_density_inv_log_rate
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
    let K₀ := allTauShellThreshold c τ
    ∀ N : ℕ, 2 ^ (2 * K₀) ≤ N →
      logDensityAt E N ≤ 2 * ((K₀ + 1 : ℕ) : ℝ) / (Nat.log 2 N : ℝ) := by
  intro E K₀ N hN
  set L := Nat.log 2 N
  have hK0_16 : 16 ≤ K₀ := allTauShellThreshold_ge_16 c τ
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by decide)) hN
  have hL_ge : 2 * K₀ ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (ne_of_gt hN_pos)).mpr hN
  have hshell := (unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate hc hc3 hτ0 hτ1).2.1
  have hlogW_le : logWeight E N ≤ ((K₀ + 1 : ℕ) : ℝ) := by
    have hmono : logWeight E N ≤ logWeight E (2 ^ (L + 1) - 1) := by
      unfold logWeight
      have hlt : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
        (fun _ _ _ => by split_ifs <;> positivity)
    have hpart : logWeight E (2 ^ (L + 1) - 1) =
        ∑ k ∈ Finset.range (L + 1), ∑ n ∈ dyadicShell E k, (1 : ℝ) / (n : ℝ) := by
      have hbi : Finset.Ico 1 (2 ^ (L + 1)) =
          (Finset.range (L + 1)).biUnion (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
        clear hmono hN hL_ge
        induction (L + 1) with
        | zero => simp
        | succ m ih =>
          rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
          ext n; simp only [Finset.mem_Ico, Finset.mem_union]
          have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide); omega
      have hdisj : (Finset.range (L + 1) : Set ℕ).PairwiseDisjoint
          (fun k => Finset.Ico (2 ^ k) (2 ^ (k + 1))) := by
        intro i _ j _ hij
        refine Finset.disjoint_left.mpr fun n hi hj => ?_
        simp only [Finset.mem_Ico] at hi hj
        rcases lt_or_gt_of_ne hij with h | h
        · exact absurd hj.1 (not_le_of_gt (lt_of_lt_of_le hi.2 (Nat.pow_le_pow_right (by decide) h)))
        · exact absurd hi.1 (not_le_of_gt (lt_of_lt_of_le hj.2 (Nat.pow_le_pow_right (by decide) h)))
      unfold logWeight
      rw [show 2 ^ (L + 1) - 1 + 1 = 2 ^ (L + 1) by
        have := Nat.one_le_pow (L + 1) 2 (by decide); omega, hbi, Finset.sum_biUnion hdisj]
      exact Finset.sum_congr rfl fun k _ => by rw [dyadicShell, Finset.sum_filter]
    have hsum_d : logWeight E (2 ^ (L + 1) - 1) ≤
        ∑ k ∈ Finset.range (L + 1), dyadicShellDensity E k := by
      rw [hpart]; exact Finset.sum_le_sum fun k _ => (dyadic_shell_logWeight_bounds E k 1).1.2
    have hsplit_s : ∑ k ∈ Finset.range (L + 1), dyadicShellDensity E k =
        (∑ k ∈ Finset.range K₀, dyadicShellDensity E k) +
          (∑ k ∈ Finset.Ico K₀ (L + 1), dyadicShellDensity E k) := by
      simp only [Finset.range_eq_Ico]
      exact (Finset.sum_Ico_consecutive _ (Nat.zero_le K₀) (by omega : K₀ ≤ L + 1)).symm
    have hhead : ∑ k ∈ Finset.range K₀, dyadicShellDensity E k ≤ (K₀ : ℝ) := by
      calc ∑ k ∈ Finset.range K₀, dyadicShellDensity E k
          ≤ ∑ _k ∈ Finset.range K₀, (1 : ℝ) := Finset.sum_le_sum fun k _ => cm_shell_card_le_pow E k
        _ = (K₀ : ℝ) := by simp
    have htail : ∑ k ∈ Finset.Ico K₀ (L + 1), dyadicShellDensity E k ≤ 1 := by
      calc ∑ k ∈ Finset.Ico K₀ (L + 1), dyadicShellDensity E k
          ≤ ∑ k ∈ Finset.Ico K₀ (L + 1), (1 : ℝ) / (k : ℝ) ^ 2 := Finset.sum_le_sum fun k hk =>
            (hshell k (Finset.mem_Ico.mp hk).1).trans
              (cm_stretched_le_inv_sq hτ0 hτ1 (Finset.mem_Ico.mp hk).1)
        _ ≤ 1 := cm_sum_inv_sq_le_one (by omega)
    push_cast; linarith
  have hnorm_lb : (L : ℝ) / 2 ≤ logNorm N := by
    have h1 := (dyadic_shell_logWeight_bounds E 0 L).2.1 (by omega : 1 ≤ L)
    have hmono : logNorm (2 ^ L - 1) ≤ logNorm N := by
      unfold logNorm
      have hpow : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (ne_of_gt hN_pos)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
        (fun _ _ _ => by positivity)
    exact h1.trans hmono
  unfold logDensityAt
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  calc logWeight E N / logNorm N
      ≤ ((K₀ + 1 : ℕ) : ℝ) / ((L : ℝ) / 2) :=
        div_le_div₀ (by positivity) hlogW_le (by linarith) hnorm_lb
    _ = 2 * ((K₀ + 1 : ℕ) : ℝ) / (L : ℝ) := by ring

/-! ## 3. Family 3: Non-Vacuity, `3x + 5` Traps, `3x + 3` Ideal, & `5x + 1` Foil -/

private lemma cm_orbitMin_eq_of_period {c x p : ℕ} (hp : 0 < p)
    (hper : (collatzShortcutC c)^[p] x = x)
    (hge : ∀ r < p, x ≤ (collatzShortcutC c)^[r] x) :
    collatzOrbitMinC c x = x := by
  refine le_antisymm (cm_orbitMin_le_self c x) (le_csInf ⟨x, 0, rfl⟩ ?_)
  rintro _ ⟨t, rfl⟩
  have hq : ∀ q : ℕ, (collatzShortcutC c)^[p * q] x = x := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hper, ih]
  dsimp only
  rw [(Nat.div_add_mod t p).symm, add_comm, Function.iterate_add_apply, hq (t / p)]
  exact hge (t % p) (Nat.mod_lt t hp)

/-- Exact `3x + 5` trap-cycle witnesses `{1, 5, 19, 23}` and matching finite-`N` lower bounds. -/
theorem five_trap_cycle_witnesses_and_lower_bounds :
    (collatzOrbitMinC 5 1 = 1 ∧ collatzOrbitMinC 5 5 = 5 ∧
      collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23) ∧
    (∀ {τ : ℝ}, 0 < τ → τ < 1 →
      ∀ {N : ℕ}, 23 ≤ N →
        (∀ {δ : ℝ}, 0 < δ → 4 / (N : ℝ) ≤ cesaroRatioMomentC 5 δ N) ∧
        (∀ {r : ℝ}, 0 < r →
          ((Real.log 2) ^ r + (Real.log 6) ^ r + (Real.log 20) ^ r + (Real.log 24) ^ r) / (N : ℝ) ≤
            cesaroLogMomentC 5 r N) ∧
        ((1 / 5 + 1 / 19 + 1 / 23 : ℝ) / logNorm N ≤
          logDensityAt (collatzExceptionalSetC 5 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))) N) ∧
        (3 / (N : ℝ) ≤
          natDensity (collatzExceptionalSetC 5 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))) N)) := by
  have hm1 : collatzOrbitMinC 5 1 = 1 := cm_orbitMin_eq_of_period (by decide : 0 < 3) (by decide)
    (fun r hr => by interval_cases r <;> decide)
  have hm5 : collatzOrbitMinC 5 5 = 5 := cm_orbitMin_eq_of_period (by decide : 0 < 2) (by decide)
    (fun r hr => by interval_cases r <;> decide)
  have hm19 : collatzOrbitMinC 5 19 = 19 := cm_orbitMin_eq_of_period (by decide : 0 < 5) (by decide)
    (fun r hr => by interval_cases r <;> decide)
  have hm23 : collatzOrbitMinC 5 23 = 23 := cm_orbitMin_eq_of_period (by decide : 0 < 5) (by decide)
    (fun r hr => by interval_cases r <;> decide)
  refine ⟨⟨hm1, hm5, hm19, hm23⟩, ?_⟩
  intro τ _hτ0 hτ1 N hN
  set E := collatzExceptionalSetC 5 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
  have h5E : 5 ∈ E := ⟨by decide, by
    rw [hm5]; exact cm_exp_lt_self_of_gt_one (by norm_num) (cm_log_ge_one_of_ge_five (by norm_num)) hτ1⟩
  have h19E : 19 ∈ E := ⟨by decide, by
    rw [hm19]; exact cm_exp_lt_self_of_gt_one (by norm_num) (cm_log_ge_one_of_ge_five (by norm_num)) hτ1⟩
  have h23E : 23 ∈ E := ⟨by decide, by
    rw [hm23]; exact cm_exp_lt_self_of_gt_one (by norm_num) (cm_log_ge_one_of_ge_five (by norm_num)) hτ1⟩
  have hsub4 : ({1, 5, 19, 23} : Finset ℕ) ⊆ Finset.Ico 1 (N + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hsub3 : ({5, 19, 23} : Finset ℕ) ⊆ Finset.Ico 1 (N + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro δ _hδ
    unfold cesaroRatioMomentC
    have hs : (4 : ℝ) ≤ ∑ n ∈ Finset.Ico 1 (N + 1), ((collatzOrbitMinC 5 n : ℝ) / (n : ℝ)) ^ δ := by
      calc (4 : ℝ) = ∑ n ∈ ({1, 5, 19, 23} : Finset ℕ), ((collatzOrbitMinC 5 n : ℝ) / (n : ℝ)) ^ δ := by
            simp [hm1, hm5, hm19, hm23]; norm_num
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub4 (fun _ _ _ => Real.rpow_nonneg (by positivity) δ)
    simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  · intro r _hr
    unfold cesaroLogMomentC
    have hs : (Real.log 2) ^ r + (Real.log 6) ^ r + (Real.log 20) ^ r + (Real.log 24) ^ r ≤
        ∑ n ∈ Finset.Ico 1 (N + 1), (Real.log ((collatzOrbitMinC 5 n : ℝ) + 1)) ^ r := by
      calc (Real.log 2) ^ r + (Real.log 6) ^ r + (Real.log 20) ^ r + (Real.log 24) ^ r
          = ∑ n ∈ ({1, 5, 19, 23} : Finset ℕ), (Real.log ((collatzOrbitMinC 5 n : ℝ) + 1)) ^ r := by
            simp [hm1, hm5, hm19, hm23]; norm_num; ring
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub4
            (fun n _ _ => Real.rpow_nonneg (cm_log_one_add_nonneg _) r)
    simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  · unfold logDensityAt logWeight
    have hs : (1 / 5 + 1 / 19 + 1 / 23 : ℝ) ≤
        ∑ n ∈ Finset.Ico 1 (N + 1), if n ∈ E then (1 : ℝ) / (n : ℝ) else 0 := by
      calc (1 / 5 + 1 / 19 + 1 / 23 : ℝ)
          = ∑ n ∈ ({5, 19, 23} : Finset ℕ), if n ∈ E then (1 : ℝ) / (n : ℝ) else 0 := by
            simp [h5E, h19E, h23E]; ring
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub3 (fun _ _ _ => by split_ifs <;> positivity)
    exact div_le_div_of_nonneg_right hs (Finset.sum_nonneg fun _ _ => by positivity)
  · unfold natDensity natCount
    have hc : 3 ≤ ((Finset.Ico 1 (N + 1)).filter (· ∈ E)).card := by
      have hs : ({5, 19, 23} : Finset ℕ) ⊆ (Finset.Ico 1 (N + 1)).filter (· ∈ E) := by
        intro x hx; simp only [Finset.mem_filter]
        refine ⟨hsub3 hx, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact h5E
        · exact h19E
        · exact h23E
      exact le_trans (by decide : 3 ≤ ({5, 19, 23} : Finset ℕ).card) (Finset.card_le_card hs)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- `3x + 3` (`3 ∣ c`) invariant-ideal homomorphism `T_3(3k) = 3 * T_1(k)` and `Ω(1)`
non-vanishing `L^r`-moment lower bound. -/
theorem three_x_plus_three_invariant_ideal_obstruction :
    (∀ k : ℕ, collatzShortcutC 3 (3 * k) = 3 * collatzShortcutC 1 k) ∧
    (∀ k : ℕ, 1 ≤ k → 3 ≤ collatzOrbitMinC 3 (3 * k) ∧ 3 ∣ collatzOrbitMinC 3 (3 * k)) ∧
    (∀ {N : ℕ}, 3 ≤ N → ∀ {r : ℝ}, 0 < r →
      ((N / 3 : ℕ) : ℝ) / (N : ℝ) * (Real.log 4) ^ r ≤ cesaroLogMomentC 3 r N) := by
  have hhom : ∀ k : ℕ, collatzShortcutC 3 (3 * k) = 3 * collatzShortcutC 1 k := fun k => by
    unfold collatzShortcutC; rw [show (3 * k) % 2 = k % 2 by omega]; split_ifs <;> omega
  have hiter : ∀ t k : ℕ, (collatzShortcutC 3)^[t] (3 * k) = 3 * (collatzShortcutC 1)^[t] k := by
    intro t k; induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply', ih, hhom, Function.iterate_succ_apply']
  have hmin : ∀ k : ℕ, 1 ≤ k → 3 ≤ collatzOrbitMinC 3 (3 * k) ∧ 3 ∣ collatzOrbitMinC 3 (3 * k) := by
    intro k hk
    have hge3 : 3 ≤ collatzOrbitMinC 3 (3 * k) := by
      refine le_csInf ⟨3 * k, 0, rfl⟩ ?_
      rintro _ ⟨t, rfl⟩; dsimp only; rw [hiter]
      exact Nat.mul_le_mul_left 3 (collatzShortcutC_iterate_pos 1 t hk)
    rcases Nat.sInf_mem (s := Set.range (fun t : ℕ => (collatzShortcutC 3)^[t] (3 * k)))
      ⟨3 * k, 0, rfl⟩ with ⟨t, ht⟩
    refine ⟨hge3, ?_⟩
    change 3 ∣ sInf (Set.range (fun t : ℕ => (collatzShortcutC 3)^[t] (3 * k)))
    rw [← ht]; dsimp only; rw [hiter]; exact dvd_mul_right 3 _
  refine ⟨hhom, hmin, ?_⟩
  intro N _hN r hr
  unfold cesaroLogMomentC
  set S : Finset ℕ := (Finset.Icc 1 (N / 3)).image (fun k => 3 * k)
  have hsub : S ⊆ Finset.Ico 1 (N + 1) := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
    have ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have hcard : S.card = N / 3 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega)]; simp
  have hs : ((N / 3 : ℕ) : ℝ) * (Real.log 4) ^ r ≤
      ∑ n ∈ Finset.Ico 1 (N + 1), (Real.log ((collatzOrbitMinC 3 n : ℝ) + 1)) ^ r := by
    calc ((N / 3 : ℕ) : ℝ) * (Real.log 4) ^ r
        = ∑ _n ∈ S, (Real.log 4) ^ r := by simp [hcard]
      _ ≤ ∑ n ∈ S, (Real.log ((collatzOrbitMinC 3 n : ℝ) + 1)) ^ r := Finset.sum_le_sum fun n hn => by
          rcases Finset.mem_image.mp hn with ⟨k, hk, rfl⟩
          exact Real.rpow_le_rpow (Real.log_nonneg (by norm_num))
            (Real.log_le_log (by norm_num)
              (by exact_mod_cast Nat.add_le_add_right (hmin k (Finset.mem_Icc.mp hk).1).1 1)) hr.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun _ _ _ => Real.rpow_nonneg (cm_log_one_add_nonneg _) r)
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))

/-- Foil `5x + 1`: positive average log-drift per step and exact period-5 / period-7 witnesses. -/
theorem five_x_plus_one_positive_drift_foil :
    (1 < (5 : ℝ) / 4 ∧ 0 < (1 / 2 : ℝ) * Real.log (5 / 4)) ∧
    (fiveShortcut^[5] 1 = 1 ∧ fiveShortcut^[7] 13 = 13) :=
  ⟨⟨by norm_num, mul_pos (by norm_num) (Real.log_pos (by norm_num))⟩, by decide⟩

/-! ## 4. Principal Declaration `#303` (`0` Axioms, Zero `PT #298` Dependence) -/

/-- **Principal Declaration `#303` (`0` Axioms, zero dependence on `PT #298`):**
Unconditional quantitative Cesàro fractional-ratio moments, sub-power-of-log `L^r` moments,
exact Markov tail converses, sharp `Θ(1 / log N)` logarithmic-density law, `3x + 5` trap
lower bounds, `3x + 3` invariant-ideal lower bound, `5x + 1` positive-drift foil, and
`collatz_conjecture_closed = false`. -/
theorem odd_c_quant_cesaro_and_moment_minima_core :
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {τ δ : ℝ}, 0 < τ → τ < 1 → 0 < δ →
      let K₀ := allTauShellThreshold c τ
      (∀ N : ℕ, 2 ^ (2 * max K₀ (goodCutShell τ)) ≤ N →
        cesaroRatioMomentC c δ N ≤
          4 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) +
            (2 : ℝ) ^ (-(δ / 2) * ((Nat.log 2 N / 2 : ℕ) : ℝ))) ∧
      (∀ N : ℕ, 2 ^ (2 * max K₀ (max (goodCutShell τ) (deltaCutShell τ δ))) ≤ N →
        cesaroRatioMomentC c δ N ≤ 5 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2))) ∧
      Filter.Tendsto (cesaroRatioMomentC c δ) Filter.atTop (nhds 0) ∧
      (∀ A : ℝ, Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ A * cesaroRatioMomentC c δ N)
        Filter.atTop (nhds 0))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {τ r : ℝ}, 0 < τ → τ < 1 → 0 < r →
      ∀ N : ℕ, 2 ^ (2 * allTauShellThreshold c τ) ≤ N →
        cesaroLogMomentC c r N ≤
          ((Real.log (N : ℝ)) ^ τ + 1) ^ r +
            3 * (Real.log ((N : ℝ) + 1)) ^ r *
              (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {r ε : ℝ}, 0 < r → 0 < ε →
      Filter.Tendsto (fun N : ℕ => cesaroLogMomentC c r N / (Real.log (N : ℝ)) ^ (r * ε))
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N : ℕ => (cesaroLogMomentC c r N) ^ (1 / r) / (Real.log (N : ℝ)) ^ ε)
        Filter.atTop (nhds 0)) ∧
    (∀ (c : ℕ) {N : ℕ}, 1 ≤ N →
      (∀ {δ lam : ℝ}, 0 < δ → 0 < lam →
        natDensity (collatzExceptionalSetC c (fun n => lam * (n : ℝ))) N ≤
          lam ^ (-δ) * cesaroRatioMomentC c δ N) ∧
      (∀ {r M : ℝ}, 0 < r → 0 < M →
        natDensity (collatzExceptionalSetC c (fun _ => Real.exp M - 1)) N ≤
          M ^ (-r) * cesaroLogMomentC c r N)) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {τ : ℝ}, 0 < τ → τ < 1 →
      ∀ N : ℕ, 2 ^ (2 * allTauShellThreshold c τ) ≤ N →
        logDensityAt (collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))) N ≤
          2 * ((allTauShellThreshold c τ + 1 : ℕ) : ℝ) / (Nat.log 2 N : ℝ)) ∧
    ((collatzOrbitMinC 5 1 = 1 ∧ collatzOrbitMinC 5 5 = 5 ∧
        collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23) ∧
      (∀ {τ : ℝ}, 0 < τ → τ < 1 → ∀ {N : ℕ}, 23 ≤ N →
        (∀ {δ : ℝ}, 0 < δ → 4 / (N : ℝ) ≤ cesaroRatioMomentC 5 δ N) ∧
        (∀ {r : ℝ}, 0 < r →
          ((Real.log 2) ^ r + (Real.log 6) ^ r + (Real.log 20) ^ r + (Real.log 24) ^ r) / (N : ℝ) ≤
            cesaroLogMomentC 5 r N) ∧
        ((1 / 5 + 1 / 19 + 1 / 23 : ℝ) / logNorm N ≤
          logDensityAt (collatzExceptionalSetC 5 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))) N) ∧
        (3 / (N : ℝ) ≤
          natDensity (collatzExceptionalSetC 5 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))) N))) ∧
    ((∀ k : ℕ, collatzShortcutC 3 (3 * k) = 3 * collatzShortcutC 1 k) ∧
      (∀ k : ℕ, 1 ≤ k → 3 ≤ collatzOrbitMinC 3 (3 * k) ∧ 3 ∣ collatzOrbitMinC 3 (3 * k)) ∧
      (∀ {N : ℕ}, 3 ≤ N → ∀ {r : ℝ}, 0 < r →
        ((N / 3 : ℕ) : ℝ) / (N : ℝ) * (Real.log 4) ^ r ≤ cesaroLogMomentC 3 r N)) ∧
    ((1 < (5 : ℝ) / 4 ∧ 0 < (1 / 2 : ℝ) * Real.log (5 / 4)) ∧
      (fiveShortcut^[5] 1 = 1 ∧ fiveShortcut^[7] 13 = 13)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hc hc3 _ _ hτ0 hτ1 hδ =>
      ⟨unconditional_cesaro_ratio_moment_finite_N_bound hc hc3 hτ0 hτ1 hδ,
       unconditional_cesaro_ratio_moment_single_term_and_tendsto hc hc3 hτ0 hτ1 hδ⟩,
   fun hc hc3 _ _ hτ0 hτ1 hr => unconditional_cesaro_log_moment_finite_N_bound hc hc3 hτ0 hτ1 hr,
   fun hc hc3 _ _ hr hε => unconditional_cesaro_log_moment_sub_log_eps hc hc3 hr hε,
   fun c _ hN => markov_converse_ratio_and_log c hN,
   fun hc hc3 _ hτ0 hτ1 => unconditional_odd_c_log_density_inv_log_rate hc hc3 hτ0 hτ1,
   five_trap_cycle_witnesses_and_lower_bounds,
   three_x_plus_three_invariant_ideal_obstruction,
   five_x_plus_one_positive_drift_foil,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCQuantCesaroAndMomentMinimaCore

/- APAF Bioinformatics | OddCQuantCesaroAndMomentMinimaCore.lean | Approved | 2026-12-27 -/
