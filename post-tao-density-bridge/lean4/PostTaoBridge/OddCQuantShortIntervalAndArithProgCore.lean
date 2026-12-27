/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCQuantShortIntervalAndArithProgBase
import PostTaoBridge.OddCQuantCesaroAndMomentMinimaCore
import PostTaoBridge.OddCSlowGrowthQuantNatDensityRateCore

/-!
# Odd-`c` Arithmetic-Progression, Short-Interval, & Maximal-Gap Bounds (`PT #304`)

Unconditional finite-`N` analytic number theory theorems across every odd `c ≥ 1` (`3 ∤ c`),
every `τ ∈ (0, 1)`, and every `a, q, H ≥ 1`, wiring `OddCQuantShortIntervalAndArithProgBase`
into `PT #302` (`OddCAllTauStretchedExpNatDensityRateCore`, zero `PT #298` dependence),
`PT #301` (`OddCSlowGrowthQuantNatDensityRateCore`), and `PT #303`
(`OddCQuantCesaroAndMomentMinimaCore`):
1. Growing-modulus stretched-exponential AP decay, fixed-AP super-polylog decay, and
   slow-growth `(log n)^a` / `(log log n)^a` / `exp(a * (log log n)^κ)` AP decay.
2. Uniform sub-polynomial short-interval almost-all contraction on `(N, N + H]` (plus polylog
   and slow-growth specialisations).
3. Maximal consecutive-exception-gap bound (`C' = 4`, strict `<` via `τ' = τ / 2`), plus
   slow-growth gap bounds.
4. Certified foils reusing `PT #303`: `3x + 5` traps (`{5, 19, 23}` in `E_5(f_τ)`,
   `{1, 5, 19, 23}` in `E_5((log n)^a)` for `0 < a ≤ 1`), `3x + 3` ideal trap (`apDensity = 1`
   on `3m, 3r`), and `5x + 1` period-5 (`1`) & period-7 (`13`) positive-drift foils.
5. Principal declaration `#304`: `odd_c_quant_short_interval_and_arith_prog_core`
   (`collatz_conjecture_closed = false`).
-/

namespace PostTaoBridge.OddCQuantShortIntervalAndArithProgCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCAllTauStretchedExpNatDensityRateCore
open PostTaoBridge.OddCQuantCesaroAndMomentMinimaBase
open PostTaoBridge.OddCQuantCesaroAndMomentMinimaCore
open PostTaoBridge.OddCSlowGrowthQuantNatDensityRateCore
open PostTaoBridge.OddCQuantShortIntervalAndArithProgBase

/-! ## 1. Exponent Bridge `PT #302` → `exp(-c₁(τ) * (log N)^(τ/2))` -/

/-- Explicit stretched-exponential decay constant `c₁(τ) = log 2 * 3^(-τ/2)`. -/
noncomputable def c1OfTau (τ : ℝ) : ℝ := Real.log 2 * (3 : ℝ) ^ (-(τ / 2))

private lemma log_two_bounds_ap : (1 / 2 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 :=
  ⟨by linarith [Real.log_two_gt_d9],
   by simpa [Real.log_exp] using Real.log_lt_log (by norm_num : (0 : ℝ) < 2)
        (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) < Real.exp 1)⟩

lemma c1OfTau_bounds {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (1 / 4 : ℝ) < c1OfTau τ ∧ c1OfTau τ < 1 := by
  unfold c1OfTau
  obtain ⟨hl_lo, hl_hi⟩ := log_two_bounds_ap
  have h3_sqrt_lt : (3 : ℝ) ^ (2⁻¹ : ℝ) < 2 := by
    have hsq : ((3 : ℝ) ^ (2⁻¹ : ℝ)) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (2⁻¹ : ℝ)]
  have h3_lo : (1 / 2 : ℝ) < (3 : ℝ) ^ (-(τ / 2)) := by
    have h2 : (1 / 2 : ℝ) < (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), one_div]
      exact inv_strictAnti₀ (by positivity) h3_sqrt_lt
    exact h2.trans_le (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  have h3_hi : (3 : ℝ) ^ (-(τ / 2)) ≤ 1 := by
    simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) (by linarith : -(τ / 2) ≤ 0)
  exact ⟨by nlinarith, by nlinarith⟩

/-- Stretched-exponential density bridge from `PT #302`:
for all `M ≥ 2^(2 * K₀)`, `natDensity E M ≤ 3 * exp(-c₁(τ) * (log M)^(τ/2)) < 1/4`. -/
theorem natDensity_le_three_exp_c1
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
    let K₀ := allTauShellThreshold c τ
    ∀ M : ℕ, 2 ^ (2 * K₀) ≤ M →
      natDensity E M ≤ 3 * Real.exp (-c1OfTau τ * (Real.log (M : ℝ)) ^ (τ / 2)) ∧
      3 * Real.exp (-c1OfTau τ * (Real.log (M : ℝ)) ^ (τ / 2)) < 1 / 4 := by
  intro E K₀ M hM
  have hK0_16 : 16 ≤ K₀ := allTauShellThreshold_ge_16 c τ
  have hM_pos : 0 < M := lt_of_lt_of_le (Nat.pow_pos (by decide)) hM
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  obtain ⟨hlog2_lo, hlog2_hi⟩ := log_two_bounds_ap
  set L := Nat.log 2 M; set K := L / 2
  have hL_ge : 2 * K₀ ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (ne_of_gt hM_pos)).mpr hM
  have hK_ge : K₀ ≤ K := by omega
  have hlogM_le : Real.log (M : ℝ) ≤ 3 * (K : ℝ) := by
    have h1 := Real.log_le_log hM_pos_r
      (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le : (M : ℝ) ≤ (2 : ℝ) ^ (L + 1))
    rw [Real.log_pow] at h1
    have hL1 : ((L + 1 : ℕ) : ℝ) ≤ 3 * (K : ℝ) := by exact_mod_cast (show L + 1 ≤ 3 * K by omega)
    nlinarith
  have hlogM_ge_K : (K : ℝ) ≤ Real.log (M : ℝ) := by
    have h1 : (2 : ℝ) ^ (2 * K) ≤ (M : ℝ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 * K ≤ L)).trans
        (Nat.pow_log_le_self 2 (ne_of_gt hM_pos))
    have h2 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * K)) h1
    rw [Real.log_pow] at h2; push_cast at h2; nlinarith
  have hpow_ub : (Real.log (M : ℝ)) ^ (τ / 2) ≤ (3 : ℝ) ^ (τ / 2) * (K : ℝ) ^ (τ / 2) := by
    rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg K)]
    exact Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))) hlogM_le (by linarith)
  have hc1_mul : c1OfTau τ * (Real.log (M : ℝ)) ^ (τ / 2) ≤ Real.log 2 * (K : ℝ) ^ (τ / 2) := by
    unfold c1OfTau
    have hcancel : (3 : ℝ) ^ (-(τ / 2)) * (3 : ℝ) ^ (τ / 2) = 1 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3), neg_add_cancel, Real.rpow_zero]
    calc Real.log 2 * (3 : ℝ) ^ (-(τ / 2)) * (Real.log (M : ℝ)) ^ (τ / 2)
        ≤ Real.log 2 * (3 : ℝ) ^ (-(τ / 2)) * ((3 : ℝ) ^ (τ / 2) * (K : ℝ) ^ (τ / 2)) :=
          mul_le_mul_of_nonneg_left hpow_ub (by positivity)
      _ = Real.log 2 * ((3 : ℝ) ^ (-(τ / 2)) * (3 : ℝ) ^ (τ / 2)) * (K : ℝ) ^ (τ / 2) := by ring
      _ = Real.log 2 * (K : ℝ) ^ (τ / 2) := by rw [hcancel, mul_one]
  have hpt302 := (unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate hc hc3 hτ0 hτ1).2.2.2.2.2 M hM
  have hmain : natDensity E M ≤ 3 * Real.exp (-c1OfTau τ * (Real.log (M : ℝ)) ^ (τ / 2)) :=
    hpt302.trans (mul_le_mul_of_nonneg_left (by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; exact Real.exp_le_exp.mpr (by linarith)) (by norm_num))
  have hK_dec : (2 ^ 18 : ℝ) ≤ (K : ℝ) ^ (τ / 2) := by
    have hc2 : (2 ^ 18 : ℝ) ^ (2 / τ) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hK_ge))))
    have hp := Real.rpow_le_rpow (by positivity) hc2 (by linarith : 0 ≤ τ / 2)
    rwa [← Real.rpow_mul (by positivity), show (2 / τ) * (τ / 2) = 1 by field_simp, Real.rpow_one] at hp
  have hlogM_dec : (2 ^ 18 : ℝ) ≤ (Real.log (M : ℝ)) ^ (τ / 2) :=
    hK_dec.trans (Real.rpow_le_rpow (Nat.cast_nonneg K) hlogM_ge_K (by linarith))
  have hlog12 : Real.log 12 < c1OfTau τ * (Real.log (M : ℝ)) ^ (τ / 2) := by
    have h12 : Real.log 12 < 3 := by
      simpa [Real.log_exp] using Real.log_lt_log (by norm_num : (0 : ℝ) < 12) (by
        have he3 : (2.7 : ℝ) ^ 3 < Real.exp 3 := by
          rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
          exact pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
        linarith : (12 : ℝ) < Real.exp 3)
    nlinarith [(c1OfTau_bounds hτ0 hτ1).1]
  have hexp_lt : Real.exp (-c1OfTau τ * (Real.log (M : ℝ)) ^ (τ / 2)) < 1 / 12 := by
    rw [show -c1OfTau τ * (Real.log (M : ℝ)) ^ (τ / 2) = -(c1OfTau τ * (Real.log (M : ℝ)) ^ (τ / 2)) by ring,
      Real.exp_neg, one_div]
    exact inv_strictAnti₀ (by norm_num : (0 : ℝ) < 12)
      (by simpa [Real.exp_log (by norm_num : (0 : ℝ) < 12)] using Real.exp_lt_exp.mpr hlog12)
  exact ⟨hmain, by linarith⟩

private lemma exp_c2_le_self {N : ℕ} {τ c₂ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hc2_hi : c₂ < c1OfTau τ) (hN16 : 16 ≤ N) :
    Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2)) ≤ (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) :=
    (cm_log_ge_one_of_ge_five (by exact_mod_cast (show 5 ≤ N by omega))).le
  have hpow_le : (Real.log (N : ℝ)) ^ (τ / 2) ≤ Real.log (N : ℝ) := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith : τ / 2 ≤ 1)
  have hc2_lt1 : c₂ < 1 := hc2_hi.trans (c1OfTau_bounds hτ0 hτ1).2
  calc Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2))
      ≤ Real.exp (Real.log (N : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ Real.log (N : ℝ)) (τ / 2)])
    _ = (N : ℝ) := Real.exp_log hN_pos

private lemma tendsto_exp_neg_rpow_log {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) :
    Tendsto (fun N : ℕ => Real.exp (-α * (Real.log (N : ℝ)) ^ γ)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith : -α < 0)
    ((tendsto_rpow_atTop hγ).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)))

private lemma tendsto_rpow_neg_loglog {η : ℝ} (hη : 0 < η) :
    Tendsto (fun N : ℕ => (Real.log (Real.log (N : ℝ))) ^ (-η)) atTop (nhds 0) :=
  (tendsto_rpow_neg_atTop hη).comp
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma loglog_ge_one_ev : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
  (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
    (eventually_ge_atTop 1)

/-! ## 2. Growing-Modulus, Fixed-AP, & Slow-Growth AP Decay (Family 1) -/

/-- **(1a) Growing-modulus stretched-exponential AP decay (`PT #302`, zero `PT #298`).** -/
theorem unconditional_odd_c_ap_exp_rate
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {τ c₂ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hc2_lo : 0 < c₂) (hc2_hi : c₂ < c1OfTau τ) :
    let E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
    let K₀ := allTauShellThreshold c τ
    (∀ (a N q : ℕ), 2 ^ (2 * K₀) ≤ N → 1 ≤ q →
      (q : ℝ) ≤ Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2)) →
      apDensity E q a N ≤ 6 * Real.exp (-(c1OfTau τ - c₂) * (Real.log (N : ℝ)) ^ (τ / 2))) ∧
    (∀ (a : ℕ) (q : ℕ → ℕ),
      (∀ᶠ N in atTop, 1 ≤ q N ∧ (q N : ℝ) ≤ Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2))) →
      Tendsto (fun N : ℕ => apDensity E (q N) a N) atTop (nhds 0)) := by
  intro E K₀
  have _hc2_pos : 0 < c₂ := hc2_lo
  have hK0_16 : 16 ≤ K₀ := allTauShellThreshold_ge_16 c τ
  have hbd : ∀ (a N q : ℕ), 2 ^ (2 * K₀) ≤ N → 1 ≤ q →
      (q : ℝ) ≤ Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2)) →
      apDensity E q a N ≤ 6 * Real.exp (-(c1OfTau τ - c₂) * (Real.log (N : ℝ)) ^ (τ / 2)) := by
    intro a N q hN hq hq_ub
    have hN16 : 16 ≤ N := le_trans (by decide : 16 ≤ 2 ^ 32)
      (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) hN)
    have hqN : q ≤ N := by exact_mod_cast hq_ub.trans (exp_c2_le_self hτ0 hτ1 hc2_hi hN16)
    have htr := (apDensity_le_natDensity_transfer (a := a) E hq hqN).2
    have hnd := (natDensity_le_three_exp_c1 hc hc3 hτ0 hτ1 N hN).1
    calc apDensity E q a N
        ≤ 2 * (q : ℝ) * natDensity E N := htr
      _ ≤ 2 * Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2)) *
            (3 * Real.exp (-c1OfTau τ * (Real.log (N : ℝ)) ^ (τ / 2))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq_ub (by norm_num)) hnd
            (by unfold natDensity; positivity) (by positivity)
      _ = 6 * Real.exp (-(c1OfTau τ - c₂) * (Real.log (N : ℝ)) ^ (τ / 2)) := by
          rw [show (2 * Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2))) *
            (3 * Real.exp (-c1OfTau τ * (Real.log (N : ℝ)) ^ (τ / 2))) =
            6 * (Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2)) *
              Real.exp (-c1OfTau τ * (Real.log (N : ℝ)) ^ (τ / 2))) by ring,
            ← Real.exp_add]; congr 2; ring
  have hlim : Tendsto (fun N : ℕ => 6 * Real.exp (-(c1OfTau τ - c₂) * (Real.log (N : ℝ)) ^ (τ / 2)))
      atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_rpow_log (by linarith : 0 < c1OfTau τ - c₂)
      (by linarith : 0 < τ / 2)).const_mul 6
  refine ⟨hbd, fun a q hq_ev => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N => by unfold apDensity; positivity) ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ (2 * K₀)), hq_ev] with N hN hqN
  exact hbd a N (q N) hN hqN.1 hqN.2

/-- **(1b) Fixed-AP super-polylogarithmic decay (`PT #302`, zero `PT #298`).** -/
theorem unconditional_odd_c_fixed_ap_super_polylog
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    {q : ℕ} (hq : 1 ≤ q) (a : ℕ) (A : ℝ) :
    Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ A *
      apDensity (collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))) q a N)
      atTop (nhds 0) := by
  set E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
  set K₀ := allTauShellThreshold c τ
  set η : ℝ := max 1 (A + 1)
  have hdom := all_tau_stretched_exp_dominates_polylog_rate (τ := τ) (C_eff := 1) (η := η)
    hτ0 one_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
  have hlim : Tendsto (fun N : ℕ => 2 * (q : ℝ) / Real.log (N : ℝ)) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (2 * (q : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 5] with N hN
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) A)
      (by unfold apDensity; positivity)
  · filter_upwards [hdom, eventually_ge_atTop (max (max 5 q) (2 ^ (2 * K₀)))] with N hdomN hN
    have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
    have hqN : q ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := (cm_log_ge_one_of_ge_five hN5).le
    have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
    have hnd := (unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate hc hc3 hτ0 hτ1).2.2.2.2.2
      N (le_trans (le_max_right _ _) hN)
    calc (Real.log (N : ℝ)) ^ A * apDensity E q a N
        ≤ (Real.log (N : ℝ)) ^ A * (2 * (q : ℝ) * natDensity E N) :=
          mul_le_mul_of_nonneg_left (apDensity_le_natDensity_transfer E hq hqN).2 (Real.rpow_nonneg hlog_pos.le A)
      _ ≤ (Real.log (N : ℝ)) ^ A * (2 * (q : ℝ) * (1 / (Real.log (N : ℝ)) ^ η)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hnd.trans hdomN) (by positivity))
            (Real.rpow_nonneg hlog_pos.le A)
      _ = 2 * (q : ℝ) * (Real.log (N : ℝ)) ^ (A - η) := by
          rw [show (Real.log (N : ℝ)) ^ A * (2 * (q : ℝ) * (1 / (Real.log (N : ℝ)) ^ η)) =
            2 * (q : ℝ) * ((Real.log (N : ℝ)) ^ A / (Real.log (N : ℝ)) ^ η) by ring, ← Real.rpow_sub hlog_pos]
      _ ≤ 2 * (q : ℝ) * (Real.log (N : ℝ)) ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith [le_max_right 1 (A + 1)]))
            (by positivity)
      _ = 2 * (q : ℝ) / Real.log (N : ℝ) := by rw [Real.rpow_neg_one]; ring

/-- **(1c) Slow-growth AP decay (`PT #301` + `collatzExceptionalSetC_natCast_eq`).** -/
theorem unconditional_odd_c_slow_growth_ap_rate
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) :
    (∀ (a : ℝ), 0 < a →
      let E := collatzExceptionalSetC c (fun n => (Real.log (n : ℝ)) ^ a)
      ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
        (∀ (q : ℕ), 1 ≤ q → ∀ (a_res N : ℕ), max N₀ q ≤ N →
          apDensity E q a_res N ≤ 2 * (q : ℝ) * C_eff / (Real.log (Real.log (N : ℝ))) ^ η) ∧
        (∀ (η' : ℝ), 0 < η' → η' < η → ∀ (a_res : ℕ) (q : ℕ → ℕ),
          (∀ᶠ N in atTop, 1 ≤ q N ∧ (q N : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ η' ∧ q N ≤ N) →
          Tendsto (fun N : ℕ => apDensity E (q N) a_res N) atTop (nhds 0))) ∧
    (∀ (a : ℝ), 0 < a →
      let E := collatzExceptionalSetC c (fun n => (Real.log (Real.log (n : ℝ))) ^ a)
      ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
        (∀ (q : ℕ), 1 ≤ q → ∀ (a_res N : ℕ), max N₀ q ≤ N →
          apDensity E q a_res N ≤ 2 * (q : ℝ) * C_eff / (Real.log (Real.log (Real.log (N : ℝ)))) ^ η)) ∧
    (∀ (a : ℝ), 0 < a → ∀ (κ : ℝ), 0 < κ → κ < 2 →
      let E := collatzExceptionalSetC c (fun n => Real.exp (a * (Real.log (Real.log (n : ℝ))) ^ κ))
      ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
        (∀ (q : ℕ), 1 ≤ q → ∀ (a_res N : ℕ), max N₀ q ≤ N →
          apDensity E q a_res N ≤ 2 * (q : ℝ) * C_eff / (Real.log (Real.log (N : ℝ))) ^ η)) := by
  have htr_ap : ∀ {f : ℕ → ℝ} {g : ℕ → ℝ} {N₀ : ℕ} {C_eff η : ℝ},
      (∀ N : ℕ, N₀ ≤ N →
        natDensity (OddCModularTwistedTransferCore.collatzExceptionalSetC (c : ℤ) f) N ≤ C_eff / g N ^ η) →
      ∀ (q : ℕ), 1 ≤ q → ∀ (a_res N : ℕ), max N₀ q ≤ N →
        apDensity (collatzExceptionalSetC c f) q a_res N ≤ 2 * (q : ℝ) * C_eff / g N ^ η := by
    intro f g N₀ C_eff η hbd q hq a_res N hN
    have hnd := hbd N (le_trans (le_max_left _ _) hN)
    rw [PostTaoBridge.OddCLogAveragingPassOptBase.collatzExceptionalSetC_natCast_eq] at hnd
    exact (apDensity_le_natDensity_transfer _ hq (le_trans (le_max_right _ _) hN)).2.trans
      ((mul_le_mul_of_nonneg_left hnd (by positivity)).trans_eq (by ring))
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, hbd⟩ := odd_c_polylog_three_halves_nat_density_rate hc hc3 a ha
    refine ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, htr_ap hbd, fun η' hη'0 hη'η a_res q hq_ev => ?_⟩
    have hlim : Tendsto (fun N : ℕ => 2 * C_eff * (Real.log (Real.log (N : ℝ))) ^ (-(η - η')))
        atTop (nhds 0) := by
      simpa using (tendsto_rpow_neg_loglog (by linarith : 0 < η - η')).const_mul (2 * C_eff)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun N => by unfold apDensity; positivity) ?_
    filter_upwards [eventually_ge_atTop N₀, loglog_ge_one_ev, hq_ev] with N hN hll hqN
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    have hnd := hbd N hN
    rw [PostTaoBridge.OddCLogAveragingPassOptBase.collatzExceptionalSetC_natCast_eq] at hnd
    calc apDensity _ (q N) a_res N
        ≤ 2 * (q N : ℝ) * natDensity _ N := (apDensity_le_natDensity_transfer _ hqN.1 hqN.2.2).2
      _ ≤ 2 * (Real.log (Real.log (N : ℝ))) ^ η' * (C_eff / (Real.log (Real.log (N : ℝ))) ^ η) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqN.2.1 (by norm_num)) hnd
            (by unfold natDensity; positivity) (by positivity)
      _ = 2 * C_eff * (Real.log (Real.log (N : ℝ))) ^ (-(η - η')) := by
          rw [show 2 * (Real.log (Real.log (N : ℝ))) ^ η' * (C_eff / (Real.log (Real.log (N : ℝ))) ^ η) =
            2 * C_eff * ((Real.log (Real.log (N : ℝ))) ^ η' / (Real.log (Real.log (N : ℝ))) ^ η) by ring,
            ← Real.rpow_sub hll_pos]; congr 2; ring
  · intro a ha
    obtain ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, hbd⟩ :=
      odd_c_loglog_pow_nat_density_rate hc hc3 a ha (3 / 2) (by norm_num) (by norm_num)
    exact ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, htr_ap hbd⟩
  · intro a ha κ hκ0 hκ2
    obtain ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, hbd⟩ :=
      odd_c_stretched_loglog_nat_density_rate hc hc3 a ha κ hκ0 hκ2 (3 / 2) (by norm_num) (by norm_num)
    exact ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, htr_ap hbd⟩

/-! ## 3. Short-Interval Almost-All Contraction (Family 2) -/

/-- **(2a) Sub-polynomial short-interval contraction (`PT #302`, zero `PT #298`).** -/
theorem unconditional_odd_c_short_interval_rate
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {τ c₂ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hc2_lo : 0 < c₂) (hc2_hi : c₂ < c1OfTau τ) :
    let E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
    let K₀ := allTauShellThreshold c τ
    (∀ (N H : ℕ), 2 ^ (2 * K₀) ≤ N → 1 ≤ H →
      (N : ℝ) * Real.exp (-c₂ * (Real.log (N : ℝ)) ^ (τ / 2)) ≤ (H : ℝ) →
      shortIntDensity E N H ≤ 6 * Real.exp (-(c1OfTau τ - c₂) * (Real.log (N : ℝ)) ^ (τ / 2))) ∧
    (∀ (A B : ℝ) (H : ℕ → ℕ), 0 < A →
      (∀ᶠ N in atTop, 1 ≤ H N ∧ (N : ℝ) / (Real.log (N : ℝ)) ^ A ≤ (H N : ℝ)) →
      Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ B * shortIntDensity E N (H N)) atTop (nhds 0)) := by
  intro E K₀
  refine ⟨?_, ?_⟩
  · intro N H hN hH hH_lb
    have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (Nat.one_le_pow _ _ (by decide)) hN)
    have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
    have hfac : ((N + H : ℕ) : ℝ) / (H : ℝ) ≤ 2 * Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2)) := by
      have hge1 : 1 ≤ Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2)) :=
        Real.one_le_exp (mul_nonneg hc2_lo.le (Real.rpow_nonneg hlog_nn _))
      have hNH_div : (N : ℝ) / (H : ℝ) ≤ Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2)) := by
        rw [div_le_iff₀ hH_pos]
        have hm := mul_le_mul_of_nonneg_left hH_lb (Real.exp_pos (c₂ * (Real.log (N : ℝ)) ^ (τ / 2))).le
        have hcancel : Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2)) *
            ((N : ℝ) * Real.exp (-c₂ * (Real.log (N : ℝ)) ^ (τ / 2))) = (N : ℝ) := by
          rw [mul_left_comm, ← Real.exp_add, show c₂ * (Real.log (N : ℝ)) ^ (τ / 2) +
            -c₂ * (Real.log (N : ℝ)) ^ (τ / 2) = 0 by ring, Real.exp_zero, mul_one]
        linarith
      rw [Nat.cast_add, add_div, div_self hH_pos.ne']; linarith
    have hnd_NH : natDensity E (N + H) ≤ 3 * Real.exp (-c1OfTau τ * (Real.log (N : ℝ)) ^ (τ / 2)) := by
      have h1 := (natDensity_le_three_exp_c1 hc hc3 hτ0 hτ1 (N + H) (le_trans hN (Nat.le_add_right N H))).1
      have h2 := Real.rpow_le_rpow hlog_nn
        (Real.log_le_log (by linarith) (by exact_mod_cast (Nat.le_add_right N H) : (N : ℝ) ≤ ((N + H : ℕ) : ℝ)))
        (by linarith : 0 ≤ τ / 2)
      have hc1_pos : 0 < c1OfTau τ := lt_trans (by norm_num) (c1OfTau_bounds hτ0 hτ1).1
      exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num))
    calc shortIntDensity E N H
        ≤ (((N + H : ℕ) : ℝ) / (H : ℝ)) * natDensity E (N + H) := (shortIntDensity_le_natDensity_transfer E hH).1
      _ ≤ (2 * Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2))) *
            (3 * Real.exp (-c1OfTau τ * (Real.log (N : ℝ)) ^ (τ / 2))) :=
          mul_le_mul hfac hnd_NH (by unfold natDensity; positivity) (by positivity)
      _ = 6 * Real.exp (-(c1OfTau τ - c₂) * (Real.log (N : ℝ)) ^ (τ / 2)) := by
          rw [show (2 * Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2))) *
            (3 * Real.exp (-c1OfTau τ * (Real.log (N : ℝ)) ^ (τ / 2))) =
            6 * (Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2)) *
              Real.exp (-c1OfTau τ * (Real.log (N : ℝ)) ^ (τ / 2))) by ring, ← Real.exp_add]; congr 2; ring
  · intro A B H hA hH_ev
    set η : ℝ := max 1 (A + B + 1)
    have hdom := all_tau_stretched_exp_dominates_polylog_rate (τ := τ) (C_eff := 1) (η := η)
      hτ0 one_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    have hlim : Tendsto (fun N : ℕ => (2 : ℝ) / Real.log (N : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_ge_atTop 5] with N hN
      exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))) B)
        (by unfold shortIntDensity; positivity)
    · filter_upwards [hdom, hH_ev, eventually_ge_atTop (max 5 (2 ^ (2 * K₀)))] with N hdomN hHN hN
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) :=
        (cm_log_ge_one_of_ge_five (by exact_mod_cast (le_trans (le_max_left _ _) hN) : (5 : ℝ) ≤ N)).le
      have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
      have hH_pos : (0 : ℝ) < (H N : ℝ) := by exact_mod_cast hHN.1
      have hfac : ((N + H N : ℕ) : ℝ) / (H N : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ A := by
        have hge1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ A := Real.one_le_rpow hlog_ge1 hA.le
        have hNH : (N : ℝ) / (H N : ℝ) ≤ (Real.log (N : ℝ)) ^ A := by
          rw [div_le_iff₀ hH_pos]
          linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (Real.log (N : ℝ)) ^ A)).mp hHN.2]
        rw [Nat.cast_add, add_div, div_self hH_pos.ne']; linarith
      have hnd_NH : natDensity E (N + H N) ≤ 1 / (Real.log (N : ℝ)) ^ η := by
        have h1 := (unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate hc hc3 hτ0 hτ1).2.2.2.2.2
          (N + H N) (le_trans (le_max_right _ _) (hN.trans (Nat.le_add_right N (H N))))
        have h2 : (2 : ℝ) ^ (-((Nat.log 2 (N + H N) / 2 : ℕ) : ℝ) ^ (τ / 2)) ≤
            (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (Real.rpow_le_rpow (Nat.cast_nonneg _)
            (by exact_mod_cast Nat.div_le_div_right (Nat.log_mono_right (Nat.le_add_right N (H N)))) (by linarith)))
        exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by norm_num)).trans hdomN)
      calc (Real.log (N : ℝ)) ^ B * shortIntDensity E N (H N)
          ≤ (Real.log (N : ℝ)) ^ B * (((N + H N : ℕ) : ℝ) / (H N : ℝ) * natDensity E (N + H N)) :=
            mul_le_mul_of_nonneg_left (shortIntDensity_le_natDensity_transfer E hHN.1).1 (Real.rpow_nonneg hlog_pos.le B)
        _ ≤ (Real.log (N : ℝ)) ^ B * (2 * (Real.log (N : ℝ)) ^ A * (1 / (Real.log (N : ℝ)) ^ η)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hfac hnd_NH (by unfold natDensity; positivity) (by positivity))
              (Real.rpow_nonneg hlog_pos.le B)
        _ = 2 * (Real.log (N : ℝ)) ^ (A + B - η) := by
            rw [show (Real.log (N : ℝ)) ^ B * (2 * (Real.log (N : ℝ)) ^ A * (1 / (Real.log (N : ℝ)) ^ η)) =
              2 * ((Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ B / (Real.log (N : ℝ)) ^ η) by ring,
              ← Real.rpow_add hlog_pos, ← Real.rpow_sub hlog_pos]
        _ ≤ 2 * (Real.log (N : ℝ)) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith [le_max_right 1 (A + B + 1)]))
              (by norm_num)
        _ = 2 / Real.log (N : ℝ) := by rw [Real.rpow_neg_one]; ring

/-- **(2b) Slow-growth short-interval contraction (`PT #301`).** -/
theorem unconditional_odd_c_slow_growth_short_interval_rate
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) (a : ℝ) (ha : 0 < a) :
    let E := collatzExceptionalSetC c (fun n => (Real.log (n : ℝ)) ^ a)
    ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ (η' : ℝ), 0 < η' → η' < η → ∀ (H : ℕ → ℕ),
        (∀ᶠ N in atTop, 1 ≤ H N ∧ (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ η' ≤ (H N : ℝ)) →
        Tendsto (fun N : ℕ => shortIntDensity E N (H N)) atTop (nhds 0) := by
  intro E
  obtain ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, hbd⟩ := odd_c_polylog_three_halves_nat_density_rate hc hc3 a ha
  refine ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, fun η' hη'0 hη'η H hH_ev => ?_⟩
  have hlim : Tendsto (fun N : ℕ => 2 * C_eff * (Real.log (Real.log (N : ℝ))) ^ (-(η - η')))
      atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_loglog (by linarith : 0 < η - η')).const_mul (2 * C_eff)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun N => by unfold shortIntDensity; positivity) ?_
  filter_upwards [eventually_ge_atTop (max N₀ 5), loglog_ge_one_ev, hH_ev] with N hN hll hHN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hlog_pos : 0 < Real.log (N : ℝ) := by
    linarith [cm_log_ge_one_of_ge_five (by exact_mod_cast (le_trans (le_max_right _ _) hN) : (5 : ℝ) ≤ N)]
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hH_pos : (0 : ℝ) < (H N : ℝ) := by exact_mod_cast hHN.1
  have hfac : ((N + H N : ℕ) : ℝ) / (H N : ℝ) ≤ 2 * (Real.log (Real.log (N : ℝ))) ^ η' := by
    have hge1 : (1 : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ η' := Real.one_le_rpow hll hη'0.le
    have hNH : (N : ℝ) / (H N : ℝ) ≤ (Real.log (Real.log (N : ℝ))) ^ η' := by
      rw [div_le_iff₀ hH_pos]
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (Real.log (Real.log (N : ℝ))) ^ η')).mp hHN.2]
    rw [Nat.cast_add, add_div, div_self hH_pos.ne']; linarith
  have hnd : natDensity E (N + H N) ≤ C_eff / (Real.log (Real.log (N : ℝ))) ^ η := by
    have h1 := hbd (N + H N) (le_trans hN0 (Nat.le_add_right N (H N)))
    rw [PostTaoBridge.OddCLogAveragingPassOptBase.collatzExceptionalSetC_natCast_eq] at h1
    have hmono := Real.log_le_log hlog_pos
      (Real.log_le_log (by exact_mod_cast (show 0 < N by omega))
        (by exact_mod_cast (Nat.le_add_right N (H N)) : (N : ℝ) ≤ ((N + H N : ℕ) : ℝ)))
    exact h1.trans (div_le_div_of_nonneg_left hC.le (by positivity) (Real.rpow_le_rpow hll_pos.le hmono hη.le))
  calc shortIntDensity E N (H N)
      ≤ (((N + H N : ℕ) : ℝ) / (H N : ℝ)) * natDensity E (N + H N) :=
        (shortIntDensity_le_natDensity_transfer E hHN.1).1
    _ ≤ 2 * (Real.log (Real.log (N : ℝ))) ^ η' * (C_eff / (Real.log (Real.log (N : ℝ))) ^ η) :=
        mul_le_mul hfac hnd (by unfold natDensity; positivity) (by positivity)
    _ = 2 * C_eff * (Real.log (Real.log (N : ℝ))) ^ (-(η - η')) := by
        rw [show 2 * (Real.log (Real.log (N : ℝ))) ^ η' * (C_eff / (Real.log (Real.log (N : ℝ))) ^ η) =
          2 * C_eff * ((Real.log (Real.log (N : ℝ))) ^ η' / (Real.log (Real.log (N : ℝ))) ^ η) by ring,
          ← Real.rpow_sub hll_pos]; congr 2; ring

/-! ## 4. Unconditional Maximal Consecutive-Exception-Gap Bounds (Family 3) -/

/-- **(3a) Stretched-exponential maximal consecutive-exception-gap bound (`C' = 4` exact).** -/
theorem unconditional_odd_c_max_exception_gap
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    (∀ (N H : ℕ), 2 ^ (2 * allTauShellThreshold c τ) ≤ N →
      4 * (N : ℝ) * Real.exp (-c1OfTau τ * (Real.log (N : ℝ)) ^ (τ / 2)) ≤ (H : ℝ) →
      ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ (collatzOrbitMinC c n : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ τ)) ∧
    (∀ (N H : ℕ), 2 ^ (2 * allTauShellThreshold c (τ / 2)) ≤ N →
      4 * (N : ℝ) * Real.exp (-c1OfTau (τ / 2) * (Real.log (N : ℝ)) ^ (τ / 4)) ≤ (H : ℝ) →
      ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ (collatzOrbitMinC c n : ℝ) < Real.exp ((Real.log (n : ℝ)) ^ τ)) := by
  have hle : ∀ {σ : ℝ}, 0 < σ → σ < 1 →
      ∀ (N H : ℕ), 2 ^ (2 * allTauShellThreshold c σ) ≤ N →
        4 * (N : ℝ) * Real.exp (-c1OfTau σ * (Real.log (N : ℝ)) ^ (σ / 2)) ≤ (H : ℝ) →
        ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ (collatzOrbitMinC c n : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ σ) := by
    intro σ hσ0 hσ1 N H hN hH_lb
    set E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ σ))
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (Nat.one_le_pow _ _ (by decide)) hN)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
    have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (by positivity) hH_lb
    have hbridge := natDensity_le_three_exp_c1 hc hc3 hσ0 hσ1 (N + H) (le_trans hN (Nat.le_add_right N H))
    have hc1_pos : 0 < c1OfTau σ := lt_trans (by norm_num) (c1OfTau_bounds hσ0 hσ1).1
    have hlog_mono := Real.rpow_le_rpow (Real.log_nonneg hN_ge1)
      (Real.log_le_log hN_pos (by exact_mod_cast (Nat.le_add_right N H) : (N : ℝ) ≤ ((N + H : ℕ) : ℝ)))
      (by linarith : 0 ≤ σ / 2)
    have hnd_N : natDensity E (N + H) ≤ 3 * Real.exp (-c1OfTau σ * (Real.log (N : ℝ)) ^ (σ / 2)) :=
      hbridge.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by norm_num))
    have hnd_lt : natDensity E (N + H) < 1 / 4 := hbridge.1.trans_lt hbridge.2
    have hmul_lt : ((N + H : ℕ) : ℝ) * natDensity E (N + H) < (H : ℝ) := by
      rw [Nat.cast_add, add_mul]
      have ht1 : (N : ℝ) * natDensity E (N + H) ≤ (3 / 4 : ℝ) * (H : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left hnd_N hN_pos.le]
      nlinarith
    obtain ⟨n, hn_gt, hn_le, hn_not⟩ := exists_good_of_natDensity_mul_lt E N H hmul_lt
    exact ⟨n, hn_gt, hn_le, by by_contra hgt; push Not at hgt; exact hn_not ⟨by omega, hgt⟩⟩
  refine ⟨hle hτ0 hτ1, fun N H hN hH => ?_⟩
  have hH' : 4 * (N : ℝ) * Real.exp (-c1OfTau (τ / 2) * (Real.log (N : ℝ)) ^ ((τ / 2) / 2)) ≤ (H : ℝ) := by
    rwa [show (τ / 2) / 2 = τ / 4 by ring]
  obtain ⟨n, hn_gt, hn_le, hn_bd⟩ := hle (by linarith) (by linarith) N H hN hH'
  have hN16 : 16 ≤ N := le_trans (by decide : 16 ≤ 2 ^ 32)
    (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by have := allTauShellThreshold_ge_16 c (τ / 2); omega)) hN)
  have hlog_gt1 : 1 < Real.log (n : ℝ) := cm_log_ge_one_of_ge_five (by exact_mod_cast (show 5 ≤ n by omega))
  exact ⟨n, hn_gt, hn_le, hn_bd.trans_lt (Real.exp_lt_exp.mpr (Real.rpow_lt_rpow_of_exponent_lt hlog_gt1 (by linarith)))⟩

/-- **(3b) Slow-growth maximal consecutive-exception-gap bound (`PT #301`).** -/
theorem unconditional_odd_c_slow_growth_max_gap
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) (a : ℝ) (ha : 0 < a) :
    (∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ (N H : ℕ), N₀ ≤ N → 2 * C_eff * (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ η ≤ (H : ℝ) →
        ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ (collatzOrbitMinC c n : ℝ) ≤ (Real.log (n : ℝ)) ^ a) ∧
    (∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
      ∀ (N H : ℕ), N₀ ≤ N → 2 * C_eff * (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ η ≤ (H : ℝ) →
        ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ (collatzOrbitMinC c n : ℝ) < (Real.log (n : ℝ)) ^ a) := by
  have hle : ∀ {b : ℝ}, 0 < b →
      ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
        ∀ (N H : ℕ), N₀ ≤ N → 2 * C_eff * (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ η ≤ (H : ℝ) →
          ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ (collatzOrbitMinC c n : ℝ) ≤ (Real.log (n : ℝ)) ^ b := by
    intro b hb
    obtain ⟨N₁, C_eff, η, hN₁, hC, hη, hη1, hbd⟩ := odd_c_polylog_three_halves_nat_density_rate hc hc3 b hb
    have hsmall_ev : ∀ᶠ N : ℕ in atTop, C_eff / (Real.log (Real.log (N : ℝ))) ^ η < 1 / 2 := by
      have hlim : Tendsto (fun N : ℕ => C_eff / (Real.log (Real.log (N : ℝ))) ^ η) atTop (nhds 0) :=
        (by simpa using (tendsto_rpow_neg_loglog hη).const_mul C_eff :
          Tendsto (fun N : ℕ => C_eff * (Real.log (Real.log (N : ℝ))) ^ (-η)) atTop (nhds 0)).congr'
          (loglog_ge_one_ev.mono fun N hll => by
            dsimp only
            rw [Real.rpow_neg (by linarith : 0 ≤ Real.log (Real.log (N : ℝ))), div_eq_mul_inv])
      exact hlim.eventually (Iio_mem_nhds (by norm_num))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hsmall_ev.and loglog_ge_one_ev)
    refine ⟨max N₁ N₂, C_eff, η, le_trans hN₁ (le_max_left _ _), hC, hη, hη1, fun N H hN hH_lb => ?_⟩
    have ⟨hsmall, hll⟩ := hN₂ N (le_trans (le_max_right _ _) hN)
    have hN16 : 16 ≤ N := le_trans hN₁ (le_trans (le_max_left _ _) hN)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlogN_pos : 0 < Real.log (N : ℝ) := by
      linarith [cm_log_ge_one_of_ge_five (by exact_mod_cast (show 5 ≤ N by omega) : (5 : ℝ) ≤ N)]
    have hH_pos : (0 : ℝ) < (H : ℝ) := lt_of_lt_of_le (by positivity) hH_lb
    set E := collatzExceptionalSetC c (fun n => (Real.log (n : ℝ)) ^ b)
    have hnd : natDensity E (N + H) ≤ C_eff / (Real.log (Real.log (N : ℝ))) ^ η := by
      have h1 := hbd (N + H) (le_trans (le_trans (le_max_left _ _) hN) (Nat.le_add_right N H))
      rw [PostTaoBridge.OddCLogAveragingPassOptBase.collatzExceptionalSetC_natCast_eq] at h1
      have hmono := Real.log_le_log hlogN_pos
        (Real.log_le_log hN_pos (by exact_mod_cast (Nat.le_add_right N H) : (N : ℝ) ≤ ((N + H : ℕ) : ℝ)))
      exact h1.trans (div_le_div_of_nonneg_left hC.le (by positivity) (Real.rpow_le_rpow (by linarith) hmono hη.le))
    have hmul_lt : ((N + H : ℕ) : ℝ) * natDensity E (N + H) < (H : ℝ) := by
      rw [Nat.cast_add, add_mul]
      have ht1 : (N : ℝ) * natDensity E (N + H) ≤ (1 / 2 : ℝ) * (H : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hnd hN_pos.le
        have h2 : (N : ℝ) * (C_eff / (Real.log (Real.log (N : ℝ))) ^ η) =
            (1 / 2 : ℝ) * (2 * C_eff * (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ η) := by ring
        linarith
      nlinarith
    obtain ⟨n, hn_gt, hn_le, hn_not⟩ := exists_good_of_natDensity_mul_lt E N H hmul_lt
    exact ⟨n, hn_gt, hn_le, by by_contra hgt; push Not at hgt; exact hn_not ⟨by omega, hgt⟩⟩
  refine ⟨hle ha, ?_⟩
  obtain ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, hgap⟩ := hle (by linarith : 0 < a / 2)
  refine ⟨N₀, C_eff, η, hN₀, hC, hη, hη1, fun N H hN hH => ?_⟩
  obtain ⟨n, hn_gt, hn_le, hn_bd⟩ := hgap N H hN hH
  have hlog_gt1 : 1 < Real.log (n : ℝ) := cm_log_ge_one_of_ge_five (by exact_mod_cast (show 5 ≤ n by omega))
  exact ⟨n, hn_gt, hn_le, hn_bd.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hlog_gt1 (by linarith))⟩

/-! ## 5. Certified Foils & Non-Vacuity Contrasts (Reusing `PT #303`) -/

/-- `3x + 5` trap-cycle progression & short-interval witnesses (`PT #303`). -/
theorem three_x_plus_five_ap_and_short_int_trap :
    (collatzOrbitMinC 5 1 = 1 ∧ collatzOrbitMinC 5 5 = 5 ∧
      collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23) ∧
    (∀ {τ : ℝ}, 0 < τ → τ < 1 →
      let E := collatzExceptionalSetC 5 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
      5 ∈ E ∧ 19 ∈ E ∧ 23 ∈ E ∧
      (∀ (q N : ℕ), 1 ≤ q → 23 ≤ N → ∀ x ∈ ({5, 19, 23} : Finset ℕ),
        1 / (apSize q x N : ℝ) ≤ apDensity E q x N) ∧
      (∀ x ∈ ({5, 19, 23} : Finset ℕ), shortIntDensity E (x - 1) 1 = 1)) ∧
    (∀ {a : ℝ}, 0 < a → a ≤ 1 →
      let E := collatzExceptionalSetC 5 (fun n => (Real.log (n : ℝ)) ^ a)
      1 ∈ E ∧ 5 ∈ E ∧ 19 ∈ E ∧ 23 ∈ E) := by
  have ⟨hm1, hm5, hm19, hm23⟩ := five_trap_cycle_witnesses_and_lower_bounds.1
  refine ⟨⟨hm1, hm5, hm19, hm23⟩, ?_, ?_⟩
  · intro τ _hτ0 hτ1
    set E := collatzExceptionalSetC 5 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
    have hmem : ∀ x ∈ ({5, 19, 23} : Finset ℕ), x ∈ E := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;>
        exact ⟨by decide, by
          simp only [hm5, hm19, hm23]
          exact cm_exp_lt_self_of_gt_one (by norm_num) (cm_log_ge_one_of_ge_five (by norm_num)) hτ1⟩
    refine ⟨hmem 5 (by decide), hmem 19 (by decide), hmem 23 (by decide), ?_, ?_⟩
    · intro q N _hq hN x hx
      have hx_in : x ∈ (apFinset q x N).filter (· ∈ E) := by
        rw [Finset.mem_filter, apFinset, Finset.mem_filter, Finset.mem_Ico]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        refine ⟨⟨⟨?_, ?_⟩, rfl⟩, hmem x (by simpa using hx)⟩
        all_goals rcases hx with rfl | rfl | rfl <;> omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_pos.mpr ⟨x, hx_in⟩) (Nat.cast_nonneg _)
    · intro x hx
      have hx1 : 1 ≤ x := by simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> omega
      have heq : shortIntFinset (x - 1) 1 = {x} := by
        ext n; simp only [shortIntFinset, Finset.mem_Ioc, Finset.mem_singleton]; omega
      unfold shortIntDensity shortIntCount
      rw [heq, Finset.filter_singleton, ite_eq_left (hmem x hx)]; norm_num
  · intro a ha0 ha1
    have hge5 : ∀ {x : ℕ}, 5 ≤ x → (Real.log (x : ℝ)) ^ a < (x : ℝ) := fun {x} hx => by
      have hx_r : (5 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      calc (Real.log (x : ℝ)) ^ a ≤ (Real.log (x : ℝ)) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (cm_log_ge_one_of_ge_five hx_r).le ha1
        _ = Real.log (x : ℝ) := Real.rpow_one _
        _ ≤ (x : ℝ) - 1 := Real.log_le_sub_one_of_pos (by linarith)
        _ < (x : ℝ) := by linarith
    exact ⟨⟨by decide, by rw [hm1]; simp [Real.zero_rpow ha0.ne']⟩,
      ⟨by decide, by rw [hm5]; exact hge5 (by decide)⟩,
      ⟨by decide, by rw [hm19]; exact hge5 (by decide)⟩,
      ⟨by decide, by rw [hm23]; exact hge5 (by decide)⟩⟩

/-- `3x + 3` (`3 ∣ c`) invariant-ideal obstruction (reusing `PT #303`). -/
theorem three_x_plus_three_ap_ideal_obstruction :
    (∀ {m : ℕ}, 1 ≤ m → ∀ (r : ℕ) {N : ℕ}, 3 * m ≤ N →
      apDensity (collatzExceptionalSetC 3 (fun _ => (2 : ℝ))) (3 * m) (3 * r) N = 1) ∧
    (∀ (N : ℕ) {H : ℕ}, 1 ≤ H →
      ((H / 3 : ℕ) : ℝ) / (H : ℝ) ≤
        shortIntDensity (collatzExceptionalSetC 3 (fun _ => (2 : ℝ))) N H) ∧
    (∀ {τ : ℝ}, 0 < τ → τ < 1 →
      3 ∈ collatzExceptionalSetC 3 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))) := by
  have hmin := three_x_plus_three_invariant_ideal_obstruction.2.1
  set E3 := collatzExceptionalSetC 3 (fun _ => (2 : ℝ))
  have hmem_mul3 : ∀ {n : ℕ}, 1 ≤ n → n % 3 = 0 → n ∈ E3 := fun {n} hn1 hmod =>
    ⟨hn1, by
      dsimp only
      have hge3 : 3 ≤ collatzOrbitMinC 3 n := by
        simpa [show 3 * (n / 3) = n by omega] using (hmin (n / 3) (by omega)).1
      have hge3_r : (3 : ℝ) ≤ (collatzOrbitMinC 3 n : ℝ) := by exact_mod_cast hge3
      linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · intro m hm r N hN
    have hsz1 : 1 ≤ apSize (3 * m) (3 * r) N := ((apSize_bounds (by omega) (3 * r) N).2 hN).1
    have heq : (apFinset (3 * m) (3 * r) N).filter (· ∈ E3) = apFinset (3 * m) (3 * r) N :=
      Finset.filter_eq_self.mpr fun n hn => by
        rw [apFinset, Finset.mem_filter, Finset.mem_Ico] at hn
        have h3 : n % 3 = 0 := by
          rw [← Nat.mod_mod_of_dvd n (dvd_mul_right 3 m), hn.2,
            Nat.mod_mod_of_dvd (3 * r) (dvd_mul_right 3 m)]
          exact Nat.mul_mod_right 3 r
        exact hmem_mul3 hn.1.1 h3
    unfold apDensity apCount apSize at *
    rw [heq]; exact div_self (by exact_mod_cast (show (apFinset (3 * m) (3 * r) N).card ≠ 0 by omega))
  · intro N H _hH
    have hsub : apShortIntFinset 3 0 N H ⊆ (shortIntFinset N H).filter (· ∈ E3) := fun n hn => by
      rw [apShortIntFinset, Finset.mem_filter, shortIntFinset, Finset.mem_Ioc] at hn
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hn.1, hmem_mul3 (by omega) hn.2⟩
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast (apShortInt_bounds_and_transfer E3 (by decide : 1 ≤ 3)).1.1.trans (Finset.card_le_card hsub))
      (Nat.cast_nonneg H)
  · intro τ _hτ0 hτ1
    have hlog3 : 1 < Real.log (3 : ℝ) := by
      simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1)
        (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
    exact ⟨by decide, (cm_exp_lt_self_of_gt_one (by norm_num) hlog3 hτ1).trans_le
      (by exact_mod_cast (hmin 1 le_rfl).1)⟩

/-- `5x + 1` positive-drift period-5 (`1`) and period-7 (`13`) foil witnesses (`PT #303`). -/
theorem five_x_plus_one_foil_ap_witness :
    (1 < (5 : ℝ) / 4 ∧ 0 < (1 / 2 : ℝ) * Real.log (5 / 4)) ∧
    (fiveShortcut^[5] 1 = 1 ∧ fiveShortcut^[7] 13 = 13) ∧
    (∀ {τ : ℝ}, 0 < τ → τ < 1 → Real.exp ((Real.log (13 : ℝ)) ^ τ) < 13) :=
  ⟨five_x_plus_one_positive_drift_foil.1, five_x_plus_one_positive_drift_foil.2,
   fun _ hτ1 => cm_exp_lt_self_of_gt_one (by norm_num) (cm_log_ge_one_of_ge_five (by norm_num)) hτ1⟩

/-! ## 6. Principal Declaration `#304` (`0` Axioms) -/

/-- **Principal Declaration `#304` (`0` Axioms):**
Unconditional quantitative arithmetic-progression, short-interval, and maximal
consecutive-exception-gap bounds across all odd `c ≥ 1` (`3 ∤ c`) and all `τ ∈ (0, 1)`,
plus slow-growth `PT #301` analogues, `3x + 5` trap-cycle witnesses, `3x + 3` invariant-ideal
obstruction, `5x + 1` positive-drift foil, and `collatz_conjecture_closed = false`. -/
theorem odd_c_quant_short_interval_and_arith_prog_core :
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {τ c₂ : ℝ}, 0 < τ → τ < 1 → 0 < c₂ → c₂ < c1OfTau τ →
      let E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
      let K₀ := allTauShellThreshold c τ
      (∀ (a N q : ℕ), 2 ^ (2 * K₀) ≤ N → 1 ≤ q →
        (q : ℝ) ≤ Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2)) →
        apDensity E q a N ≤ 6 * Real.exp (-(c1OfTau τ - c₂) * (Real.log (N : ℝ)) ^ (τ / 2))) ∧
      (∀ (a : ℕ) (q : ℕ → ℕ),
        (∀ᶠ N in atTop, 1 ≤ q N ∧ (q N : ℝ) ≤ Real.exp (c₂ * (Real.log (N : ℝ)) ^ (τ / 2))) →
        Tendsto (fun N : ℕ => apDensity E (q N) a N) atTop (nhds 0))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {τ : ℝ}, 0 < τ → τ < 1 →
      ∀ {q : ℕ}, 1 ≤ q → ∀ (a : ℕ) (A : ℝ),
        Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ A *
          apDensity (collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))) q a N)
          atTop (nhds 0)) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {τ c₂ : ℝ}, 0 < τ → τ < 1 → 0 < c₂ → c₂ < c1OfTau τ →
      let E := collatzExceptionalSetC c (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
      let K₀ := allTauShellThreshold c τ
      (∀ (N H : ℕ), 2 ^ (2 * K₀) ≤ N → 1 ≤ H →
        (N : ℝ) * Real.exp (-c₂ * (Real.log (N : ℝ)) ^ (τ / 2)) ≤ (H : ℝ) →
        shortIntDensity E N H ≤ 6 * Real.exp (-(c1OfTau τ - c₂) * (Real.log (N : ℝ)) ^ (τ / 2))) ∧
      (∀ (A B : ℝ) (H : ℕ → ℕ), 0 < A →
        (∀ᶠ N in atTop, 1 ≤ H N ∧ (N : ℝ) / (Real.log (N : ℝ)) ^ A ≤ (H N : ℝ)) →
        Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ B * shortIntDensity E N (H N)) atTop (nhds 0))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ {τ : ℝ}, 0 < τ → τ < 1 →
      (∀ (N H : ℕ), 2 ^ (2 * allTauShellThreshold c τ) ≤ N →
        4 * (N : ℝ) * Real.exp (-c1OfTau τ * (Real.log (N : ℝ)) ^ (τ / 2)) ≤ (H : ℝ) →
        ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ (collatzOrbitMinC c n : ℝ) ≤ Real.exp ((Real.log (n : ℝ)) ^ τ)) ∧
      (∀ (N H : ℕ), 2 ^ (2 * allTauShellThreshold c (τ / 2)) ≤ N →
        4 * (N : ℝ) * Real.exp (-c1OfTau (τ / 2) * (Real.log (N : ℝ)) ^ (τ / 4)) ≤ (H : ℝ) →
        ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ (collatzOrbitMinC c n : ℝ) < Real.exp ((Real.log (n : ℝ)) ^ τ))) ∧
    (∀ {c : ℕ}, c % 2 = 1 → c % 3 ≠ 0 → ∀ (a : ℝ), 0 < a →
      ∃ (N₀ : ℕ) (C_eff η : ℝ), 16 ≤ N₀ ∧ 0 < C_eff ∧ 0 < η ∧ η ≤ 1 ∧
        ∀ (N H : ℕ), N₀ ≤ N → 2 * C_eff * (N : ℝ) / (Real.log (Real.log (N : ℝ))) ^ η ≤ (H : ℝ) →
          ∃ n : ℕ, N < n ∧ n ≤ N + H ∧ (collatzOrbitMinC c n : ℝ) < (Real.log (n : ℝ)) ^ a) ∧
    ((collatzOrbitMinC 5 1 = 1 ∧ collatzOrbitMinC 5 5 = 5 ∧
        collatzOrbitMinC 5 19 = 19 ∧ collatzOrbitMinC 5 23 = 23) ∧
      (∀ {τ : ℝ}, 0 < τ → τ < 1 →
        let E := collatzExceptionalSetC 5 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ))
        5 ∈ E ∧ 19 ∈ E ∧ 23 ∈ E ∧
        (∀ (q N : ℕ), 1 ≤ q → 23 ≤ N → ∀ x ∈ ({5, 19, 23} : Finset ℕ),
          1 / (apSize q x N : ℝ) ≤ apDensity E q x N) ∧
        (∀ x ∈ ({5, 19, 23} : Finset ℕ), shortIntDensity E (x - 1) 1 = 1)) ∧
      (∀ {a : ℝ}, 0 < a → a ≤ 1 →
        let E := collatzExceptionalSetC 5 (fun n => (Real.log (n : ℝ)) ^ a)
        1 ∈ E ∧ 5 ∈ E ∧ 19 ∈ E ∧ 23 ∈ E)) ∧
    ((∀ {m : ℕ}, 1 ≤ m → ∀ (r : ℕ) {N : ℕ}, 3 * m ≤ N →
      apDensity (collatzExceptionalSetC 3 (fun _ => (2 : ℝ))) (3 * m) (3 * r) N = 1) ∧
      (∀ (N : ℕ) {H : ℕ}, 1 ≤ H →
        ((H / 3 : ℕ) : ℝ) / (H : ℝ) ≤
          shortIntDensity (collatzExceptionalSetC 3 (fun _ => (2 : ℝ))) N H) ∧
      (∀ {τ : ℝ}, 0 < τ → τ < 1 →
        3 ∈ collatzExceptionalSetC 3 (fun n => Real.exp ((Real.log (n : ℝ)) ^ τ)))) ∧
    ((1 < (5 : ℝ) / 4 ∧ 0 < (1 / 2 : ℝ) * Real.log (5 / 4)) ∧
      (fiveShortcut^[5] 1 = 1 ∧ fiveShortcut^[7] 13 = 13)) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨fun hc hc3 _ _ hτ0 hτ1 hc2l hc2h => unconditional_odd_c_ap_exp_rate hc hc3 hτ0 hτ1 hc2l hc2h,
   fun hc hc3 _ hτ0 hτ1 _ hq a A => unconditional_odd_c_fixed_ap_super_polylog hc hc3 hτ0 hτ1 hq a A,
   fun hc hc3 _ _ hτ0 hτ1 hc2l hc2h => unconditional_odd_c_short_interval_rate hc hc3 hτ0 hτ1 hc2l hc2h,
   fun hc hc3 _ hτ0 hτ1 => unconditional_odd_c_max_exception_gap hc hc3 hτ0 hτ1,
   fun hc hc3 a ha => (unconditional_odd_c_slow_growth_max_gap hc hc3 a ha).2,
   three_x_plus_five_ap_and_short_int_trap,
   three_x_plus_three_ap_ideal_obstruction,
   ⟨five_x_plus_one_foil_ap_witness.1, five_x_plus_one_foil_ap_witness.2.1⟩,
   ⟨false, rfl⟩⟩

end PostTaoBridge.OddCQuantShortIntervalAndArithProgCore

/- APAF Bioinformatics | OddCQuantShortIntervalAndArithProgCore.lean | Approved | 2026-12-27 -/
