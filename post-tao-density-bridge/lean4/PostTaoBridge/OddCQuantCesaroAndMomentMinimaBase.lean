/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCAllTauStretchedExpNatDensityRateCore

/-!
# Odd-`c` Quantitative Cesàro Moments Base (`PT #303` Base)

Core definitions, shared helper lemmas, Theorem Family 1 (stretched-exponential finite-`N`
bounds and super-polylogarithmic decay for `cesaroRatioMomentC c δ N`), and exact Markov tail
converses for `OddCQuantCesaroAndMomentMinimaCore` (`PT #303`). Zero `sorryAx`, zero
`Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCQuantCesaroAndMomentMinimaBase

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCAllTauStretchedExpNatDensityRateCore

/-! ## 1. Core Definitions & Shared Helpers -/

/-- Cesàro `δ`-moment of the normalised orbit minimum `collatzOrbitMinC c n / n`. -/
noncomputable def cesaroRatioMomentC (c : ℕ) (δ : ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.Ico 1 (N + 1),
    ((collatzOrbitMinC c n : ℝ) / (n : ℝ)) ^ δ

/-- Cesàro `L^r`-moment of `log(collatzOrbitMinC c n + 1)`. -/
noncomputable def cesaroLogMomentC (c : ℕ) (r : ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n ∈ Finset.Ico 1 (N + 1),
    (Real.log ((collatzOrbitMinC c n : ℝ) + 1)) ^ r

/-- Cutoff shell ensuring `(log n)^τ ≤ (1/2) * log n` for all `n ≥ 2^M`. -/
noncomputable def goodCutShell (τ : ℝ) : ℕ :=
  max 2 (Nat.ceil (2 * (2 : ℝ) ^ (1 / (1 - τ))))

/-- Cutoff shell ensuring `(δ/2) * M ≥ M^(τ/2)` for all `M ≥ deltaCutShell τ δ`. -/
noncomputable def deltaCutShell (τ δ : ℝ) : ℕ :=
  max 2 (Nat.ceil ((2 / δ : ℝ) ^ (1 / (1 - τ / 2))))

/-- Foil `5x + 1` shortcut map. -/
def fiveShortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (5 * n + 1) / 2

lemma cm_orbitMin_le_self (c n : ℕ) : collatzOrbitMinC c n ≤ n := by
  simpa using collatzOrbitMinC_le_iterate c n 0

lemma cm_log_one_add_nonneg (a : ℕ) : 0 ≤ Real.log ((a : ℝ) + 1) :=
  Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) a])

lemma cm_ratio_nonneg (c : ℕ) (δ : ℝ) (N : ℕ) : 0 ≤ cesaroRatioMomentC c δ N := by
  unfold cesaroRatioMomentC
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by positivity) δ)

lemma cm_log_moment_nonneg (c : ℕ) (r : ℝ) (N : ℕ) : 0 ≤ cesaroLogMomentC c r N := by
  unfold cesaroLogMomentC
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun n _ => Real.rpow_nonneg (cm_log_one_add_nonneg _) r)

lemma cm_log_ge_one_of_ge_five {x : ℝ} (hx : 5 ≤ x) : 1 < Real.log x := by
  have hlt : Real.exp 1 < x := by linarith [real_exp_one_lt_four]
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hlt

lemma cm_rpow_log_le_half_log {τ x : ℝ} (hτ1 : τ < 1)
    (hx : (2 : ℝ) ^ (1 / (1 - τ)) ≤ x) :
    x ^ τ ≤ (1 / 2 : ℝ) * x := by
  have h1τ : 0 < 1 - τ := by linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  have hpow : (2 : ℝ) ≤ x ^ (1 - τ) := by
    have h := Real.rpow_le_rpow (by positivity) hx h1τ.le
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel h1τ.ne',
      Real.rpow_one] at h
  have hsplit : x ^ τ * x ^ (1 - τ) = x := by rw [← Real.rpow_add hx_pos]; simp
  have hmul : x ^ τ * 2 ≤ x ^ τ * x ^ (1 - τ) :=
    mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx_pos.le τ)
  linarith

lemma cm_half_pow_le_stretched {L M : ℕ} {τ : ℝ}
    (hτ1 : τ < 1) (hM1 : 1 ≤ M) (hML : M ≤ L - M) :
    (1 / 2 : ℝ) ^ (L - M) ≤ (2 : ℝ) ^ (-((M : ℝ) ^ (τ / 2))) := by
  rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
  have h1 : (M : ℝ) ^ (τ / 2) ≤ (M : ℝ) := by
    have hm : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
    conv_rhs => rw [← Real.rpow_one (M : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  exact h1.trans (by exact_mod_cast hML)

lemma cm_shell_card_le_pow (E : Set ℕ) (k : ℕ) : dyadicShellDensity E k ≤ 1 := by
  unfold dyadicShellDensity dyadicShell
  have hc : ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ E)).card ≤ 2 ^ k := by
    calc ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter (· ∈ E)).card
        ≤ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card := Finset.card_filter_le _ _
      _ = 2 ^ (k + 1) - 2 ^ k := Nat.card_Ico _ _
      _ = 2 ^ k := by rw [pow_succ]; omega
  exact (div_le_one (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)).mpr (by exact_mod_cast hc)

lemma cm_stretched_le_inv_sq {c K : ℕ} {τ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hK : allTauShellThreshold c τ ≤ K) :
    (2 : ℝ) ^ (-((K : ℝ) ^ (τ / 2))) ≤ 1 / (K : ℝ) ^ 2 := by
  have hK16 : 16 ≤ K := le_trans (allTauShellThreshold_ge_16 c τ) hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  have hK_pref : (12416 : ℝ) / τ ^ 2 ≤ (K : ℝ) ^ (τ / 4) := by
    have hc : (12416 / τ ^ 2 : ℝ) ^ (4 / τ) ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) hK))))
    have hp := Real.rpow_le_rpow (by positivity) hc (by linarith : 0 ≤ τ / 4)
    rwa [← Real.rpow_mul (by positivity),
      show (4 / τ) * (τ / 4) = 1 by field_simp, Real.rpow_one] at hp
  have h16_le : (16 : ℝ) / τ ≤ (12416 : ℝ) / τ ^ 2 := by
    rw [div_le_div_iff₀ hτ0 (by positivity)]; nlinarith
  have hlogK : 4 * Real.log (K : ℝ) ≤ (16 / τ) * (K : ℝ) ^ (τ / 4) := by
    have h1 : Real.log ((K : ℝ) ^ (τ / 4)) ≤ (K : ℝ) ^ (τ / 4) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hK_pos _)
    rw [Real.log_rpow hK_pos] at h1
    have h2 : Real.log (K : ℝ) ≤ (4 / τ) * (K : ℝ) ^ (τ / 4) := by
      rw [show (4 / τ) * (K : ℝ) ^ (τ / 4) = (K : ℝ) ^ (τ / 4) / (τ / 4) by field_simp,
        le_div_iff₀ (by linarith : 0 < τ / 4)]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 4)
    rwa [show 4 * (4 / τ * (K : ℝ) ^ (τ / 4)) = (16 / τ) * (K : ℝ) ^ (τ / 4) by ring] at h3
  have hsplit : (K : ℝ) ^ (τ / 2) = (K : ℝ) ^ (τ / 4) * (K : ℝ) ^ (τ / 4) := by
    rw [← Real.rpow_add hK_pos]; congr 1; ring
  have h4log : 4 * Real.log (K : ℝ) ≤ (K : ℝ) ^ (τ / 2) := by
    rw [hsplit]
    exact hlogK.trans (mul_le_mul_of_nonneg_right (h16_le.trans hK_pref)
      (Real.rpow_nonneg hK_pos.le _))
  have hexp_le : 2 * Real.log (K : ℝ) ≤ (K : ℝ) ^ (τ / 2) * Real.log 2 := by
    have hlog2 := mul_le_mul_of_nonneg_left real_log_two_ge_half.le
      (Real.rpow_nonneg hK_pos.le (τ / 2))
    linarith
  have hsq_le : (K : ℝ) ^ 2 ≤ (2 : ℝ) ^ ((K : ℝ) ^ (τ / 2)) := by
    calc (K : ℝ) ^ 2 = Real.exp (2 * Real.log (K : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hK_pos]; congr 1; ring
      _ ≤ Real.exp ((K : ℝ) ^ (τ / 2) * Real.log 2) := Real.exp_le_exp.mpr hexp_le
      _ = (2 : ℝ) ^ ((K : ℝ) ^ (τ / 2)) := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
  exact inv_anti₀ (by positivity) hsq_le

lemma cm_sum_inv_sq_le_one {K₀ L : ℕ} (hK₀ : 2 ≤ K₀) :
    ∑ k ∈ Finset.Ico K₀ (L + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 := by
  have htele : ∀ m : ℕ, ∑ k ∈ Finset.Ico K₀ (K₀ + m), (1 : ℝ) / (k : ℝ) ^ 2 ≤
      1 / ((K₀ - 1 : ℕ) : ℝ) - 1 / ((K₀ + m - 1 : ℕ) : ℝ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show K₀ + (m + 1) = (K₀ + m) + 1 by omega,
        Finset.sum_Ico_succ_top (by omega : K₀ ≤ K₀ + m)]
      have hpos1 : (0 : ℝ) < ((K₀ + m - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < K₀ + m - 1 by omega)
      have hpos2 : (0 : ℝ) < ((K₀ + m : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < K₀ + m by omega)
      have hstep : (1 : ℝ) / ((K₀ + m : ℕ) : ℝ) ^ 2 ≤
          1 / ((K₀ + m - 1 : ℕ) : ℝ) - 1 / ((K₀ + m : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hpos1.ne' hpos2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        have hcast : ((K₀ + m - 1 : ℕ) : ℝ) = ((K₀ + m : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ K₀ + m)]; push_cast; rfl
        nlinarith [hcast]
      rw [show K₀ + m + 1 - 1 = K₀ + m by omega]; linarith
  by_cases hle : K₀ ≤ L + 1
  · have h := htele (L + 1 - K₀)
    rw [show K₀ + (L + 1 - K₀) = L + 1 by omega] at h
    have hK1 : (1 : ℝ) ≤ ((K₀ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ K₀ - 1 by omega)
    have h1 : (1 : ℝ) / ((K₀ - 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ hK1 (by positivity)
    have h2 : (0 : ℝ) ≤ 1 / ((L + 1 - 1 : ℕ) : ℝ) := by positivity
    linarith
  · rw [Finset.Ico_eq_empty_of_le (by omega)]; norm_num

lemma cm_log_add_one_le_two_log {N : ℕ} (hN : 2 ≤ N) :
    Real.log ((N : ℝ) + 1) ≤ 2 * Real.log (N : ℝ) := by
  have hN_r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  calc Real.log ((N : ℝ) + 1) ≤ Real.log ((N : ℝ) ^ 2) :=
        Real.log_le_log (by linarith) (by nlinarith)
    _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num

lemma cm_exp_lt_self_of_gt_one {x τ : ℝ} (hx_pos : 0 < x) (hx : 1 < Real.log x) (hτ1 : τ < 1) :
    Real.exp ((Real.log x) ^ τ) < x := by
  have hlt : (Real.log x) ^ τ < Real.log x := by
    conv_rhs => rw [← Real.rpow_one (Real.log x)]
    exact Real.rpow_lt_rpow_of_exponent_lt hx hτ1
  calc Real.exp ((Real.log x) ^ τ) < Real.exp (Real.log x) := Real.exp_lt_exp.mpr hlt
    _ = x := Real.exp_log hx_pos

/-! ## 2. Family 1: Fractional-Ratio Cesàro Moments -/

/-- Exact universal finite-`N` split for `cesaroRatioMomentC`. -/
theorem cesaroRatioMomentC_split_le (c : ℕ) {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N)
    (f : ℕ → ℝ) (hf_nn : ∀ n, 0 ≤ f n) :
    cesaroRatioMomentC c δ N ≤
      natDensity (collatzExceptionalSetC c f) N +
        (1 / (N : ℝ)) * ∑ n ∈ Finset.Ico 1 (N + 1), (min 1 (f n / (n : ℝ))) ^ δ := by
  set E := collatzExceptionalSetC c f
  unfold cesaroRatioMomentC natDensity natCount
  have hpt : ∀ n ∈ Finset.Ico 1 (N + 1),
      ((collatzOrbitMinC c n : ℝ) / (n : ℝ)) ^ δ ≤
        (if n ∈ E then (1 : ℝ) else 0) + (min 1 (f n / (n : ℝ))) ^ δ := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hmin_nn : 0 ≤ (min 1 (f n / (n : ℝ))) ^ δ :=
      Real.rpow_nonneg (le_min (by norm_num) (div_nonneg (hf_nn n) hn_pos.le)) δ
    have hrat_le1 : (collatzOrbitMinC c n : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast cm_orbitMin_le_self c n)
    by_cases hmem : n ∈ E
    · simp only [hmem, ↓reduceIte]
      linarith [Real.rpow_le_one (by positivity) hrat_le1 hδ.le]
    · simp only [hmem, ↓reduceIte, zero_add]
      have hle_f : (collatzOrbitMinC c n : ℝ) ≤ f n := by
        by_contra hgt; push Not at hgt; exact hmem ⟨hn1, hgt⟩
      exact Real.rpow_le_rpow (by positivity)
        (le_min hrat_le1 (div_le_div_of_nonneg_right hle_f hn_pos.le)) hδ.le
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_boole] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  rw [mul_add] at hmul
  simpa [div_eq_mul_inv, mul_comm] using hmul

/-- Unconditional finite-`N` stretched-exponential bound on `cesaroRatioMomentC c δ N`
with zero `δ`-dependence in the threshold on `N`. -/
theorem unconditional_cesaro_ratio_moment_finite_N_bound
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {τ δ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hδ : 0 < δ) :
    let K₀ := allTauShellThreshold c τ
    ∀ N : ℕ, 2 ^ (2 * max K₀ (goodCutShell τ)) ≤ N →
      cesaroRatioMomentC c δ N ≤
        4 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) +
          (2 : ℝ) ^ (-(δ / 2) * ((Nat.log 2 N / 2 : ℕ) : ℝ)) := by
  intro K₀ N hN
  set f : ℕ → ℝ := fun n => Real.exp ((Real.log (n : ℝ)) ^ τ)
  set L := Nat.log 2 N
  set M := L / 2
  set cut := 2 ^ M
  have hN_pos_nat : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by decide)) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hL_ge : 2 * max K₀ (goodCutShell τ) ≤ L :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (ne_of_gt hN_pos_nat)).mpr hN
  have hM_good : goodCutShell τ ≤ M := by omega
  have hM_ge2 : 2 ≤ M := le_trans (le_max_left _ _) hM_good
  have hcut_pos : 1 ≤ cut := Nat.one_le_pow _ _ (by decide)
  have hcut_le_N : cut ≤ N :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self L 2)).trans
      (Nat.pow_log_le_self 2 (ne_of_gt hN_pos_nat))
  have hsplit := cesaroRatioMomentC_split_le c hδ hN_pos_nat f (fun n => (Real.exp_pos _).le)
  have hpt302 := (unconditional_odd_c_subexp_all_tau_stretched_finite_N_rate hc hc3 hτ0 hτ1).2.2.2.2.2
    N (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) hN)
  have hsum_split : ∑ n ∈ Finset.Ico 1 (N + 1), (min 1 (f n / (n : ℝ))) ^ δ =
      (∑ n ∈ Finset.Ico 1 cut, (min 1 (f n / (n : ℝ))) ^ δ) +
        (∑ n ∈ Finset.Ico cut (N + 1), (min 1 (f n / (n : ℝ))) ^ δ) :=
    (Finset.sum_Ico_consecutive _ hcut_pos (by omega : cut ≤ N + 1)).symm
  have hhead : (1 / (N : ℝ)) * ∑ n ∈ Finset.Ico 1 cut, (min 1 (f n / (n : ℝ))) ^ δ ≤
      (2 : ℝ) ^ (-((M : ℝ) ^ (τ / 2))) := by
    have hle1 : ∑ n ∈ Finset.Ico 1 cut, (min 1 (f n / (n : ℝ))) ^ δ ≤ (cut : ℝ) := by
      calc ∑ n ∈ Finset.Ico 1 cut, (min 1 (f n / (n : ℝ))) ^ δ
          ≤ ∑ _n ∈ Finset.Ico 1 cut, (1 : ℝ) := Finset.sum_le_sum fun n hn => by
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
            exact Real.rpow_le_one (le_min (by norm_num) (by positivity)) (min_le_left _ _) hδ.le
        _ = ((cut - 1 : ℕ) : ℝ) := by simp
        _ ≤ (cut : ℝ) := by exact_mod_cast Nat.sub_le cut 1
    have hN_lb : (2 : ℝ) ^ L ≤ (N : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (ne_of_gt hN_pos_nat)
    have hdiv : (cut : ℝ) / (N : ℝ) ≤ (1 / 2 : ℝ) ^ (L - M) := by
      have hcut_r : (cut : ℝ) = (2 : ℝ) ^ M := by push_cast [cut]; rfl
      rw [hcut_r, one_div, inv_pow]
      calc (2 : ℝ) ^ M / (N : ℝ) ≤ (2 : ℝ) ^ M / (2 : ℝ) ^ L :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hN_lb
        _ = ((2 : ℝ) ^ (L - M))⁻¹ := by
            rw [show (2 : ℝ) ^ L = (2 : ℝ) ^ M * (2 : ℝ) ^ (L - M) by
              rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self L 2)]]; field_simp
    calc (1 / (N : ℝ)) * ∑ n ∈ Finset.Ico 1 cut, (min 1 (f n / (n : ℝ))) ^ δ
        ≤ (1 / (N : ℝ)) * (cut : ℝ) := mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = (cut : ℝ) / (N : ℝ) := by ring
      _ ≤ (1 / 2 : ℝ) ^ (L - M) := hdiv
      _ ≤ (2 : ℝ) ^ (-((M : ℝ) ^ (τ / 2))) := cm_half_pow_le_stretched hτ1 (by omega) (by omega)
  have hbulk : (1 / (N : ℝ)) * ∑ n ∈ Finset.Ico cut (N + 1), (min 1 (f n / (n : ℝ))) ^ δ ≤
      (2 : ℝ) ^ (-(δ / 2) * (M : ℝ)) := by
    have hterm : ∀ n ∈ Finset.Ico cut (N + 1),
        (min 1 (f n / (n : ℝ))) ^ δ ≤ (2 : ℝ) ^ (-(δ / 2) * (M : ℝ)) := by
      intro n hn
      have hn_lo : cut ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < cut) hn_lo)
      have hlogn_lb : (M : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)
          (by exact_mod_cast hn_lo : (2 : ℝ) ^ M ≤ (n : ℝ))
        rwa [Real.log_pow] at h
      have hM_cut : 2 * (2 : ℝ) ^ (1 / (1 - τ)) ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hM_good))
      have hlogn_cut : (2 : ℝ) ^ (1 / (1 - τ)) ≤ Real.log (n : ℝ) := by
        linarith [mul_le_mul_of_nonneg_left real_log_two_ge_half.le (Nat.cast_nonneg M)]
      have hpow_le := cm_rpow_log_le_half_log hτ1 hlogn_cut
      have hfn_div : f n / (n : ℝ) ≤ (2 : ℝ) ^ (-((M : ℝ) / 2)) := by
        calc f n / (n : ℝ)
            = Real.exp ((Real.log (n : ℝ)) ^ τ) / Real.exp (Real.log (n : ℝ)) := by
              rw [Real.exp_log hn_pos]
          _ = Real.exp ((Real.log (n : ℝ)) ^ τ - Real.log (n : ℝ)) := (Real.exp_sub _ _).symm
          _ ≤ Real.exp (-((M : ℝ) / 2) * Real.log 2) := Real.exp_le_exp.mpr (by linarith)
          _ = (2 : ℝ) ^ (-((M : ℝ) / 2)) := by
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
      calc (min 1 (f n / (n : ℝ))) ^ δ
          ≤ ((2 : ℝ) ^ (-((M : ℝ) / 2))) ^ δ :=
            Real.rpow_le_rpow (le_min (by norm_num) (by positivity))
              ((min_le_right _ _).trans hfn_div) hδ.le
        _ = (2 : ℝ) ^ (-(δ / 2) * (M : ℝ)) := by
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    have hcard : ((Finset.Ico cut (N + 1)).card : ℝ) ≤ (N : ℝ) := by
      simp only [Nat.card_Ico]; exact_mod_cast (show N + 1 - cut ≤ N by omega)
    calc (1 / (N : ℝ)) * ∑ n ∈ Finset.Ico cut (N + 1), (min 1 (f n / (n : ℝ))) ^ δ
        ≤ (1 / (N : ℝ)) * ∑ _n ∈ Finset.Ico cut (N + 1), (2 : ℝ) ^ (-(δ / 2) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
      _ = ((Finset.Ico cut (N + 1)).card : ℝ) / (N : ℝ) * (2 : ℝ) ^ (-(δ / 2) * (M : ℝ)) := by
          simp [Finset.sum_const]; ring
      _ ≤ 1 * (2 : ℝ) ^ (-(δ / 2) * (M : ℝ)) :=
          mul_le_mul_of_nonneg_right ((div_le_one hN_pos).mpr hcard) (by positivity)
      _ = (2 : ℝ) ^ (-(δ / 2) * (M : ℝ)) := one_mul _
  rw [hsum_split, mul_add] at hsplit
  linarith

/-- Single-term stretched-exponential bound above `deltaCutShell`, unconditional `→ 0` limit,
and super-polylogarithmic decay `(log N)^A * cesaroRatioMomentC c δ N → 0` for all `A : ℝ`. -/
theorem unconditional_cesaro_ratio_moment_single_term_and_tendsto
    {c : ℕ} (hc : c % 2 = 1) (hc3 : c % 3 ≠ 0) {τ δ : ℝ}
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (hδ : 0 < δ) :
    let K₀ := allTauShellThreshold c τ
    (∀ N : ℕ, 2 ^ (2 * max K₀ (max (goodCutShell τ) (deltaCutShell τ δ))) ≤ N →
      cesaroRatioMomentC c δ N ≤ 5 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2))) ∧
    Filter.Tendsto (cesaroRatioMomentC c δ) Filter.atTop (nhds 0) ∧
    (∀ A : ℝ, Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ A * cesaroRatioMomentC c δ N)
      Filter.atTop (nhds 0)) := by
  intro K₀
  set K_all := max K₀ (max (goodCutShell τ) (deltaCutShell τ δ))
  have hsingle : ∀ N : ℕ, 2 ^ (2 * K_all) ≤ N →
      cesaroRatioMomentC c δ N ≤ 5 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) := by
    intro N hN
    have hN_pos : 0 < N := lt_of_lt_of_le (Nat.pow_pos (by decide)) hN
    have hL_ge : 2 * K_all ≤ Nat.log 2 N :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (ne_of_gt hN_pos)).mpr hN
    set M := Nat.log 2 N / 2
    have hM_d : deltaCutShell τ δ ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (le_trans (le_max_left _ _) hM_d))
    have h1t : 0 < 1 - τ / 2 := by linarith
    have hc_d : (2 / δ : ℝ) ≤ (M : ℝ) ^ (1 - τ / 2) := by
      have hceil : (2 / δ : ℝ) ^ (1 / (1 - τ / 2)) ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (le_max_right _ _) hM_d))
      have hp := Real.rpow_le_rpow (by positivity) hceil h1t.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1t.ne', Real.rpow_one] at hp
    have hpow_cmp : (M : ℝ) ^ (τ / 2) ≤ (δ / 2) * (M : ℝ) := by
      have hsplit : (M : ℝ) ^ (τ / 2) * (M : ℝ) ^ (1 - τ / 2) = (M : ℝ) := by
        rw [← Real.rpow_add hM_pos]; simp
      have hmul := mul_le_mul_of_nonneg_left hc_d (Real.rpow_nonneg hM_pos.le (τ / 2))
      rw [hsplit] at hmul
      have := mul_le_mul_of_nonneg_left hmul (by linarith : (0 : ℝ) ≤ δ / 2)
      have hcancel : (δ / 2) * ((M : ℝ) ^ (τ / 2) * (2 / δ)) = (M : ℝ) ^ (τ / 2) := by field_simp
      linarith
    have hexp_cmp : (2 : ℝ) ^ (-(δ / 2) * (M : ℝ)) ≤ (2 : ℝ) ^ (-((M : ℝ) ^ (τ / 2))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hbd := unconditional_cesaro_ratio_moment_finite_N_bound hc hc3 hτ0 hτ1 hδ N
      (le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)) hN)
    linarith
  have hsuper : ∀ A : ℝ,
      Filter.Tendsto (fun N : ℕ => (Real.log (N : ℝ)) ^ A * cesaroRatioMomentC c δ N)
        Filter.atTop (nhds 0) := by
    intro A
    set η : ℝ := max 1 (A + 1)
    have hη_pos : 0 < η := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hdom := all_tau_stretched_exp_dominates_polylog_rate (τ := τ) (C_eff := 1) (η := η)
      hτ0 (by norm_num) hη_pos
    have hlim : Filter.Tendsto (fun N : ℕ => (2 : ℝ) / Real.log (N : ℝ)) Filter.atTop (nhds 0) := by
      have hlog : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hlog).const_mul (2 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [Filter.eventually_atTop.mpr ⟨5, fun _ h => h⟩] with N hN
      have hlog_nn : 0 ≤ Real.log (N : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
      exact mul_nonneg (Real.rpow_nonneg hlog_nn A) (cm_ratio_nonneg c δ N)
    · filter_upwards [hdom, Filter.eventually_atTop.mpr ⟨max 5 (2 ^ (2 * K_all)), fun _ h => h⟩]
        with N hdomN hN
      have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hN)
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := (cm_log_ge_one_of_ge_five hN5).le
      have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
      have hbd := hsingle N (le_trans (le_max_right _ _) hN)
      have h5_le : 5 * (2 : ℝ) ^ (-((Nat.log 2 N / 2 : ℕ) : ℝ) ^ (τ / 2)) ≤
          2 / (Real.log (N : ℝ)) ^ η := by
        have h53 := mul_le_mul_of_nonneg_left hdomN (by norm_num : (0 : ℝ) ≤ 5 / 3)
        have h2d : (5 / 3 : ℝ) * (1 / (Real.log (N : ℝ)) ^ η) ≤ 2 / (Real.log (N : ℝ)) ^ η := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
      calc (Real.log (N : ℝ)) ^ A * cesaroRatioMomentC c δ N
          ≤ (Real.log (N : ℝ)) ^ A * (2 / (Real.log (N : ℝ)) ^ η) :=
            mul_le_mul_of_nonneg_left (hbd.trans h5_le) (Real.rpow_nonneg hlog_pos.le A)
        _ = 2 * ((Real.log (N : ℝ)) ^ A / (Real.log (N : ℝ)) ^ η) := by ring
        _ = 2 * (Real.log (N : ℝ)) ^ (A - η) := by rw [← Real.rpow_sub hlog_pos]
        _ ≤ 2 * (Real.log (N : ℝ)) ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith [le_max_right 1 (A + 1)]))
              (by norm_num)
        _ = 2 / Real.log (N : ℝ) := by rw [Real.rpow_neg_one]; ring
  exact ⟨hsingle, by simpa using hsuper 0, hsuper⟩

/-! ## 3. Exact Finite-`N` Markov Tail Converses -/

/-- Exact finite-`N` Markov tail converses for both `cesaroRatioMomentC` and `cesaroLogMomentC`. -/
theorem markov_converse_ratio_and_log (c : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    (∀ {δ lam : ℝ}, 0 < δ → 0 < lam →
      natDensity (collatzExceptionalSetC c (fun n => lam * (n : ℝ))) N ≤
        lam ^ (-δ) * cesaroRatioMomentC c δ N) ∧
    (∀ {r M : ℝ}, 0 < r → 0 < M →
      natDensity (collatzExceptionalSetC c (fun _ => Real.exp M - 1)) N ≤
        M ^ (-r) * cesaroLogMomentC c r N) := by
  have _hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  constructor
  · intro δ lam hδ hlam
    unfold natDensity natCount cesaroRatioMomentC
    have hpt : ∀ n ∈ Finset.Ico 1 (N + 1),
        (if n ∈ collatzExceptionalSetC c (fun n => lam * (n : ℝ)) then (1 : ℝ) else 0) ≤
          lam ^ (-δ) * ((collatzOrbitMinC c n : ℝ) / (n : ℝ)) ^ δ := by
      intro n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      by_cases hmem : n ∈ collatzExceptionalSetC c (fun n => lam * (n : ℝ))
      · simp only [hmem, ↓reduceIte]
        have hlt : lam < (collatzOrbitMinC c n : ℝ) / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr hmem.2
        calc (1 : ℝ) = lam ^ (-δ) * lam ^ δ := by
              rw [← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero]
          _ ≤ lam ^ (-δ) * ((collatzOrbitMinC c n : ℝ) / (n : ℝ)) ^ δ :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlam.le hlt.le hδ.le) (by positivity)
      · simp only [hmem, ↓reduceIte]; positivity
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_boole, ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    rw [show (1 / (N : ℝ)) * (lam ^ (-δ) * ∑ n ∈ Finset.Ico 1 (N + 1),
        ((collatzOrbitMinC c n : ℝ) / (n : ℝ)) ^ δ) =
        lam ^ (-δ) * ((1 / (N : ℝ)) * ∑ n ∈ Finset.Ico 1 (N + 1),
          ((collatzOrbitMinC c n : ℝ) / (n : ℝ)) ^ δ) by ring] at hmul
    simpa [div_eq_mul_inv, mul_comm] using hmul
  · intro r M hr hM
    unfold natDensity natCount cesaroLogMomentC
    have hpt : ∀ n ∈ Finset.Ico 1 (N + 1),
        (if n ∈ collatzExceptionalSetC c (fun _ => Real.exp M - 1) then (1 : ℝ) else 0) ≤
          M ^ (-r) * (Real.log ((collatzOrbitMinC c n : ℝ) + 1)) ^ r := by
      intro n _
      by_cases hmem : n ∈ collatzExceptionalSetC c (fun _ => Real.exp M - 1)
      · simp only [hmem, ↓reduceIte]
        have hlt : M < Real.log ((collatzOrbitMinC c n : ℝ) + 1) := by
          simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos M) (by linarith [hmem.2])
        calc (1 : ℝ) = M ^ (-r) * M ^ r := by
              rw [← Real.rpow_add hM, neg_add_cancel, Real.rpow_zero]
          _ ≤ M ^ (-r) * (Real.log ((collatzOrbitMinC c n : ℝ) + 1)) ^ r :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM.le hlt.le hr.le) (by positivity)
      · simp only [hmem, ↓reduceIte]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (cm_log_one_add_nonneg _) r)
    have hsum := Finset.sum_le_sum hpt
    rw [Finset.sum_boole, ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    rw [show (1 / (N : ℝ)) * (M ^ (-r) * ∑ n ∈ Finset.Ico 1 (N + 1),
        (Real.log ((collatzOrbitMinC c n : ℝ) + 1)) ^ r) =
        M ^ (-r) * ((1 / (N : ℝ)) * ∑ n ∈ Finset.Ico 1 (N + 1),
          (Real.log ((collatzOrbitMinC c n : ℝ) + 1)) ^ r) by ring] at hmul
    simpa [div_eq_mul_inv, mul_comm] using hmul

end PostTaoBridge.OddCQuantCesaroAndMomentMinimaBase

/- APAF Bioinformatics | OddCQuantCesaroAndMomentMinimaBase.lean | Approved | 2026-12-27 -/
