/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCStopTimeDropLD

/-!
# `L^r` Shell Assembly & `3x + c` Stopping-Time Concentration (`PT #316` Drop Conc)

Reusable `L^r` convergence assembly (`shell_lr_combine`, `log_succ2_ge_one`,
`tendsto_log_succ2_div_nat`) and the complete `3x + c` stopping-time concentration theorem
`three_x_c_drop_stopping_time_lr_and_density_one` (exact `O_{c,δ,r}((log(M+2)/M)^{r/2})`
for every real `r > 0`, convergent reciprocal sum, `O(1 / log(N + 1))` Tao log density,
and all-`σ ∈ [0, 1)` Dirichlet density-`1`).

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCStopTimeDropConcentration

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
open PostTaoBridge.OddCStopTimeRateAndConcentrationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCStopTimeDropLD

/-! ## 1. Reusable `L^r` Shell Assembly Helpers -/

lemma log_succ2_ge_one (M : ℕ) (hM : 2 ≤ M) :
    (1 : ℝ) ≤ Real.log ((M + 2 : ℕ) : ℝ) := by
  have he : Real.exp 1 < ((M + 2 : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (show 4 ≤ M + 2 by omega)
    linarith [Real.exp_one_lt_d9]
  exact (Real.le_log_iff_exp_le (by positivity)).mpr he.le

lemma tendsto_log_succ2_div_nat :
    Tendsto (fun M : ℕ => Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) atTop (nhds 0) := by
  have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    simpa [Real.rpow_one] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
  have h1 : Tendsto (fun M : ℕ => Real.log ((M + 2 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ)) atTop (nhds 0) :=
    h0.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have h2 : Tendsto (fun M : ℕ => 2 * (Real.log ((M + 2 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ)))
      atTop (nhds 0) := by simpa using h1.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun M =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M + 2 by omega))) (Nat.cast_nonneg M))
    ((eventually_ge_atTop 2).mono fun M hM => ?_) h2
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
  have hle : ((M + 2 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast (show M + 2 ≤ 2 * M by omega)
  have hl_nn : 0 ≤ Real.log ((M + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ M + 2 by omega))
  calc Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)
      = 2 * (Real.log ((M + 2 : ℕ) : ℝ) / (2 * (M : ℝ))) := by field_simp [hM_pos.ne']
    _ ≤ 2 * (Real.log ((M + 2 : ℕ) : ℝ) / ((M + 2 : ℕ) : ℝ)) := by gcongr

lemma shell_lr_combine {τ : ℕ → ℕ} {target r K_r C_b : ℝ} {M0 : ℕ}
    (ht0 : 0 < target) (ht_half : target < 1 / 2)
    (hτ_cap : ∀ x : ℕ, τ x ≤ Nat.log 2 x / 2 + 1)
    (hr : 0 < r) (hKr : 0 < K_r) (hCb : 0 ≤ C_b)
    (hbad : ∀ M : ℕ, M0 ≤ M →
      let η0 := K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ))
      (((dyadicOddShell M).filter (fun x =>
          η0 < |(τ x : ℝ) / (M : ℝ) - target|)).card : ℝ) ≤
        ((dyadicOddShell M).card : ℝ) *
          (C_b * ((M + 2 : ℕ) : ℝ) * Real.exp (-(r / 2 + 2) * Real.log ((M + 2 : ℕ) : ℝ)))) :
    ∃ C > 0, ∀ M : ℕ, 2 ≤ M →
      (∑ x ∈ dyadicOddShell M, |(τ x : ℝ) / Real.logb 2 (x : ℝ) - target| ^ r) /
        ((dyadicOddShell M).card : ℝ) ≤
        C * (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2) := by
  set C_hi : ℝ := (K_r + 1) ^ r + C_b
  set C_lo : ℝ := ((M0 + 2 : ℕ) : ℝ) ^ (r / 2)
  set C : ℝ := max 1 (max C_hi C_lo)
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_left _ _), fun M hM2 => ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hlog1 : (1 : ℝ) ≤ Real.log ((M + 2 : ℕ) : ℝ) := log_succ2_ge_one M hM2
  have hbd : ∀ x ∈ dyadicOddShell M, |(τ x : ℝ) / Real.logb 2 (x : ℝ) - target| ≤ 1 := by
    intro x hx
    obtain ⟨hlog, hlb, _⟩ := dyadicOddShell_log2_bounds hx
    have hτ_le : τ x ≤ M := le_trans (hlog ▸ hτ_cap x) (by omega)
    have hl_pos : 0 < Real.logb 2 (x : ℝ) := lt_of_lt_of_le hM_pos hlb
    have hdiv_nn : 0 ≤ (τ x : ℝ) / Real.logb 2 (x : ℝ) := div_nonneg (Nat.cast_nonneg _) hl_pos.le
    have hdiv_le : (τ x : ℝ) / Real.logb 2 (x : ℝ) ≤ 1 :=
      calc (τ x : ℝ) / Real.logb 2 (x : ℝ) ≤ (M : ℝ) / (M : ℝ) :=
            div_le_div₀ (by positivity) (by exact_mod_cast hτ_le) hM_pos hlb
        _ = 1 := div_self hM_pos.ne'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hM : M0 ≤ M
  · set η0 := K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ))
    set η := 1 / (M : ℝ) + η0
    have hsub : (dyadicOddShell M).filter (fun x => η < |(τ x : ℝ) / Real.logb 2 (x : ℝ) - target|) ⊆
        (dyadicOddShell M).filter (fun x => η0 < |(τ x : ℝ) / (M : ℝ) - target|) := by
      intro x hx; simp only [Finset.mem_filter] at hx ⊢
      refine ⟨hx.1, ?_⟩
      have hτM : τ x ≤ M := le_trans ((dyadicOddShell_log2_bounds hx.1).1 ▸ hτ_cap x) (by omega)
      have htri := tau_div_log2_sub_div_M_le hM1 hx.1 hτM
      have h1 := abs_sub_le ((τ x : ℝ) / Real.logb 2 (x : ℝ)) ((τ x : ℝ) / (M : ℝ)) target
      linarith
    have hM2_pos : (0 : ℝ) < ((M + 2 : ℕ) : ℝ) := by positivity
    have hexp_eq : ((M + 2 : ℕ) : ℝ) * Real.exp (-(r / 2 + 2) * Real.log ((M + 2 : ℕ) : ℝ)) =
        ((M + 2 : ℕ) : ℝ) ^ (-(r / 2 + 1)) := by
      have h1 : ((M + 2 : ℕ) : ℝ) * Real.exp (-(r / 2 + 2) * Real.log ((M + 2 : ℕ) : ℝ)) =
          ((M + 2 : ℕ) : ℝ) ^ (1 : ℝ) * ((M + 2 : ℕ) : ℝ) ^ (-(r / 2 + 2)) := by
        rw [Real.rpow_one, Real.rpow_def_of_pos hM2_pos]; congr 2; ring
      rw [h1, ← Real.rpow_add hM2_pos]; congr 1; ring
    have hbad_η : (((dyadicOddShell M).filter
          (fun x => η < |(τ x : ℝ) / Real.logb 2 (x : ℝ) - target|)).card : ℝ) ≤
        ((dyadicOddShell M).card : ℝ) * (C_b * ((M + 2 : ℕ) : ℝ) ^ (-(r / 2 + 1))) := by
      have h0 := hbad M hM
      rw [mul_assoc C_b, hexp_eq] at h0
      exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) h0
    have hmom := lr_moment_le_of_exp_band (dyadicOddShell M)
      (fun x => (τ x : ℝ) / Real.logb 2 (x : ℝ)) (c := target) (η := η) (B := 1)
      (r := r) (pbad := C_b * ((M + 2 : ℕ) : ℝ) ^ (-(r / 2 + 1)))
      (dyadicOddShell_nonempty hM1) (by positivity) (by norm_num) hr hbd hbad_η
    have hsqrt_ge : 1 / (M : ℝ) ≤ Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) := by
      rw [Real.le_sqrt (by positivity) (by positivity), div_pow, one_pow,
        div_le_div_iff₀ (by positivity) hM_pos]
      have hMr : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
      nlinarith
    have hη_pow : η ^ r ≤ (K_r + 1) ^ r * (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2) := by
      calc η ^ r
          ≤ ((K_r + 1) * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ))) ^ r :=
            Real.rpow_le_rpow (by positivity) (by dsimp [η, η0]; linarith) hr.le
        _ = (K_r + 1) ^ r * (Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ))) ^ r :=
            Real.mul_rpow (by positivity) (Real.sqrt_nonneg _)
        _ = (K_r + 1) ^ r * (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2) := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; congr 1; ring
    have hpbad_le : ((M + 2 : ℕ) : ℝ) ^ (-(r / 2 + 1)) ≤
        (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2) := by
      have hM_le : (M : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (show M ≤ M + 2 by omega)
      calc ((M + 2 : ℕ) : ℝ) ^ (-(r / 2 + 1))
          ≤ ((M + 2 : ℕ) : ℝ) ^ (-(r / 2)) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ M + 2 by omega)) (by linarith)
        _ ≤ (M : ℝ) ^ (-(r / 2)) := Real.rpow_le_rpow_of_nonpos hM_pos hM_le (by linarith)
        _ = (1 / (M : ℝ)) ^ (r / 2) := by
            rw [Real.rpow_neg hM_pos.le, one_div, Real.inv_rpow hM_pos.le]
        _ ≤ (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2) :=
            Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hlog1 hM_pos.le) (by linarith)
    calc _ ≤ η ^ r + 1 ^ r * (C_b * ((M + 2 : ℕ) : ℝ) ^ (-(r / 2 + 1))) := hmom
      _ ≤ (K_r + 1) ^ r * (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2) +
            C_b * (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2) := by
            rw [Real.one_rpow, one_mul]
            linarith [mul_le_mul_of_nonneg_left hpbad_le hCb]
      _ = C_hi * (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2) := by dsimp [C_hi]; ring
      _ ≤ C * (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2) :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity)
  · have hM_lt : M < M0 := Nat.lt_of_not_le hM
    have hcard_pos : (0 : ℝ) < ((dyadicOddShell M).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (dyadicOddShell_nonempty hM1)
    have havg : (∑ x ∈ dyadicOddShell M, |(τ x : ℝ) / Real.logb 2 (x : ℝ) - target| ^ r) /
        ((dyadicOddShell M).card : ℝ) ≤ 1 := by
      rw [div_le_iff₀ hcard_pos]
      calc _ ≤ ∑ _x ∈ dyadicOddShell M, (1 : ℝ) := Finset.sum_le_sum fun x hx => by
              simpa [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg _) (hbd x hx) hr.le
        _ = 1 * ((dyadicOddShell M).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hratio_lb : 1 / ((M0 + 2 : ℕ) : ℝ) ≤ Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ) := by
      have hM_le : (M : ℝ) ≤ ((M0 + 2 : ℕ) : ℝ) := by exact_mod_cast (show M ≤ M0 + 2 by omega)
      exact le_trans (one_div_le_one_div_of_le hM_pos hM_le) (div_le_div_of_nonneg_right hlog1 hM_pos.le)
    have h1_le : (1 : ℝ) ≤ ((M0 + 2 : ℕ) : ℝ) ^ (r / 2) *
        (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2) := by
      have h := Real.rpow_le_rpow (by positivity) hratio_lb (by linarith : 0 ≤ r / 2)
      rw [one_div, Real.inv_rpow (by positivity)] at h
      have hpos : 0 < ((M0 + 2 : ℕ) : ℝ) ^ (r / 2) := by positivity
      calc (1 : ℝ) = ((M0 + 2 : ℕ) : ℝ) ^ (r / 2) * (((M0 + 2 : ℕ) : ℝ) ^ (r / 2))⁻¹ :=
              (mul_inv_cancel₀ hpos.ne').symm
        _ ≤ ((M0 + 2 : ℕ) : ℝ) ^ (r / 2) * (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2) :=
              mul_le_mul_of_nonneg_left h hpos.le
    calc _ ≤ 1 := havg
      _ ≤ C_lo * (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2) := h1_le
      _ ≤ C * (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2) :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (by positivity)

/-! ## 2. `3x + c` Stopping-Time `L^r` Convergence & Density-`1` -/

private lemma drop_band_bound {c M : ℕ} {δ η0 : ℝ}
    (hc : c % 2 = 1) (hc_pos : 1 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ < deltaMaxP 3)
    (hM2 : 2 ≤ M) (hM0 : M0DropC c δ ≤ M) (hηM : 2 / (M : ℝ) ≤ η0)
    (hη_lt : η0 < min (δ * gammaCritP 3 / 2) ((1 / 2 - δ * gammaCritP 3) / 2)) :
    (((dyadicOddShell M).filter (fun x =>
        η0 < |(tauDropC c δ x : ℝ) / (M : ℝ) - δ * gammaCritP 3|)).card : ℝ) ≤
      ((dyadicOddShell M).card : ℝ) *
        (68 * ((M + 2 : ℕ) : ℝ) * Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / (6 * gammaCritP 3 ^ 2))) := by
  set g3 := gammaCritP 3
  set target := δ * g3
  have hg3_pos : 0 < g3 := gammaCritP_pos (Or.inl rfl)
  have ht0 : 0 < target := mul_pos hδ0 hg3_pos
  have hpsi := psiStopDrop_properties_and_quad_lower hδ0 hδ1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hη0_pos : 0 < η0 := lt_of_lt_of_le (by positivity) hηM
  have hη_lo : η0 < target / 2 := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_hi : η0 < (1 / 2 - target) / 2 := lt_of_lt_of_le hη_lt (min_le_right _ _)
  set t_lo := Nat.floor ((target - η0) * (M : ℝ))
  set t_hi := Nat.floor ((target + η0) * (M : ℝ))
  have ht_lo_ge1 : 1 ≤ t_lo := Nat.le_floor (by
    push_cast; have : 2 ≤ η0 * (M : ℝ) := (div_le_iff₀ hM_pos).mp hηM; nlinarith)
  have ht_lo_pos : (0 : ℝ) < (t_lo : ℝ) := by exact_mod_cast ht_lo_ge1
  have ht_lo_ub : (t_lo : ℝ) ≤ (target - η0) * (M : ℝ) := Nat.floor_le (by nlinarith)
  have ht_lo_lt : (t_lo : ℝ) < target * (M : ℝ) := by nlinarith
  have ht_hi_lb : (target + η0 / 2) * (M : ℝ) ≤ (t_hi : ℝ) := by
    have hf : (target + η0) * (M : ℝ) < (t_hi : ℝ) + 1 := Nat.lt_floor_add_one _
    have : 2 ≤ η0 * (M : ℝ) := (div_le_iff₀ hM_pos).mp hηM; nlinarith
  have ht_hi_ub : (t_hi : ℝ) ≤ (target + η0) * (M : ℝ) := Nat.floor_le (by nlinarith)
  have h2t_hi : 2 * t_hi ≤ M := by exact_mod_cast (by nlinarith : (2 * t_hi : ℝ) ≤ (M : ℝ))
  have ht_hi_gt : target * (M : ℝ) < (t_hi : ℝ) := by nlinarith
  have hsub : (dyadicOddShell M).filter (fun x => η0 < |(tauDropC c δ x : ℝ) / (M : ℝ) - target|) ⊆
      ((dyadicOddShell M).filter (fun x => tauDropC c δ x ≤ t_lo)) ∪
      ((dyadicOddShell M).filter (fun x => t_hi < tauDropC c δ x)) := by
    intro x hx; simp only [Finset.mem_union, Finset.mem_filter] at hx ⊢
    rcases lt_abs.mp hx.2 with hpos | hneg
    · right; refine ⟨hx.1, ?_⟩
      exact Nat.cast_lt (α := ℝ).mp (lt_of_le_of_lt ht_hi_ub ((lt_div_iff₀ hM_pos).mp (by linarith)))
    · left; refine ⟨hx.1, Nat.le_floor ((div_lt_iff₀ hM_pos).mp (by linarith)).le⟩
  have hq_lo : (η0 / 2) ^ 2 / (6 * g3 ^ 2) ≤ psiStopDrop δ ((t_lo : ℝ) / (M : ℝ)) := by
    have hα_mem : (t_lo : ℝ) / (M : ℝ) ∈ Set.Ioc 0 (1 / 2 : ℝ) :=
      ⟨div_pos ht_lo_pos hM_pos, (div_le_iff₀ hM_pos).mpr (by nlinarith)⟩
    have hdiff : η0 / 2 ≤ target - (t_lo : ℝ) / (M : ℝ) := by
      linarith [(div_le_iff₀ hM_pos).mpr ht_lo_ub]
    exact (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans (hpsi.2.2.2 _ hα_mem)
  have hq_hi : (η0 / 2) ^ 2 / (6 * g3 ^ 2) ≤ psiStopDrop δ ((t_hi : ℝ) / (M : ℝ)) := by
    have hα_mem : (t_hi : ℝ) / (M : ℝ) ∈ Set.Ioc 0 (1 / 2 : ℝ) :=
      ⟨div_pos (by nlinarith) hM_pos, (div_le_iff₀ hM_pos).mpr (by nlinarith)⟩
    have hdiff : η0 / 2 ≤ (t_hi : ℝ) / (M : ℝ) - target := by
      linarith [(le_div_iff₀ hM_pos).mpr ht_hi_lb]
    exact (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans (hpsi.2.2.2 _ hα_mem)
  have h1 := (three_x_c_drop_stopping_time_lower_and_upper_ld (c := c) (M := M) (t := t_lo)
    hc hc_pos hδ0 hδ1).1 ht_lo_ge1 ht_lo_lt
  have h2 := (three_x_c_drop_stopping_time_lower_and_upper_ld (c := c) (M := M) (t := t_hi)
    hc hc_pos hδ0 hδ1).2 ht_hi_gt h2t_hi hM0
  have hrew_exp : -(M : ℝ) * (η0 / 2) ^ 2 / (6 * g3 ^ 2) =
      -(M : ℝ) * ((η0 / 2) ^ 2 / (6 * g3 ^ 2)) := by ring
  have he1 : Real.exp (-(M : ℝ) * psiStopDrop δ ((t_lo : ℝ) / (M : ℝ))) ≤
      Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / (6 * g3 ^ 2)) := by
    rw [hrew_exp]; exact Real.exp_le_exp.mpr (by nlinarith only [hM_pos, hq_lo])
  have he2 : Real.exp (-(M : ℝ) * psiStopDrop δ ((t_hi : ℝ) / (M : ℝ))) ≤
      Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / (6 * g3 ^ 2)) := by
    rw [hrew_exp]; exact Real.exp_le_exp.mpr (by nlinarith only [hM_pos, hq_hi])
  have ht_lo_M : (t_lo : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by
    have : (t_lo : ℝ) ≤ (M : ℝ) := by nlinarith
    push_cast; linarith
  have hM2_ge1 : (1 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M + 2 by omega)
  have hcu : (((dyadicOddShell M).filter
        (fun x => η0 < |(tauDropC c δ x : ℝ) / (M : ℝ) - target|)).card : ℝ) ≤
      (((dyadicOddShell M).filter (fun x => tauDropC c δ x ≤ t_lo)).card : ℝ) +
      (((dyadicOddShell M).filter (fun x => t_hi < tauDropC c δ x)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcard1 := h1.trans (mul_le_mul_of_nonneg_left he1
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  have hcard2 := h2.trans (mul_le_mul_of_nonneg_left he2
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  have hstep1 : 4 * (t_lo : ℝ) * ((dyadicOddShell M).card : ℝ) *
      Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / (6 * g3 ^ 2)) +
      64 * ((dyadicOddShell M).card : ℝ) *
      Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / (6 * g3 ^ 2)) ≤
      ((dyadicOddShell M).card : ℝ) *
        (68 * ((M + 2 : ℕ) : ℝ) * Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / (6 * g3 ^ 2))) := by
    have hcoeff : 4 * (t_lo : ℝ) + 64 ≤ 68 * ((M + 2 : ℕ) : ℝ) := by linarith [ht_lo_M, hM2_ge1]
    calc _ = ((dyadicOddShell M).card : ℝ) *
            ((4 * (t_lo : ℝ) + 64) * Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / (6 * g3 ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le) (Nat.cast_nonneg _)
  exact (hcu.trans (add_le_add hcard1 hcard2)).trans hstep1

/-- Exact finite-shell `L^r` convergence rate `O_{c,δ,r}((log(M+2)/M)^{r/2})` for every real
`r > 0`, convergent reciprocal sum, `O(1 / log(N + 1))` Tao logarithmic density, and all-`σ ∈ [0, 1)`
Dirichlet density-`1` for `tauDropC c δ`. -/
theorem three_x_c_drop_stopping_time_lr_and_density_one {c : ℕ} {δ r η : ℝ}
    (hc : c % 2 = 1) (hc_pos : 1 ≤ c) (hδ0 : 0 < δ) (hδ1 : δ < deltaMaxP 3)
    (hr : 0 < r) (hη : 0 < η) :
    (∃ C > 0, ∀ M : ℕ, 2 ≤ M →
      (∑ x ∈ dyadicOddShell M,
          |(tauDropC c δ x : ℝ) / Real.logb 2 (x : ℝ) - δ * gammaCritP 3| ^ r) /
        ((dyadicOddShell M).card : ℝ) ≤
        C * (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2)) ∧
    (let S := {x : ℕ | x % 2 = 1 →
        |(tauDropC c δ x : ℝ) / Real.logb 2 (x : ℝ) - δ * gammaCritP 3| ≤ η}
      ∃ C_harm > 0,
        Summable (fun x : ℕ => if x ∈ Sᶜ then (x : ℝ)⁻¹ else 0) ∧
        (∀ N : ℕ, 2 ≤ N → logDensityAt Sᶜ N ≤ C_harm / Real.log ((N + 1 : ℕ) : ℝ)) ∧
        (∀ σ : ℝ, 0 ≤ σ → σ < 1 → Tendsto (fun N : ℕ => dirichletDensityAt S σ N) atTop (nhds 1))) := by
  set g3 := gammaCritP 3
  set target := δ * g3
  have hg3_pos : 0 < g3 := gammaCritP_pos (Or.inl rfl)
  have ht0 : 0 < target := mul_pos hδ0 hg3_pos
  have ht_half : target < 1 / 2 := by
    have := mul_lt_mul_of_pos_right hδ1 hg3_pos
    linarith [deltaMaxP_mul_gammaCritP (p := 3) (Or.inl rfl)]
  have hband_M := fun (M : ℕ) (η0 : ℝ) =>
    drop_band_bound (c := c) (M := M) (δ := δ) (η0 := η0) hc hc_pos hδ0 hδ1
  constructor
  · set K_r : ℝ := 2 * Real.sqrt (6 * g3 ^ 2 * (r / 2 + 2))
    have hKr_pos : 0 < K_r := by positivity
    set gap := min (target / 2) ((1 / 2 - target) / 2)
    have hev_small : ∀ᶠ M : ℕ in atTop,
        K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) < gap := by
      have ht : Tendsto (fun M : ℕ =>
          K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ))) atTop (nhds 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0 |>.comp tendsto_log_succ2_div_nat).const_mul K_r
      exact ht.eventually (gt_mem_nhds (lt_min (by linarith) (by linarith)))
    have hev_M : ∀ᶠ M : ℕ in atTop,
        2 ≤ M ∧ M0DropC c δ ≤ M ∧ 4 / K_r ^ 2 ≤ (M : ℝ) ∧
        K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) < gap := by
      filter_upwards [eventually_ge_atTop (max 2 (max (M0DropC c δ) (Nat.ceil (4 / K_r ^ 2)))),
        hev_small] with M hM hs
      refine ⟨le_trans (le_max_left _ _) hM,
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM,
        le_trans (Nat.le_ceil _) (by
          exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM), hs⟩
    obtain ⟨M0, hM0_spec⟩ := eventually_atTop.mp hev_M
    refine shell_lr_combine ht0 ht_half (tauDropC_le_cap c δ) hr hKr_pos (by norm_num : (0 : ℝ) ≤ 68)
      (M0 := M0) fun M hM => ?_
    obtain ⟨hM2, hM0D, hM4K, hsmall⟩ := hM0_spec M hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hηM : 2 / (M : ℝ) ≤ K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) := by
      rw [div_le_iff₀ hM_pos]
      have hsq : (2 : ℝ) ^ 2 ≤
          (K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) * (M : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (Real.log_nonneg
          (by exact_mod_cast (show 1 ≤ M + 2 by omega))) hM_pos.le)]
        have h1 : Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ) * (M : ℝ) ^ 2 =
            Real.log ((M + 2 : ℕ) : ℝ) * (M : ℝ) := by field_simp [hM_pos.ne']
        have h2 : 4 ≤ K_r ^ 2 * (M : ℝ) := by linarith [(div_le_iff₀ (sq_pos_of_pos hKr_pos)).mp hM4K]
        nlinarith [log_succ2_ge_one M hM2]
      exact le_of_sq_le_sq hsq (by positivity)
    have hbd := hband_M M (K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)))
      hM2 hM0D hηM hsmall
    have hexp_id : -(M : ℝ) * ((K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) / 2) ^ 2) /
        (6 * g3 ^ 2) = -(r / 2 + 2) * Real.log ((M + 2 : ℕ) : ℝ) := by
      have hKr_sq : K_r ^ 2 = 4 * (6 * g3 ^ 2 * (r / 2 + 2)) := by
        dsimp [K_r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      have hsq_l : Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ 2 =
          Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ) :=
        Real.sq_sqrt (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M + 2 by omega))) hM_pos.le)
      rw [div_pow, mul_pow, hKr_sq, hsq_l]; field_simp [hM_pos.ne', hg3_pos.ne']; ring
    rwa [hexp_id] at hbd
  · intro S
    set η0 := min (η / 2) (min (target / 4) ((1 / 2 - target) / 4))
    have hη0_pos : 0 < η0 := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hη0_lt : η0 < min (target / 2) ((1 / 2 - target) / 2) :=
      lt_min (lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith))
        (lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith))
    set M0 := max 2 (max (M0DropC c δ) (Nat.ceil (2 / η0)))
    set c_exp := (η0 / 2) ^ 2 / (6 * g3 ^ 2)
    obtain ⟨C_harm, hCh_pos, hsum, hlog, hdir⟩ :=
      density_one_of_oddShell_exp_tail (E := S) (C := 68) (c_exp := c_exp) (M0 := M0)
        (by norm_num) (by positivity)
        (fun M hM => by
          have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM
          have hM0D : M0DropC c δ ≤ M := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM
          have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
          have hηM : 2 / (M : ℝ) ≤ η0 := by
            have h1 : 2 / η0 ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by
              exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM)
            rw [div_le_iff₀ hM_pos]; linarith [(div_le_iff₀ hη0_pos).mp h1]
          have hsub : (dyadicOddShell M).filter (fun x => x ∈ Sᶜ) ⊆
              (dyadicOddShell M).filter (fun x => η0 < |(tauDropC c δ x : ℝ) / (M : ℝ) - target|) := by
            intro x hx; simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le,
              Finset.mem_filter] at hx ⊢
            obtain ⟨hx_sh, _, hgt⟩ := hx
            have htri := tau_div_log2_sub_div_M_le (by omega) hx_sh
              (le_trans ((dyadicOddShell_log2_bounds hx_sh).1 ▸ tauDropC_le_cap c δ x) (by omega))
            have h1 := abs_sub_le ((tauDropC c δ x : ℝ) / Real.logb 2 (x : ℝ))
              ((tauDropC c δ x : ℝ) / (M : ℝ)) target
            have hη_ge : 2 * η0 ≤ η := by
              linarith [min_le_left (η / 2) (min (target / 4) ((1 / 2 - target) / 4))]
            have h1M : 1 / (M : ℝ) ≤ η0 / 2 := by
              rw [show 1 / (M : ℝ) = (2 / (M : ℝ)) / 2 by ring]; linarith
            exact ⟨hx_sh, by linarith⟩
          have hbd := hband_M M η0 hM2 hM0D hηM hη0_lt
          have heq : -(M : ℝ) * (η0 / 2) ^ 2 / (6 * g3 ^ 2) = -c_exp * (M : ℝ) := by dsimp [c_exp]; ring
          rw [heq] at hbd
          have hcard : (((dyadicOddShell M).filter (fun x => x ∈ Sᶜ)).card : ℝ) ≤
              (((dyadicOddShell M).filter
                (fun x => η0 < |(tauDropC c δ x : ℝ) / (M : ℝ) - δ * gammaCritP 3|)).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card (by simpa [target, g3] using hsub))
          push_cast at hbd ⊢
          convert le_trans hcard hbd)
        (fun _ hx hxodd => by omega)
    exact ⟨C_harm, hCh_pos, by convert hsum, hlog, hdir⟩

end PostTaoBridge.OddCStopTimeDropConcentration

/- APAF Bioinformatics | OddCStopTimeDropConcentration.lean | Approved | 2026-12-28 -/
