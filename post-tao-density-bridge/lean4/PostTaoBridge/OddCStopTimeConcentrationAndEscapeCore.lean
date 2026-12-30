/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCTrajectoryTubeAndTerrasTube
import PostTaoBridge.OddCStopTimeEscapeLD
import PostTaoBridge.OddCStopTimeDropConcentration

/-!
# Stopping-Time Concentration, Permanent Escape & Core Bundle (`PT #316` Core)

Completes `PT #316` on top of `OddCStopTimeRateAndConcentrationBase`,
`OddCStopTimeShellAndStoppingDefs`, `OddCStopTimeDropLD`, `OddCStopTimeEscapeLD`,
`OddCStopTimeDropConcentration`, and `OddCTrajectoryTubeAndTerrasTube`:

1. **`all_odd_p_ge5_escape_time_ld_lr_and_min_altitude`**: exact two-sided finite-`N`
   escape-time LD bounds, `L^r` convergence `O_{p,c,δ,r}((log(M+2)/M)^{r/2})` for every
   real `r > 0`, permanent escape `T_{p,c}^t(x) > x^{1 + δ}` on
   `[(δ * γ_p + η) * log_2 x, k_η(x)]`, and minimum altitude `T_{p,c}^t(x) ≥ x^{1 - ε}`
   on `[0, k_η(x)]` via `PT #315` `STubeSet`, with convergent reciprocal sum,
   `O(1 / log(N + 1))` Tao log density, and all-`σ ∈ [0, 1)` Dirichlet density-`1`.
2. **`pt316_slope_foil_and_nonvacuity_witnesses`** (`3x + c` vs `5x + c` vs `3x - 1`
   cycles `5, 17`, multi-prime `gammaCritP`/`deltaMaxP` identities, exact integer checks).
3. Principal bundle **`odd_c_stop_time_concentration_and_escape_core`**.

**Scope limit:** Governs finite-shell stopping-time concentration and finite-horizon
escape altitudes (`t ≤ Nat.log 2 x / 2` and `t ≤ k_η(x)`). Does not exclude zero-density
divergent orbits or nontrivial cycles of `3x + 1`, and does not close the Collatz
conjecture or Wall 3 Q1.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCStopTimeConcentrationAndEscapeCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
open PostTaoBridge.OddCUniversalPAndLogDensityBase
open PostTaoBridge.OddCKorecOptimalScalingBase
open PostTaoBridge.OddCTrajectoryTubeAndTerrasBase
open PostTaoBridge.OddCTrajectoryTubeAndTerrasTube
open PostTaoBridge.OddCStopTimeRateAndConcentrationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCStopTimeDropLD
open PostTaoBridge.OddCStopTimeEscapeLD
open PostTaoBridge.OddCStopTimeDropConcentration

private lemma h5c_of_log_le {c M : ℕ} (hM : 2 * Nat.log 2 (5 * c) + 2 ≤ M) :
    5 * (c : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) / 2) := by
  have hnat : 5 * c < 2 ^ (Nat.log 2 (5 * c) + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (5 * c)
  have hle : ((Nat.log 2 (5 * c) + 1 : ℕ) : ℝ) ≤ (M : ℝ) / 2 := by
    have h : 2 * ((Nat.log 2 (5 * c) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast (show 2 * (Nat.log 2 (5 * c) + 1) ≤ M by omega)
    linarith only [h]
  calc 5 * (c : ℝ) = ((5 * c : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((2 ^ (Nat.log 2 (5 * c) + 1) : ℕ) : ℝ) := by exact_mod_cast hnat.le
    _ = (2 : ℝ) ^ ((Nat.log 2 (5 * c) + 1 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    _ ≤ (2 : ℝ) ^ ((M : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle

private lemma esc_quad_lo {p M : ℕ} {δ η0 : ℝ} {t_lo : ℕ}
    (hp5 : 5 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ < deltaMaxP p)
    (hM_pos : (0 : ℝ) < (M : ℝ)) (hMδ : 1 / (M : ℝ) < δ / 2)
    (hη2 : 2 / (M : ℝ) ≤ η0) (hηgp : 2 * gammaCritP p / (M : ℝ) ≤ η0)
    (hη_lo : η0 < (δ * gammaCritP p - δ / (Real.logb 2 (p : ℝ) - 1)) / 2)
    (ht_lo_ub : (t_lo : ℝ) ≤ (δ * gammaCritP p - η0) * (M : ℝ))
    (ht_lo_lb : (δ * gammaCritP p - η0) * (M : ℝ) - 1 < (t_lo : ℝ))
    (ht_lo_lt' : (t_lo : ℝ) < (δ - 1 / (M : ℝ)) * gammaCritP p * (M : ℝ)) :
    (η0 / 2) ^ 2 / (6 * gammaCritP p * max (gammaCritP p) 1) ≤
      psiStopEsc p (δ - 1 / (M : ℝ)) ((t_lo : ℝ) / (M : ℝ)) := by
  set b := Real.logb 2 (p : ℝ)
  set gp := gammaCritP p
  set δ' := δ - 1 / (M : ℝ)
  have hb2 : 2 < b := by dsimp [b]; rw [Real.logb]; linarith only [(p5_log2_gt_nine_fourths hp5).1]
  have hbm : 0 < b - 1 := by linarith only [hb2]
  have hgp_pos : 0 < gp := gammaCritP_pos (Or.inr hp5)
  have hη0_pos : 0 < η0 := lt_of_lt_of_le (div_pos (by norm_num) hM_pos) hη2
  have hδ'0 : 0 < δ' := by dsimp [δ']; linarith only [hMδ, hδ0]
  have hδ'1 : δ' < deltaMaxP p := by dsimp [δ']; linarith only [hδ1, div_pos one_pos hM_pos]
  have hDp_pos : 0 < 6 * gp * max gp 1 :=
    mul_pos (mul_pos (by norm_num) hgp_pos) (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hα_hi : (t_lo : ℝ) / (M : ℝ) ≤ 1 / 2 := (div_le_iff₀ hM_pos).mpr (by
    have hmul := mul_lt_mul_of_pos_right hδ'1 hgp_pos
    have h1 : δ' * gp < 1 / 2 := by linarith only [hmul, deltaMaxP_mul_gammaCritP (p := p) (Or.inr hp5)]
    nlinarith only [h1, ht_lo_lt', hM_pos])
  have hα_lo : δ' / (b - 1) < (t_lo : ℝ) / (M : ℝ) := by
    rw [div_lt_div_iff₀ hbm hM_pos]
    have h1 : 1 ≤ η0 * (M : ℝ) / 2 := by linarith only [(div_le_iff₀ hM_pos).mp hη2]
    have h2 : δ' < δ := by dsimp [δ']; linarith only [div_pos one_pos hM_pos]
    have hmul_b : δ < (δ * gp - 2 * η0) * (b - 1) := (div_lt_iff₀ hbm).mp (by linarith only [hη_lo])
    have hstep : δ * (M : ℝ) < (δ * gp - 2 * η0) * (b - 1) * (M : ℝ) :=
      mul_lt_mul_of_pos_right hmul_b hM_pos
    have hstep2 : b - 1 ≤ η0 * (M : ℝ) * (b - 1) := by nlinarith only [hbm, h1]
    have htl : ((δ * gp - η0) * (M : ℝ) - 1) * (b - 1) < (t_lo : ℝ) * (b - 1) :=
      mul_lt_mul_of_pos_right ht_lo_lb hbm
    nlinarith only [h2, hstep, hstep2, htl, hM_pos]
  have hdiff : η0 / 2 ≤ δ' * gp - (t_lo : ℝ) / (M : ℝ) := by
    have h1 : gp / (M : ℝ) ≤ η0 / 2 := by
      rw [div_le_iff₀ hM_pos]; linarith only [(div_le_iff₀ hM_pos).mp hηgp]
    have h2 : δ' * gp = δ * gp - gp / (M : ℝ) := by dsimp [δ']; ring
    have h3 : (t_lo : ℝ) / (M : ℝ) ≤ δ * gp - η0 := (div_le_iff₀ hM_pos).mpr ht_lo_ub
    linarith only [h1, h2, h3]
  have hsq : (η0 / 2) ^ 2 ≤ ((t_lo : ℝ) / (M : ℝ) - δ' * gp) ^ 2 := by
    nlinarith only [hη0_pos, hdiff]
  exact (div_le_div_of_nonneg_right hsq hDp_pos.le).trans
    ((psiStopEsc_properties_and_quad_lower hp5 hδ'0 hδ'1).2.2.2 _ ⟨hα_lo, hα_hi⟩)

private lemma esc_band_bound {p c M : ℕ} {δ η0 : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hc_pos : 1 ≤ c)
    (hδ0 : 0 < δ) (hδ1 : δ < deltaMaxP p) (hM2 : 2 ≤ M)
    (h5c : 5 * (c : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) / 2))
    (hMδ : 1 / (M : ℝ) < δ / 2)
    (hη_lb : max (2 / (M : ℝ)) (max (2 * gammaCritP p / (M : ℝ)) (δ / (M : ℝ))) ≤ η0)
    (hη_lt : η0 < min ((δ * gammaCritP p - δ / (Real.logb 2 (p : ℝ) - 1)) / 2)
      ((1 + δ) / Real.logb 2 (p : ℝ) - δ * gammaCritP p)) :
    (((dyadicOddShell M).filter (fun x =>
        η0 < |(tauEscP p c δ x : ℝ) / (M : ℝ) - δ * gammaCritP p|)).card : ℝ) ≤
      ((dyadicOddShell M).card : ℝ) *
        ((4 + 4 * (2 : ℝ) ^ (δ + 1)) * ((M + 2 : ℕ) : ℝ) *
          Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / (6 * gammaCritP p * max (gammaCritP p) 1))) := by
  set b := Real.logb 2 (p : ℝ)
  set gp := gammaCritP p
  set target := δ * gp
  set D_p := 6 * gp * max gp 1
  have hb2 : 2 < b := by dsimp [b]; rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths hp5).1]
  have hgp_eq : gp = 1 / (b - 2) := gammaCritP_of_ge5 hp5
  have hgp_pos : 0 < gp := gammaCritP_pos (Or.inr hp5)
  have hDp_pos : 0 < D_p := mul_pos (mul_pos (by norm_num) hgp_pos) (lt_of_lt_of_le one_pos (le_max_right _ _))
  have hM1 : 1 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hη2 : 2 / (M : ℝ) ≤ η0 := le_trans (le_max_left _ _) hη_lb
  have hηgp : 2 * gp / (M : ℝ) ≤ η0 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hη_lb
  have hηδ : δ / (M : ℝ) ≤ η0 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hη_lb
  have hη0_pos : 0 < η0 := lt_of_lt_of_le (by positivity) hη2
  have hη_lo : η0 < (target - δ / (b - 1)) / 2 := lt_of_lt_of_le hη_lt (min_le_left _ _)
  have hη_hi : η0 < (1 + δ) / b - target := lt_of_lt_of_le hη_lt (min_le_right _ _)
  have hδ_left_pos : 0 < δ / (b - 1) := div_pos hδ0 (by linarith)
  set δ' := δ - 1 / (M : ℝ)
  have hδ'0 : 0 < δ' := by dsimp [δ']; linarith
  have hδ'1 : δ' < deltaMaxP p := by dsimp [δ']; linarith [div_pos one_pos hM_pos]
  set t_lo := Nat.floor ((target - η0) * (M : ℝ))
  set t_hi := Nat.floor ((target + η0) * (M : ℝ))
  have ht_lo_ge1 : 1 ≤ t_lo := Nat.le_floor (by
    push_cast; have : 2 ≤ η0 * (M : ℝ) := (div_le_iff₀ hM_pos).mp hη2; nlinarith)
  have ht_lo_ub : (t_lo : ℝ) ≤ (target - η0) * (M : ℝ) := Nat.floor_le (by nlinarith)
  have ht_lo_lb : (target - η0) * (M : ℝ) - 1 < (t_lo : ℝ) := by
    linarith [Nat.lt_floor_add_one ((target - η0) * (M : ℝ))]
  have ht_lo_lt' : (t_lo : ℝ) < δ' * gp * (M : ℝ) := by
    have h1 : 2 * gp ≤ η0 * (M : ℝ) := (div_le_iff₀ hM_pos).mp hηgp
    have h2 : δ' * gp * (M : ℝ) = target * (M : ℝ) - gp := by dsimp [δ', target]; field_simp [hM_pos.ne']
    linarith
  have ht_hi_lb : (target + η0 / 2) * (M : ℝ) ≤ (t_hi : ℝ) := by
    have hf : (target + η0) * (M : ℝ) < (t_hi : ℝ) + 1 := Nat.lt_floor_add_one _
    have : 2 ≤ η0 * (M : ℝ) := (div_le_iff₀ hM_pos).mp hη2; nlinarith
  have ht_hi_ub : (t_hi : ℝ) ≤ (target + η0) * (M : ℝ) := Nat.floor_le (by nlinarith)
  have ht_hi_gt : target * (M : ℝ) < (t_hi : ℝ) := by nlinarith
  have ht_hi_ge1 : 1 ≤ t_hi := by
    have : 2 ≤ η0 * (M : ℝ) := (div_le_iff₀ hM_pos).mp hη2
    exact_mod_cast (by nlinarith : (1 : ℝ) ≤ (t_hi : ℝ))
  have ht_hi_hor : (t_hi : ℝ) * b ≤ (1 + δ) * (M : ℝ) := by
    calc (t_hi : ℝ) * b ≤ (((1 + δ) / b) * (M : ℝ)) * b :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
      _ = (1 + δ) * (M : ℝ) := by field_simp [(by linarith : b ≠ 0)]
  have hδ_le_thi : δ ≤ (t_hi : ℝ) := by
    have : δ ≤ η0 * (M : ℝ) := (div_le_iff₀ hM_pos).mp hηδ
    nlinarith [mul_pos hδ0 hgp_pos]
  have hsub : (dyadicOddShell M).filter (fun x => η0 < |(tauEscP p c δ x : ℝ) / (M : ℝ) - target|) ⊆
      ((dyadicOddShell M).filter (fun x => tauEscP p c δ x ≤ t_lo)) ∪
      ((dyadicOddShell M).filter (fun x => t_hi < tauEscP p c δ x)) := by
    intro x hx; simp only [Finset.mem_union, Finset.mem_filter] at hx ⊢
    rcases lt_abs.mp hx.2 with hpos | hneg
    · right; refine ⟨hx.1, ?_⟩
      exact Nat.cast_lt (α := ℝ).mp (lt_of_le_of_lt ht_hi_ub ((lt_div_iff₀ hM_pos).mp (by linarith)))
    · left; refine ⟨hx.1, Nat.le_floor ((div_lt_iff₀ hM_pos).mp (by linarith)).le⟩
  have hq_lo : (η0 / 2) ^ 2 / D_p ≤ psiStopEsc p δ' ((t_lo : ℝ) / (M : ℝ)) :=
    esc_quad_lo hp5 hδ0 hδ1 hM_pos hMδ hη2 hηgp hη_lo ht_lo_ub ht_lo_lb ht_lo_lt'
  have hq_hi : (η0 / 2) ^ 2 / D_p ≤ psiStopEsc p δ ((t_hi : ℝ) / (M : ℝ)) := by
    have hα_hi : (t_hi : ℝ) / (M : ℝ) ≤ 1 / 2 := (div_le_iff₀ hM_pos).mpr (by
      have h2b := p_ge5_two_mul_one_add_lt_log2 hp5 hδ1
      have h1 : (1 + δ) / b < 1 / 2 := by
        rw [div_lt_div_iff₀ (by linarith only [hb2]) (by norm_num)]; linarith only [h2b]
      have h2 : (t_hi : ℝ) ≤ ((1 + δ) / b) * (M : ℝ) := by
        rw [div_mul_eq_mul_div]; exact (le_div_iff₀ (by linarith only [hb2])).mpr ht_hi_hor
      nlinarith only [h1, h2, hM_pos])
    have hleft_gap : δ / (b - 1) < target := by
      rw [show target = δ / (b - 2) by dsimp [target]; rw [hgp_eq]; ring]
      exact div_lt_div_of_pos_left hδ0 (by linarith only [hb2]) (by linarith only [hb2])
    have hα_lo : δ / (b - 1) < (t_hi : ℝ) / (M : ℝ) :=
      lt_trans hleft_gap ((lt_div_iff₀ hM_pos).mpr ht_hi_gt)
    have hdiff : η0 / 2 ≤ (t_hi : ℝ) / (M : ℝ) - target := by
      linarith only [(le_div_iff₀ hM_pos).mpr ht_hi_lb]
    have hsq : (η0 / 2) ^ 2 ≤ ((t_hi : ℝ) / (M : ℝ) - target) ^ 2 := by
      nlinarith only [hη0_pos, hdiff]
    exact (div_le_div_of_nonneg_right hsq hDp_pos.le).trans
      ((psiStopEsc_properties_and_quad_lower hp5 hδ0 hδ1).2.2.2 _ ⟨hα_lo, hα_hi⟩)
  have hld1 := (all_odd_p_ge5_escape_time_lower_and_upper_ld (p := p) (c := c) (M := M) (t := t_lo)
    hp hp5 hc hc_pos hδ0 hδ1 hM1).2.1 h5c ht_lo_ge1 (by linarith) ht_lo_lt'
  have hld2 := (all_odd_p_ge5_escape_time_lower_and_upper_ld (p := p) (c := c) (M := M) (t := t_hi)
    hp hp5 hc hc_pos hδ0 hδ1 hM1).2.2 ht_hi_ge1 ht_hi_gt ht_hi_hor hδ_le_thi
  have hrew_exp : -(M : ℝ) * (η0 / 2) ^ 2 / D_p = -(M : ℝ) * ((η0 / 2) ^ 2 / D_p) := by ring
  have he1 : Real.exp (-(M : ℝ) * psiStopEsc p δ' ((t_lo : ℝ) / (M : ℝ))) ≤
      Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / D_p) := by
    rw [hrew_exp]; exact Real.exp_le_exp.mpr (by nlinarith only [hM_pos, hq_lo])
  have he2 : Real.exp (-(M : ℝ) * psiStopEsc p δ ((t_hi : ℝ) / (M : ℝ))) ≤
      Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / D_p) := by
    rw [hrew_exp]; exact Real.exp_le_exp.mpr (by nlinarith only [hM_pos, hq_hi])
  have ht_lo_M : (t_lo : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by
    have hmul := mul_lt_mul_of_pos_right hδ'1 hgp_pos
    have h1 : δ' * gp < 1 / 2 := by
      linarith only [hmul, deltaMaxP_mul_gammaCritP (p := p) (Or.inr hp5)]
    have h2 : (t_lo : ℝ) ≤ (M : ℝ) := by nlinarith only [h1, ht_lo_lt', hM_pos]
    push_cast; linarith only [h2]
  have hM2_ge1 : (1 : ℝ) ≤ ((M + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ M + 2 by omega)
  have hcu : (((dyadicOddShell M).filter
        (fun x => η0 < |(tauEscP p c δ x : ℝ) / (M : ℝ) - target|)).card : ℝ) ≤
      (((dyadicOddShell M).filter (fun x => tauEscP p c δ x ≤ t_lo)).card : ℝ) +
      (((dyadicOddShell M).filter (fun x => t_hi < tauEscP p c δ x)).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcard1 := hld1.trans (mul_le_mul_of_nonneg_left he1
    (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  have hcard2 := hld2.trans (mul_le_mul_of_nonneg_left he2
    (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)))
  have hstep1 : 4 * (t_lo : ℝ) * ((dyadicOddShell M).card : ℝ) *
      Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / D_p) +
      4 * (2 : ℝ) ^ (δ + 1) * ((dyadicOddShell M).card : ℝ) *
      Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / D_p) ≤
      ((dyadicOddShell M).card : ℝ) *
        ((4 + 4 * (2 : ℝ) ^ (δ + 1)) * ((M + 2 : ℕ) : ℝ) *
          Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / D_p)) := by
    have hcoeff : 4 * (t_lo : ℝ) + 4 * (2 : ℝ) ^ (δ + 1) ≤
        (4 + 4 * (2 : ℝ) ^ (δ + 1)) * ((M + 2 : ℕ) : ℝ) := by
      nlinarith only [ht_lo_M, hM2_ge1, show (0 : ℝ) ≤ (2 : ℝ) ^ (δ + 1) by positivity]
    calc _ = ((dyadicOddShell M).card : ℝ) *
            ((4 * (t_lo : ℝ) + 4 * (2 : ℝ) ^ (δ + 1)) *
              Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / D_p)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le) (Nat.cast_nonneg _)
  exact (hcu.trans (add_le_add hcard1 hcard2)).trans hstep1

/-- Combined all-odd `p ≥ 5`, all-odd `c ≥ 1` escape-time milestone: two-sided LD bounds,
finite-shell `L^r` convergence `O_{p,c,δ,r}((log(M+2)/M)^{r/2})`, permanent escape
`T_{p,c}^t(x) > x^{1 + δ}` on `[(δ * γ_p + η) * log_2 x, k_η(x)]`, minimum altitude
`T_{p,c}^t(x) ≥ x^{1 - ε}` on `[0, k_η(x)]`, convergent reciprocal sum, `O(1 / log(N + 1))`
Tao log density, and all-`σ ∈ [0, 1)` Dirichlet density-`1`. -/
theorem all_odd_p_ge5_escape_time_ld_lr_and_min_altitude {p c : ℕ} {δ r ε η : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hc_pos : 1 ≤ c)
    (hδ0 : 0 < δ) (hδ1 : δ < deltaMaxP p) (hr : 0 < r) (hε : 0 < ε) (hη : 0 < η) :
    (∀ M t : ℕ, 1 ≤ M →
      (5 * (c : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) / 2) → 1 ≤ t →
        (t : ℝ) ≤ (δ * (M : ℝ) - 1) / (Real.logb 2 (p : ℝ) - 1) →
        ((dyadicOddShell M).filter (fun x => tauEscP p c δ x ≤ t)).card = 0) ∧
      (5 * (c : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) / 2) → 1 ≤ t → 1 / (M : ℝ) < δ →
        (t : ℝ) < (δ - 1 / (M : ℝ)) * gammaCritP p * (M : ℝ) →
        (((dyadicOddShell M).filter (fun x => tauEscP p c δ x ≤ t)).card : ℝ) ≤
          4 * (t : ℝ) * ((dyadicOddShell M).card : ℝ) *
            Real.exp (-(M : ℝ) * psiStopEsc p (δ - 1 / (M : ℝ)) ((t : ℝ) / (M : ℝ)))) ∧
      (1 ≤ t → δ * gammaCritP p * (M : ℝ) < (t : ℝ) →
        (t : ℝ) * Real.logb 2 (p : ℝ) ≤ (1 + δ) * (M : ℝ) → δ ≤ (t : ℝ) →
        (((dyadicOddShell M).filter (fun x => t < tauEscP p c δ x)).card : ℝ) ≤
          4 * (2 : ℝ) ^ (δ + 1) * ((dyadicOddShell M).card : ℝ) *
            Real.exp (-(M : ℝ) * psiStopEsc p δ ((t : ℝ) / (M : ℝ))))) ∧
    (∃ C > 0, ∀ M : ℕ, 2 ≤ M →
      (∑ x ∈ dyadicOddShell M,
          |(tauEscP p c δ x : ℝ) / Real.logb 2 (x : ℝ) - δ * gammaCritP p| ^ r) /
        ((dyadicOddShell M).card : ℝ) ≤
        C * (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2)) ∧
    (∃ ε_tube > 0, ∃ S_esc : Set ℕ, ∃ C_harm > 0,
      ε_tube ≤ ε ∧
      (∀ x ∈ S_esc, max 2 (X0Korec p c ε_tube) ≤ x → x % 2 = 1 →
        |(tauEscP p c δ x : ℝ) / Real.logb 2 (x : ℝ) - δ * gammaCritP p| ≤ η ∧
        (∀ t ≤ kEta (etaOfPEps p ε_tube) x, (x : ℝ) ^ (1 - ε) ≤ ((syrOddStepP p c)^[t] x : ℝ)) ∧
        (∀ t : ℕ, (δ * gammaCritP p + η) * Real.logb 2 (x : ℝ) ≤ (t : ℝ) →
          t ≤ kEta (etaOfPEps p ε_tube) x → (x : ℝ) ^ (1 + δ) < ((syrOddStepP p c)^[t] x : ℝ))) ∧
      Summable (fun x : ℕ => if x ∈ S_escᶜ then (x : ℝ)⁻¹ else 0) ∧
      (∀ N : ℕ, 2 ≤ N → logDensityAt S_escᶜ N ≤ C_harm / Real.log ((N + 1 : ℕ) : ℝ)) ∧
      (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
        Tendsto (fun N : ℕ => dirichletDensityAt S_esc σ N) atTop (nhds 1))) := by
  set b := Real.logb 2 (p : ℝ)
  set gp := gammaCritP p
  set target := δ * gp
  have hb2 : 2 < b := by dsimp [b]; rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths hp5).1]
  have hgp_eq : gp = 1 / (b - 2) := gammaCritP_of_ge5 hp5
  have hgp_pos : 0 < gp := gammaCritP_pos (Or.inr hp5)
  have ht0 : 0 < target := mul_pos hδ0 hgp_pos
  have ht_half : target < 1 / 2 := by
    have := mul_lt_mul_of_pos_right hδ1 hgp_pos
    linarith [deltaMaxP_mul_gammaCritP (p := p) (Or.inr hp5)]
  have hhor_gap : target < (1 + δ) / b := by
    rw [show target = δ / (b - 2) by dsimp [target]; rw [hgp_eq]; ring,
      div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [p_ge5_two_mul_one_add_lt_log2 hp5 hδ1]
  have hleft_gap : δ / (b - 1) < target := by
    rw [show target = δ / (b - 2) by dsimp [target]; rw [hgp_eq]; ring]
    exact div_lt_div_of_pos_left hδ0 (by linarith) (by linarith)
  set D_p : ℝ := 6 * gp * max gp 1
  have hDp_pos : 0 < D_p := mul_pos (mul_pos (by norm_num) hgp_pos) (lt_of_lt_of_le one_pos (le_max_right _ _))
  set C_p : ℝ := 4 + 4 * (2 : ℝ) ^ (δ + 1)
  set B_step : ℝ := max 2 (max (2 * gp) δ)
  refine ⟨fun _ _ hM1 => all_odd_p_ge5_escape_time_lower_and_upper_ld hp hp5 hc hc_pos hδ0 hδ1 hM1, ?_, ?_⟩
  · set K_r : ℝ := 2 * Real.sqrt (D_p * (r / 2 + 2))
    have hKr_pos : 0 < K_r := by positivity
    set gap := min ((target - δ / (b - 1)) / 2) ((1 + δ) / b - target)
    have hev_small : ∀ᶠ M : ℕ in atTop,
        K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) < gap := by
      have ht : Tendsto (fun M : ℕ =>
          K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ))) atTop (nhds 0) := by
        simpa using (Real.continuous_sqrt.tendsto 0 |>.comp tendsto_log_succ2_div_nat).const_mul K_r
      exact ht.eventually (gt_mem_nhds (lt_min (by linarith) (by linarith)))
    set Mbase := max 2 (max (2 * Nat.log 2 (5 * c) + 2)
      (max (Nat.ceil (2 / δ) + 1) (Nat.ceil (B_step ^ 2 / K_r ^ 2))))
    obtain ⟨M0, hM0_spec⟩ := eventually_atTop.mp (show ∀ᶠ M : ℕ in atTop,
        Mbase ≤ M ∧ K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) < gap by
      filter_upwards [eventually_ge_atTop Mbase, hev_small] with M hM hs; exact ⟨hM, hs⟩)
    refine shell_lr_combine ht0 ht_half (tauEscP_le_cap p c δ) hr hKr_pos (by positivity : 0 ≤ C_p)
      (M0 := M0) fun M hM => ?_
    obtain ⟨hMb, hsmall⟩ := hM0_spec M hM
    have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hMb
    have h5c := h5c_of_log_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMb)
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hMδ : 1 / (M : ℝ) < δ / 2 := by
      have h1 : 2 / δ < (M : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by
        exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _)
          (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hMb))
      rw [div_lt_div_iff₀ hM_pos (by norm_num)]; linarith [(div_lt_iff₀ hδ0).mp h1]
    have hη_lb : max (2 / (M : ℝ)) (max (2 * gp / (M : ℝ)) (δ / (M : ℝ))) ≤
        K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) := by
      have h1 : B_step ^ 2 / K_r ^ 2 ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by
        exact_mod_cast le_trans (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))) hMb)
      rw [show max (2 / (M : ℝ)) (max (2 * gp / (M : ℝ)) (δ / (M : ℝ))) = B_step / (M : ℝ) by
        dsimp [B_step]; rw [max_div_div_right hM_pos.le, max_div_div_right hM_pos.le], div_le_iff₀ hM_pos]
      have hsq : B_step ^ 2 ≤ (K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) * (M : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg (Real.log_nonneg
          (by exact_mod_cast (show 1 ≤ M + 2 by omega))) hM_pos.le)]
        have h2 : B_step ^ 2 ≤ K_r ^ 2 * (M : ℝ) := by
          linarith [(div_le_iff₀ (sq_pos_of_pos hKr_pos)).mp h1]
        have h3 : Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ) * (M : ℝ) ^ 2 =
            Real.log ((M + 2 : ℕ) : ℝ) * (M : ℝ) := by field_simp [hM_pos.ne']
        nlinarith [log_succ2_ge_one M hM2]
      exact le_of_sq_le_sq hsq (by positivity)
    have hbd := esc_band_bound hp hp5 hc hc_pos hδ0 hδ1 hM2 h5c hMδ hη_lb hsmall
    have hexp_id : -(M : ℝ) * ((K_r * Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) / 2) ^ 2) / D_p =
        -(r / 2 + 2) * Real.log ((M + 2 : ℕ) : ℝ) := by
      have hKr_sq : K_r ^ 2 = 4 * (D_p * (r / 2 + 2)) := by
        dsimp [K_r]; rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
      have hsq_l : Real.sqrt (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ 2 =
          Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ) :=
        Real.sq_sqrt (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ M + 2 by omega))) hM_pos.le)
      rw [div_pow, mul_pow, hKr_sq, hsq_l]; field_simp [hM_pos.ne', hDp_pos.ne']; ring
    rwa [hexp_id] at hbd
  · set ε_tube := min ε (η / (2 * gp))
    have hε_t_pos : 0 < ε_tube := lt_min hε (div_pos hη (by positivity))
    have hε_t_le : ε_tube ≤ ε := min_le_left _ _
    have hε_t_η : ε_tube ≤ η / (2 * gp) := min_le_right _ _
    let S_tau : Set ℕ := {x : ℕ | x % 2 = 1 →
      |(tauEscP p c δ x : ℝ) / Real.logb 2 (x : ℝ) - target| ≤ η}
    let S_esc : Set ℕ := STubeSet p c ε_tube ∩ S_tau
    set η_t := etaOfPEps p ε_tube
    obtain ⟨hηt0, _, _⟩ := etaOfPEps_spec (p := p) (by omega) hε_t_pos
    have htube := all_odd_p_simultaneous_trajectory_tube (p := p) (c := c) (ε := ε_tube)
      hp (by omega) hc hc_pos hε_t_pos
    set η0 := min (η / 2) (min ((target - δ / (b - 1)) / 4) (((1 + δ) / b - target) / 2))
    have hη0_pos : 0 < η0 := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hη0_lt : η0 < min ((target - δ / (b - 1)) / 2) ((1 + δ) / b - target) :=
      lt_min (lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith))
        (lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith))
    set c_exp := min ((η0 / 2) ^ 2 / D_p) (η_t ^ 2 * Real.log 2 / 24)
    set C_tot := C_p + 8 + 32 / η_t ^ 2 + 16 / η_t ^ 2
    set M0 := max 2 (max (2 * Nat.log 2 (5 * c) + 2)
      (max (Nat.ceil (2 / δ) + 1) (Nat.ceil (B_step / η0))))
    obtain ⟨C_harm, hCh_pos, hsum, hlog, hdir⟩ := density_one_of_oddShell_exp_tail
      (E := S_esc) (C := C_tot) (c_exp := c_exp) (M0 := M0)
      (by positivity) (lt_min (by positivity) (by positivity))
      (fun M hM => by
        have hM2 : 2 ≤ M := le_trans (le_max_left _ _) hM
        have hM1 : 1 ≤ M := by omega
        have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
        have h5c := h5c_of_log_le (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
        have hMδ : 1 / (M : ℝ) < δ / 2 := by
          have h1 : 2 / δ < (M : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (by
            exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self _)
              (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hM))
          rw [div_lt_div_iff₀ hM_pos (by norm_num)]; linarith [(div_lt_iff₀ hδ0).mp h1]
        have hη_lb : max (2 / (M : ℝ)) (max (2 * gp / (M : ℝ)) (δ / (M : ℝ))) ≤ η0 := by
          have h1 : B_step / η0 ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by
            exact_mod_cast le_trans (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_max_right _ _))) hM)
          rw [show max (2 / (M : ℝ)) (max (2 * gp / (M : ℝ)) (δ / (M : ℝ))) = B_step / (M : ℝ) by
            dsimp [B_step]; rw [max_div_div_right hM_pos.le, max_div_div_right hM_pos.le], div_le_iff₀ hM_pos]
          linarith [(div_le_iff₀ hη0_pos).mp h1]
        have hsub_u : (dyadicOddShell M).filter (fun x => x ∈ S_escᶜ) ⊆
            ((dyadicOddShell M).filter (fun x => x ∈ (STubeSet p c ε_tube)ᶜ)) ∪
            ((dyadicOddShell M).filter (fun x => x ∈ S_tauᶜ)) := fun x hx => by
          simp only [S_esc, Set.mem_compl_iff, Set.mem_inter_iff, not_and_or,
            Finset.mem_filter, Finset.mem_union] at hx ⊢
          rcases hx.2 with h1 | h2
          · exact Or.inl ⟨hx.1, h1⟩
          · exact Or.inr ⟨hx.1, h2⟩
        have hsub_tau : (dyadicOddShell M).filter (fun x => x ∈ S_tauᶜ) ⊆
            (dyadicOddShell M).filter (fun x => η0 < |(tauEscP p c δ x : ℝ) / (M : ℝ) - target|) := by
          intro x hx; simp only [S_tau, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le,
            Finset.mem_filter] at hx ⊢
          obtain ⟨hx_sh, _, hgt⟩ := hx
          have htri := tau_div_log2_sub_div_M_le hM1 hx_sh
            (le_trans ((dyadicOddShell_log2_bounds hx_sh).1 ▸ tauEscP_le_cap p c δ x) (by omega))
          have h1 := abs_sub_le ((tauEscP p c δ x : ℝ) / Real.logb 2 (x : ℝ))
            ((tauEscP p c δ x : ℝ) / (M : ℝ)) target
          have h2M : 2 / (M : ℝ) ≤ η0 := le_trans (le_max_left _ _) hη_lb
          have hη_ge : 2 * η0 ≤ η := by
            linarith [min_le_left (η / 2) (min ((target - δ / (b - 1)) / 4) (((1 + δ) / b - target) / 2))]
          have h1M : 1 / (M : ℝ) ≤ η0 / 2 := by
            rw [show 1 / (M : ℝ) = (2 / (M : ℝ)) / 2 by ring]; linarith
          exact ⟨hx_sh, by linarith⟩
        have htau_bd : (((dyadicOddShell M).filter (fun x => x ∈ S_tauᶜ)).card : ℝ) ≤
            ((dyadicOddShell M).card : ℝ) * (C_p * ((M + 2 : ℕ) : ℝ) * Real.exp (-c_exp * (M : ℝ))) := by
          have h0 := esc_band_bound hp hp5 hc hc_pos hδ0 hδ1 hM2 h5c hMδ hη_lb hη0_lt
          have hmin : c_exp ≤ (η0 / 2) ^ 2 / D_p :=
            min_le_left ((η0 / 2) ^ 2 / D_p) (η_t ^ 2 * Real.log 2 / 24)
          have he : Real.exp (-(M : ℝ) * (η0 / 2) ^ 2 / D_p) ≤ Real.exp (-c_exp * (M : ℝ)) := by
            rw [show -(M : ℝ) * (η0 / 2) ^ 2 / D_p = -((η0 / 2) ^ 2 / D_p) * (M : ℝ) by ring]
            exact Real.exp_le_exp.mpr (by nlinarith only [hM_pos.le, hmin])
          exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub_tau)) (le_trans h0 (by gcongr))
        have htube_bd : (((dyadicOddShell M).filter (fun x => x ∈ (STubeSet p c ε_tube)ᶜ)).card : ℝ) ≤
            ((dyadicOddShell M).card : ℝ) *
              ((8 + 32 / η_t ^ 2 + 16 / η_t ^ 2) * ((M + 2 : ℕ) : ℝ) * Real.exp (-c_exp * (M : ℝ))) := by
          have hsh := htube.2.1 M
          have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := pow_pos (by norm_num) M
          have hcard_sh : ((dyadicShell (STubeSet p c ε_tube)ᶜ M).card : ℝ) ≤
              (2 : ℝ) ^ M * ((4 + 16 / η_t ^ 2 + (8 / η_t ^ 2) * (M : ℝ)) *
                (2 : ℝ) ^ (-(M : ℝ) * (η_t ^ 2 / 24))) := by
            unfold dyadicShellDensity at hsh
            linarith only [(div_le_iff₀ h2M_pos).mp hsh]
          have hsub_t : (dyadicOddShell M).filter (fun x => x ∈ (STubeSet p c ε_tube)ᶜ) ⊆
              dyadicShell (STubeSet p c ε_tube)ᶜ M := fun x hx => by
            simp only [dyadicOddShell, dyadicShell, Finset.mem_filter] at hx ⊢
            exact ⟨hx.1.1, hx.2⟩
          have h2M_card : (2 : ℝ) ^ M = 2 * ((dyadicOddShell M).card : ℝ) := by
            rw [dyadicOddShell_card hM1]
            have : 2 ^ M = 2 * 2 ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ']
            exact_mod_cast this
          have hmin2 : c_exp ≤ η_t ^ 2 * Real.log 2 / 24 :=
            min_le_right ((η0 / 2) ^ 2 / D_p) (η_t ^ 2 * Real.log 2 / 24)
          have h2exp : (2 : ℝ) ^ (-(M : ℝ) * (η_t ^ 2 / 24)) ≤ Real.exp (-c_exp * (M : ℝ)) := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hrew : Real.log 2 * (-(M : ℝ) * (η_t ^ 2 / 24)) =
                -(η_t ^ 2 * Real.log 2 / 24) * (M : ℝ) := by ring
            rw [hrew]
            exact Real.exp_le_exp.mpr (by nlinarith only [hM_pos.le, hmin2])
          have hlin : 2 * (4 + 16 / η_t ^ 2 + (8 / η_t ^ 2) * (M : ℝ)) ≤
              (8 + 32 / η_t ^ 2 + 16 / η_t ^ 2) * ((M + 2 : ℕ) : ℝ) := by
            have hinv : (0 : ℝ) ≤ 1 / η_t ^ 2 := div_nonneg zero_le_one (sq_nonneg η_t)
            have hMnn : (0 : ℝ) ≤ (M : ℝ) := hM_pos.le
            have h1 : (0 : ℝ) ≤ 8 + 32 * (1 / η_t ^ 2) := by linarith only [hinv]
            have h2 : (0 : ℝ) ≤ 16 * (1 / η_t ^ 2) := by linarith only [hinv]
            push_cast
            calc 2 * (4 + 16 / η_t ^ 2 + (8 / η_t ^ 2) * (M : ℝ))
                = (8 + 32 * (1 / η_t ^ 2)) * 1 + (16 * (1 / η_t ^ 2)) * (M : ℝ) := by ring
              _ ≤ (8 + 32 * (1 / η_t ^ 2)) * ((M : ℝ) + 2) +
                    (16 * (1 / η_t ^ 2)) * ((M : ℝ) + 2) :=
                  add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hMnn]) h1)
                    (mul_le_mul_of_nonneg_left (by linarith only) h2)
              _ = (8 + 32 / η_t ^ 2 + 16 / η_t ^ 2) * ((M : ℝ) + 2) := by ring
          have hstep : (((dyadicOddShell M).filter (fun x => x ∈ (STubeSet p c ε_tube)ᶜ)).card : ℝ) ≤
              ((dyadicOddShell M).card : ℝ) *
                (2 * (4 + 16 / η_t ^ 2 + (8 / η_t ^ 2) * (M : ℝ)) *
                  (2 : ℝ) ^ (-(M : ℝ) * (η_t ^ 2 / 24))) := by
            have hc := le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub_t)) hcard_sh
            rw [h2M_card] at hc
            calc _ ≤ 2 * ((dyadicOddShell M).card : ℝ) *
                    ((4 + 16 / η_t ^ 2 + (8 / η_t ^ 2) * (M : ℝ)) *
                      (2 : ℝ) ^ (-(M : ℝ) * (η_t ^ 2 / 24))) := hc
              _ = _ := by ring
          have hnn_r : (0 : ℝ) ≤ (8 + 32 / η_t ^ 2 + 16 / η_t ^ 2) * ((M + 2 : ℕ) : ℝ) :=
            mul_nonneg
              (add_nonneg (add_nonneg (by norm_num) (div_nonneg (by norm_num) (sq_nonneg η_t)))
                (div_nonneg (by norm_num) (sq_nonneg η_t)))
              (Nat.cast_nonneg _)
          exact le_trans hstep (mul_le_mul_of_nonneg_left
            (mul_le_mul hlin h2exp (Real.rpow_nonneg (by norm_num) _) hnn_r) (Nat.cast_nonneg _))
        have hcu : (((dyadicOddShell M).filter (fun x => x ∈ S_escᶜ)).card : ℝ) ≤
            (((dyadicOddShell M).filter (fun x => x ∈ (STubeSet p c ε_tube)ᶜ)).card : ℝ) +
            (((dyadicOddShell M).filter (fun x => x ∈ S_tauᶜ)).card : ℝ) := by
          exact_mod_cast le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
        dsimp [C_tot]; push_cast at htau_bd htube_bd ⊢
        have hcomb := hcu.trans (add_le_add htube_bd htau_bd)
        have hrhs : ((dyadicOddShell M).card : ℝ) *
              ((8 + 32 / η_t ^ 2 + 16 / η_t ^ 2) * ((M : ℝ) + 2) * Real.exp (-c_exp * (M : ℝ))) +
            ((dyadicOddShell M).card : ℝ) *
              (C_p * ((M : ℝ) + 2) * Real.exp (-c_exp * (M : ℝ))) =
            ((dyadicOddShell M).card : ℝ) *
              ((C_p + 8 + 32 / η_t ^ 2 + 16 / η_t ^ 2) * ((M : ℝ) + 2) *
                Real.exp (-c_exp * (M : ℝ))) := by ring
        rw [hrhs] at hcomb
        convert hcomb)
      (fun _ hx => ⟨fun _ hxodd => by omega, fun hxodd => by omega⟩)
    refine ⟨ε_tube, hε_t_pos, S_esc, C_harm, hCh_pos, hε_t_le, ?_, by convert hsum, hlog, hdir⟩
    intro x ⟨hx_tube, hx_tau⟩ hx_ge hxodd
    have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx_ge
    have hxX0 : X0Korec p c ε_tube ≤ x := le_trans (le_max_right _ _) hx_ge
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hx_gt1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
    refine ⟨hx_tau hxodd, ?_, ?_⟩
    · intro t ht
      have hbase : (1 : ℝ) ≤ (p : ℝ) / 4 := by
        have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        linarith
      calc (x : ℝ) ^ (1 - ε)
          ≤ (x : ℝ) ^ (1 - ε_tube) := Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by linarith)
        _ ≤ (x : ℝ) ^ (1 - ε_tube) * ((p : ℝ) / 4) ^ t :=
              le_mul_of_one_le_right (by positivity) (one_le_pow₀ hbase)
        _ ≤ ((syrOddStepP p c)^[t] x : ℝ) := (hx_tube hxX0 hxodd t ht).1
    · intro t ht_lo ht_hi
      have hp4_eq : ((p : ℝ) / 4) ^ t = (2 : ℝ) ^ ((t : ℝ) / gp) := by
        rw [← Real.rpow_natCast _ t, Real.rpow_def_of_pos (by positivity)]
        conv_rhs => rw [Real.rpow_def_of_pos (by norm_num)]
        congr 1; rw [hgp_eq, one_div, div_inv_eq_mul]
        have hl2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        dsimp [b]; rw [Real.logb, Real.log_div (by positivity) (by norm_num),
          show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
        field_simp [hl2]
      have hlogx_pos : 0 < Real.logb 2 (x : ℝ) := Real.logb_pos (by norm_num) hx_gt1
      have hmul : (δ + ε_tube) * Real.logb 2 (x : ℝ) < (t : ℝ) / gp := by
        have h1 : δ + η / gp ≤ (t : ℝ) / gp / Real.logb 2 (x : ℝ) := by
          rw [le_div_iff₀ hlogx_pos, show (δ + η / gp) * Real.logb 2 (x : ℝ) =
            (δ * gp + η) * Real.logb 2 (x : ℝ) / gp by field_simp [hgp_pos.ne']]
          exact div_le_div_of_nonneg_right ht_lo hgp_pos.le
        have h2 : ε_tube < η / gp := lt_of_le_of_lt hε_t_η (by
          rw [div_lt_div_iff₀ (by positivity) hgp_pos]; linarith only [mul_pos hη hgp_pos])
        exact (lt_div_iff₀ hlogx_pos).mp (by linarith)
      have hpow_gt : (x : ℝ) ^ (δ + ε_tube) < ((p : ℝ) / 4) ^ t := by
        rw [hp4_eq]
        have h2 : (2 : ℝ) ^ ((δ + ε_tube) * Real.logb 2 (x : ℝ)) = (x : ℝ) ^ (δ + ε_tube) := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx_pos]
        exact h2 ▸ Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hmul
      have hx_mul : (x : ℝ) ^ (1 + δ) = (x : ℝ) ^ (1 - ε_tube) * (x : ℝ) ^ (δ + ε_tube) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      exact lt_of_lt_of_le (by rw [hx_mul]; exact mul_lt_mul_of_pos_left hpow_gt (by positivity))
        (hx_tube hxX0 hxodd t ht_hi).1

/-! ## 2. Slope Foil, Non-Vacuity Witnesses & Principal Bundle -/

/-- Exact `3x + c` vs `5x + c` vs `3x - 1` foil separation, exact integer arithmetic checks,
multi-prime `gammaCritP` / `deltaMaxP` identities, and explicit positive `3x - 1` cycles (`5`, `17`). -/
theorem pt316_slope_foil_and_nonvacuity_witnesses :
    (2 ^ 8 > 3 ^ 5 ∧ 3 ^ 2 > 2 ^ 3 ∧ 5 ^ 4 > 2 ^ 9 ∧ 3 ^ 13 < 2 ^ 21 ∧
      24 ^ 4 > 2 ^ 9 * 5 ^ 4) ∧
    ((3 * 5 - 1 = 2 ^ 1 * 7 ∧ 3 * 7 - 1 = 2 ^ 2 * 5) ∧
      (3 * 17 - 1 = 2 ^ 1 * 25 ∧ 3 * 25 - 1 = 2 ^ 1 * 37 ∧ 3 * 37 - 1 = 2 ^ 1 * 55 ∧
       3 * 55 - 1 = 2 ^ 2 * 41 ∧ 3 * 41 - 1 = 2 ^ 1 * 61 ∧ 3 * 61 - 1 = 2 ^ 1 * 91 ∧
       3 * 91 - 1 = 2 ^ 4 * 17)) ∧
    (syrOddStepP 3 1 1 = 1 ∧ (syrOddStepP 5 1)^[3] 13 = 13 ∧
      syrOddStepP 7 1 1 = 1 ∧ syrOddStepP 11 5 1 = 1 ∧ syrOddStepP 13 3 1 = 1) ∧
    (∀ p : ℕ, p ∈ ({3, 5, 7, 11, 13} : Finset ℕ) →
      0 < deltaMaxP p ∧ deltaMaxP p * gammaCritP p = 1 / 2) ∧
    (Real.logb 2 3 - 2 < 0 ∧ 0 < Real.logb 2 5 - 2 ∧
      gammaCritP 13 < gammaCritP 11 ∧ gammaCritP 11 < gammaCritP 7 ∧ gammaCritP 7 < gammaCritP 5) := by
  have h51a : syrOddStepP 5 1 13 = 33 := syrOddStepP_eq_of_factor (v := 1) (by decide) (by decide)
  have h51b : syrOddStepP 5 1 33 = 83 := syrOddStepP_eq_of_factor (v := 1) (by decide) (by decide)
  have h51c : syrOddStepP 5 1 83 = 13 := syrOddStepP_eq_of_factor (v := 5) (by decide) (by decide)
  have h51 : (syrOddStepP 5 1)^[3] 13 = 13 := by simp [Function.iterate_succ_apply, h51a, h51b, h51c]
  have hgam_lt : ∀ p q : ℕ, 5 ≤ p → p < q → gammaCritP q < gammaCritP p := fun p q hp5 hpq => by
    rw [gammaCritP_of_ge5 hp5, gammaCritP_of_ge5 (by omega)]
    have h1 : 2 < Real.logb 2 (p : ℝ) := by
      rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths hp5).1]
    have h2 : Real.logb 2 (p : ℝ) < Real.logb 2 (q : ℝ) :=
      Real.logb_lt_logb (by norm_num) (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast hpq)
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide⟩,
    ⟨⟨by decide, by decide⟩,
      ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩,
    ⟨syrOddStepP_eq_of_factor (v := 2) (by decide) (by decide), h51,
      syrOddStepP_eq_of_factor (v := 3) (by decide) (by decide),
      syrOddStepP_eq_of_factor (v := 4) (by decide) (by decide),
      syrOddStepP_eq_of_factor (v := 4) (by decide) (by decide)⟩,
    fun p hp => by
      have hp' : p = 3 ∨ 5 ≤ p := by simp at hp; omega
      exact ⟨deltaMaxP_pos hp', deltaMaxP_mul_gammaCritP hp'⟩,
    ⟨by rw [Real.logb]; linarith [p3_log2_bounds.2.1],
     by rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths (p := 5) (by decide)).1],
     hgam_lt 11 13 (by decide) (by decide),
     hgam_lt 7 11 (by decide) (by decide),
     hgam_lt 5 7 (by decide) (by decide)⟩⟩

/-- **Principal `PT #316` bundle**: unconditional universal all-odd `p ≥ 3`, all-odd `c ≥ 1`
two-sided finite-`N` stopping-time Everett-Terras large-deviation concentration, `L^r` moment
convergence `O((log(M+2)/M)^{r/2})` for every real `r > 0`, convergent reciprocal sum,
`O(1 / log(N + 1))` Tao log density, all-`σ ∈ [0, 1)` Dirichlet density-`1`, permanent escape
and minimum altitude `≥ x^{1 - ε}` for all odd `p ≥ 5`, and `3x + c` vs `5x + c` vs `3x - 1`
foil separation. Zero `PT #298`, zero `MeasureTheory`. -/
theorem odd_c_stop_time_concentration_and_escape_core :
    (∀ {δ : ℝ}, 0 < δ → δ < deltaMaxP 3 →
      psiStopDrop δ (δ * gammaCritP 3) = 0 ∧
      StrictAntiOn (psiStopDrop δ) (Set.Ioo 0 (δ * gammaCritP 3)) ∧
      StrictMonoOn (psiStopDrop δ) (Set.Ici (δ * gammaCritP 3)) ∧
      (∀ α ∈ Set.Ioc 0 (1 / 2 : ℝ),
        (α - δ * gammaCritP 3) ^ 2 / (6 * gammaCritP 3 ^ 2) ≤ psiStopDrop δ α)) ∧
    (∀ {p : ℕ} {δ : ℝ}, 5 ≤ p → 0 < δ → δ < deltaMaxP p →
      psiStopEsc p δ (δ * gammaCritP p) = 0 ∧
      StrictAntiOn (psiStopEsc p δ) (Set.Ioo (δ / (Real.logb 2 (p : ℝ) - 1)) (δ * gammaCritP p)) ∧
      StrictMonoOn (psiStopEsc p δ) (Set.Ici (δ * gammaCritP p)) ∧
      (∀ α ∈ Set.Ioc (δ / (Real.logb 2 (p : ℝ) - 1)) (1 / 2 : ℝ),
        (α - δ * gammaCritP p) ^ 2 / (6 * gammaCritP p * max (gammaCritP p) 1) ≤
          psiStopEsc p δ α)) ∧
    (∀ {c M t : ℕ} {δ : ℝ}, c % 2 = 1 → 1 ≤ c → 0 < δ → δ < deltaMaxP 3 →
      (1 ≤ t → (t : ℝ) < δ * gammaCritP 3 * (M : ℝ) →
        (((dyadicOddShell M).filter (fun x => tauDropC c δ x ≤ t)).card : ℝ) ≤
          4 * (t : ℝ) * ((dyadicOddShell M).card : ℝ) *
            Real.exp (-(M : ℝ) * psiStopDrop δ ((t : ℝ) / (M : ℝ)))) ∧
      (δ * gammaCritP 3 * (M : ℝ) < (t : ℝ) → 2 * t ≤ M → M0DropC c δ ≤ M →
        (((dyadicOddShell M).filter (fun x => t < tauDropC c δ x)).card : ℝ) ≤
          64 * ((dyadicOddShell M).card : ℝ) *
            Real.exp (-(M : ℝ) * psiStopDrop δ ((t : ℝ) / (M : ℝ))))) ∧
    (∀ {c : ℕ} {δ r η : ℝ}, c % 2 = 1 → 1 ≤ c → 0 < δ → δ < deltaMaxP 3 → 0 < r → 0 < η →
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
          (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
            Tendsto (fun N : ℕ => dirichletDensityAt S σ N) atTop (nhds 1)))) ∧
    (∀ {p c : ℕ} {δ r ε η : ℝ}, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ c →
      0 < δ → δ < deltaMaxP p → 0 < r → 0 < ε → 0 < η →
      (∃ C > 0, ∀ M : ℕ, 2 ≤ M →
        (∑ x ∈ dyadicOddShell M,
            |(tauEscP p c δ x : ℝ) / Real.logb 2 (x : ℝ) - δ * gammaCritP p| ^ r) /
          ((dyadicOddShell M).card : ℝ) ≤
          C * (Real.log ((M + 2 : ℕ) : ℝ) / (M : ℝ)) ^ (r / 2)) ∧
      (∃ ε_tube > 0, ∃ S_esc : Set ℕ, ∃ C_harm > 0,
        ε_tube ≤ ε ∧
        (∀ x ∈ S_esc, max 2 (X0Korec p c ε_tube) ≤ x → x % 2 = 1 →
          |(tauEscP p c δ x : ℝ) / Real.logb 2 (x : ℝ) - δ * gammaCritP p| ≤ η ∧
          (∀ t ≤ kEta (etaOfPEps p ε_tube) x,
            (x : ℝ) ^ (1 - ε) ≤ ((syrOddStepP p c)^[t] x : ℝ)) ∧
          (∀ t : ℕ, (δ * gammaCritP p + η) * Real.logb 2 (x : ℝ) ≤ (t : ℝ) →
            t ≤ kEta (etaOfPEps p ε_tube) x →
            (x : ℝ) ^ (1 + δ) < ((syrOddStepP p c)^[t] x : ℝ))) ∧
        Summable (fun x : ℕ => if x ∈ S_escᶜ then (x : ℝ)⁻¹ else 0) ∧
        (∀ N : ℕ, 2 ≤ N → logDensityAt S_escᶜ N ≤ C_harm / Real.log ((N + 1 : ℕ) : ℝ)) ∧
        (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
          Tendsto (fun N : ℕ => dirichletDensityAt S_esc σ N) atTop (nhds 1)))) ∧
    (2 ^ 8 > 3 ^ 5 ∧ 5 ^ 4 > 2 ^ 9 ∧ 24 ^ 4 > 2 ^ 9 * 5 ^ 4 ∧
      (3 * 5 - 1 = 2 ^ 1 * 7 ∧ 3 * 7 - 1 = 2 ^ 2 * 5) ∧
      Real.logb 2 3 - 2 < 0 ∧ 0 < Real.logb 2 5 - 2) :=
  ⟨fun hδ0 hδ1 => psiStopDrop_properties_and_quad_lower hδ0 hδ1,
   fun hp5 hδ0 hδ1 => psiStopEsc_properties_and_quad_lower hp5 hδ0 hδ1,
   fun hc hc1 hδ0 hδ1 => three_x_c_drop_stopping_time_lower_and_upper_ld hc hc1 hδ0 hδ1,
   fun hc hc1 hδ0 hδ1 hr hη => three_x_c_drop_stopping_time_lr_and_density_one hc hc1 hδ0 hδ1 hr hη,
   fun hp hp5 hc hc1 hδ0 hδ1 hr hε hη =>
     let h := all_odd_p_ge5_escape_time_ld_lr_and_min_altitude hp hp5 hc hc1 hδ0 hδ1 hr hε hη
     ⟨h.2.1, h.2.2⟩,
   let w := pt316_slope_foil_and_nonvacuity_witnesses
   ⟨w.1.1, w.1.2.2.1, w.1.2.2.2.2, w.2.1.1, w.2.2.2.2.1, w.2.2.2.2.2.1⟩⟩

end PostTaoBridge.OddCStopTimeConcentrationAndEscapeCore

/- APAF Bioinformatics | OddCStopTimeConcentrationAndEscapeCore.lean | Approved | 2026-12-28 -/
