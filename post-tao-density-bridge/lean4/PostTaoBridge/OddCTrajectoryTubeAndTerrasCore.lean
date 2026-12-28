/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCTrajectoryTubeAndTerrasTube

/-!
# Simultaneous Trajectory-Tube Envelope & Terras-Everett Core (`PT #315` Core)

Completes `PT #315` on top of `OddCTrajectoryTubeAndTerrasBase` and
`OddCTrajectoryTubeAndTerrasTube`, with zero `PT #298` imports, zero legacy hub imports,
zero `MeasureTheory`, zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `maxHeartbeats`:

1. **`terras_everett_p3_dynamical_stopping_tail`** (general `δ < 2 - log_2 3`, exact
   `kappaEverett (2 - δ)` rate and explicit carry constant `K(δ) = 3 * 2^δ / (4 - 3 * 2^δ)`)
   and quarter-range corollary **`terras_everett_p3_dynamical_stopping_tail_quarter`**.
2. **`simultaneous_ratio_tube_and_critical_slope_dichotomy`**: ratio tube
   `x^{-2ε} (p/3)^t ≤ T_{p,c}^t(x) / T_{3,c}^t(x) ≤ x^{2ε} (p/3)^t` and opposite-sign
   critical slope dichotomy `γ_3 = 1 / (2 - log_2 3)` vs `log_2 p - 2 > 0`.
3. **`pt315_multi_prime_nonvacuity_and_foil_witnesses`** and principal bundle
   **`odd_c_trajectory_tube_and_terras_core`**.

**Scope limit:** Governs finite-horizon pure `2`-adic trajectories (`0 ≤ t ≤ k_η(x)`), exact
multi-stage `2`-adic bit conservation, and finite-`N` Terras-Everett stopping-time exponential
tails. Does not exclude zero-density divergent orbits or nontrivial cycles of `3x + 1`, and
does not close the Collatz conjecture or Wall 3 Q1.
-/

namespace PostTaoBridge.OddCTrajectoryTubeAndTerrasCore

open scoped BigOperators Classical
open Filter Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
open PostTaoBridge.OddCUniversalPAndLogDensityBase
open PostTaoBridge.OddCKorecOptimalScalingBase
open PostTaoBridge.OddCTrajectoryTubeAndTerrasBase
open PostTaoBridge.OddCTrajectoryTubeAndTerrasTube

/-! ## 1. Dynamical `3x + c` Terras-Everett Stopping-Time Tail -/

private lemma p3_dynamical_good_drops {c t N x : ℕ} {δ β : ℝ}
    (hc : c % 2 = 1) (hx_odd : x % 2 = 1) (hN_pos : 0 < N)
    (hβ0 : 0 < β) (hq_lt1 : 3 * (2 : ℝ) ^ δ / 4 < 1)
    (hdrop : (3 * (2 : ℝ) ^ δ / 4) ^ t ≤ 1 / 2)
    (hx_gt : (2 * (c : ℝ) / 3) * ((3 * (2 : ℝ) ^ δ / 4) / (1 - 3 * (2 : ℝ) ^ δ / 4)) * (N : ℝ) ^ β < (x : ℝ))
    (hS_lb : (2 - δ) * (t : ℝ) ≤ (syrValSumP 3 c x t : ℝ))
    (hsuf : ∀ r ∈ Finset.Icc 1 t,
      (2 - δ) * (r : ℝ) - β * (Real.log (N : ℝ) / Real.log 2) ≤
        ((syrValSumP 3 c x t - syrValSumP 3 c x (t - r) : ℕ) : ℝ)) :
    ((syrOddStepP 3 c)^[t] x : ℝ) < (x : ℝ) := by
  set q := 3 * (2 : ℝ) ^ δ / 4
  set K := q / (1 - q)
  have haff : (2 : ℝ) ^ syrValSumP 3 c x t * ((syrOddStepP 3 c)^[t] x : ℝ) =
      (3 : ℝ) ^ t * (x : ℝ) + (syrTupleCP 3 c x t : ℝ) := by
    exact_mod_cast syr_affine_identity_general_p 3 c t x (by decide) hc hx_odd
  have hmt : (x : ℝ) * ((3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c x t) ≤ (x : ℝ) / 2 := by
    have h2lb : (2 : ℝ) ^ ((2 - δ) * (t : ℝ)) ≤ (2 : ℝ) ^ syrValSumP 3 c x t := by
      rw [← Real.rpow_natCast (2 : ℝ)]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hS_lb
    have hq_eq : (3 : ℝ) ^ t / (2 : ℝ) ^ ((2 - δ) * (t : ℝ)) = q ^ t := by
      dsimp [q]
      rw [show (2 : ℝ) ^ ((2 - δ) * (t : ℝ)) = ((2 : ℝ) ^ (2 - δ)) ^ t by
        rw [← Real.rpow_natCast _ t, ← Real.rpow_mul (by norm_num)], ← div_pow]
      congr 1; rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
        show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
      field_simp [(by positivity : (2 : ℝ) ^ δ ≠ 0)]
    have hfrac : (3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c x t ≤ 1 / 2 :=
      le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) h2lb) (hq_eq ▸ hdrop)
    nlinarith [Nat.cast_nonneg (α := ℝ) x]
  have hct : (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t ≤
      ((c : ℝ) / 3) * K * (N : ℝ) ^ β := by
    have hcb := carry_geom_bound_general (p := 3) (c := c) (x := x) (t := t)
      (δ := δ) (β := β) (NM := (N : ℝ)) (by decide) (by exact_mod_cast hN_pos) hsuf
    have hgs : ∑ r ∈ Finset.Icc 1 t, q ^ r ≤ K :=
      geom_Icc_sum_le (by dsimp [q]; positivity) hq_lt1
    have hcb' : (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t ≤
        ((c : ℝ) / 3) * (N : ℝ) ^ β * ∑ r ∈ Finset.Icc 1 t, q ^ r := by
      simpa [Nat.cast_ofNat, q] using hcb
    have hmul := mul_le_mul_of_nonneg_left hgs
      (show (0 : ℝ) ≤ ((c : ℝ) / 3) * (N : ℝ) ^ β by positivity)
    linarith
  have hEq : ((syrOddStepP 3 c)^[t] x : ℝ) =
      (x : ℝ) * ((3 : ℝ) ^ t / (2 : ℝ) ^ syrValSumP 3 c x t) +
      (syrTupleCP 3 c x t : ℝ) / (2 : ℝ) ^ syrValSumP 3 c x t := by
    field_simp [(by positivity : (2 : ℝ) ^ syrValSumP 3 c x t ≠ 0)]; linarith
  have _ := hβ0
  linarith

/-- Exact finite-`N` dynamical `3x + c` Terras-Everett stopping-time tail with exact Everett rate
`kappaEverett (2 - δ)` and explicit carry constant `K(δ) = 3 * 2^δ / (4 - 3 * 2^δ)`. -/
theorem terras_everett_p3_dynamical_stopping_tail {c t N : ℕ} {δ δhi β : ℝ}
    (hc : c % 2 = 1) (hc_pos : 1 ≤ c) (ht : 1 ≤ t)
    (hδ0 : 0 < δ) (hδ1 : δ < 2 - Real.logb 2 3)
    (hδhi : 0 < δhi) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hdrop : (3 * (2 : ℝ) ^ δ / 4) ^ t ≤ 1 / 2)
    (hpow_hi : 2 ^ Nat.floor ((2 + δhi) * (t : ℝ)) ≤ N) (hN : 16 ≤ N) :
    let q := 3 * (2 : ℝ) ^ δ / 4
    let K := q / (1 - q)
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
        ∀ j ∈ Finset.Icc 1 t, x ≤ (syrOddStepP 3 c)^[j] x)).card : ℝ) ≤
      (2 * (c : ℝ) / 3) * K * (N : ℝ) ^ β +
      (N : ℝ) * Real.exp (-kappaEverett (2 - δ) * (t : ℝ)) +
      (N : ℝ) * Real.exp (-kappaEverett (2 + δhi) * (t : ℝ)) +
      (t : ℝ) * (N : ℝ) ^ (1 - δ * β / 2) := by
  intro q K
  have _ := hc_pos; have _ := hβ1
  have hδ_lt1 : δ < 1 := by
    have : (1 : ℝ) < Real.logb 2 3 := by rw [Real.logb]; linarith [p3_log2_bounds.1]
    linarith
  have hq_lt1 : q < 1 := by
    dsimp [q]
    have h2lt : (2 : ℝ) ^ δ < (2 : ℝ) ^ (2 - Real.logb 2 3) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hδ1
    rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num),
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)] at h2lt
    linarith
  have hK_pos : 0 < K := div_pos (by dsimp [q]; positivity) (by linarith)
  set Slo := Nat.floor ((t : ℝ) * (2 - δ)) + 1
  set Shi := Nat.floor ((2 + δhi) * (t : ℝ))
  have hpow_lo : 2 ^ Slo ≤ N := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hlt_2t : (t : ℝ) * (2 - δ) < ((2 * t : ℕ) : ℝ) := by push_cast; nlinarith
    have hfl_lt : Nat.floor ((t : ℝ) * (2 - δ)) < 2 * t :=
      (Nat.floor_lt (by nlinarith)).mpr hlt_2t
    have h2t_le : 2 * t ≤ Shi := Nat.le_floor (by push_cast; nlinarith)
    exact le_trans (Nat.pow_le_pow_right (by omega) (by omega : Slo ≤ Shi)) hpow_hi
  let B0 := (Finset.Icc 1 N).filter (fun x : ℕ => (x : ℝ) ≤ (2 * (c : ℝ) / 3) * K * (N : ℝ) ^ β)
  let B1 := (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ syrValSumP 3 c x t < Slo)
  let B2 := (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ Shi ≤ syrValSumP 3 c x t)
  let f3 : ℕ → Finset ℕ := fun r =>
    (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ syrValSumP 3 c x t < Shi ∧
      ((syrValSumP 3 c x t - syrValSumP 3 c x (t - r) : ℕ) : ℝ) <
        (2 - δ) * (r : ℝ) - β * (Real.log (N : ℝ) / Real.log 2))
  let B3 := (Finset.Icc 1 t).biUnion f3
  have hsub : (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
      ∀ j ∈ Finset.Icc 1 t, x ≤ (syrOddStepP 3 c)^[j] x) ⊆ B0 ∪ B1 ∪ B2 ∪ B3 := by
    intro x hx; simp only [Finset.mem_filter] at hx
    by_contra hnb
    simp only [B0, B1, B2, B3, f3, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion,
      not_or, not_and, not_exists, not_lt, not_le] at hnb
    have hx_gt := hnb.1.1.1 hx.1
    have hSlo : Slo ≤ syrValSumP 3 c x t := hnb.1.1.2 hx.1 hx.2.1
    have hShi : syrValSumP 3 c x t < Shi := hnb.1.2 hx.1 hx.2.1
    have hS_lb : (2 - δ) * (t : ℝ) ≤ (syrValSumP 3 c x t : ℝ) := by
      have h1 : (t : ℝ) * (2 - δ) < (Slo : ℝ) := by dsimp [Slo]; push_cast; exact Nat.lt_floor_add_one _
      linarith [show (Slo : ℝ) ≤ (syrValSumP 3 c x t : ℝ) by exact_mod_cast hSlo]
    have hlt := p3_dynamical_good_drops hc hx.2.1 (by omega) hβ0 hq_lt1 hdrop hx_gt hS_lb
      (fun r hr => hnb.2 r hr hx.1 hx.2.1 hShi)
    have hge : (x : ℝ) ≤ ((syrOddStepP 3 c)^[t] x : ℝ) := by
      exact_mod_cast hx.2.2 t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)
    linarith
  have hB0 : (B0.card : ℝ) ≤ (2 * (c : ℝ) / 3) * K * (N : ℝ) ^ β := by
    set R := Nat.floor ((2 * (c : ℝ) / 3) * K * (N : ℝ) ^ β)
    have hsub0 : B0 ⊆ Finset.Icc 1 R := fun x hx => by
      simp only [B0, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨hx.1.1, Nat.le_floor hx.2⟩
    have hc0 : (B0.card : ℝ) ≤ (R : ℝ) := by
      have := Finset.card_le_card hsub0
      rw [Nat.card_Icc, Nat.add_sub_cancel] at this; exact_mod_cast this
    exact le_trans hc0 (Nat.floor_le (by positivity))
  have hB1 : (B1.card : ℝ) ≤ (N : ℝ) * Real.exp (-kappaEverett (2 - δ) * (t : ℝ)) :=
    terras_everett_valsum_lower_tail (by decide) hc ht (by linarith) (by linarith) hpow_lo
  have hB2 : (B2.card : ℝ) ≤ (N : ℝ) * Real.exp (-kappaEverett (2 + δhi) * (t : ℝ)) := by
    have hpow' : 2 ^ Nat.floor ((t : ℝ) * (2 + δhi)) ≤ N := by rwa [mul_comm]
    have h := terras_everett_valsum_upper_tail_floor (p := 3) (c := c) (t := t) (N := N)
      (a := 2 + δhi) (by decide) hc ht (by linarith) hpow'
    have hB2_eq : B2 = (Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
        Nat.floor ((t : ℝ) * (2 + δhi)) ≤ syrValSumP 3 c x t) := by
      dsimp [B2, Shi]; congr 1; ext x; rw [mul_comm (t : ℝ)]
    exact hB2_eq ▸ h
  have hB3 : (B3.card : ℝ) ≤ (t : ℝ) * (N : ℝ) ^ (1 - δ * β / 2) := by
    have hbi : (B3.card : ℝ) ≤ ∑ r ∈ Finset.Icc 1 t, ((f3 r).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    calc _ ≤ ∑ _r ∈ Finset.Icc 1 t, (N : ℝ) * (N : ℝ) ^ (-(δ * β / 2)) :=
            le_trans hbi (Finset.sum_le_sum fun r hr =>
              all_odd_p_suffix_lower_tail_of_shi (by decide) hc (Finset.mem_Icc.mp hr).2
                hδ0 hδ_lt1 hβ0 (by omega) hpow_hi)
      _ = (t : ℝ) * ((N : ℝ) * (N : ℝ) ^ (-(δ * β / 2))) := by
            rw [Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul]
      _ = (t : ℝ) * (N : ℝ) ^ (1 - δ * β / 2) := by
            congr 1; rw [show (N : ℝ) * (N : ℝ) ^ (-(δ * β / 2)) =
              (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(δ * β / 2)) by rw [Real.rpow_one],
              ← Real.rpow_add (by exact_mod_cast (by omega : 0 < N)), sub_eq_add_neg]
  have hcu : ((B0 ∪ B1 ∪ B2 ∪ B3).card : ℝ) ≤
      (B0.card : ℝ) + (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_right (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _)
  linarith [show (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
      ∀ j ∈ Finset.Icc 1 t, x ≤ (syrOddStepP 3 c)^[j] x)).card : ℝ) ≤
      ((B0 ∪ B1 ∪ B2 ∪ B3).card : ℝ) by exact_mod_cast Finset.card_le_card hsub]

/-- Quarter-range corollary (`0 < δ ≤ 1/4`) yielding the explicit `12 * c * N^β` carry term
and quadratic-KL exponential tails. -/
theorem terras_everett_p3_dynamical_stopping_tail_quarter {c t N : ℕ} {δ β : ℝ}
    (hc : c % 2 = 1) (hc_pos : 1 ≤ c) (ht : 1 ≤ t)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hdrop : (3 * (2 : ℝ) ^ δ / 4) ^ t ≤ 1 / 2)
    (hpow : 2 ^ Nat.floor ((2 + δ) * (t : ℝ)) ≤ N) (hN : 16 ≤ N) :
    (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
        ∀ j ∈ Finset.Icc 1 t, x ≤ (syrOddStepP 3 c)^[j] x)).card : ℝ) ≤
      12 * (c : ℝ) * (N : ℝ) ^ β +
      2 * (N : ℝ) * Real.exp (-(δ ^ 2) * (t : ℝ) / 6) +
      (t : ℝ) * (N : ℝ) ^ (1 - δ * β / 2) := by
  have hδ_lt : δ < 2 - Real.logb 2 3 := by
    have : Real.logb 2 3 < 7 / 4 := by rw [Real.logb]; linarith [p3_log2_bounds.2.1]
    linarith
  have h0 := terras_everett_p3_dynamical_stopping_tail hc hc_pos ht hδ0 hδ_lt hδ0 hβ0 hβ1
    hdrop hpow hN
  have hq : 3 * (2 : ℝ) ^ δ / 4 ≤ 9 / 10 := p3_q_le_nine_tenths hδ1
  have hK : (3 * (2 : ℝ) ^ δ / 4) / (1 - 3 * (2 : ℝ) ^ δ / 4) ≤ 9 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hcarry : (2 * (c : ℝ) / 3) * ((3 * (2 : ℝ) ^ δ / 4) / (1 - 3 * (2 : ℝ) ^ δ / 4)) *
      (N : ℝ) ^ β ≤ 12 * (c : ℝ) * (N : ℝ) ^ β := by
    have h1 := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ 2 * (c : ℝ) / 3)
    have h2 : (2 * (c : ℝ) / 3) * 9 ≤ 12 * (c : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_right (le_trans h1 h2) (by positivity)
  have hlo : -kappaEverett (2 - δ) * (t : ℝ) ≤ -(δ ^ 2) * (t : ℝ) / 6 := by
    rw [kappaEverett_sub_eq_kl_lower]
    have hg := kl_lower_le_neg_sq_div_four hδ0.le (by linarith)
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith [sq_nonneg δ]
  have hhi : -kappaEverett (2 + δ) * (t : ℝ) ≤ -(δ ^ 2) * (t : ℝ) / 6 := by
    rw [kappaEverett_add_eq_kl_upper]
    have hf := kl_upper_le_neg_sq_div_six hδ0.le hδ1
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith [sq_nonneg δ]
  have he1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlo) (Nat.cast_nonneg (α := ℝ) N)
  have he2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhi) (Nat.cast_nonneg (α := ℝ) N)
  linarith

/-! ## 2. Simultaneous Ratio Tube & Critical-Slope Dichotomy -/

/-- Simultaneous ratio-tube envelope (`T_{p,c}^t / T_{3,c}^t`) and exact opposite-sign critical
stopping-time slope dichotomy (`γ_3 = 1 / (2 - log_2 3)` vs `log_2 p - 2 > 0`). -/
theorem simultaneous_ratio_tube_and_critical_slope_dichotomy {p c : ℕ} {ε : ℝ}
    (hp_odd : p % 2 = 1) (hp5 : 5 ≤ p) (hc_odd : c % 2 = 1) (hc_pos : 1 ≤ c) (hε : 0 < ε) :
    (Real.logb 2 3 - 2 < 0 ∧ 0 < Real.logb 2 (p : ℝ) - 2) ∧
    (let γ3 := 1 / (2 - Real.logb 2 3); 1 - (1 / 2) * (1 / γ3) = Real.log 3 / Real.log 4) ∧
    (∀ x ∈ STubeSet 3 c ε ∩ STubeSet p c ε,
      max (X0Korec 3 c ε) (X0Korec p c ε) ≤ x → x % 2 = 1 →
      ∀ t ≤ min (kEta (etaOfPEps 3 ε) x) (kEta (etaOfPEps p ε) x),
        (x : ℝ) ^ (-2 * ε) * ((p : ℝ) / 3) ^ t ≤
          ((syrOddStepP p c)^[t] x : ℝ) / ((syrOddStepP 3 c)^[t] x : ℝ) ∧
        ((syrOddStepP p c)^[t] x : ℝ) / ((syrOddStepP 3 c)^[t] x : ℝ) ≤
          (x : ℝ) ^ (2 * ε) * ((p : ℝ) / 3) ^ t) ∧
    Summable (fun x : ℕ => if x ∈ (STubeSet 3 c ε ∩ STubeSet p c ε)ᶜ then (x : ℝ)⁻¹ else 0) := by
  have h3_neg : Real.logb 2 3 - 2 < 0 := by rw [Real.logb]; linarith [p3_log2_bounds.2.1]
  have hp_pos : 0 < Real.logb 2 (p : ℝ) - 2 := by
    rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths hp5).1]
  have hγ : 1 - (1 / 2) * (1 / (1 / (2 - Real.logb 2 3))) = Real.log 3 / Real.log 4 := by
    rw [one_div_one_div, Real.logb,
      show Real.log 4 = 2 * Real.log 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num]
    ring
  have hratio : ∀ x ∈ STubeSet 3 c ε ∩ STubeSet p c ε,
      max (X0Korec 3 c ε) (X0Korec p c ε) ≤ x → x % 2 = 1 →
      ∀ t ≤ min (kEta (etaOfPEps 3 ε) x) (kEta (etaOfPEps p ε) x),
        (x : ℝ) ^ (-2 * ε) * ((p : ℝ) / 3) ^ t ≤
          ((syrOddStepP p c)^[t] x : ℝ) / ((syrOddStepP 3 c)^[t] x : ℝ) ∧
        ((syrOddStepP p c)^[t] x : ℝ) / ((syrOddStepP 3 c)^[t] x : ℝ) ≤
          (x : ℝ) ^ (2 * ε) * ((p : ℝ) / 3) ^ t := by
    intro x ⟨hx3, hxp⟩ hxX hxodd t ht
    have hx3_ge : X0Korec 3 c ε ≤ x := le_trans (le_max_left _ _) hxX
    have hxp_ge : X0Korec p c ε ≤ x := le_trans (le_max_right _ _) hxX
    have ⟨h3_lb, h3_ub⟩ := hx3 hx3_ge hxodd t (le_trans ht (min_le_left _ _))
    have ⟨hp_lb, hp_ub⟩ := hxp hxp_ge hxodd t (le_trans ht (min_le_right _ _))
    have hx_pos : (0 : ℝ) < (x : ℝ) := by
      have : 1 ≤ x := le_trans (Nat.one_le_pow _ 2 (by decide)) (le_trans (le_max_left _ _) hx3_ge)
      exact_mod_cast this
    have h3_pos : (0 : ℝ) < ((syrOddStepP 3 c)^[t] x : ℝ) := by
      have hodd := syrOddStepP_iter_odd (p := 3) (c := c) (x := x) (k := t) (by decide) hc_odd hxodd
      exact_mod_cast (show 0 < (syrOddStepP 3 c)^[t] x by omega)
    constructor
    · calc (x : ℝ) ^ (-2 * ε) * ((p : ℝ) / 3) ^ t
          = ((x : ℝ) ^ (1 - ε) * ((p : ℝ) / 4) ^ t) / ((x : ℝ) ^ (1 + ε) * ((3 : ℝ) / 4) ^ t) := by
              rw [mul_div_mul_comm, ← Real.rpow_sub hx_pos, ← div_pow]
              rw [show (1 - ε) - (1 + ε) = -2 * ε by ring, show (p : ℝ) / 4 / (3 / 4) = (p : ℝ) / 3 by ring]
        _ ≤ ((syrOddStepP p c)^[t] x : ℝ) / ((syrOddStepP 3 c)^[t] x : ℝ) :=
              div_le_div₀ (by positivity) hp_lb h3_pos h3_ub
    · calc ((syrOddStepP p c)^[t] x : ℝ) / ((syrOddStepP 3 c)^[t] x : ℝ)
          ≤ ((x : ℝ) ^ (1 + ε) * ((p : ℝ) / 4) ^ t) / ((x : ℝ) ^ (1 - ε) * ((3 : ℝ) / 4) ^ t) :=
              div_le_div₀ (by positivity) hp_ub (by positivity) h3_lb
        _ = (x : ℝ) ^ (2 * ε) * ((p : ℝ) / 3) ^ t := by
              rw [mul_div_mul_comm, ← Real.rpow_sub hx_pos, ← div_pow]
              rw [show (1 + ε) - (1 - ε) = 2 * ε by ring, show (p : ℝ) / 4 / (3 / 4) = (p : ℝ) / 3 by ring]
  have hsum3 := (all_odd_p_simultaneous_trajectory_tube (p := 3) (c := c) (ε := ε)
    (by decide) (by decide) hc_odd hc_pos hε).2.2.1
  have hsump := (all_odd_p_simultaneous_trajectory_tube (p := p) (c := c) (ε := ε)
    hp_odd (by omega) hc_odd hc_pos hε).2.2.1
  have hsum : Summable (fun x : ℕ => if x ∈ (STubeSet 3 c ε ∩ STubeSet p c ε)ᶜ then (x : ℝ)⁻¹ else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity) (fun x => by
      by_cases hx : x ∈ (STubeSet 3 c ε ∩ STubeSet p c ε)ᶜ
      · rw [ite_eq_left hx]
        have hx' : x ∈ (STubeSet 3 c ε)ᶜ ∨ x ∈ (STubeSet p c ε)ᶜ := by
          simp only [Set.mem_compl_iff, Set.mem_inter_iff, not_and_or] at hx ⊢; exact hx
        rcases hx' with h3 | hp
        · rw [ite_eq_left h3]; split_ifs <;> linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) x)]
        · rw [ite_eq_left hp]; split_ifs <;> linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) x)]
      · rw [ite_eq_right hx]; positivity) (hsum3.add hsump)
  exact ⟨⟨h3_neg, hp_pos⟩, hγ, hratio, hsum⟩

/-! ## 3. Multi-Prime Non-Vacuity / Foil Witnesses & Principal Bundle -/

/-- Exact multi-prime non-vacuity and foil witnesses (`p ∈ {3, 5, 7, 11, 13}`, `c ∈ {1, 3, 5, 7}`,
plus exact Terras-Everett integer checks and explicit `3x + 1` / `3x - 1` / `5x + 1` foils). -/
theorem pt315_multi_prime_nonvacuity_and_foil_witnesses :
    2 * 3 ^ 8 * 4 < 4 ^ 8 ∧ 2 * 9 ^ 7 < 10 ^ 7 ∧
    syrOddStepP 3 1 1 = 1 ∧ syrOddStepP 3 5 5 = 5 ∧
    syrOddStepP 5 3 1 = 1 ∧ (syrOddStepP 5 1)^[3] 13 = 13 ∧
    syrOddStepP 7 1 1 = 1 ∧ syrOddStepP 11 5 1 = 1 ∧ syrOddStepP 13 3 1 = 1 ∧
    (∀ k1 : ℕ, (syrOddStepP 3 1)^[k1] 1 = 1) ∧
    ((3 * 1 - 1) / 2 = 1 ∧ (3 * 5 - 1) / 2 = 7 ∧ (3 * 7 - 1) / 4 = 5) ∧
    (0 < kappaEverett (Real.logb 2 3) ∧ 0 < kappaEverett (Real.logb 2 5) ∧
      kappaEverett (Real.logb 2 5) < kappaEverett (Real.logb 2 7)) := by
  have h31 : syrOddStepP 3 1 1 = 1 := syrOddStepP_eq_of_factor (v := 2) (by decide) (by decide)
  have h35 : syrOddStepP 3 5 5 = 5 := syrOddStepP_eq_of_factor (v := 2) (by decide) (by decide)
  have h53 : syrOddStepP 5 3 1 = 1 := syrOddStepP_eq_of_factor (v := 3) (by decide) (by decide)
  have h51a : syrOddStepP 5 1 13 = 33 := syrOddStepP_eq_of_factor (v := 1) (by decide) (by decide)
  have h51b : syrOddStepP 5 1 33 = 83 := syrOddStepP_eq_of_factor (v := 1) (by decide) (by decide)
  have h51c : syrOddStepP 5 1 83 = 13 := syrOddStepP_eq_of_factor (v := 5) (by decide) (by decide)
  have h51 : (syrOddStepP 5 1)^[3] 13 = 13 := by simp [Function.iterate_succ_apply, h51a, h51b, h51c]
  have h71 : syrOddStepP 7 1 1 = 1 := syrOddStepP_eq_of_factor (v := 3) (by decide) (by decide)
  have h11 : syrOddStepP 11 5 1 = 1 := syrOddStepP_eq_of_factor (v := 4) (by decide) (by decide)
  have h13 : syrOddStepP 13 3 1 = 1 := syrOddStepP_eq_of_factor (v := 4) (by decide) (by decide)
  have hfix : ∀ k1 : ℕ, (syrOddStepP 3 1)^[k1] 1 = 1 := fun k1 => by
    induction k1 with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, h31]
  have hkap := kappaEverett_eq_binary_entropy_and_phase_sign
  have h3a : 1 < Real.logb 2 3 ∧ Real.logb 2 3 ≠ 2 := by
    rw [Real.logb]; exact ⟨by linarith [p3_log2_bounds.1], by linarith [p3_log2_bounds.2.1]⟩
  have h5a : 2 < Real.logb 2 5 := by
    rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths (p := 5) (by decide)).1]
  have h57 : Real.logb 2 5 < Real.logb 2 7 :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  exact ⟨by decide, by decide, h31, h35, h53, h51, h71, h11, h13, hfix,
    ⟨by decide, by decide, by decide⟩,
    ⟨hkap.2.2.2.1 _ h3a.1 h3a.2, hkap.2.2.2.1 _ (by linarith) (by linarith),
      hkap.2.2.1 (Set.mem_Ici.mpr h5a.le) (Set.mem_Ici.mpr (by linarith)) h57⟩⟩

/-- **Principal `PT #315` bundle**: unconditional universal all-odd `p ≥ 3`, all-odd `c ≥ 1`
multi-stage `2`-adic affine bijection & bit-conservation barrier, unified Everett-Terras KL rate
function `kappaEverett` and prefactor-`1` finite-`N` exponential tails (`p = 3` and all odd
`p ≥ 5`), simultaneous full-path trajectory-tube envelope (`∀ 0 ≤ t ≤ k_η(x)`, explicit
`C_harm_tube = 192/η² + 768/η⁴ + 18432/η⁶`), dynamical `3x + c` stopping-time tail, ratio-tube
and critical-slope dichotomy, and multi-prime non-vacuity/foil witnesses.
Zero `PT #298`, zero `MeasureTheory`. -/
theorem odd_c_trajectory_tube_and_terras_core :
    (∀ {p c x0 k1 S2 : ℕ}, p % 2 = 1 → c % 2 = 1 → x0 % 2 = 1 →
      let S1 := syrValSumP p c x0 k1
      let y0 := (syrOddStepP p c)^[k1] x0
      (∀ m : ℕ, valVecP p c (x0 + 2 ^ (S1 + 1) * m) k1 = valVecP p c x0 k1 ∧
        (syrOddStepP p c)^[k1] (x0 + 2 ^ (S1 + 1) * m) = y0 + 2 * p ^ k1 * m) ∧
      Function.Bijective (fun m : ZMod (2 ^ S2) =>
        ((((y0 - 1) / 2 : ℕ) : ZMod (2 ^ S2)) + (p ^ k1 : ZMod (2 ^ S2)) * m))) ∧
    (∀ {p c : ℕ}, p % 2 = 1 → c % 2 = 1 →
      ∀ (ks : List ℕ) (x y : ℕ), x % 2 = 1 → y % 2 = 1 →
        valVecP p c x ks.sum = valVecP p c y ks.sum →
        2 ^ (syrValSumP p c x ks.sum + 1) ∣ (x : ℤ) - (y : ℤ)) ∧
    (kappaEverett 2 = 0 ∧
      StrictAntiOn kappaEverett (Set.Ioc 1 2) ∧
      StrictMonoOn kappaEverett (Set.Ici 2) ∧
      (∀ a : ℝ, 1 < a → a ≠ 2 → 0 < kappaEverett a) ∧
      (∀ a : ℝ, 1 < a →
        kappaEverett a = a * Real.log 2 *
          (1 - (-((1 / a) * Real.logb 2 (1 / a) + (1 - 1 / a) * Real.logb 2 (1 - 1 / a)))))) ∧
    (∀ {c t N : ℕ}, c % 2 = 1 → 1 ≤ t → 2 * 3 ^ t ≤ N →
      (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ 2 ^ syrValSumP 3 c x t ≤ 3 ^ t)).card : ℝ) ≤
        (N : ℝ) * Real.exp (-kappaEverett (Real.logb 2 3) * (t : ℝ))) ∧
    (∀ {p c t N : ℕ}, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ t → 2 * p ^ t ≤ N →
      (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ (syrOddStepP p c)^[t] x ≤ x)).card : ℝ) ≤
        (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ p ^ t ≤ 2 ^ syrValSumP p c x t)).card : ℝ) ∧
      (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧ p ^ t ≤ 2 ^ syrValSumP p c x t)).card : ℝ) ≤
        (N : ℝ) * Real.exp (-kappaEverett (Real.logb 2 (p : ℝ)) * (t : ℝ))) ∧
    (∀ {p c : ℕ} {ε : ℝ}, p % 2 = 1 → 3 ≤ p → c % 2 = 1 → 1 ≤ c → 0 < ε →
      let η := etaOfPEps p ε
      (∀ x ∈ STubeSet p c ε, X0Korec p c ε ≤ x → x % 2 = 1 →
        ∀ t ≤ kEta η x,
          (x : ℝ) ^ (1 - ε) * ((p : ℝ) / 4) ^ t ≤ ((syrOddStepP p c)^[t] x : ℝ) ∧
          ((syrOddStepP p c)^[t] x : ℝ) ≤ (x : ℝ) ^ (1 + ε) * ((p : ℝ) / 4) ^ t) ∧
      (∀ M : ℕ, dyadicShellDensity (STubeSet p c ε)ᶜ M ≤
        (4 + 16 / η ^ 2 + (8 / η ^ 2) * (M : ℝ)) * (2 : ℝ) ^ (-(M : ℝ) * (η ^ 2 / 24))) ∧
      Summable (fun x : ℕ => if x ∈ (STubeSet p c ε)ᶜ then (x : ℝ)⁻¹ else 0) ∧
      (∑' x : ℕ, if x ∈ (STubeSet p c ε)ᶜ then (x : ℝ)⁻¹ else 0) ≤
        192 / η ^ 2 + 768 / η ^ 4 + 18432 / η ^ 6 ∧
      (∀ N : ℕ, 2 ≤ N → logDensityAt (STubeSet p c ε)ᶜ N ≤
        (192 / η ^ 2 + 768 / η ^ 4 + 18432 / η ^ 6) / Real.log ((N + 1 : ℕ) : ℝ)) ∧
      (∀ σ : ℝ, 0 ≤ σ → σ < 1 →
        Tendsto (fun N : ℕ => dirichletDensityAt (STubeSet p c ε) σ N) atTop (nhds 1))) ∧
    (∀ {c t N : ℕ} {δ β : ℝ}, c % 2 = 1 → 1 ≤ c → 1 ≤ t → 0 < δ → δ ≤ 1 / 4 →
      0 < β → β ≤ 1 / 2 → (3 * (2 : ℝ) ^ δ / 4) ^ t ≤ 1 / 2 →
      2 ^ Nat.floor ((2 + δ) * (t : ℝ)) ≤ N → 16 ≤ N →
      (((Finset.Icc 1 N).filter (fun x => x % 2 = 1 ∧
          ∀ j ∈ Finset.Icc 1 t, x ≤ (syrOddStepP 3 c)^[j] x)).card : ℝ) ≤
        12 * (c : ℝ) * (N : ℝ) ^ β +
        2 * (N : ℝ) * Real.exp (-(δ ^ 2) * (t : ℝ) / 6) +
        (t : ℝ) * (N : ℝ) ^ (1 - δ * β / 2)) ∧
    (∀ {p c : ℕ} {ε : ℝ}, p % 2 = 1 → 5 ≤ p → c % 2 = 1 → 1 ≤ c → 0 < ε →
      (Real.logb 2 3 - 2 < 0 ∧ 0 < Real.logb 2 (p : ℝ) - 2) ∧
      (let γ3 := 1 / (2 - Real.logb 2 3); 1 - (1 / 2) * (1 / γ3) = Real.log 3 / Real.log 4) ∧
      Summable (fun x : ℕ => if x ∈ (STubeSet 3 c ε ∩ STubeSet p c ε)ᶜ then (x : ℝ)⁻¹ else 0)) ∧
    (2 * 3 ^ 8 * 4 < 4 ^ 8 ∧ 2 * 9 ^ 7 < 10 ^ 7 ∧
      syrOddStepP 3 1 1 = 1 ∧ syrOddStepP 3 5 5 = 5 ∧
      syrOddStepP 5 3 1 = 1 ∧ (syrOddStepP 5 1)^[3] 13 = 13 ∧
      syrOddStepP 7 1 1 = 1 ∧ syrOddStepP 11 5 1 = 1 ∧ syrOddStepP 13 3 1 = 1 ∧
      (0 < kappaEverett (Real.logb 2 3) ∧ 0 < kappaEverett (Real.logb 2 5) ∧
        kappaEverett (Real.logb 2 5) < kappaEverett (Real.logb 2 7))) :=
  ⟨fun hp hc hx => two_stage_affine_bijection_mod_pow2 hp hc hx,
   fun hp hc => multi_stage_bit_conservation_eq_single_shot hp hc,
   kappaEverett_eq_binary_entropy_and_phase_sign,
   fun hc ht hN => terras_everett_p3_lower_tail hc ht hN,
   fun hp hp5 hc ht hN => terras_everett_all_odd_p_ge5_upper_escape_tail hp hp5 hc ht hN,
   fun hp hp3 hc hc1 hε => all_odd_p_simultaneous_trajectory_tube hp hp3 hc hc1 hε,
   fun hc hc1 ht hδ0 hδ1 hβ0 hβ1 hd hpow hN =>
     terras_everett_p3_dynamical_stopping_tail_quarter hc hc1 ht hδ0 hδ1 hβ0 hβ1 hd hpow hN,
   fun hp hp5 hc hc1 hε =>
     let h := simultaneous_ratio_tube_and_critical_slope_dichotomy hp hp5 hc hc1 hε
     ⟨h.1, h.2.1, h.2.2.2⟩,
   let w := pt315_multi_prime_nonvacuity_and_foil_witnesses
   ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
    w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.2.2.2.2⟩⟩

end PostTaoBridge.OddCTrajectoryTubeAndTerrasCore

/- APAF Bioinformatics | OddCTrajectoryTubeAndTerrasCore.lean | Approved | 2026-12-28 -/
