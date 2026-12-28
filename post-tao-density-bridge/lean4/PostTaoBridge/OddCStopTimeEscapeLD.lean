/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import PostTaoBridge.OddCStopTimeDropLD

/-!
# All Odd `p ≥ 5` Escape-Time Two-Sided Finite-`N` Large Deviations (`PT #316` Escape LD)

Proves `all_odd_p_ge5_escape_time_lower_and_upper_ld`:
1. Deterministic zero for `t ≤ (δ * M - 1) / (log_2 p - 1)` when `5 * c ≤ 2^{M / 2}`.
2. Prefactor-`1` per-step lower tail (at `δ' = δ - 1 / M`, carry ratio `< 1 / 3 < 5`).
3. Zero-carry-loss upper tail on `δ * γ_p * M < t ≤ (1 + δ) * M / log_2 p`.

Zero `PT #298` imports, zero legacy hub imports, zero `MeasureTheory`, zero `sorryAx`,
zero `Lean.ofReduceBool`, and zero `maxHeartbeats` overrides.
-/

namespace PostTaoBridge.OddCStopTimeEscapeLD

open scoped BigOperators Classical
open Real
open PostTaoBridge.OddCForwardLargeDeviationBase
open PostTaoBridge.OddCKorecOptimalScalingBase
open PostTaoBridge.OddCTrajectoryTubeAndTerrasBase
open PostTaoBridge.OddCStopTimeRateAndConcentrationBase
open PostTaoBridge.OddCStopTimeShellAndStoppingDefs
open PostTaoBridge.OddCStopTimeDropLD

private lemma p_div_two_pow_eq_two_rpow {p j : ℕ} (hp5 : 5 ≤ p) :
    ((p : ℝ) / 2) ^ j = (2 : ℝ) ^ ((j : ℝ) * (Real.logb 2 (p : ℝ) - 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  rw [← Real.rpow_natCast _ j, Real.rpow_def_of_pos (by positivity)]
  conv_rhs => rw [Real.rpow_def_of_pos (by norm_num)]
  congr 1; rw [Real.logb, Real.log_div hp_pos.ne' (by norm_num)]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

lemma p_ge5_two_mul_one_add_lt_log2 {p : ℕ} {δ : ℝ} (hp5 : 5 ≤ p) (hδ1 : δ < deltaMaxP p) :
    2 * (1 + δ) < Real.logb 2 (p : ℝ) := by
  have hδ1' : δ < Real.logb 4 (p : ℝ) - 1 := deltaMaxP_of_ge5 hp5 ▸ hδ1
  rw [Real.logb] at hδ1'; rw [Real.logb]
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hlog4] at hδ1'
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := (lt_div_iff₀ (by linarith : 0 < 2 * Real.log 2)).mp
    (by linarith : 1 + δ < Real.log (p : ℝ) / (2 * Real.log 2))
  exact (lt_div_iff₀ hl2).mpr (by linarith)

private lemma p_ge5_det_bound {p c M j x : ℕ} {δ : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1)
    (hδ0 : 0 < δ) (h5c : 5 * (c : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) / 2))
    (hx_sh : x ∈ dyadicOddShell M)
    (hj_le : (j : ℝ) * (Real.logb 2 (p : ℝ) - 1) ≤ δ * (M : ℝ) - 1) :
    ((syrOddStepP p c)^[j] x : ℝ) ≤ (x : ℝ) ^ (1 + δ) := by
  have hmem := Finset.mem_filter.mp hx_sh
  have ⟨hxlo, _⟩ := Finset.mem_Ico.mp hmem.1
  have hxodd := hmem.2
  have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast le_trans (Nat.one_le_pow M 2 (by decide)) hxlo
  have haff : (2 : ℝ) ^ syrValSumP p c x j * ((syrOddStepP p c)^[j] x : ℝ) =
      (p : ℝ) ^ j * (x : ℝ) + (syrTupleCP p c x j : ℝ) := by
    exact_mod_cast syr_affine_identity_general_p p c j x hp hc hxodd
  have hSj_ge : j ≤ syrValSumP p c x j := by
    simpa [syrValSumP] using syrValSumP_sub_ge (p := p) (c := c) (x := x) hp hc hxodd le_rfl
  have hmain : (x : ℝ) * ((p : ℝ) ^ j / (2 : ℝ) ^ syrValSumP p c x j) ≤
      (x : ℝ) * ((p : ℝ) / 2) ^ j := by
    rw [div_pow]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) hSj_ge))
      hx_pos.le
  have hcarry := syrTupleCP_div_two_pow_le_geom_all_p (p := p) (c := c) (x := x) (j := j)
    hp (by omega) hc hxodd
  have hc_le_x : (c : ℝ) / ((p : ℝ) - 2) ≤ (x : ℝ) := by
    have h1 : (2 : ℝ) ^ ((M : ℝ) / 2) ≤ (2 : ℝ) ^ (M : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_natCast] at h1
    exact le_trans (div_le_self (Nat.cast_nonneg c) (by linarith))
      (le_trans (by linarith) (le_trans h1 (by exact_mod_cast hxlo)))
  have hp2_le : ((p : ℝ) / 2) ^ j ≤ (x : ℝ) ^ δ / 2 := by
    rw [p_div_two_pow_eq_two_rpow hp5]
    calc (2 : ℝ) ^ ((j : ℝ) * (Real.logb 2 (p : ℝ) - 1))
        ≤ (2 : ℝ) ^ (δ * (M : ℝ) - 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hj_le
      _ = (2 : ℝ) ^ (δ * (M : ℝ)) / 2 := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg_one]; ring
      _ = ((2 : ℝ) ^ M) ^ δ / 2 := by
            congr 1; rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      _ ≤ (x : ℝ) ^ δ / 2 := div_le_div_of_nonneg_right
            (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxlo) hδ0.le) (by norm_num)
  have hEq : ((syrOddStepP p c)^[j] x : ℝ) =
      (x : ℝ) * ((p : ℝ) ^ j / (2 : ℝ) ^ syrValSumP p c x j) +
      (syrTupleCP p c x j : ℝ) / (2 : ℝ) ^ syrValSumP p c x j := by
    field_simp [(by positivity : (2 : ℝ) ^ syrValSumP p c x j ≠ 0)]; linarith
  calc ((syrOddStepP p c)^[j] x : ℝ)
      ≤ (2 * (x : ℝ)) * ((p : ℝ) / 2) ^ j := by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ) / 2) j]
    _ ≤ (2 * (x : ℝ)) * ((x : ℝ) ^ δ / 2) := mul_le_mul_of_nonneg_left hp2_le (by positivity)
    _ = (x : ℝ) ^ (1 + δ) := by rw [Real.rpow_add hx_pos, Real.rpow_one]; ring

private lemma p_ge5_lower_step_imp {p c M j x : ℕ} {δ δ' aj : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1)
    (hδ0 : 0 < δ) (hδ'_eq : δ' * (M : ℝ) = δ * (M : ℝ) - 1)
    (h5c : 5 * (c : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) / 2))
    (hj1 : 1 ≤ j) (hjb : (j : ℝ) * (Real.logb 2 (p : ℝ) - 2) < δ' * (M : ℝ))
    (hjh : (j : ℝ) < (M : ℝ) / 2) (haj_def : aj = Real.logb 2 (p : ℝ) - δ' * (M : ℝ) / (j : ℝ))
    (hxlo : 2 ^ M ≤ x) (hxodd : x % 2 = 1)
    (hgt : (x : ℝ) ^ (1 + δ) < ((syrOddStepP p c)^[j] x : ℝ)) :
    syrValSumP p c x j < Nat.floor ((j : ℝ) * aj) + 1 := by
  by_contra hge_S
  have hp_r : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast le_trans (Nat.one_le_pow M 2 (by decide)) hxlo
  have haff : (2 : ℝ) ^ syrValSumP p c x j * ((syrOddStepP p c)^[j] x : ℝ) =
      (p : ℝ) ^ j * (x : ℝ) + (syrTupleCP p c x j : ℝ) := by
    exact_mod_cast syr_affine_identity_general_p p c j x hp hc hxodd
  have hS_lb : (j : ℝ) * aj ≤ (syrValSumP p c x j : ℝ) := by
    have h1 : (j : ℝ) * aj < ((Nat.floor ((j : ℝ) * aj) + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    linarith [show ((Nat.floor ((j : ℝ) * aj) + 1 : ℕ) : ℝ) ≤ (syrValSumP p c x j : ℝ) by
      exact_mod_cast not_lt.mp hge_S]
  have hmain : (x : ℝ) * ((p : ℝ) ^ j / (2 : ℝ) ^ syrValSumP p c x j) ≤ (x : ℝ) ^ (1 + δ) / 2 := by
    have hpj : (p : ℝ) ^ j = (2 : ℝ) ^ ((j : ℝ) * Real.logb 2 (p : ℝ)) := by
      rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hp_pos, Real.rpow_natCast]
    have h2S : 2 * (p : ℝ) ^ j ≤ (2 : ℝ) ^ syrValSumP p c x j * (2 : ℝ) ^ (δ * (M : ℝ)) := by
      have h1 : (2 : ℝ) ^ ((j : ℝ) * aj) * (2 : ℝ) ^ (δ * (M : ℝ)) = 2 * (p : ℝ) ^ j := by
        rw [← Real.rpow_add (by norm_num),
          show (j : ℝ) * aj + δ * (M : ℝ) = 1 + (j : ℝ) * Real.logb 2 (p : ℝ) by
            rw [haj_def]; field_simp [hj_pos.ne']; linarith [hδ'_eq],
          Real.rpow_add (by norm_num), Real.rpow_one, ← hpj]
      rw [← h1]
      exact mul_le_mul_of_nonneg_right
        (by rw [← Real.rpow_natCast (2 : ℝ)]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hS_lb)
        (by positivity)
    have h2M : (2 : ℝ) ^ (δ * (M : ℝ)) ≤ (x : ℝ) ^ δ := by
      calc (2 : ℝ) ^ (δ * (M : ℝ)) = ((2 : ℝ) ^ M) ^ δ := by
            rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        _ ≤ (x : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxlo) hδ0.le
    have hden : 2 * (p : ℝ) ^ j ≤ (2 : ℝ) ^ syrValSumP p c x j * (x : ℝ) ^ δ :=
      le_trans h2S (mul_le_mul_of_nonneg_left h2M (by positivity))
    rw [Real.rpow_add hx_pos, Real.rpow_one,
      show (x : ℝ) * (x : ℝ) ^ δ / 2 = (x : ℝ) * ((x : ℝ) ^ δ / 2) by ring]
    exact mul_le_mul_of_nonneg_left (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
      hx_pos.le
  have hcarry : (syrTupleCP p c x j : ℝ) / (2 : ℝ) ^ syrValSumP p c x j ≤ (x : ℝ) ^ (1 + δ) / 2 := by
    have hc0 := syrTupleCP_div_two_pow_le_geom_all_p (p := p) (c := c) (x := x) (j := j)
      hp (by omega) hc hxodd
    have hp2_lt : ((p : ℝ) / 2) ^ j < (2 : ℝ) ^ ((δ + 1 / 2) * (M : ℝ)) := by
      rw [p_div_two_pow_eq_two_rpow hp5]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith [hδ'_eq])
    have h2M_x : (2 : ℝ) ^ ((1 + δ) * (M : ℝ)) ≤ (x : ℝ) ^ (1 + δ) := by
      calc (2 : ℝ) ^ ((1 + δ) * (M : ℝ)) = ((2 : ℝ) ^ M) ^ (1 + δ) := by
            rw [← Real.rpow_natCast (2 : ℝ) M, ← Real.rpow_mul (by norm_num)]; congr 1; ring
        _ ≤ (x : ℝ) ^ (1 + δ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxlo) (by linarith)
    have hcp : (c : ℝ) / ((p : ℝ) - 2) ≤ (2 : ℝ) ^ ((M : ℝ) / 2) / 2 :=
      le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg c) (by norm_num : (0 : ℝ) < 3)
        (by linarith : (3 : ℝ) ≤ (p : ℝ) - 2)) (by linarith)
    calc _ ≤ ((c : ℝ) / ((p : ℝ) - 2)) * ((p : ℝ) / 2) ^ j := hc0
      _ ≤ ((2 : ℝ) ^ ((M : ℝ) / 2) / 2) * (2 : ℝ) ^ ((δ + 1 / 2) * (M : ℝ)) :=
            mul_le_mul hcp hp2_lt.le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ ((1 + δ) * (M : ℝ)) / 2 := by
            rw [div_mul_eq_mul_div, ← Real.rpow_add (by norm_num)]; congr 2; ring
      _ ≤ (x : ℝ) ^ (1 + δ) / 2 := div_le_div_of_nonneg_right h2M_x (by norm_num)
  have hEq : ((syrOddStepP p c)^[j] x : ℝ) =
      (x : ℝ) * ((p : ℝ) ^ j / (2 : ℝ) ^ syrValSumP p c x j) +
      (syrTupleCP p c x j : ℝ) / (2 : ℝ) ^ syrValSumP p c x j := by
    field_simp [(by positivity : (2 : ℝ) ^ syrValSumP p c x j ≠ 0)]; linarith
  linarith

private lemma p_ge5_lower_ld {p c M t : ℕ} {δ : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1)
    (hδ0 : 0 < δ) (hδ1 : δ < deltaMaxP p) (hM1 : 1 ≤ M)
    (h5c : 5 * (c : ℝ) ≤ (2 : ℝ) ^ ((M : ℝ) / 2)) (ht1 : 1 ≤ t) (hMδ : 1 / (M : ℝ) < δ)
    (hlt : (t : ℝ) < (δ - 1 / (M : ℝ)) * gammaCritP p * (M : ℝ)) :
    (((dyadicOddShell M).filter (fun x => tauEscP p c δ x ≤ t)).card : ℝ) ≤
      4 * (t : ℝ) * ((dyadicOddShell M).card : ℝ) *
        Real.exp (-(M : ℝ) * psiStopEsc p (δ - 1 / (M : ℝ)) ((t : ℝ) / (M : ℝ))) := by
  set b := Real.logb 2 (p : ℝ)
  set gp := gammaCritP p
  set δ' := δ - 1 / (M : ℝ)
  have hb2 : 2 < b := by dsimp [b]; rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths hp5).1]
  have hgp_eq : gp = 1 / (b - 2) := gammaCritP_of_ge5 hp5
  have hgp_pos : 0 < gp := gammaCritP_pos (Or.inr hp5)
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hδ'0 : 0 < δ' := by dsimp [δ']; linarith
  have hδ'1 : δ' < deltaMaxP p := by dsimp [δ']; linarith [div_pos one_pos hM_pos_r]
  have hd'gp_lt : δ' * gp < 1 / 2 := by
    linarith [mul_lt_mul_of_pos_right hδ'1 hgp_pos, deltaMaxP_mul_gammaCritP (p := p) (Or.inr hp5)]
  have ht_cap : t < M / 2 + 1 := by
    have hnat : 2 * t < M := by exact_mod_cast (by nlinarith : (2 * t : ℝ) < (M : ℝ))
    omega
  have hpsi := psiStopEsc_properties_and_quad_lower hp5 hδ'0 hδ'1
  set NM := 2 ^ (M + 1) - 1
  let fj : ℕ → Finset ℕ := fun j =>
    (dyadicOddShell M).filter (fun x => (x : ℝ) ^ (1 + δ) < ((syrOddStepP p c)^[j] x : ℝ))
  have hsub : (dyadicOddShell M).filter (fun x => tauEscP p c δ x ≤ t) ⊆
      (Finset.Icc 1 t).biUnion fj := fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_biUnion, fj] at hx ⊢
    obtain ⟨j, hj, hgt⟩ := tauEscP_le_imp_exists ((dyadicOddShell_log2_bounds hx.1).1.symm ▸ ht_cap) hx.2
    exact ⟨j, hj, hx.1, hgt⟩
  have hδ'_eq : δ' * (M : ℝ) = δ * (M : ℝ) - 1 := by dsimp [δ']; field_simp [hM_pos_r.ne']
  have hj_bd : ∀ j ∈ Finset.Icc 1 t,
      ((fj j).card : ℝ) ≤ (NM : ℝ) * Real.exp (-(M : ℝ) * psiStopEsc p δ' ((t : ℝ) / (M : ℝ))) :=
    fun j hj => by
      obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp hj
      have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
      have hjt_r : (j : ℝ) ≤ (t : ℝ) := by exact_mod_cast hjt
      by_cases hdet : (j : ℝ) * (b - 1) ≤ δ' * (M : ℝ)
      · have hemp : fj j = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
          obtain ⟨hx_sh, hgt⟩ := Finset.mem_filter.mp hx
          linarith [p_ge5_det_bound hp hp5 hc hδ0 h5c hx_sh (hδ'_eq ▸ hdet)]
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
      · push Not at hdet
        set aj := b - δ' * (M : ℝ) / (j : ℝ)
        have haj_gt1 : 1 < aj := by
          have : δ' * (M : ℝ) / (j : ℝ) < b - 1 := (div_lt_iff₀ hj_pos).mpr (by linarith)
          dsimp [aj]; linarith
        have haj_lt2 : aj < 2 := by
          have h1 : 1 / gp < δ' * (M : ℝ) / (j : ℝ) := by
            rw [div_lt_div_iff₀ hgp_pos hj_pos]; nlinarith
          have h2 : 1 / gp = b - 2 := by rw [hgp_eq]; field_simp [(show b - 2 ≠ 0 by linarith)]
          dsimp [aj]; linarith
        set S0 := Nat.floor ((j : ℝ) * aj) + 1
        have hS0_le_M : S0 ≤ M := by
          have : Nat.floor ((j : ℝ) * aj) < M := (Nat.floor_lt (by positivity)).mpr (by nlinarith)
          omega
        have hpow : 2 ^ S0 ≤ NM := le_trans (Nat.pow_le_pow_right (by decide) hS0_le_M) (by
          have := Nat.one_le_pow M 2 (by decide); dsimp [NM]; rw [pow_succ']; omega)
        have hjb : (j : ℝ) * (b - 2) < δ' * (M : ℝ) := by
          have h3 : (j : ℝ) < δ' * (M : ℝ) / (b - 2) := by
            rw [show δ' * (M : ℝ) / (b - 2) = δ' * gp * (M : ℝ) by rw [hgp_eq]; ring]; linarith
          exact (lt_div_iff₀ (by linarith)).mp h3
        have hsub_j : fj j ⊆
            (Finset.Icc 1 NM).filter (fun x => x % 2 = 1 ∧ syrValSumP p c x j < S0) := fun x hx => by
          obtain ⟨hx_sh, hgt⟩ := Finset.mem_filter.mp hx
          have hmem := Finset.mem_filter.mp hx_sh
          have ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hmem.1
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨le_trans (Nat.one_le_pow M 2 (by decide)) hxlo, by dsimp [NM]; omega⟩,
              hmem.2, p_ge5_lower_step_imp hp hp5 hc hδ0 hδ'_eq h5c hj1 hjb (by nlinarith) rfl hxlo hmem.2 hgt⟩
        have htail := terras_everett_valsum_lower_tail (p := p) (c := c) (t := j) (N := NM)
          (a := aj) hp hc hj1 haj_gt1 haj_lt2 hpow
        have hrate_eq : kappaEverett aj * (j : ℝ) = (M : ℝ) * psiStopEsc p δ' ((j : ℝ) / (M : ℝ)) := by
          unfold psiStopEsc
          have : b - δ' / ((j : ℝ) / (M : ℝ)) = aj := by dsimp [aj]; field_simp [hM_pos_r.ne', hj_pos.ne']
          change kappaEverett aj * (j : ℝ) =
            (M : ℝ) * (((j : ℝ) / (M : ℝ)) * kappaEverett (b - δ' / ((j : ℝ) / (M : ℝ))))
          rw [this]; field_simp [hM_pos_r.ne']
        have hmono_rate : psiStopEsc p δ' ((t : ℝ) / (M : ℝ)) ≤ psiStopEsc p δ' ((j : ℝ) / (M : ℝ)) := by
          rcases eq_or_lt_of_le hjt_r with heq | hlt_jt
          · rw [heq]
          · have hjl : δ' / (b - 1) < (j : ℝ) / (M : ℝ) := by
              rw [div_lt_div_iff₀ (by linarith) hM_pos_r]; linarith
            exact (hpsi.2.1
              ⟨hjl, (div_lt_iff₀ hM_pos_r).mpr (by linarith)⟩
              ⟨lt_trans hjl (div_lt_div_of_pos_right hlt_jt hM_pos_r), (div_lt_iff₀ hM_pos_r).mpr hlt⟩
              (div_lt_div_of_pos_right hlt_jt hM_pos_r)).le
        exact le_trans (by exact_mod_cast Finset.card_le_card hsub_j)
          (le_trans htail (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Nat.cast_nonneg _)))
  have hbi : (((dyadicOddShell M).filter (fun x => tauEscP p c δ x ≤ t)).card : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 t, ((fj j).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  have hsum := Finset.sum_le_sum hj_bd
  rw [Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul] at hsum
  have hNM := odd_shell_card_ratio hM1
  calc _ ≤ (t : ℝ) * ((NM : ℝ) * Real.exp (-(M : ℝ) * psiStopEsc p δ' ((t : ℝ) / (M : ℝ)))) :=
          le_trans hbi hsum
    _ ≤ (t : ℝ) * ((4 * ((dyadicOddShell M).card : ℝ)) *
          Real.exp (-(M : ℝ) * psiStopEsc p δ' ((t : ℝ) / (M : ℝ)))) := by gcongr
    _ = 4 * (t : ℝ) * ((dyadicOddShell M).card : ℝ) *
          Real.exp (-(M : ℝ) * psiStopEsc p δ' ((t : ℝ) / (M : ℝ))) := by ring

private lemma p_ge5_upper_ld {p c M t : ℕ} {δ : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hc_pos : 1 ≤ c)
    (hδ0 : 0 < δ) (hδ1 : δ < deltaMaxP p) (hM1 : 1 ≤ M)
    (ht1 : 1 ≤ t) (hgt : δ * gammaCritP p * (M : ℝ) < (t : ℝ))
    (hhor : (t : ℝ) * Real.logb 2 (p : ℝ) ≤ (1 + δ) * (M : ℝ)) (hδ_le_t : δ ≤ (t : ℝ)) :
    (((dyadicOddShell M).filter (fun x => t < tauEscP p c δ x)).card : ℝ) ≤
      4 * (2 : ℝ) ^ (δ + 1) * ((dyadicOddShell M).card : ℝ) *
        Real.exp (-(M : ℝ) * psiStopEsc p δ ((t : ℝ) / (M : ℝ))) := by
  set b := Real.logb 2 (p : ℝ)
  set gp := gammaCritP p
  have hb2 : 2 < b := by dsimp [b]; rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths hp5).1]
  have hgp_eq : gp = 1 / (b - 2) := gammaCritP_of_ge5 hp5
  have hgp_pos : 0 < gp := gammaCritP_pos (Or.inr hp5)
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hcap_M : 2 * t ≤ M := by
    have h1 := p_ge5_two_mul_one_add_lt_log2 hp5 hδ1
    exact_mod_cast le_of_mul_le_mul_right (by nlinarith : (2 * t : ℝ) * b ≤ (M : ℝ) * b) (by linarith)
  set a := b - δ * (M : ℝ) / (t : ℝ)
  have ha_gt2 : 2 < a := by
    have h1 : δ * (M : ℝ) / (t : ℝ) < 1 / gp := by rw [div_lt_div_iff₀ ht_pos hgp_pos]; linarith
    have h2 : 1 / gp = b - 2 := by rw [hgp_eq]; field_simp [(show b - 2 ≠ 0 by linarith)]
    dsimp [a]; linarith
  have hta_le_M : (t : ℝ) * a ≤ (M : ℝ) := by
    have : (t : ℝ) * a = (t : ℝ) * b - δ * (M : ℝ) := by dsimp [a]; field_simp [ht_pos.ne']
    linarith
  set S0 := Nat.ceil ((t : ℝ) * a - δ)
  have hS0_ge_t : t ≤ S0 := by
    exact_mod_cast le_trans (by nlinarith : (t : ℝ) ≤ (t : ℝ) * a - δ) (Nat.le_ceil _)
  have hpow : 2 ^ S0 ≤ 2 ^ (M + 1) :=
    Nat.pow_le_pow_right (by decide) (Nat.ceil_le.mpr (by push_cast; linarith))
  have hsub : (dyadicOddShell M).filter (fun x => t < tauEscP p c δ x) ⊆
      (Finset.Icc 1 (2 ^ (M + 1))).filter (fun x => x % 2 = 1 ∧ S0 ≤ syrValSumP p c x t) :=
    fun x hx => by
      obtain ⟨hx_sh, hlt_tau⟩ := Finset.mem_filter.mp hx
      have hmem := Finset.mem_filter.mp hx_sh
      have ⟨hxlo, hxhi⟩ := Finset.mem_Ico.mp hmem.1
      have hcap : t ≤ Nat.log 2 x / 2 + 1 := by rw [(dyadicOddShell_log2_bounds hx_sh).1]; omega
      have hle_x := lt_tauEscP_imp_le ht1 hcap hlt_tau
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_trans (Nat.one_le_pow M 2 (by decide)) hxlo, le_of_lt hxhi⟩,
          hmem.2, Nat.ceil_le.mpr ?_⟩
      have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast le_trans (Nat.one_le_pow M 2 (by decide)) hxlo
      have haff : (2 : ℝ) ^ syrValSumP p c x t * ((syrOddStepP p c)^[t] x : ℝ) =
          (p : ℝ) ^ t * (x : ℝ) + (syrTupleCP p c x t : ℝ) := by
        exact_mod_cast syr_affine_identity_general_p p c t x hp hc hmem.2
      have hC_pos : 0 < (syrTupleCP p c x t : ℝ) := by
        exact_mod_cast syrTupleCP_pos (p := p) (c := c) (x := x) (k := t) hc_pos ht1
      have hpt_lt : (p : ℝ) ^ t < (2 : ℝ) ^ syrValSumP p c x t * (x : ℝ) ^ δ := by
        have h1 := mul_le_mul_of_nonneg_left hle_x (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ syrValSumP p c x t)
        have h2 : (x : ℝ) ^ (1 + δ) = (x : ℝ) ^ δ * (x : ℝ) := by
          rw [Real.rpow_add hx_pos, Real.rpow_one, mul_comm]
        rw [h2] at h1
        exact lt_of_mul_lt_mul_right (by linarith) hx_pos.le
      have hxd_lt : (x : ℝ) ^ δ < (2 : ℝ) ^ (δ * ((M : ℝ) + 1)) := by
        calc (x : ℝ) ^ δ < ((2 : ℝ) ^ (M + 1)) ^ δ :=
              Real.rpow_lt_rpow hx_pos.le (by exact_mod_cast hxhi) hδ0
          _ = (2 : ℝ) ^ (δ * ((M : ℝ) + 1)) := by
              rw [← Real.rpow_natCast (2 : ℝ) (M + 1), ← Real.rpow_mul (by norm_num)]; congr 1; push_cast; ring
      have hp_eq : (p : ℝ) ^ t = (2 : ℝ) ^ ((t : ℝ) * b) := by
        rw [mul_comm, Real.rpow_mul (by norm_num),
          Real.rpow_logb (by norm_num) (by norm_num) hp_pos, Real.rpow_natCast]
      have h2lt : (2 : ℝ) ^ ((t : ℝ) * b) < (2 : ℝ) ^ ((syrValSumP p c x t : ℝ) + δ * ((M : ℝ) + 1)) := by
        rw [← hp_eq, Real.rpow_add (by norm_num), Real.rpow_natCast]
        exact lt_trans hpt_lt (mul_lt_mul_of_pos_left hxd_lt (by positivity))
      have hexp : (t : ℝ) * b < (syrValSumP p c x t : ℝ) + δ * ((M : ℝ) + 1) := by
        by_contra hge; push Not at hge
        linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hge]
      have : (t : ℝ) * a - δ = (t : ℝ) * b - δ * ((M : ℝ) + 1) := by
        dsimp [a]; field_simp [ht_pos.ne']; ring
      linarith
  have htail := terras_everett_valsum_upper_tail_shift (p := p) (c := c) (t := t) (S0 := S0)
    (N := 2 ^ (M + 1)) (a := a) (d := δ) hp hc ht1 ha_gt2 hδ0.le hS0_ge_t (Nat.le_ceil _) hpow
  have hrate_eq : kappaEverett a * (t : ℝ) = (M : ℝ) * psiStopEsc p δ ((t : ℝ) / (M : ℝ)) := by
    unfold psiStopEsc
    have : b - δ / ((t : ℝ) / (M : ℝ)) = a := by dsimp [a]; field_simp [hM_pos_r.ne', ht_pos.ne']
    change kappaEverett a * (t : ℝ) =
      (M : ℝ) * (((t : ℝ) / (M : ℝ)) * kappaEverett (b - δ / ((t : ℝ) / (M : ℝ))))
    rw [this]; field_simp [hM_pos_r.ne']
  have hNbig : ((2 ^ (M + 1) : ℕ) : ℝ) = 4 * ((dyadicOddShell M).card : ℝ) := by
    rw [dyadicOddShell_card hM1]
    have : 2 ^ (M + 1) = 4 * 2 ^ (M - 1) := by
      calc 2 ^ (M + 1) = 2 ^ (2 + (M - 1)) := by congr 1; omega
        _ = 2 ^ 2 * 2 ^ (M - 1) := by rw [pow_add]
        _ = 4 * 2 ^ (M - 1) := by norm_num
    exact_mod_cast this
  calc _ ≤ ((2 ^ (M + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (δ + 1) * Real.exp (-kappaEverett a * (t : ℝ)) :=
          le_trans (by exact_mod_cast Finset.card_le_card hsub) htail
    _ = 4 * (2 : ℝ) ^ (δ + 1) * ((dyadicOddShell M).card : ℝ) *
          Real.exp (-(M : ℝ) * psiStopEsc p δ ((t : ℝ) / (M : ℝ))) := by
          rw [hNbig, show -kappaEverett a * (t : ℝ) = -(M : ℝ) * psiStopEsc p δ ((t : ℝ) / (M : ℝ)) by linarith]
          ring

/-- Exact two-sided finite-`N` Everett-Terras escape-time large-deviation bounds for all odd
`p ≥ 5`, all odd `c ≥ 1`, and all `δ ∈ (0, log_4 p - 1)`. -/
theorem all_odd_p_ge5_escape_time_lower_and_upper_ld {p c M t : ℕ} {δ : ℝ}
    (hp : p % 2 = 1) (hp5 : 5 ≤ p) (hc : c % 2 = 1) (hc_pos : 1 ≤ c)
    (hδ0 : 0 < δ) (hδ1 : δ < deltaMaxP p) (hM1 : 1 ≤ M) :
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
          Real.exp (-(M : ℝ) * psiStopEsc p δ ((t : ℝ) / (M : ℝ)))) := by
  refine ⟨?_,
    fun h5c ht1 hMδ hlt => p_ge5_lower_ld hp hp5 hc hδ0 hδ1 hM1 h5c ht1 hMδ hlt,
    fun ht1 hgt hhor hδt => p_ge5_upper_ld hp hp5 hc hc_pos hδ0 hδ1 hM1 ht1 hgt hhor hδt⟩
  intro h5c _ht1 ht_le
  set b := Real.logb 2 (p : ℝ)
  have hb2 : 2 < b := by dsimp [b]; rw [Real.logb]; linarith [(p5_log2_gt_nine_fourths hp5).1]
  have hgp_pos : 0 < gammaCritP p := gammaCritP_pos (Or.inr hp5)
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
  obtain ⟨hx_sh, hle_tau⟩ := Finset.mem_filter.mp hx
  have ht_cap : t < M / 2 + 1 := by
    have h1 : (t : ℝ) < δ * gammaCritP p * (M : ℝ) := by
      have h2 : (δ * (M : ℝ) - 1) / (b - 1) < δ * (M : ℝ) / (b - 2) := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
      rw [gammaCritP_of_ge5 hp5, show δ * (1 / (b - 2)) * (M : ℝ) = δ * (M : ℝ) / (b - 2) by ring]
      exact lt_of_le_of_lt ht_le h2
    have hdh : δ * gammaCritP p < 1 / 2 := by
      linarith [mul_lt_mul_of_pos_right hδ1 hgp_pos, deltaMaxP_mul_gammaCritP (p := p) (Or.inr hp5)]
    have hnat : 2 * t < M := by exact_mod_cast (by nlinarith : (2 * t : ℝ) < (M : ℝ))
    omega
  obtain ⟨j, hj, hgt⟩ := tauEscP_le_imp_exists ((dyadicOddShell_log2_bounds hx_sh).1.symm ▸ ht_cap) hle_tau
  obtain ⟨_, hjt⟩ := Finset.mem_Icc.mp hj
  have hj_le : (j : ℝ) * (b - 1) ≤ δ * (M : ℝ) - 1 :=
    (le_div_iff₀ (by linarith)).mp (le_trans (by exact_mod_cast hjt) ht_le)
  linarith [p_ge5_det_bound hp hp5 hc hδ0 h5c hx_sh hj_le]

end PostTaoBridge.OddCStopTimeEscapeLD

/- APAF Bioinformatics | OddCStopTimeEscapeLD.lean | Approved | 2026-12-28 -/
