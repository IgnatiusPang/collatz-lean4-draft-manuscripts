/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzLean.SyracuseCore
import CollatzSynthesis.DensityAndOrbitMin
import CollatzSynthesis.LogAveragingPassOpt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `CollatzSynthesis.LogAveragingOddShells`
-/

namespace CollatzSynthesis

open scoped BigOperators
open Filter CollatzLean
noncomputable section
open Classical

private theorem one_add_mul_le_rpow_nat (α : ℝ) (hα : 1 < α) (k : ℕ) :
    1 + (k : ℝ) * (α - 1) ≤ α ^ (k : ℝ) := by
  rw [Real.rpow_natCast]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hnn : 0 ≤ (k : ℝ) * (α - 1) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
    have hmul : (1 + (k : ℝ) * (α - 1)) * α ≤ α ^ k * α :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hexp : (1 + ((k + 1 : ℕ) : ℝ) * (α - 1)) ≤ (1 + (k : ℝ) * (α - 1)) * α := by
      push_cast
      nlinarith
    exact le_trans hexp hmul

/-- Stabilization of odd Syracuse first passage implies odd-only threshold tightness. -/
theorem firstPassageStabilization_implies_oddSyracuseTightness
    (hStab : SyracuseFirstPassageStabilization) : OddSyracuseTightness := by
  intro ε hε
  obtain ⟨α, c, C, X₀, hα, hc, hC, hX₀, hprop⟩ := hStab
  have hα_pos : 0 < α := by linarith
  have hr_nn : 0 ≤ α ^ (-c) := Real.rpow_nonneg hα_pos.le _
  have hr_lt : α ^ (-c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
  let M_geo : ℝ := 1 + (1 - α ^ (-c))⁻¹
  have hM_pos : 0 < M_geo := by
    have hinv_pos : 0 < (1 - α ^ (-c))⁻¹ := inv_pos.mpr (by linarith)
    linarith
  let δ : ℝ := ε / (4 * α)
  have hδ_pos : 0 < δ := by positivity
  let target : ℝ := δ / (C * M_geo)
  have htarget_pos : 0 < target := by positivity
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp (tendsto_rpow_neg_atTop hc) target htarget_pos
  let L₀ : ℝ := max (max (Real.log X₀) 4) (max L₁ (4 / (α - 1)))
  have hL₀_ge4 : 4 ≤ L₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hL₀_ge_logX : Real.log X₀ ≤ L₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hL₀_ge_L₁ : L₁ ≤ L₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hL₀_gap : 4 / (α - 1) ≤ L₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  let x₀ : ℝ := Real.exp L₀
  have hx₀_ge_X₀ : X₀ ≤ x₀ := by
    have hX₀_pos : 0 < X₀ := by linarith
    simpa [x₀, Real.exp_log hX₀_pos] using Real.exp_le_exp.mpr hL₀_ge_logX
  have hx₀_gt_one : 1 < x₀ := by
    dsimp [x₀]
    rw [Real.one_lt_exp_iff]
    linarith
  have hx₀_pos : 0 < x₀ := by linarith
  have hx₀_ge_4 : 4 ≤ x₀ := by linarith
  have hlog_x₀ : Real.log x₀ = L₀ := Real.log_exp L₀
  have hlog_pow_le : (Real.log x₀) ^ (-c) ≤ target := by
    rw [hlog_x₀]
    have hdist := hL₁ L₀ hL₀_ge_L₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hdist
    exact le_of_lt hdist
  let x_j : ℕ → ℝ := fun j => x₀ ^ (α ^ (j : ℝ))
  let B : ℕ := ⌊x₀⌋₊
  have hx_j_0 : x_j 0 = x₀ := by simp [x_j]
  have hx_j_ge_x₀ : ∀ j : ℕ, x₀ ≤ x_j j := by
    intro j
    have hpow1 : 1 ≤ α ^ (j : ℝ) := by
      rw [Real.rpow_natCast]
      exact one_le_pow₀ hα.le
    calc
      x₀ = x₀ ^ (1 : ℝ) := (Real.rpow_one x₀).symm
      _ ≤ x₀ ^ (α ^ (j : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx₀_gt_one.le hpow1
  have hx_j_ge_X₀ : ∀ j : ℕ, X₀ ≤ x_j j := fun j => le_trans hx₀_ge_X₀ (hx_j_ge_x₀ j)
  have hx_j_mono : ∀ j : ℕ, x_j j ≤ x_j (j + 1) := by
    intro j
    have hx_pos : 0 < x_j j := lt_of_lt_of_le (by linarith) (hx_j_ge_x₀ j)
    have hx_gt1 : 1 ≤ x_j j := by linarith [hx_j_ge_x₀ j]
    dsimp [x_j]
    rw [← rpow_alpha_succ_of_one_lt hx₀_pos hα j]
    calc
      x₀ ^ α ^ (j : ℝ) = (x₀ ^ α ^ (j : ℝ)) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (x₀ ^ α ^ (j : ℝ)) ^ α := Real.rpow_le_rpow_of_exponent_le hx_gt1 hα.le
  have hB_le_floor : ∀ j : ℕ, B ≤ ⌊x_j j⌋₊ := fun j => Nat.floor_mono (hx_j_ge_x₀ j)
  let P : ℕ → Option ℕ → ℝ :=
    fun j => passDist B (oddShellPMF (x_j (j + 1)) α) (oddShell (x_j (j + 1)) α)
  have hstep_tv : ∀ r : ℕ, optTvDist B (P r) (P (r + 1)) ≤ C * (Real.log x₀) ^ (-c) * (α ^ (-c)) ^ r := by
    intro r
    let B₁ := ⌊x_j r⌋₊
    have hB_le : B ≤ B₁ := hB_le_floor r
    have hP_r : P r = bindPass B B₁ (passDist B₁ (oddShellPMF (x_j (r + 1)) α) (oddShell (x_j (r + 1)) α)) := by
      funext o
      exact passDist_bind_eq hB_le _ _ o
    have hP_r1 : P (r + 1) = bindPass B B₁ (passDist B₁ (oddShellPMF (x_j (r + 2)) α) (oddShell (x_j (r + 2)) α)) := by
      funext o
      exact passDist_bind_eq hB_le _ _ o
    rw [hP_r, hP_r1]
    have hdp := optTvDist_bind_passOpt_le B B₁
      (passDist B₁ (oddShellPMF (x_j (r + 1)) α) (oddShell (x_j (r + 1)) α))
      (passDist B₁ (oddShellPMF (x_j (r + 2)) α) (oddShell (x_j (r + 2)) α))
    have hstab_r := (hprop (x_j r) (hx_j_ge_X₀ r)).2
    have hr1_eq : (x_j r) ^ α = x_j (r + 1) := rpow_alpha_succ_of_one_lt hx₀_pos hα r
    have hr2_eq : (x_j r) ^ (α ^ 2) = x_j (r + 2) := rpow_alpha_sq_of_one_lt hx₀_pos hα r
    rw [hr1_eq, hr2_eq] at hstab_r
    have hlog_r : Real.log (x_j r) = α ^ (r : ℝ) * Real.log x₀ := by
      dsimp [x_j]
      exact Real.log_rpow hx₀_pos _
    have hlog_neg : (Real.log (x_j r)) ^ (-c) = (Real.log x₀) ^ (-c) * (α ^ (-c)) ^ r := by
      rw [hlog_r, Real.mul_rpow (Real.rpow_nonneg hα_pos.le _) (by rw [hlog_x₀]; linarith)]
      have hpow_comm : (α ^ (r : ℝ)) ^ (-c) = (α ^ (-c)) ^ r := by
        rw [← Real.rpow_mul hα_pos.le, mul_comm (r : ℝ) (-c), Real.rpow_mul hα_pos.le, Real.rpow_natCast]
      rw [hpow_comm, mul_comm]
    calc
      optTvDist B
          (bindPass B B₁ (passDist B₁ (oddShellPMF (x_j (r + 1)) α) (oddShell (x_j (r + 1)) α)))
          (bindPass B B₁ (passDist B₁ (oddShellPMF (x_j (r + 2)) α) (oddShell (x_j (r + 2)) α)))
          ≤ optTvDist B₁
              (passDist B₁ (oddShellPMF (x_j (r + 1)) α) (oddShell (x_j (r + 1)) α))
              (passDist B₁ (oddShellPMF (x_j (r + 2)) α) (oddShell (x_j (r + 2)) α)) := hdp
      _ ≤ C * (Real.log (x_j r)) ^ (-c) := hstab_r
      _ = C * (Real.log x₀) ^ (-c) * (α ^ (-c)) ^ r := by rw [hlog_neg]; ring
  have hP0_none : P 0 none ≤ C * (Real.log x₀) ^ (-c) := by
    have h0 := (hprop x₀ hx₀_ge_X₀).1
    have h1 : x₀ ^ α = x_j 1 := by
      simp [x_j]
    simpa [P, B, h1] using h0
  have hPj_tv : ∀ j : ℕ, optTvDist B (P 0) (P j) ≤ ∑ r ∈ Finset.range j, optTvDist B (P r) (P (r + 1)) := by
    intro j
    induction j with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      unfold optTvDist
      simp
    | succ j ih =>
      rw [Finset.sum_range_succ]
      exact le_trans (optTvDist_triangle B (P 0) (P j) (P (j + 1))) (add_le_add ih le_rfl)
  have hPj_none : ∀ j : ℕ, P j none ≤ δ := by
    intro j
    have hdiff : P j none ≤ P 0 none + optTvDist B (P 0) (P j) := by
      have hab := abs_sub_none_le_optTvDist B (P 0) (P j)
      linarith [(abs_le.mp hab).1]
    have hsum_step :
        ∑ r ∈ Finset.range j, optTvDist B (P r) (P (r + 1)) ≤
          C * (Real.log x₀) ^ (-c) * (1 - α ^ (-c))⁻¹ := by
      calc
        ∑ r ∈ Finset.range j, optTvDist B (P r) (P (r + 1))
            ≤ ∑ r ∈ Finset.range j, C * (Real.log x₀) ^ (-c) * (α ^ (-c)) ^ r :=
              Finset.sum_le_sum fun r _ => hstep_tv r
        _ = C * (Real.log x₀) ^ (-c) * ∑ r ∈ Finset.range j, (α ^ (-c)) ^ r := by
              rw [← Finset.mul_sum]
        _ ≤ C * (Real.log x₀) ^ (-c) * (1 - α ^ (-c))⁻¹ :=
              mul_le_mul_of_nonneg_left (geom_alpha_pow_sum_bound α c hα hc j)
                (mul_nonneg hC.le (Real.rpow_nonneg (by rw [hlog_x₀]; linarith) _))
    have hCM : C * (Real.log x₀) ^ (-c) * M_geo ≤ δ := by
      have hmul := mul_le_mul_of_nonneg_left hlog_pow_le (mul_nonneg hC.le hM_pos.le)
      have heq : C * M_geo * target = δ := by
        dsimp [target]
        have hne : C * M_geo ≠ 0 := by positivity
        field_simp
      calc
        C * (Real.log x₀) ^ (-c) * M_geo = C * M_geo * (Real.log x₀) ^ (-c) := by ring
        _ ≤ C * M_geo * target := hmul
        _ = δ := heq
    have htot : P 0 none + optTvDist B (P 0) (P j) ≤ C * (Real.log x₀) ^ (-c) * M_geo := by
      have : C * (Real.log x₀) ^ (-c) * M_geo =
          C * (Real.log x₀) ^ (-c) + C * (Real.log x₀) ^ (-c) * (1 - α ^ (-c))⁻¹ := by
        dsimp [M_geo]; ring
      linarith [hP0_none, hPj_tv j, hsum_step]
    exact le_trans hdiff (le_trans htot hCM)
  have hshell_bad : ∀ j : ℕ,
      (∑ n ∈ oddShell (x_j (j + 1)) α, if ¬ ∃ t, iterSyracuse t n ≤ B then (n : ℝ)⁻¹ else 0) ≤
        δ * oddShellWeight (x_j (j + 1)) α := by
    intro j
    have hy2 : 2 ≤ x_j (j + 1) := by linarith [hx_j_ge_x₀ (j + 1)]
    have hdiff_gap : ⌈x_j (j + 1)⌉₊ + 2 ≤ ⌈x_j (j + 2)⌉₊ := by
      have hlog_j1 : 4 / (α - 1) ≤ Real.log (x_j (j + 1)) := by
        rw [show Real.log (x_j (j + 1)) = α ^ ((j + 1 : ℕ) : ℝ) * Real.log x₀ from by
          dsimp [x_j]; exact Real.log_rpow hx₀_pos _]
        have h1 : 1 ≤ α ^ ((j + 1 : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]; exact one_le_pow₀ hα.le
        rw [hlog_x₀]
        nlinarith [hL₀_gap, show 0 ≤ 4 / (α - 1) by positivity]
      have h_mul_sub : 4 ≤ (α - 1) * Real.log (x_j (j + 1)) := by
        have hpos_a : 0 < α - 1 := by linarith
        have := mul_le_mul_of_nonneg_left hlog_j1 hpos_a.le
        have hcancel : (α - 1) * (4 / (α - 1)) = 4 := by field_simp
        linarith
      have hx_diff : 4 ≤ x_j (j + 2) - x_j (j + 1) := by
        have hlog_eq : Real.log (x_j (j + 1) ^ (α - 1)) = (α - 1) * Real.log (x_j (j + 1)) :=
          Real.log_rpow (by linarith [hx_j_ge_x₀ (j + 1)]) _
        have hexp4 : (4 : ℝ) + 1 ≤ x_j (j + 1) ^ (α - 1) := by
          have hexp_ge : Real.exp 4 ≤ Real.exp ((α - 1) * Real.log (x_j (j + 1))) :=
            Real.exp_le_exp.mpr h_mul_sub
          rw [← hlog_eq, Real.exp_log (Real.rpow_pos_of_pos (by linarith [hx_j_ge_x₀ (j + 1)]) _)] at hexp_ge
          have h1e : 5 ≤ Real.exp 4 := by
            have := Real.add_one_lt_exp (by norm_num : (4 : ℝ) ≠ 0)
            linarith
          linarith
        have hprod : x_j (j + 2) = x_j (j + 1) * x_j (j + 1) ^ (α - 1) := by
          dsimp [x_j]
          rw [← rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)]
          have hpx : 0 < x₀ ^ α ^ ((j + 1 : ℕ) : ℝ) := by
            have := hx_j_ge_x₀ (j + 1)
            dsimp [x_j] at this
            linarith
          calc
            (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ α
                = (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ ((1 : ℝ) + (α - 1)) := by congr 1; ring
            _ = (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ (1 : ℝ) * (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ (α - 1) :=
                  Real.rpow_add hpx _ _
            _ = (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) * (x₀ ^ α ^ ((j + 1 : ℕ) : ℝ)) ^ (α - 1) := by
                  rw [Real.rpow_one]
        nlinarith [hx_j_ge_x₀ (j + 1)]
      have hc1 : (⌈x_j (j + 1)⌉₊ : ℝ) < x_j (j + 1) + 1 := Nat.ceil_lt_add_one (by linarith)
      have hc2 : x_j (j + 2) ≤ (⌈x_j (j + 2)⌉₊ : ℝ) := Nat.le_ceil _
      have hreal : (⌈x_j (j + 1)⌉₊ : ℝ) + 2 ≤ (⌈x_j (j + 2)⌉₊ : ℝ) := by linarith
      exact_mod_cast hreal
    have hgap' : ⌈x_j (j + 1)⌉₊ + 2 ≤ ⌈(x_j (j + 1)) ^ α⌉₊ := by
      rwa [rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)]
    have hw_pos : 0 < oddShellWeight (x_j (j + 1)) α := oddShellWeight_pos hy2 hgap'
    have hP_eq :
        P j none * oddShellWeight (x_j (j + 1)) α =
          ∑ n ∈ oddShell (x_j (j + 1)) α, if ¬ ∃ t, iterSyracuse t n ≤ B then (n : ℝ)⁻¹ else 0 := by
      dsimp [P, passDist, oddShellPMF]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      by_cases hnone : passOpt B n = none
      · have hnot : ¬ ∃ t, iterSyracuse t n ≤ B := (passOpt_eq_none_iff B n).mp hnone
        have hw_ne : oddShellWeight (x_j (j + 1)) α ≠ 0 := ne_of_gt hw_pos
        simp [hnone, hn, hnot]
        field_simp
      · have hex : ∃ t, iterSyracuse t n ≤ B := by
          by_contra hc_not
          exact hnone ((passOpt_eq_none_iff B n).mpr hc_not)
        simp [hnone, hex]
    rw [← hP_eq]
    exact mul_le_mul_of_nonneg_right (hPj_none j) hw_pos.le
  let C_pref : ℝ := (harmonic ⌈x_j 1⌉₊ : ℝ) + 2 * δ
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp tendsto_harmonic_atTop (4 * C_pref / ε))
  refine ⟨B, max (⌈x_j 1⌉₊ + 1) (max N₂ 2), fun N hN => ?_⟩
  have hN_ge_x1 : ⌈x_j 1⌉₊ + 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_N₂ : N₂ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge_2 : 2 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hx1_lt_N : x_j 1 < (N : ℝ) := by
    have h1 : x_j 1 ≤ (⌈x_j 1⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈x_j 1⌉₊ : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hN_ge_x1
    linarith
  have hex_gt : ∃ k : ℕ, (N : ℝ) < x_j (k + 1) := by
    let M_k : ℕ := Nat.ceil (((N : ℝ) / L₀) / (α - 1)) + 1
    refine ⟨M_k, ?_⟩
    have h1 : (N : ℝ) < (M_k : ℝ) * (α - 1) * L₀ := by
      have hpos1 : 0 < α - 1 := by linarith
      have hpos2 : 0 < L₀ := by linarith
      have hceil : ((N : ℝ) / L₀) / (α - 1) < (M_k : ℝ) := by
        have := Nat.le_ceil (((N : ℝ) / L₀) / (α - 1))
        dsimp [M_k]; push_cast; linarith
      calc
        (N : ℝ) = (((N : ℝ) / L₀) / (α - 1)) * (α - 1) * L₀ := by field_simp
        _ < (M_k : ℝ) * (α - 1) * L₀ := by
              nlinarith [mul_pos hpos1 hpos2]
    have h2 : (M_k : ℝ) * (α - 1) * L₀ < α ^ ((M_k + 1 : ℕ) : ℝ) * L₀ := by
      have hmk := one_add_mul_le_rpow_nat α hα (M_k + 1)
      have hposL : 0 < L₀ := by linarith
      have hlt : (M_k : ℝ) * (α - 1) < α ^ ((M_k + 1 : ℕ) : ℝ) := by
        push_cast at hmk ⊢
        linarith
      exact mul_lt_mul_of_pos_right hlt hposL
    have hlog_lt : Real.log (N : ℝ) < Real.log (x_j (M_k + 1)) := by
      have hN_le_log : Real.log (N : ℝ) ≤ (N : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < N)
        linarith
      have hlog_x : Real.log (x_j (M_k + 1)) = α ^ ((M_k + 1 : ℕ) : ℝ) * L₀ := by
        dsimp [x_j]
        rw [Real.log_rpow hx₀_pos, hlog_x₀]
      linarith
    exact (Real.log_lt_log_iff (by positivity) (by linarith [hx_j_ge_x₀ (M_k + 1)])).mp hlog_lt
  classical
  let k₀ := Nat.find hex_gt
  have hk₀_gt : (N : ℝ) < x_j (k₀ + 1) := Nat.find_spec hex_gt
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0, zero_add] at hk₀_gt
    linarith [hx1_lt_N, hk₀_gt]
  let J := k₀
  have hxJ_le_N : x_j J ≤ (N : ℝ) := by
    by_contra hgt
    have hmin := Nat.find_min hex_gt (show J - 1 < k₀ by omega)
    rw [show J - 1 + 1 = J by omega] at hmin
    exact hmin (not_le.mp hgt)
  have hN_lt_ceil : N < ⌈x_j (J + 1)⌉₊ := by
    have h1 : (N : ℝ) < (⌈x_j (J + 1)⌉₊ : ℝ) := lt_of_lt_of_le hk₀_gt (Nat.le_ceil _)
    exact_mod_cast h1
  let OddBad : ℕ → Prop := fun n => n % 2 = 1 ∧ ¬ ∃ t, iterSyracuse t n ≤ B
  have hdisj_sum :
      (logWeight OddBad N : ℝ) ≤
        (harmonic ⌈x_j 1⌉₊ : ℝ) +
          δ * (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) := by
    have hrewrite : ∀ M : ℕ,
        (logWeight OddBad M : ℝ) =
          ∑ n ∈ Finset.Ico 1 (M + 1), if OddBad n then (n : ℝ)⁻¹ else 0 := by
      intro M
      rw [logWeight_real_eq_sum]
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        have := Finset.mem_range.mp hi
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro i₁ _ i₂ _ h; omega
      · intro n hn
        have := Finset.mem_Ico.mp hn
        exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    have hN_le_pred : N + 1 ≤ ⌈x_j (J + 1)⌉₊ := hN_lt_ceil
    have hmonoN :
        (logWeight OddBad N : ℝ) ≤
          ∑ n ∈ Finset.Ico 1 ⌈x_j (J + 1)⌉₊, if OddBad n then (n : ℝ)⁻¹ else 0 := by
      rw [hrewrite N]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hN_le_pred) ?_
      intro n _ _
      by_cases h : OddBad n
      · simp only [h, ↓reduceIte]; positivity
      · simp [h]
    have hceil_mono : ∀ r : ℕ, ⌈x_j r⌉₊ ≤ ⌈x_j (r + 1)⌉₊ :=
      fun r => Nat.ceil_mono (hx_j_mono r)
    have hpref1 : 1 ≤ ⌈x_j 1⌉₊ := by
      have := Nat.le_ceil (x_j 1)
      have hx1 : (1 : ℝ) ≤ x_j 1 := by linarith [hx_j_ge_x₀ 1]
      exact_mod_cast le_trans hx1 this
    have hle_1_J1 : ⌈x_j 1⌉₊ ≤ ⌈x_j (J + 1)⌉₊ := by
      have hstep : ∀ d : ℕ, ⌈x_j 1⌉₊ ≤ ⌈x_j (1 + d)⌉₊ := by
        intro d
        induction d with
        | zero => simp
        | succ d ihd => exact le_trans ihd (hceil_mono _)
      simpa [Nat.add_comm] using hstep J
    have hblocks :
        ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (J + 1)⌉₊, (if OddBad n then (n : ℝ)⁻¹ else 0) =
          ∑ j ∈ Finset.range J,
            ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊,
              if OddBad n then (n : ℝ)⁻¹ else 0 := by
      have hgen : ∀ K : ℕ, 1 ≤ K →
          ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (K + 1)⌉₊, (if OddBad n then (n : ℝ)⁻¹ else 0) =
            ∑ j ∈ Finset.range K,
              ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊,
                if OddBad n then (n : ℝ)⁻¹ else 0 := by
        intro K hK
        induction K with
        | zero => omega
        | succ K ih =>
          rcases Nat.eq_or_lt_of_le hK with h1 | hgt
          · have hk0 : K = 0 := by omega
            subst hk0; simp
          · rw [Finset.sum_range_succ, ← ih (by omega)]
            have hle1 : ⌈x_j 1⌉₊ ≤ ⌈x_j (K + 1)⌉₊ := by
              clear ih hK hgt
              induction K with
              | zero => exact le_rfl
              | succ K ihk => exact le_trans ihk (hceil_mono (K + 1))
            exact (Finset.sum_Ico_consecutive _ hle1 (hceil_mono (K + 1))).symm
      exact hgen J hk₀_pos
    have hsplit_ico :
        ∑ n ∈ Finset.Ico 1 ⌈x_j (J + 1)⌉₊, (if OddBad n then (n : ℝ)⁻¹ else 0) =
          (∑ n ∈ Finset.Ico 1 ⌈x_j 1⌉₊, if OddBad n then (n : ℝ)⁻¹ else 0) +
            ∑ j ∈ Finset.range J,
              ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊,
                if OddBad n then (n : ℝ)⁻¹ else 0 := by
      rw [← hblocks, Finset.sum_Ico_consecutive _ hpref1 hle_1_J1]
    have hpref_harm :
        (∑ n ∈ Finset.Ico 1 ⌈x_j 1⌉₊, if OddBad n then (n : ℝ)⁻¹ else 0) ≤
          (harmonic ⌈x_j 1⌉₊ : ℝ) := by
      rw [← logWeight_true ⌈x_j 1⌉₊, logWeight_real_eq_sum]
      calc
        ∑ n ∈ Finset.Ico 1 ⌈x_j 1⌉₊, (if OddBad n then (n : ℝ)⁻¹ else 0)
            ≤ ∑ n ∈ Finset.Ico 1 ⌈x_j 1⌉₊, (n : ℝ)⁻¹ := by
              refine Finset.sum_le_sum fun n _ => ?_
              by_cases h : OddBad n
              · simp [h]
              · simp only [h, ↓reduceIte]; positivity
        _ ≤ ∑ n ∈ Finset.Ico 1 (⌈x_j 1⌉₊ + 1), if True then (n : ℝ)⁻¹ else 0 := by
              simp only [↓reduceIte]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
                (fun _ _ _ => by positivity)
        _ = ∑ i ∈ Finset.range ⌈x_j 1⌉₊, if True then ((i + 1 : ℕ) : ℝ)⁻¹ else 0 := by
              refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
              · intro n hn
                have := Finset.mem_Ico.mp hn
                exact Finset.mem_range.mpr (by omega)
              · intro n₁ hn₁ n₂ hn₂ h
                have h1 := (Finset.mem_Ico.mp hn₁).1
                have h2 := (Finset.mem_Ico.mp hn₂).1
                omega
              · intro i hi
                have hi' := Finset.mem_range.mp hi
                exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro n hn
                have h1 := (Finset.mem_Ico.mp hn).1
                simp only [↓reduceIte]
                rw [show n - 1 + 1 = n by omega]
    have hshell_rewrite : ∀ j : ℕ,
        (∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊,
          if OddBad n then (n : ℝ)⁻¹ else 0) =
          ∑ n ∈ oddShell (x_j (j + 1)) α,
            if ¬ ∃ t, iterSyracuse t n ≤ B then (n : ℝ)⁻¹ else 0 := by
      intro j
      have hr2 : (x_j (j + 1)) ^ α = x_j (j + 2) := rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)
      dsimp [oddShell, OddBad]
      rw [hr2, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases ho : n % 2 = 1 <;> by_cases hb : ¬ ∃ t, iterSyracuse t n ≤ B <;> simp [ho, hb]
    have hw_sum :
        (∑ j ∈ Finset.range J, oddShellWeight (x_j (j + 1)) α) ≤
          (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) := by
      have hshell_le : ∀ j : ℕ,
          oddShellWeight (x_j (j + 1)) α ≤
            ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, (n : ℝ)⁻¹ := by
        intro j
        have hr2 : (x_j (j + 1)) ^ α = x_j (j + 2) := rpow_alpha_succ_of_one_lt hx₀_pos hα (j + 1)
        dsimp [oddShellWeight, oddShell]
        rw [hr2]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
      have hblock_all :
          (∑ j ∈ Finset.range J,
            ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, (n : ℝ)⁻¹) =
            ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (J + 1)⌉₊, (n : ℝ)⁻¹ := by
        have hgen : ∀ K : ℕ, 1 ≤ K →
            (∑ j ∈ Finset.range K,
              ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, (n : ℝ)⁻¹) =
              ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (K + 1)⌉₊, (n : ℝ)⁻¹ := by
          intro K hK
          induction K with
          | zero => omega
          | succ K ih =>
            rcases Nat.eq_or_lt_of_le hK with h1 | hgt
            · have hk0 : K = 0 := by omega
              subst hk0; simp
            · rw [Finset.sum_range_succ, ih (by omega)]
              have hle1 : ⌈x_j 1⌉₊ ≤ ⌈x_j (K + 1)⌉₊ := by
                clear ih hK hgt
                induction K with
                | zero => exact le_rfl
                | succ K ihk => exact le_trans ihk (hceil_mono (K + 1))
              exact Finset.sum_Ico_consecutive _ hle1 (hceil_mono (K + 1))
        exact hgen J hk₀_pos
      calc
        ∑ j ∈ Finset.range J, oddShellWeight (x_j (j + 1)) α
            ≤ ∑ j ∈ Finset.range J,
                ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊, (n : ℝ)⁻¹ :=
              Finset.sum_le_sum fun j _ => hshell_le j
        _ = ∑ n ∈ Finset.Ico ⌈x_j 1⌉₊ ⌈x_j (J + 1)⌉₊, (n : ℝ)⁻¹ := hblock_all
        _ ≤ ∑ n ∈ Finset.Ico 1 (⌈x_j (J + 1)⌉₊ + 1), (n : ℝ)⁻¹ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Ico_subset_Ico hpref1 (by omega)) (fun _ _ _ => by positivity)
        _ = (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) := by
              rw [← logWeight_true ⌈x_j (J + 1)⌉₊, logWeight_real_eq_sum]
              refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
              · intro n hn
                have := Finset.mem_Ico.mp hn
                exact Finset.mem_range.mpr (by omega)
              · intro n₁ hn₁ n₂ hn₂ h
                have h1 := (Finset.mem_Ico.mp hn₁).1
                have h2 := (Finset.mem_Ico.mp hn₂).1
                omega
              · intro i hi
                have := Finset.mem_range.mp hi
                exact ⟨i + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro n hn
                have h1 := (Finset.mem_Ico.mp hn).1
                simp [show n - 1 + 1 = n by omega]
    have hsum_shells_bd :
        (∑ j ∈ Finset.range J,
          ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊,
            if OddBad n then (n : ℝ)⁻¹ else 0) ≤
          δ * (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) := by
      calc
        (∑ j ∈ Finset.range J,
          ∑ n ∈ Finset.Ico ⌈x_j (j + 1)⌉₊ ⌈x_j (j + 2)⌉₊,
            if OddBad n then (n : ℝ)⁻¹ else 0)
            = ∑ j ∈ Finset.range J,
                ∑ n ∈ oddShell (x_j (j + 1)) α,
                  if ¬ ∃ t, iterSyracuse t n ≤ B then (n : ℝ)⁻¹ else 0 :=
              Finset.sum_congr rfl fun j _ => hshell_rewrite j
        _ ≤ ∑ j ∈ Finset.range J, δ * oddShellWeight (x_j (j + 1)) α :=
              Finset.sum_le_sum fun j _ => hshell_bad j
        _ = δ * ∑ j ∈ Finset.range J, oddShellWeight (x_j (j + 1)) α := by
              rw [← Finset.mul_sum]
        _ ≤ δ * (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) :=
              mul_le_mul_of_nonneg_left hw_sum hδ_pos.le
    linarith [hmonoN, hsplit_ico, hpref_harm, hsum_shells_bd]
  have hharm_ceil_le : (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) ≤ 2 + α * (harmonic N : ℝ) := by
    have hxJ1_ge2 : 2 ≤ x_j (J + 1) := by linarith [hx_j_ge_x₀ (J + 1)]
    have hc_pos : (0 : ℝ) < (⌈x_j (J + 1)⌉₊ : ℝ) := by
      have := Nat.le_ceil (x_j (J + 1))
      linarith
    have hc_lt : (⌈x_j (J + 1)⌉₊ : ℝ) ≤ 2 * x_j (J + 1) := by
      have := Nat.ceil_lt_add_one (by linarith : 0 ≤ x_j (J + 1))
      linarith
    have hlog_c : Real.log (⌈x_j (J + 1)⌉₊ : ℝ) ≤ Real.log 2 + Real.log (x_j (J + 1)) := by
      calc
        Real.log (⌈x_j (J + 1)⌉₊ : ℝ) ≤ Real.log (2 * x_j (J + 1)) :=
          Real.log_le_log hc_pos hc_lt
        _ = Real.log 2 + Real.log (x_j (J + 1)) :=
          Real.log_mul (by norm_num) (by linarith)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlog_x : Real.log (x_j (J + 1)) = α * Real.log (x_j J) := by
      dsimp [x_j]
      rw [← rpow_alpha_succ_of_one_lt hx₀_pos hα J]
      exact Real.log_rpow (by linarith [hx_j_ge_x₀ J]) α
    have hlog_J_le_N : Real.log (x_j J) ≤ Real.log (N : ℝ) :=
      Real.log_le_log (by linarith [hx_j_ge_x₀ J]) hxJ_le_N
    have hlogN_le_harm : Real.log (N : ℝ) ≤ (harmonic N : ℝ) := by
      simpa [Nat.floor_natCast] using log_le_harmonic_floor (N : ℝ) (Nat.cast_nonneg N)
    have h1 := harmonic_le_one_add_log ⌈x_j (J + 1)⌉₊
    linarith [mul_le_mul_of_nonneg_left (le_trans hlog_J_le_N hlogN_le_harm) hα_pos.le]
  have hδ_mul : δ * (harmonic ⌈x_j (J + 1)⌉₊ : ℝ) ≤ 2 * δ + (ε / 4) * (harmonic N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hharm_ceil_le hδ_pos.le
    have heq_eps : δ * (α * (harmonic N : ℝ)) = (ε / 4) * (harmonic N : ℝ) := by
      dsimp [δ]
      have hα_ne : α ≠ 0 := ne_of_gt hα_pos
      field_simp
    linarith
  have hCpref_le : C_pref ≤ (ε / 4) * (harmonic N : ℝ) := by
    have hhm := hN₂ N hN_ge_N₂
    have hmul := mul_le_mul_of_nonneg_left hhm (by linarith : 0 ≤ ε / 4)
    have hcancel : (ε / 4) * (4 * C_pref / ε) = C_pref := by
      have hε_ne : ε ≠ 0 := ne_of_gt hε
      field_simp
    linarith
  dsimp [C_pref] at hCpref_le
  have hharm_nn : (0 : ℝ) ≤ (harmonic N : ℝ) := by
    exact_mod_cast (harmonic_pos_of_pos (by omega : 1 ≤ N)).le
  exact le_trans hdisj_sum (by linarith [hδ_mul, hCpref_le, mul_nonneg hε.le hharm_nn])

theorem firstPassageStabilization_implies_taoAlmostBoundedOrbits
    (hStab : SyracuseFirstPassageStabilization) : TaoAlmostBoundedOrbits :=
  taoTightness_implies_taoAlmostBoundedOrbits
    (oddSyracuseTightness_implies_taoTightness
      (firstPassageStabilization_implies_oddSyracuseTightness hStab))

end
end CollatzSynthesis

/- APAF Bioinformatics | LogAveragingOddShells.lean | Approved | 2026-12-07 -/
