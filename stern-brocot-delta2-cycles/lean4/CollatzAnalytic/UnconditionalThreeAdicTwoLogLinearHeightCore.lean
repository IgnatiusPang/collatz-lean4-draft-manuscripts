/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ThreeAdicLaurentMatrixCore

/-!
# Unconditional Linear-in-Height `3`-Adic Two-Logarithm Theorem (`Campaign 50`, Track 50A)

Balances the `3`-adic valuation lower bound from `ThreeAdicLaurentMatrixCore` against the
Archimedean determinant upper bound over `[0, L₁] × [0, L₂]` with
`(C₂, C₁, C_K, C_R, R_min) = (48, 2400, 9600, 200, 20000000)` and combines all cases
(`3 | u ∨ 3 | v`, pure-`2`-power locus, `M ≤ L₁`, `L₁ < M`, and `g = gcd |q| |ξ_z|`) to prove:

`unconditional_three_adic_two_log_linear_height_bound`:
`∃ C₃ : ℕ, 1 ≤ C₃ ∧ ∀ (q ξ_z : ℤ) (M : ℕ), q ≠ 0 → ξ_z ≠ 0 → 2 ≤ M → ξ_z.natAbs < 2 ^ M →`
`  padicValNat 3 (2^M * q + ξ_z).natAbs ≤ C₃ * (Nat.log 3 (max q.natAbs ξ_z.natAbs) + 1) * (Nat.log 2 M + 2)^2`.
-/

namespace CollatzAnalytic.UnconditionalThreeAdicTwoLogLinearHeightCore

open scoped BigOperators Classical
open CollatzAnalytic.PadicTwoLogUnconditional
open CollatzAnalytic.ThreeAdicLTEAndAsymmetricZeroGridBase
open CollatzAnalytic.ThreeAdicLaurentMatrixCore

/-! ## 1. Archimedean Determinant Upper Bound & Asymmetric Grid Contraction -/

private lemma laurentIntMatrix3_archimedean_bound
    (M u v L₁ L₂ K R h : ℕ) (hu : u ≤ 3 ^ h) (hv : v ≤ 3 ^ h) (_hL1 : 1 ≤ L₁) (_hL2 : 1 ≤ L₂) (_hM : 1 ≤ M)
    (rows : Fin (K * R) → ℕ × ℕ) (hrows : ∀ idx, (rows idx).1 ≤ L₁ ∧ (rows idx).2 ≤ L₂) :
    (laurentIntMatrix3 M u v L₂ K R rows).det.natAbs ≤
      (K * R) ^ (K * R) * ((L₁ + L₂ * M) ^ K * 4 ^ (L₁ * R) * 3 ^ (2 * h * L₂ * R)) ^ (K * R) := by
  have hdet := natAbs_det_le_factorial_mul_pow (laurentIntMatrix3 M u v L₂ K R rows)
    ((L₁ + L₂ * M) ^ K * 4 ^ (L₁ * R) * 3 ^ (2 * h * L₂ * R)) fun idx col => by
    rcases Nat.eq_zero_or_pos R with rfl | hR
    · exact Fin.elim0 col
    · set i := (rows idx).1; set j := (rows idx).2; set k := col.val / R; set r := col.val % R
      have hi : i ≤ L₁ := (hrows idx).1
      have hj : j ≤ L₂ := (hrows idx).2
      have hk : k ≤ K := (Nat.div_lt_of_lt_mul (lt_of_lt_of_eq col.isLt (Nat.mul_comm K R))).le
      have hr : r ≤ R := (Nat.mod_lt col.val hR).le
      have hr_m1 : r ≤ R - 1 := by have := Nat.mod_lt col.val hR; omega
      have h1 : (i + j * M).choose k ≤ (L₁ + L₂ * M) ^ K := by
        have hch := nat_choose_le_pow (i + j * M) k
        have hbase : i + j * M ≤ L₁ + L₂ * M := Nat.add_le_add hi (Nat.mul_le_mul_right M hj)
        have hLM_pos : 1 ≤ L₁ + L₂ * M := by omega
        exact hch.trans ((Nat.pow_le_pow_left hbase k).trans (Nat.pow_le_pow_right hLM_pos hk))
      have h2 : 4 ^ (i * r) ≤ 4 ^ (L₁ * R) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hi hr)
      have h3 : (v ^ 2) ^ (j * r) * (u ^ 2) ^ (L₂ * (R - 1) - j * r) ≤ 3 ^ (2 * h * L₂ * R) := by
        have hv2 : v ^ 2 ≤ 3 ^ (2 * h) := by
          rw [mul_comm 2 h, pow_mul]; exact Nat.pow_le_pow_left hv 2
        have hu2 : u ^ 2 ≤ 3 ^ (2 * h) := by
          rw [mul_comm 2 h, pow_mul]; exact Nat.pow_le_pow_left hu 2
        have hjr_le : j * r ≤ L₂ * (R - 1) := Nat.mul_le_mul hj hr_m1
        calc (v ^ 2) ^ (j * r) * (u ^ 2) ^ (L₂ * (R - 1) - j * r)
            ≤ (3 ^ (2 * h)) ^ (j * r) * (3 ^ (2 * h)) ^ (L₂ * (R - 1) - j * r) :=
              Nat.mul_le_mul (Nat.pow_le_pow_left hv2 _) (Nat.pow_le_pow_left hu2 _)
          _ = 3 ^ (2 * h * (L₂ * (R - 1))) := by
              rw [← pow_add, Nat.add_sub_cancel' hjr_le, ← pow_mul]
          _ ≤ 3 ^ (2 * h * L₂ * R) := by
              refine Nat.pow_le_pow_right (by decide) ?_
              have hsub : L₂ * (R - 1) ≤ L₂ * R := Nat.mul_le_mul_left _ (Nat.sub_le R 1)
              have := Nat.mul_le_mul_left (2 * h) hsub
              simpa [Nat.mul_assoc] using this
      dsimp only [laurentIntMatrix3, Matrix.of_apply]
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast,
        Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast,
        show (4 : ℤ).natAbs = 4 by rfl]
      rw [Nat.mul_assoc ((i + j * M).choose k * 4 ^ (i * r))]
      exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  exact hdet.trans (Nat.mul_le_mul_right _ (fact_le_pow_self (K * R)))

private lemma grid_rect_ineq_of_params {h R L₁ L₂ K : ℕ} (hh : 1 ≤ h) (hR : 20000000 ≤ R)
    (hL1_eq : L₁ = 2400 * h * R) (hL2_eq : L₂ = 48 * R) (hK_eq : K = 9600 * h * R) :
    zeroBoundRect L₁ L₂ (K - 1) (R - 1) < (L₁ + 1) * (L₂ + 1) := by
  dsimp only [zeroBoundRect]
  set s := Nat.sqrt (8 * (L₁ + 1) * (L₂ + 1) * (K - 1) * (R - 1))
  have hs_lt : 100 * s < 85 * (L₁ * L₂) := by
    have hL1_bd : 100 * (L₁ + 1) ≤ 101 * L₁ := by rw [hL1_eq]; nlinarith
    have hL2_bd : 100 * (L₂ + 1) ≤ 101 * L₂ := by rw [hL2_eq]; nlinarith
    have hKR_bd : 12 * ((K - 1) * (R - 1)) ≤ L₁ * L₂ := by
      have hprod : (K - 1) * (R - 1) ≤ K * R := Nat.mul_le_mul (Nat.sub_le K 1) (Nat.sub_le R 1)
      have h12 : 12 * (K * R) = L₁ * L₂ := by rw [hK_eq, hL1_eq, hL2_eq]; ring
      omega
    have hs_sq : s * s ≤ 8 * (L₁ + 1) * (L₂ + 1) * (K - 1) * (R - 1) := by
      simpa [sq] using Nat.sqrt_le' (8 * (L₁ + 1) * (L₂ + 1) * (K - 1) * (R - 1))
    have hsq_le : 12 * (100 * s) ^ 2 ≤ 8 * 101 * 101 * (L₁ * L₂) ^ 2 := calc
      12 * (100 * s) ^ 2 = 12 * 10000 * (s * s) := by ring
      _ ≤ 12 * 10000 * (8 * (L₁ + 1) * (L₂ + 1) * (K - 1) * (R - 1)) := Nat.mul_le_mul_left _ hs_sq
      _ = 8 * (100 * (L₁ + 1)) * (100 * (L₂ + 1)) * (12 * ((K - 1) * (R - 1))) := by ring
      _ ≤ 8 * (101 * L₁) * (101 * L₂) * (L₁ * L₂) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hL1_bd) hL2_bd) hKR_bd
      _ = 8 * 101 * 101 * (L₁ * L₂) ^ 2 := by ring
    have hL12_pos : 0 < L₁ * L₂ := by rw [hL1_eq, hL2_eq]; positivity
    have hsq_lt : (100 * s) ^ 2 < (85 * (L₁ * L₂)) ^ 2 := by nlinarith [sq_pos_of_pos hL12_pos]
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hsq_lt
  have hlin_lt : 100 * ((K - 1) + (R - 1)) ≤ 15 * (L₁ * L₂) := by
    have hk_le : K - 1 ≤ 9600 * h * R := by rw [hK_eq]; exact Nat.sub_le _ 1
    have hr_le : R - 1 ≤ h * R := (Nat.sub_le R 1).trans (Nat.le_mul_of_pos_left R hh)
    have hsum : (K - 1) + (R - 1) ≤ 9601 * h * R :=
      (Nat.add_le_add hk_le hr_le).trans_eq (by ring)
    have hprod : 100 * (9601 * h * R) ≤ 15 * (L₁ * L₂) := by
      rw [hL1_eq, hL2_eq]
      have hR_le : 9601 ≤ 17280 * R := by omega
      calc 100 * (9601 * h * R) = (100 * 9601) * (h * R) := by ring
        _ ≤ (100 * (17280 * R)) * (h * R) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 hR_le)
        _ = 15 * (2400 * h * R * (48 * R)) := by ring
    exact le_trans (Nat.mul_le_mul_left 100 hsum) hprod
  have hll : L₁ * L₂ ≤ (L₁ + 1) * (L₂ + 1) := by
    nlinarith only []
  omega

private lemma three_adic_det_contradiction
    {M u v h R L₁ L₂ K : ℕ} (hM : 2 ≤ M) (hh : 1 ≤ h)
    (hR : 20000000 ≤ R) (hR_log : 200 * (Real.log (M : ℝ) + 1) ≤ (R : ℝ))
    (hL1_eq : L₁ = 2400 * h * R) (hL2_eq : L₂ = 48 * R) (hK_eq : K = 9600 * h * R)
    (hL1_lt_M : L₁ < M)
    (hu3 : u ≤ 3 ^ h) (hv3 : v ≤ 3 ^ h)
    {rows : Fin (K * R) → ℕ × ℕ}
    (hrows : ∀ idx, (rows idx).1 ≤ L₁ ∧ (rows idx).2 ≤ L₂)
    (hlow_val : K * (R - 1) * (K * (R - 1) + 1) / 2 ≤
      padicValNat 3 (laurentIntMatrix3 M u v L₂ K R rows).det.natAbs)
    (hdet_ne : (laurentIntMatrix3 M u v L₂ K R rows).det ≠ 0) : False := by
  set D_abs := (laurentIntMatrix3 M u v L₂ K R rows).det.natAbs
  have hD_pos : 0 < D_abs := Int.natAbs_pos.mpr hdet_ne
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3pow_le : 3 ^ (K * (R - 1) * (K * (R - 1) + 1) / 2) ≤ D_abs := by
    have hdvd : 3 ^ padicValNat 3 D_abs ∣ D_abs := by
      rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hD_pos.ne').mpr le_rfl
    exact (Nat.pow_le_pow_right (by decide) hlow_val).trans (Nat.le_of_dvd hD_pos hdvd)
  have hup := laurentIntMatrix3_archimedean_bound M u v L₁ L₂ K R h hu3 hv3
    (by rw [hL1_eq]; nlinarith) (by rw [hL2_eq]; omega) (by omega) rows hrows
  have hcomb_real : (3 : ℝ) ^ (K * (R - 1) * (K * (R - 1) + 1) / 2) ≤
      ((K * R : ℕ) : ℝ) ^ (K * R) *
        ((((L₁ + L₂ * M : ℕ) : ℝ) ^ K * (4 : ℝ) ^ (L₁ * R) * (3 : ℝ) ^ (2 * h * L₂ * R)) ^ (K * R)) := by
    exact_mod_cast h3pow_le.trans hup
  have hlog3_gt : (1 : ℝ) < Real.log 3 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have hlog4_lt : Real.log 4 < (4 / 3 : ℝ) * Real.log 3 := by
    have hlog := Real.log_lt_log (by positivity) (show (4 : ℝ) ^ 3 < (3 : ℝ) ^ 4 by norm_num)
    rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog; linarith
  have hlog_ineq := Real.log_le_log (by positivity) hcomb_real
  have hlog_lhs : Real.log ((3 : ℝ) ^ (K * (R - 1) * (K * (R - 1) + 1) / 2)) =
      ((K * (R - 1) * (K * (R - 1) + 1) / 2 : ℕ) : ℝ) * Real.log 3 := Real.log_pow _ _
  have hKR_pos : (0 : ℝ) < (K * R : ℕ) := by rw [hK_eq]; positivity
  have hLM_pos : (0 : ℝ) < (L₁ + L₂ * M : ℕ) := by rw [hL1_eq, hL2_eq]; positivity
  have hlog_rhs : Real.log (((K * R : ℕ) : ℝ) ^ (K * R) *
        ((((L₁ + L₂ * M : ℕ) : ℝ) ^ K * (4 : ℝ) ^ (L₁ * R) * (3 : ℝ) ^ (2 * h * L₂ * R)) ^ (K * R))) =
      (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
        (K * R : ℝ) * ((K : ℝ) * Real.log ((L₁ + L₂ * M : ℕ) : ℝ) +
          (L₁ * R : ℝ) * Real.log 4 + (2 * h * L₂ * R : ℝ) * Real.log 3) := by
    have h1 : (0 : ℝ) < ((K * R : ℕ) : ℝ) ^ (K * R) := by positivity
    have h2 : (0 : ℝ) < (((L₁ + L₂ * M : ℕ) : ℝ) ^ K * (4 : ℝ) ^ (L₁ * R) * (3 : ℝ) ^ (2 * h * L₂ * R)) ^ (K * R) := by positivity
    rw [Real.log_mul h1.ne' h2.ne', Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog_lhs, hlog_rhs] at hlog_ineq
  have hhR : (1 : ℝ) ≤ (h : ℝ) ∧ (20000000 : ℝ) ≤ (R : ℝ) := ⟨by exact_mod_cast hh, by exact_mod_cast hR⟩
  have hh_lt_M : (h : ℝ) < (M : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (by rw [hL1_eq]; nlinarith : h ≤ L₁) hL1_lt_M
  have hlogM_le : Real.log (M : ℝ) ≤ (R : ℝ) / 200 := by linarith only [hR_log]
  have hlogh_lt : Real.log (h : ℝ) ≤ (R : ℝ) / 200 :=
    (Real.log_le_log (by linarith only [hhR.1]) hh_lt_M.le).trans hlogM_le
  have hlogR_le : Real.log (R : ℝ) ≤ (R : ℝ) / 1000 + 1000 := by
    have hr1 : Real.log ((R : ℝ) / 1000) ≤ (R : ℝ) / 1000 - 1 := Real.log_le_sub_one_of_pos (by linarith only [hhR.2])
    have hr1000 : Real.log (1000 : ℝ) ≤ 1000 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hsplit : Real.log (R : ℝ) = Real.log 1000 + Real.log ((R : ℝ) / 1000) := by
      rw [← Real.log_mul (by norm_num) (by linarith only [hhR.2])]; ring_nf
    linarith only [hsplit, hr1, hr1000]
  have hlogKR_le : Real.log ((K * R : ℕ) : ℝ) ≤ (R : ℝ) / 50 := by
    have hkr_eq : ((K * R : ℕ) : ℝ) = 9600 * (h : ℝ) * ((R : ℝ) * (R : ℝ)) := by
      rw [hK_eq]; push_cast; ring
    have h9600 : Real.log (9600 : ℝ) ≤ 9600 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    rw [hkr_eq, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by linarith only [hhR.1]),
      Real.log_mul (by linarith only [hhR.2]) (by linarith only [hhR.2])]
    linarith only [h9600, hlogh_lt, hlogR_le, hhR.2]
  have hlogLM_le : Real.log ((L₁ + L₂ * M : ℕ) : ℝ) ≤ (R : ℝ) / 100 := by
    have hLM_ub : ((L₁ + L₂ * M : ℕ) : ℝ) ≤ 49 * (R : ℝ) * (M : ℝ) := by
      have h1 : L₁ + L₂ * M ≤ M + 48 * R * M := by rw [hL2_eq]; omega
      have h2 : M + 48 * R * M ≤ 49 * R * M := by
        have hM_le_RM : M ≤ 1 * R * M := by nlinarith only [hR]
        nlinarith only [hM_le_RM]
      exact_mod_cast h1.trans h2
    have h49k : Real.log (49000 : ℝ) ≤ 49000 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hr1 : Real.log ((R : ℝ) / 1000) ≤ (R : ℝ) / 1000 - 1 := Real.log_le_sub_one_of_pos (by linarith only [hhR.2])
    have hsplit : Real.log (49 * (R : ℝ) * (M : ℝ)) =
        Real.log 49000 + Real.log ((R : ℝ) / 1000) + Real.log (M : ℝ) := by
      have h49r_ne : (49000 : ℝ) * ((R : ℝ) / 1000) ≠ 0 := by linarith only [hhR.2]
      have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      rw [← Real.log_mul (by norm_num) (by linarith only [hhR.2]),
        ← Real.log_mul h49r_ne hM_posR.ne']
      congr 1; ring
    have hmono := Real.log_le_log hLM_pos hLM_ub
    linarith only [hmono, hsplit, h49k, hr1, hlogM_le, hhR.2]
  set X : ℝ := 9600 ^ 2 * (h : ℝ) ^ 2 * (R : ℝ) ^ 4 * Real.log 3
  have hX_pos : 0 < X := by positivity
  have hK_eqR : (K : ℝ) = 9600 * (h : ℝ) * (R : ℝ) := by rw [hK_eq]; push_cast; ring
  have hKR_eqR : (K * R : ℝ) = 9600 * (h : ℝ) * (R : ℝ) ^ 2 := by rw [hK_eqR]; ring
  have hL1_eqR : (L₁ : ℝ) = 2400 * (h : ℝ) * (R : ℝ) := by rw [hL1_eq]; push_cast; ring
  have hL2_eqR : (L₂ : ℝ) = 48 * (R : ℝ) := by rw [hL2_eq]; push_cast; ring
  have ht1 : (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) ≤ (1 / 1000 : ℝ) * X := by
    calc (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ)
        ≤ (9600 * (h : ℝ) * (R : ℝ) ^ 2) * ((R : ℝ) / 50) := by
          rw [hKR_eqR]; exact mul_le_mul_of_nonneg_left hlogKR_le (by positivity)
      _ = (192 : ℝ) * (h : ℝ) * (R : ℝ) ^ 3 := by ring
      _ ≤ (1 / 1000 : ℝ) * (9600 ^ 2 * (h : ℝ) ^ 2 * (R : ℝ) ^ 4 * 1) := by
          have h192 : (192 : ℝ) ≤ (1 / 1000 : ℝ) * 9600 ^ 2 * 1 * 20000000 := by norm_num
          calc (192 : ℝ) * (h : ℝ) * (R : ℝ) ^ 3
              ≤ ((1 / 1000 : ℝ) * 9600 ^ 2 * 1 * 20000000) * (h : ℝ) * (R : ℝ) ^ 3 := by gcongr
            _ ≤ ((1 / 1000 : ℝ) * 9600 ^ 2 * (h : ℝ) * (R : ℝ)) * (h : ℝ) * (R : ℝ) ^ 3 := by
                gcongr; exact hhR.1; exact hhR.2
            _ = (1 / 1000 : ℝ) * (9600 ^ 2 * (h : ℝ) ^ 2 * (R : ℝ) ^ 4 * 1) := by ring
      _ ≤ (1 / 1000 : ℝ) * X := by dsimp [X]; gcongr
  have ht2 : (K * R : ℝ) * ((K : ℝ) * Real.log ((L₁ + L₂ * M : ℕ) : ℝ)) ≤ (1 / 100 : ℝ) * X := by
    have hK2R : (K * R : ℝ) * (K : ℝ) = 9600 ^ 2 * (h : ℝ) ^ 2 * (R : ℝ) ^ 3 := by
      rw [hKR_eqR, hK_eqR]; ring
    calc (K * R : ℝ) * ((K : ℝ) * Real.log ((L₁ + L₂ * M : ℕ) : ℝ))
        = ((K * R : ℝ) * (K : ℝ)) * Real.log ((L₁ + L₂ * M : ℕ) : ℝ) := by ring
      _ ≤ (9600 ^ 2 * (h : ℝ) ^ 2 * (R : ℝ) ^ 3) * ((R : ℝ) / 100) := by
          rw [hK2R]; exact mul_le_mul_of_nonneg_left hlogLM_le (by positivity)
      _ = (1 / 100 : ℝ) * (9600 ^ 2 * (h : ℝ) ^ 2 * (R : ℝ) ^ 4 * 1) := by ring
      _ ≤ (1 / 100 : ℝ) * X := by dsimp [X]; gcongr
  have ht3 : (K * R : ℝ) * ((L₁ * R : ℝ) * Real.log 4 + (2 * h * L₂ * R : ℝ) * Real.log 3) ≤
      (3296 / 9600 : ℝ) * X := by
    have h4lt : (L₁ * R : ℝ) * Real.log 4 ≤ (L₁ * R : ℝ) * ((4 / 3 : ℝ) * Real.log 3) :=
      mul_le_mul_of_nonneg_left hlog4_lt.le (by positivity)
    have hin : (L₁ * R : ℝ) * Real.log 4 + (2 * (h : ℝ) * L₂ * R : ℝ) * Real.log 3 ≤
        (2400 * (h : ℝ) * (R : ℝ) ^ 2) * ((4 / 3 : ℝ) * Real.log 3) +
          (2 * (h : ℝ) * (48 * (R : ℝ)) * (R : ℝ)) * Real.log 3 := by
      have h1 : (L₁ * R : ℝ) * ((4 / 3 : ℝ) * Real.log 3) =
          (2400 * (h : ℝ) * (R : ℝ) ^ 2) * ((4 / 3 : ℝ) * Real.log 3) := by rw [hL1_eqR]; ring
      have h2 : (2 * (h : ℝ) * L₂ * R : ℝ) * Real.log 3 =
          (2 * (h : ℝ) * (48 * (R : ℝ)) * (R : ℝ)) * Real.log 3 := by rw [hL2_eqR]
      linarith only [h4lt, h1, h2]
    calc (K * R : ℝ) * ((L₁ * R : ℝ) * Real.log 4 + (2 * h * L₂ * R : ℝ) * Real.log 3)
        ≤ (9600 * (h : ℝ) * (R : ℝ) ^ 2) *
            ((2400 * (h : ℝ) * (R : ℝ) ^ 2) * ((4 / 3 : ℝ) * Real.log 3) +
              (2 * (h : ℝ) * (48 * (R : ℝ)) * (R : ℝ)) * Real.log 3) := by
          rw [← hKR_eqR]; exact mul_le_mul_of_nonneg_left hin (by positivity)
      _ = (3296 / 9600 : ℝ) * X := by dsimp [X]; ring
  have hlhs_exp : (49 / 128 : ℝ) * 9600 ^ 2 * (h : ℝ) ^ 2 * (R : ℝ) ^ 4 ≤
      ((K * (R - 1) * (K * (R - 1) + 1) / 2 : ℕ) : ℝ) := by
    have hdiv2 : 2 ∣ K * (R - 1) * (K * (R - 1) + 1) := by
      rcases Nat.even_or_odd (K * (R - 1)) with ⟨q, hq⟩ | ⟨q, hq⟩
      · rw [hq]; exact ⟨q * (q + q + 1), by ring⟩
      · rw [hq]; exact ⟨(2 * q + 1) * (q + 1), by ring⟩
    obtain ⟨q, hq⟩ := hdiv2
    have hq_real : ((K * (R - 1) * (K * (R - 1) + 1) / 2 : ℕ) : ℝ) =
        ((K : ℝ) * ((R : ℝ) - 1) * ((K : ℝ) * ((R : ℝ) - 1) + 1)) / 2 := by
      rw [hq, Nat.mul_div_cancel_left _ (by decide)]
      have hqR : (2 : ℝ) * (q : ℝ) = ((K * (R - 1) * (K * (R - 1) + 1) : ℕ) : ℝ) := by exact_mod_cast hq.symm
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ R), Nat.cast_one] at hqR
      linarith only [hqR]
    rw [hq_real]
    have hR78 : (7 / 8 : ℝ) * (R : ℝ) ≤ (R : ℝ) - 1 := by linarith only [hhR.2]
    have hmul_ge : (7 / 8 : ℝ) * (K : ℝ) * (R : ℝ) ≤ (K : ℝ) * ((R : ℝ) - 1) := by
      calc (7 / 8 : ℝ) * (K : ℝ) * (R : ℝ)
          = (K : ℝ) * ((7 / 8 : ℝ) * (R : ℝ)) := by ring
        _ ≤ (K : ℝ) * ((R : ℝ) - 1) := mul_le_mul_of_nonneg_left hR78 (Nat.cast_nonneg _)
    have hKRm1_nn : (0 : ℝ) ≤ (K : ℝ) * ((R : ℝ) - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith only [hhR.2])
    calc (49 / 128 : ℝ) * 9600 ^ 2 * (h : ℝ) ^ 2 * (R : ℝ) ^ 4
        = ((7 / 8 : ℝ) * (K : ℝ) * (R : ℝ)) ^ 2 / 2 := by rw [hK_eqR]; ring
      _ ≤ ((K : ℝ) * ((R : ℝ) - 1)) ^ 2 / 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmul_ge 2) (by norm_num)
      _ ≤ ((K : ℝ) * ((R : ℝ) - 1) * ((K : ℝ) * ((R : ℝ) - 1) + 1)) / 2 := by
          have hsq : ((K : ℝ) * ((R : ℝ) - 1)) ^ 2 ≤
              (K : ℝ) * ((R : ℝ) - 1) * ((K : ℝ) * ((R : ℝ) - 1) + 1) := by
            rw [mul_add, mul_one, sq]; exact le_add_of_nonneg_right hKRm1_nn
          exact div_le_div_of_nonneg_right hsq (by norm_num)
  have hlhs_gt : (36 / 100 : ℝ) * X <
      ((K * (R - 1) * (K * (R - 1) + 1) / 2 : ℕ) : ℝ) * Real.log 3 := by
    have h1 : (36 / 100 : ℝ) * X < (49 / 128 : ℝ) * X := mul_lt_mul_of_pos_right (by norm_num) hX_pos
    have h2 : (49 / 128 : ℝ) * X = ((49 / 128 : ℝ) * 9600 ^ 2 * (h : ℝ) ^ 2 * (R : ℝ) ^ 4) * Real.log 3 := by
      dsimp [X]; ring
    linarith only [h1, h2, mul_le_mul_of_nonneg_right hlhs_exp (by linarith only [hlog3_gt] : 0 ≤ Real.log 3)]
  have hrhs_lt : (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
      (K * R : ℝ) * ((K : ℝ) * Real.log ((L₁ + L₂ * M : ℕ) : ℝ) +
        (L₁ * R : ℝ) * Real.log 4 + (2 * h * L₂ * R : ℝ) * Real.log 3) ≤ (36 / 100 : ℝ) * X := by
    have hmul_sum : (K * R : ℝ) * ((K : ℝ) * Real.log ((L₁ + L₂ * M : ℕ) : ℝ) +
        (L₁ * R : ℝ) * Real.log 4 + (2 * h * L₂ * R : ℝ) * Real.log 3) =
        (K * R : ℝ) * ((K : ℝ) * Real.log ((L₁ + L₂ * M : ℕ) : ℝ)) +
          (K * R : ℝ) * ((L₁ * R : ℝ) * Real.log 4 + (2 * h * L₂ * R : ℝ) * Real.log 3) := by ring
    have hsum1 : (K * R : ℝ) * Real.log ((K * R : ℕ) : ℝ) +
        (K * R : ℝ) * ((K : ℝ) * Real.log ((L₁ + L₂ * M : ℕ) : ℝ) +
          (L₁ * R : ℝ) * Real.log 4 + (2 * h * L₂ * R : ℝ) * Real.log 3) ≤
        (1 / 1000 + 1 / 100 + 3296 / 9600 : ℝ) * X := by linarith only [ht1, ht2, ht3, hmul_sum]
    have hcoeff : (1 / 1000 + 1 / 100 + 3296 / 9600 : ℝ) * X ≤ (36 / 100 : ℝ) * X :=
      mul_le_mul_of_nonneg_right (by norm_num) hX_pos.le
    exact hsum1.trans hcoeff
  linarith only [hlhs_gt, hlog_ineq, hrhs_lt]

private lemma two_mul_add_one_le_three_pow (h : ℕ) : 2 * h + 1 ≤ 3 ^ h := by
  induction h with
  | zero => decide
  | succ h ih => rw [pow_succ]; omega

/-! ## 2. Unconditional Linear-in-Height `3`-Adic Two-Logarithm Theorem -/

private lemma unconditional_three_adic_two_log_of_const
    (C_base : ℕ) (_hCb1 : 4 ≤ C_base) (hCb2 : 2400 * 20000000 ≤ C_base)
    (hCb3 : 9600 * (20000000 * 20000000) ≤ C_base) :
    ∀ (q ξ_z : ℤ) (M : ℕ), q ≠ 0 → ξ_z ≠ 0 → 2 ≤ M → ξ_z.natAbs < 2 ^ M →
      padicValNat 3 ((2 : ℤ) ^ M * q + ξ_z).natAbs ≤
        (C_base + 10) * (Nat.log 3 (max q.natAbs ξ_z.natAbs) + 1) * (Nat.log 2 M + 2) ^ 2 := by
  intro q ξ_z M hq hxi hM hxi_lt
  have hgcd := coprime_gcd_strip_and_two_pow_locus_v3_bound hq hxi hM hxi_lt
  set g := Nat.gcd q.natAbs ξ_z.natAbs
  set q' := q / (g : ℤ)
  set xi' := ξ_z / (g : ℤ)
  set u := q'.natAbs
  set v := xi'.natAbs
  rcases hgcd with ⟨hg1, hu1, hv1, hcop, hv_lt, _, hne2, hval_split, hg_log, hmod3_zero, hlocus⟩
  set h_orig := Nat.log 3 (max q.natAbs ξ_z.natAbs) + 1
  set h := Nat.log 3 (max u v) + 1
  have hu_le : u ≤ q.natAbs := by
    have hqeq : (g : ℤ) * q' = q := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    have ha := congrArg Int.natAbs hqeq
    rw [Int.natAbs_mul, Int.natAbs_natCast] at ha
    calc u ≤ g * u := Nat.le_mul_of_pos_left u hg1
      _ = q.natAbs := ha
  have hv_le : v ≤ ξ_z.natAbs := by
    have hxe : (g : ℤ) * xi' = ξ_z := Int.mul_ediv_cancel' (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
    have ha := congrArg Int.natAbs hxe
    rw [Int.natAbs_mul, Int.natAbs_natCast] at ha
    calc v ≤ g * v := Nat.le_mul_of_pos_left v hg1
      _ = ξ_z.natAbs := ha
  have hh_le : h ≤ h_orig := Nat.add_le_add_right (Nat.log_mono_right (max_le_max hu_le hv_le)) 1
  have hh1 : 1 ≤ h := by omega
  set S₂ := Nat.log 2 M + 2
  have hS2_ge2 : 2 ≤ S₂ := by dsimp [S₂]; omega
  have hS2_sq : 4 ≤ S₂ ^ 2 := by nlinarith [hS2_ge2]
  set E := padicValNat 3 ((2 : ℤ) ^ M * q' + xi').natAbs
  have hE_le : E ≤ (C_base + 5) * h * S₂ ^ 2 := by
    by_cases hdiv3 : u % 3 = 0 ∨ v % 3 = 0
    · rw [hmod3_zero hdiv3]; exact Nat.zero_le _
    · push Not at hdiv3
      by_cases h2p : ∃ a b : ℕ, u = 2 ^ a ∧ v = 2 ^ b
      · have hl := hlocus h2p
        have hu_lt_3h : u < 3 ^ h := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_pow_succ_log_self (by decide) _)
        have hlog2u_lt : Nat.log 2 u < 2 * h := by
          have h1 : 2 ^ Nat.log 2 u ≤ u := Nat.pow_log_le_self 2 (by omega)
          have h2 : 3 ^ h ≤ 2 ^ (2 * h) := by
            rw [pow_mul, show 2 ^ 2 = 4 by norm_num]; exact Nat.pow_le_pow_left (by decide) h
          exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt h1 (lt_of_lt_of_le hu_lt_3h h2))
        have hM_lt : M < 3 ^ (Nat.log 2 M + 1) :=
          lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) M) (Nat.pow_le_pow_left (by decide) _)
        have hsum_lt : M + Nat.log 2 u + 1 < 3 ^ (Nat.log 2 M + h + 1).succ := by
          have h2h : 2 * h + 1 ≤ 3 ^ h := two_mul_add_one_le_three_pow h
          have hm1 : 3 ^ (Nat.log 2 M + 1) ≤ 3 ^ (Nat.log 2 M + 1 + h) := Nat.pow_le_pow_right (by decide) (by omega)
          have hm2 : 3 ^ h ≤ 3 ^ (Nat.log 2 M + 1 + h) := Nat.pow_le_pow_right (by decide) (by omega)
          have hp2 : 2 * 3 ^ (Nat.log 2 M + 1 + h) < 3 * 3 ^ (Nat.log 2 M + 1 + h) := by
            have : 0 < 3 ^ (Nat.log 2 M + 1 + h) := by positivity
            omega
          calc M + Nat.log 2 u + 1 < 3 ^ (Nat.log 2 M + 1) + 3 ^ h := by omega
            _ ≤ 3 ^ (Nat.log 2 M + 1 + h) + 3 ^ (Nat.log 2 M + 1 + h) := Nat.add_le_add hm1 hm2
            _ < 3 * 3 ^ (Nat.log 2 M + 1 + h) := by omega
            _ = 3 ^ (Nat.log 2 M + h + 1).succ := by
                rw [pow_succ', show Nat.log 2 M + 1 + h = Nat.log 2 M + h + 1 by omega]
        have hlog3_le : Nat.log 3 (M + Nat.log 2 u + 1) ≤ Nat.log 2 M + h + 1 := by
          by_cases h0 : M + Nat.log 2 u + 1 = 0
          · rw [h0, Nat.log_zero_right]; exact Nat.zero_le _
          · exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
              (lt_of_le_of_lt (Nat.pow_log_le_self 3 h0) hsum_lt))
        have hquad : Nat.log 2 M + h + 3 ≤ 4 * h * S₂ ^ 2 := by
          have hS2_eq : S₂ = Nat.log 2 M + 2 := rfl
          have hS2_le : S₂ ≤ S₂ ^ 2 := by nlinarith only [hS2_ge2]
          have hmul : h + S₂ + 1 ≤ 4 * h * S₂ ^ 2 := by
            calc h + S₂ + 1 ≤ h + S₂ ^ 2 + h := by omega
              _ ≤ h * 4 + h * S₂ ^ 2 + h * 4 := by
                  have h1 : h ≤ h * 4 := by omega
                  have h2 : S₂ ^ 2 ≤ h * S₂ ^ 2 := Nat.le_mul_of_pos_left _ hh1
                  exact Nat.add_le_add (Nat.add_le_add h1 h2) h1
              _ ≤ h * S₂ ^ 2 + h * S₂ ^ 2 + h * S₂ ^ 2 := by
                  have hs : h * 4 ≤ h * S₂ ^ 2 := Nat.mul_le_mul_left h hS2_sq
                  exact Nat.add_le_add (Nat.add_le_add hs le_rfl) hs
              _ ≤ 4 * h * S₂ ^ 2 := by ring_nf; omega
          calc Nat.log 2 M + h + 3 = h + (Nat.log 2 M + 2) + 1 := by omega
            _ = h + S₂ + 1 := by rw [← hS2_eq]
            _ ≤ 4 * h * S₂ ^ 2 := hmul
        have h4le : 4 * h * S₂ ^ 2 ≤ (C_base + 5) * h * S₂ ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        exact le_trans hl (le_trans (Nat.add_le_add_right hlog3_le 2) (le_trans hquad h4le))
      · let R := max 20000000 (Nat.ceil (200 * (Real.log (M : ℝ) + 1)))
        let L₂ := 48 * R; let L₁ := 2400 * h * R; let K := 9600 * h * R
        have hR_min : 20000000 ≤ R := le_max_left _ _
        have hR_log : 200 * (Real.log (M : ℝ) + 1) ≤ (R : ℝ) :=
          le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 20000000 _)
        have hR_ub : R ≤ 20000000 * S₂ := by
          have hM_lt2 : (M : ℝ) < (2 : ℝ) ^ (Nat.log 2 M + 1) := by
            exact_mod_cast Nat.lt_pow_succ_log_self (by decide) M
          have hlogM_lt : Real.log (M : ℝ) < ((Nat.log 2 M + 1 : ℕ) : ℝ) := by
            have hl := Real.log_lt_log (by exact_mod_cast (by omega : 0 < M)) hM_lt2
            rw [Real.log_pow] at hl
            have hlog2_le : Real.log 2 ≤ 1 := by
              rw [← Real.log_exp 1]; exact (Real.log_le_log (by norm_num) (le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9))).trans (by norm_num)
            have hle : ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.log 2 ≤ ((Nat.log 2 M + 1 : ℕ) : ℝ) :=
              mul_le_of_le_one_right (by positivity) hlog2_le
            linarith
          have hceil : Nat.ceil (200 * (Real.log (M : ℝ) + 1)) ≤ 200 * S₂ + 1 := by
            refine Nat.ceil_le.mpr ?_
            have hS2R : (S₂ : ℝ) = ((Nat.log 2 M + 1 : ℕ) : ℝ) + 1 := by dsimp [S₂]; push_cast; ring
            push_cast; linarith
          exact max_le (by omega) (hceil.trans (by omega))
        have hu_le3 : u ≤ 3 ^ h := (le_max_left u v).trans (Nat.lt_pow_succ_log_self (by decide) _).le
        have hv_le3 : v ≤ 3 ^ h := (le_max_right u v).trans (Nat.lt_pow_succ_log_self (by decide) _).le
        have hK1 : 1 ≤ K := by dsimp [K]; nlinarith
        have hR2 : 2 ≤ R := by omega
        by_cases hLM : L₁ < M
        · obtain ⟨rows, hrows, hdet_rat, hdet_int⟩ :=
            exists_nonvanishing_minor_rect3 (L₁ := L₁) (L₂ := L₂) (K := K) hu1 hv1 hcop
              hdiv3.1 hdiv3.2 h2p hLM hK1 hR2 (grid_rect_ineq_of_params hh1 hR_min rfl rfl rfl)
          have hE_lt : E < K * (R - 1) := by
            by_contra hge; push Not at hge
            have hlow := laurent3_valuation_lower_bound (L₂ := L₂) (K := K) hu1 hv1
              hdiv3.1 hdiv3.2 hv_lt hK1 hR2 rfl hge rows (fun idx => (hrows idx).2) hdet_rat
            exact three_adic_det_contradiction hM hh1 hR_min hR_log rfl rfl rfl hLM hu_le3 hv_le3
              hrows hlow hdet_int
          have hKR_ub : K * (R - 1) ≤ C_base * h * S₂ ^ 2 := by
            calc K * (R - 1) ≤ 9600 * h * (R * R) := by
                  have := Nat.sub_le R 1; exact (Nat.mul_le_mul_left K this).trans_eq (by dsimp [K]; ring)
              _ ≤ 9600 * h * ((20000000 * S₂) * (20000000 * S₂)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul hR_ub hR_ub)
              _ = (9600 * (20000000 * 20000000)) * h * S₂ ^ 2 := by ring
              _ ≤ C_base * h * S₂ ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCb3)
          exact le_trans hE_lt.le (hKR_ub.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
        · have hM_le_L1 : M ≤ L₁ := not_lt.mp hLM
          have hsum_le : ((2 : ℤ) ^ M * q' + xi').natAbs < 3 ^ (M + 1 + h) := by
            have htri : ((2 : ℤ) ^ M * q' + xi').natAbs ≤ 2 ^ M * u + v := by
              have h1 := Int.natAbs_add_le ((2 : ℤ) ^ M * q') xi'
              rw [Int.natAbs_mul, Int.natAbs_pow, show (2 : ℤ).natAbs = 2 by rfl] at h1
              exact h1
            have hpow23 : 2 ^ (M + 1) < 3 ^ (M + 1) := Nat.pow_lt_pow_left (by decide) (by omega)
            calc ((2 : ℤ) ^ M * q' + xi').natAbs ≤ 2 ^ M * 3 ^ h + 3 ^ h := by nlinarith
              _ ≤ 2 ^ M * 3 ^ h + 2 ^ M * 3 ^ h := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by positivity)) _
              _ = 2 ^ (M + 1) * 3 ^ h := by rw [pow_succ']; ring
              _ < 3 ^ (M + 1) * 3 ^ h := Nat.mul_lt_mul_of_pos_right hpow23 (by positivity)
              _ = 3 ^ (M + 1 + h) := by rw [← pow_add]
          have hE_lt_pow : E < M + 1 + h := by
            have : Fact (Nat.Prime 3) := ⟨by decide⟩
            have hne : ((2 : ℤ) ^ M * q' + xi').natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hne2
            have hdvd : 3 ^ E ∣ ((2 : ℤ) ^ M * q' + xi').natAbs := by
              dsimp [E]; rw [Nat.padicValNat_def]; exact (multiplicity_dvd_iff_le hne).mpr le_rfl
            exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
              (lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd) hsum_le)
          have h24 : 2400 * h * R ≤ C_base * h * S₂ ^ 2 := by
            have hS2_le : S₂ ≤ S₂ ^ 2 := by nlinarith only [hS2_ge2]
            calc 2400 * h * R ≤ 2400 * h * (20000000 * S₂) := Nat.mul_le_mul_left _ hR_ub
              _ = (2400 * 20000000) * h * S₂ := by ring
              _ ≤ C_base * h * S₂ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hCb2)
              _ ≤ C_base * h * S₂ ^ 2 := Nat.mul_le_mul_left _ hS2_le
          have h5_le : 1 + h ≤ 5 * h * S₂ ^ 2 := by
            calc 1 + h ≤ 5 * h * 4 := by omega
              _ ≤ 5 * h * S₂ ^ 2 := Nat.mul_le_mul_left _ hS2_sq
          have hbd : M + 1 + h ≤ (C_base + 5) * h * S₂ ^ 2 := by
            calc M + 1 + h ≤ 2400 * h * R + (1 + h) := by omega
              _ ≤ C_base * h * S₂ ^ 2 + 5 * h * S₂ ^ 2 := Nat.add_le_add h24 h5_le
              _ = (C_base + 5) * h * S₂ ^ 2 := by ring
          exact hE_lt_pow.le.trans hbd
  have htot1 : h_orig ≤ h_orig * S₂ ^ 2 := Nat.le_mul_of_pos_right _ (by omega)
  have htot2 : (C_base + 5) * h * S₂ ^ 2 ≤ (C_base + 5) * h_orig * S₂ ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh_le)
  have h5le10 : (1 + (C_base + 5)) * h_orig * S₂ ^ 2 ≤ (C_base + 10) * h_orig * S₂ ^ 2 := by
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  calc padicValNat 3 ((2 : ℤ) ^ M * q + ξ_z).natAbs
      = padicValNat 3 g + E := hval_split
    _ ≤ h_orig + (C_base + 5) * h * S₂ ^ 2 := Nat.add_le_add hg_log hE_le
    _ ≤ h_orig * S₂ ^ 2 + (C_base + 5) * h_orig * S₂ ^ 2 := Nat.add_le_add htot1 htot2
    _ = (1 + (C_base + 5)) * h_orig * S₂ ^ 2 := by ring
    _ ≤ (C_base + 10) * h_orig * S₂ ^ 2 := h5le10

/-- **Unconditional Linear-in-Height `3`-Adic Two-Logarithm Theorem (`Track 50A`):** -/
theorem unconditional_three_adic_two_log_linear_height_bound :
    ∃ C₃ : ℕ, 1 ≤ C₃ ∧
      ∀ (q ξ_z : ℤ) (M : ℕ), q ≠ 0 → ξ_z ≠ 0 → 2 ≤ M → ξ_z.natAbs < 2 ^ M →
        padicValNat 3 ((2 : ℤ) ^ M * q + ξ_z).natAbs ≤
          C₃ * (Nat.log 3 (max q.natAbs ξ_z.natAbs) + 1) * (Nat.log 2 M + 2) ^ 2 :=
  ⟨9600 * (20000000 * 20000000) + 10, Nat.succ_le_succ (Nat.zero_le _),
    unconditional_three_adic_two_log_of_const (9600 * (20000000 * 20000000))
      (by decide) (by decide) le_rfl⟩

end CollatzAnalytic.UnconditionalThreeAdicTwoLogLinearHeightCore

-- APAF Bioinformatics | UnconditionalThreeAdicTwoLogLinearHeightCore.lean | Approved | 2026-12-13
