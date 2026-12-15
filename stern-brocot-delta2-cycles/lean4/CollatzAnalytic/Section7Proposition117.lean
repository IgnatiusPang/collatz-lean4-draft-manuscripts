/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SyracuseCharCore
import CollatzAnalytic.SyracuseValuationCylinders
import CollatzAnalytic.Section7TriangleGeometry
import CollatzAnalytic.Section7WhiteContraction
import CollatzAnalytic.Section7PairCombinators
import CollatzAnalytic.Section7Lemma710LargeTriangles
import CollatzAnalytic.Section7EpochPigeonhole
import CollatzAnalytic.Section7Proposition73

/-!
# `CollatzAnalytic.Section7Proposition117`
-/

namespace CollatzAnalytic

open scoped BigOperators
open MeasureTheory Filter Topology CollatzLean
noncomputable section
open Classical

private theorem pow_eight_le_two_pow {L : ℕ} (hL : 64 ≤ L) : L ^ 8 ≤ 2 ^ (L - 2) := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ L hL ih =>
    have h12 : 12 * (L + 1) ≤ 13 * L := by omega
    have hpow : (12 * (L + 1)) ^ 8 ≤ (13 * L) ^ 8 := Nat.pow_le_pow_left h12 8
    have h13 : (13 : ℕ) ^ 8 < 2 * 12 ^ 8 := by decide
    have hsub : L + 1 - 2 = (L - 2) + 1 := by omega
    have hstep : 12 ^ 8 * (L + 1) ^ 8 ≤ 12 ^ 8 * 2 ^ (L + 1 - 2) := by
      calc 12 ^ 8 * (L + 1) ^ 8 = (12 * (L + 1)) ^ 8 := by ring
        _ ≤ (13 * L) ^ 8 := hpow
        _ = 13 ^ 8 * L ^ 8 := by ring
        _ ≤ (2 * 12 ^ 8) * L ^ 8 := Nat.mul_le_mul_right _ h13.le
        _ ≤ (2 * 12 ^ 8) * 2 ^ (L - 2) := Nat.mul_le_mul_left _ ih
        _ = 12 ^ 8 * 2 ^ ((L - 2) + 1) := by rw [pow_succ']; ring
        _ = 12 ^ 8 * 2 ^ (L + 1 - 2) := by rw [hsub]
    exact Nat.le_of_mul_le_mul_left hstep (by decide)

private theorem stage_prob_rhs_le_inv_two_pow
    {m_s k_s L₂ R_stage B_skip C_max S_log K_ep P_exp t : ℕ}
    (hms_le : m_s ≤ k_s) (hk_lt : k_s < 2 ^ (Nat.log 2 k_s + 1))
    (hL2_eq : L₂ = Nat.log 2 k_s + 2) (hL2_big : 100000000 ≤ L₂)
    (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_L2 : K_ep ≤ L₂) (ht_B : t ≤ B_skip) (ht4_le : t ^ 4 ≤ L₂)
    (htP : 2 ^ (P_exp + 24 + Nat.ceil c1_710) + 4 * R_stage + 40 ≤ t) :
    (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) +
        2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) +
        (1 / 2 : ℝ) ^ B_skip +
        (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
          (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
            c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤
      (1 / 2 : ℝ) ^ (P_exp + 1) := by
  have hk_lt_2L2 : k_s < 2 ^ (L₂ - 1) := by
    have h1 : Nat.log 2 k_s + 1 = L₂ - 1 := by omega
    rw [← h1]; exact hk_lt
  have hms_lt : (m_s : ℝ) ≤ (2 : ℝ) ^ L₂ := by
    have h2 : 2 ^ (L₂ - 1) ≤ 2 ^ L₂ := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast le_trans hms_le (le_trans hk_lt_2L2.le h2)
  have ht_le_L2 : t ≤ L₂ := le_trans (Nat.le_self_pow (by decide) t) ht4_le
  have hPL2 : P_exp + 24 ≤ L₂ := by
    have h1 : P_exp + 24 ≤ P_exp + 24 + Nat.ceil c1_710 := Nat.le_add_right _ _
    have h2 : P_exp + 24 + Nat.ceil c1_710 < 2 ^ (P_exp + 24 + Nat.ceil c1_710) := Nat.lt_two_pow_self
    omega
  have ht1_bd : (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have h45 : (4 / 5 : ℝ) ^ C_max ≤ (1 / 2 : ℝ) ^ (2 * L₂) := by
      rw [hC_eq, show 8 * L₂ = 4 * (2 * L₂) by ring, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hm4 : (m_s : ℝ) * 4 ≤ (2 : ℝ) ^ (L₂ + 2) := by
      calc (m_s : ℝ) * 4 ≤ (2 : ℝ) ^ L₂ * 4 := mul_le_mul_of_nonneg_right hms_lt (by norm_num)
        _ = (2 : ℝ) ^ (L₂ + 2) := by rw [pow_add]; norm_num
    have hexp_gap : P_exp + 3 ≤ L₂ - 2 := by omega
    have h2eq : 2 * L₂ = (L₂ + 2) + (L₂ - 2) := by omega
    have hbd1 : (2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (2 * L₂) = (1 / 2 : ℝ) ^ (L₂ - 2) := by
      have hcancel : (2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (L₂ + 2) = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (2 * L₂)
          = (2 : ℝ) ^ (L₂ + 2) * ((1 / 2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (L₂ - 2)) := by
            rw [h2eq, pow_add]; ring
        _ = ((2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (L₂ + 2)) * (1 / 2 : ℝ) ^ (L₂ - 2) := by ring
        _ = (1 / 2 : ℝ) ^ (L₂ - 2) := by rw [hcancel, one_mul]
    calc (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) = ((m_s : ℝ) * 4) * (4 / 5 : ℝ) ^ C_max := by ring
      _ ≤ (2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (2 * L₂) := mul_le_mul hm4 h45 (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ (L₂ - 2) := hbd1
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_gap
  have hexp_half : Real.exp (-((L₂ : ℝ) ^ 2) / 800) ≤ (1 / 2 : ℝ) ^ (4 * L₂) := by
    have hL2_exp : 4 * (L₂ : ℝ) ≤ (L₂ : ℝ) ^ 2 / 800 := by
      have h3200 : (3200 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast (by omega : 3200 ≤ L₂)
      have hL0 : (0 : ℝ) ≤ (L₂ : ℝ) := by positivity
      nlinarith
    have h2exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hm1 : Real.exp (-1) ≤ 1 / 2 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2exp
    calc Real.exp (-((L₂ : ℝ) ^ 2) / 800) ≤ Real.exp (-(4 * (L₂ : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (((4 * L₂ : ℕ) : ℝ) * (-1)) := by push_cast; ring_nf
      _ = (Real.exp (-1)) ^ (4 * L₂) := Real.exp_nat_mul (-1) (4 * L₂)
      _ ≤ (1 / 2 : ℝ) ^ (4 * L₂) := pow_le_pow_left₀ (Real.exp_pos (-1)).le hm1 (4 * L₂)
  have ht2_bd : 2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have hm2 : 2 * (m_s : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * L₂ + 1) := by
      have hsq : (m_s : ℝ) ^ 2 ≤ ((2 : ℝ) ^ L₂) ^ 2 := pow_le_pow_left₀ (by positivity) hms_lt 2
      calc 2 * (m_s : ℝ) ^ 2 ≤ 2 * ((2 : ℝ) ^ L₂) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = (2 : ℝ) ^ (2 * L₂ + 1) := by rw [← pow_mul, mul_comm L₂ 2, pow_succ']
    have hexp_gap : P_exp + 3 ≤ 2 * L₂ - 1 := by omega
    have h4eq : 4 * L₂ = (2 * L₂ + 1) + (2 * L₂ - 1) := by omega
    have hbd1 : (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂) = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by
      have hcancel : (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (2 * L₂ + 1) = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂)
          = (2 : ℝ) ^ (2 * L₂ + 1) * ((1 / 2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (2 * L₂ - 1)) := by
            rw [h4eq, pow_add]; ring
        _ = ((2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (2 * L₂ + 1)) * (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by ring
        _ = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by rw [hcancel, one_mul]
    calc 2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800)
        ≤ (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂) := mul_le_mul hm2 hexp_half (Real.exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := hbd1
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_gap
  have ht3_bd : (1 / 2 : ℝ) ^ B_skip ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have h1 : P_exp + 3 < 2 ^ (P_exp + 24 + Nat.ceil c1_710) :=
      lt_of_lt_of_le (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hc1_le_ceil : c1_710 ≤ (Nat.ceil c1_710 : ℝ) := Nat.le_ceil c1_710
  have hceil_pow : Nat.ceil c1_710 + 1 ≤ 2 ^ (Nat.ceil c1_710) := by
    have := Nat.lt_two_pow_self (n := Nat.ceil c1_710); omega
  have ht4a_bd : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) ≤
      (1 / 2 : ℝ) ^ (P_exp + 4) := by
    have hL2_r : (0 : ℝ) < L₂ := Nat.cast_pos.mpr (by omega)
    have hKep_r : (K_ep : ℝ) ≤ L₂ := by exact_mod_cast hKep_L2
    have hc1_nat_r : c1_710 ≤ ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hnum : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ))) ≤
        32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6 := by
      have hsq : (K_ep : ℝ) ^ 2 ≤ (L₂ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hKep_r 2
      have hC_r : (C_max : ℝ) = 8 * (L₂ : ℝ) := by rw [hC_eq]; push_cast; ring
      have hc1_pos := c1_710_pos
      rw [hC_r]
      calc (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (8 * (L₂ : ℝ))))
          ≤ (L₂ : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * ((L₂ : ℝ) * (8 * (L₂ : ℝ)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hsq (by positivity))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1_nat_r (by norm_num)) (by positivity))
              (by positivity) (by positivity)
        _ = 32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6 := by ring
    have hS_r : (S_log : ℝ) = (L₂ : ℝ) ^ 14 := by rw [hS_eq]; push_cast; ring
    have hdiv : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) ≤
        32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) / (L₂ : ℝ) ^ 8 := by
      rw [show (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) =
          ((K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)))) / (S_log : ℝ) by ring,
        hS_r, div_le_div_iff₀ (pow_pos hL2_r 14) (pow_pos hL2_r 8)]
      calc _ ≤ (32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6) * (L₂ : ℝ) ^ 8 :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = 32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 14 := by ring
    have h2pow_L : (32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (P_exp + 4) ≤ (L₂ : ℝ) ^ 8 := by
      have h1 : 32 * (Nat.ceil c1_710 + 1) * 2 ^ (P_exp + 4) ≤ 2 ^ (P_exp + 24 + Nat.ceil c1_710) := by
        calc 32 * (Nat.ceil c1_710 + 1) * 2 ^ (P_exp + 4)
            ≤ 2 ^ 5 * 2 ^ (Nat.ceil c1_710) * 2 ^ (P_exp + 4) := by
              gcongr; decide
          _ = 2 ^ (P_exp + 9 + Nat.ceil c1_710) := by rw [← pow_add, ← pow_add]; congr 1; omega
          _ ≤ 2 ^ (P_exp + 24 + Nat.ceil c1_710) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2 : 2 ^ (P_exp + 24 + Nat.ceil c1_710) ≤ L₂ := by
        have ha : 2 ^ (P_exp + 24 + Nat.ceil c1_710) ≤ t := by omega
        exact le_trans ha ht_le_L2
      have h3 : L₂ ≤ L₂ ^ 8 := Nat.le_self_pow (by decide) L₂
      exact_mod_cast le_trans h1 (le_trans h2 h3)
    have hdiv2 : 32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) / (L₂ : ℝ) ^ 8 ≤ (1 / 2 : ℝ) ^ (P_exp + 4) := by
      have hcancel : (2 : ℝ) ^ (P_exp + 4) * (1 / 2 : ℝ) ^ (P_exp + 4) = 1 := by rw [← mul_pow]; norm_num
      rw [div_le_iff₀ (pow_pos hL2_r 8)]
      calc 32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ)
          = (32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ)) * ((2 : ℝ) ^ (P_exp + 4) * (1 / 2 : ℝ) ^ (P_exp + 4)) := by
            rw [hcancel, mul_one]
        _ = (32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (P_exp + 4)) * (1 / 2 : ℝ) ^ (P_exp + 4) := by ring
        _ ≤ (L₂ : ℝ) ^ 8 * (1 / 2 : ℝ) ^ (P_exp + 4) := mul_le_mul_of_nonneg_right h2pow_L (by positivity)
        _ = (1 / 2 : ℝ) ^ (P_exp + 4) * (L₂ : ℝ) ^ 8 := by ring
    exact le_trans hdiv hdiv2
  have ht4b_bd : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤
      (1 / 2 : ℝ) ^ (P_exp + 4) := by
    have hKL_le : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 ≤ (2 : ℝ) ^ L₂ := by
      have h1 : K_ep ^ 2 * L₂ ^ 2 ≤ L₂ ^ 4 := by
        have hsq : K_ep ^ 2 ≤ L₂ ^ 2 := Nat.pow_le_pow_left hKep_L2 2
        nlinarith [Nat.pow_le_pow_left (by omega : 10 ≤ L₂) 2]
      have h4_8 : L₂ ^ 4 ≤ L₂ ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
      have hpow := pow_eight_le_two_pow (by omega : 64 ≤ L₂)
      have h2m : 2 ^ (L₂ - 2) ≤ 2 ^ L₂ := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast le_trans (le_trans h1 h4_8) (le_trans hpow h2m)
    have hc1_2L2 : c1_710 ≤ (2 : ℝ) ^ L₂ := by
      have h1 : Nat.ceil c1_710 + 1 ≤ t := by
        have := Nat.lt_two_pow_self (n := P_exp + 24 + Nat.ceil c1_710)
        omega
      have h2 : Nat.ceil c1_710 + 1 ≤ 2 ^ L₂ :=
        le_trans h1 (le_trans ht_le_L2 (Nat.lt_two_pow_self.le))
      have h2r : ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L₂ := by exact_mod_cast h2
      push_cast at h2r; linarith
    have hexp_sq : Real.exp (-((L₂ : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ (5 * L₂) := by
      have hL_le : 5 * (L₂ : ℝ) ≤ (L₂ : ℝ) ^ 2 := by
        have : (5 : ℝ) ≤ L₂ := by exact_mod_cast (by omega : 5 ≤ L₂)
        nlinarith [show (0 : ℝ) ≤ L₂ by positivity]
      have h2exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hm1 : Real.exp (-1) ≤ 1 / 2 := by rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2exp
      calc Real.exp (-((L₂ : ℝ) ^ 2)) ≤ Real.exp (-(5 * (L₂ : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-1)) ^ (5 * L₂) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ (1 / 2 : ℝ) ^ (5 * L₂) := pow_le_pow_left₀ (Real.exp_pos (-1)).le hm1 (5 * L₂)
    have h4L2_eq : 5 * L₂ = (4 * L₂) + L₂ := by omega
    have hbd_pow : (2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (5 * L₂) = (1 / 2 : ℝ) ^ L₂ := by
      have hcancel : (2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (4 * L₂) = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (5 * L₂)
          = (2 : ℝ) ^ (4 * L₂) * ((1 / 2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ L₂) := by rw [h4L2_eq, pow_add]
        _ = ((2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (4 * L₂)) * (1 / 2 : ℝ) ^ L₂ := by ring
        _ = (1 / 2 : ℝ) ^ L₂ := by rw [hcancel, one_mul]
    have hprod_2 : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1_710 * (2 : ℝ) ^ (2 * L₂) ≤ (2 : ℝ) ^ (4 * L₂) := by
      calc (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1_710 * (2 : ℝ) ^ (2 * L₂)
          ≤ (2 : ℝ) ^ L₂ * (2 : ℝ) ^ L₂ * (2 : ℝ) ^ (2 * L₂) := by
            have h1 := mul_le_mul hKL_le hc1_2L2 c1_710_pos.le (by positivity)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 : ℝ) ^ (4 * L₂) := by rw [← pow_add, ← pow_add, show L₂ + L₂ + 2 * L₂ = 4 * L₂ by omega]
    calc (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)))
        = ((K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1_710 * (2 : ℝ) ^ (2 * L₂)) * Real.exp (-((L₂ : ℝ) ^ 2)) := by ring
      _ ≤ (2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (5 * L₂) := mul_le_mul hprod_2 hexp_sq (Real.exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) ^ L₂ := hbd_pow
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 4) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht4_bd :
      (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
          (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
            c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤
        (1 / 2 : ℝ) ^ (P_exp + 3) := by
    rw [mul_add]
    have hsum : (1 / 2 : ℝ) ^ (P_exp + 4) + (1 / 2 : ℝ) ^ (P_exp + 4) = (1 / 2 : ℝ) ^ (P_exp + 3) := by
      rw [show P_exp + 4 = (P_exp + 3) + 1 by omega, pow_succ']; norm_num; ring
    linarith
  have hsum_4 : 4 * ((1 / 2 : ℝ) ^ (P_exp + 3)) = (1 / 2 : ℝ) ^ (P_exp + 1) := by
    rw [show P_exp + 3 = (P_exp + 1) + 2 by omega, pow_add]; norm_num; ring
  linarith

theorem stage_whiteCount_le_inv_two_pow
    {N t_s L₀ m_s k_s R_stage P_exp : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hR1 : 1 ≤ R_stage)
    (ht_req : max (100 + kc710) (2 ^ (P_exp + 24 + Nat.ceil c1_710) + 4 * R_stage + 40) ≤
      Nat.sqrt (Nat.sqrt (Nat.log 2 k_s + 2))) :
    geomPairTupleExpect m_s
        (fun cs => if whiteCount N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ (P_exp + 1) := by
  let L₂ : ℕ := Nat.log 2 k_s + 2
  let t : ℕ := Nat.sqrt (Nat.sqrt L₂)
  let B_skip : ℕ := Nat.sqrt L₂
  let C_max : ℕ := 8 * L₂
  let S_log : ℕ := L₂ ^ 14
  let K_ep : ℕ := 4 + 4 * R_stage + B_skip
  let B : ℕ := 16 * K_ep * C_max * S_log
  let u_star : ℕ := 13 * t
  have ht100 : 100 + kc710 ≤ t := le_trans (le_max_left _ _) ht_req
  have htP : 2 ^ (P_exp + 24 + Nat.ceil c1_710) + 4 * R_stage + 40 ≤ t := le_trans (le_max_right _ _) ht_req
  have ht2_le : t ^ 2 ≤ B_skip := by simpa [t, B_skip, sq] using Nat.sqrt_le (Nat.sqrt L₂)
  have hBskip_le : B_skip ^ 2 ≤ L₂ := by simpa [B_skip, sq] using Nat.sqrt_le L₂
  have ht4_le : t ^ 4 ≤ L₂ := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ ≤ B_skip ^ 2 := Nat.pow_le_pow_left ht2_le 2
      _ ≤ L₂ := hBskip_le
  have hL2_100 : 100000000 ≤ L₂ := by have h1 : 100 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
  have hL2_kc : max 1000 kc710 ≤ L₂ := by
    have ht_L2 : t ≤ L₂ := le_trans (Nat.le_self_pow (by decide) t) ht4_le
    omega
  have hk_ne : k_s ≠ 0 := by intro hk0; subst hk0; simp [L₂] at hL2_100
  have h2pow_k : 2 ^ (L₂ - 2) ≤ k_s := by change 2 ^ Nat.log 2 k_s ≤ k_s; exact Nat.pow_log_le_self 2 hk_ne
  have hpow8_k : L₂ ^ 8 ≤ k_s := le_trans (pow_eight_le_two_pow (by omega)) h2pow_k
  have hk_big : 20000 ≤ k_s := by have h1 : 100 ^ 8 ≤ L₂ ^ 8 := Nat.pow_le_pow_left (by omega) 8; omega
  have hL2_hi : L₂ ≤ 16 * t ^ 4 := by
    have hlt1 : B_skip < (t + 1) ^ 2 := by simpa [t, B_skip, sq] using Nat.lt_succ_sqrt (Nat.sqrt L₂)
    have hlt2 : L₂ < (B_skip + 1) ^ 2 := by simpa [B_skip, sq] using Nat.lt_succ_sqrt L₂
    have hbt : B_skip + 1 ≤ (2 * t) ^ 2 := le_trans hlt1 (Nat.pow_le_pow_left (by omega) 2)
    have hL : L₂ ≤ ((2 * t) ^ 2) ^ 2 := le_trans hlt2.le (Nat.pow_le_pow_left hbt 2)
    linarith [show ((2 * t) ^ 2) ^ 2 = 16 * t ^ 4 by ring]
  have hL2_t8 : L₂ ≤ t ^ 8 := by
    have h16 : 16 ≤ t ^ 4 := by have h1 : 2 ^ 4 ≤ t ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
    calc L₂ ≤ 16 * t ^ 4 := hL2_hi
      _ ≤ t ^ 4 * t ^ 4 := Nat.mul_le_mul_right _ h16
      _ = t ^ 8 := by ring
  have hBskip_4t2 : B_skip ≤ 4 * t ^ 2 := by
    have hlt1 : B_skip < (t + 1) ^ 2 := by simpa [t, B_skip, sq] using Nat.lt_succ_sqrt (Nat.sqrt L₂)
    have hsq : (t + 1) ^ 2 ≤ (2 * t) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
    omega
  have hKep_5t2 : K_ep ≤ 5 * t ^ 2 := by
    have hpow24 : 4 ≤ 2 ^ (P_exp + 24 + Nat.ceil c1_710) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    have h4R : 4 + 4 * R_stage ≤ t := by omega
    have htt2 : t ≤ t ^ 2 := Nat.le_self_pow (by decide) t
    change 4 + 4 * R_stage + B_skip ≤ 5 * t ^ 2
    omega
  have hu_gt : 32 * K_ep < u_star ^ 2 := by
    have hu2 : u_star ^ 2 = 169 * t ^ 2 := by dsimp [u_star]; ring
    have h1 : 1 ≤ t ^ 2 := by nlinarith
    omega
  have hKep_L2 : K_ep ≤ L₂ := by
    have h5t2 : 5 * t ^ 2 ≤ t ^ 4 := by nlinarith
    omega
  have hB_le : B ≤ t ^ 136 := by
    have hB1 : B ≤ 128 * L₂ ^ 16 := by
      dsimp [B, C_max, S_log]
      calc 16 * K_ep * (8 * L₂) * L₂ ^ 14 = 128 * K_ep * L₂ ^ 15 := by ring
        _ ≤ 128 * L₂ * L₂ ^ 15 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 128 hKep_L2)
        _ = 128 * L₂ ^ 16 := by ring
    have hB2 : 128 * L₂ ^ 16 ≤ L₂ ^ 17 := by
      calc 128 * L₂ ^ 16 ≤ L₂ * L₂ ^ 16 := Nat.mul_le_mul_right _ (by omega)
        _ = L₂ ^ 17 := by ring
    calc B ≤ L₂ ^ 17 := le_trans hB1 hB2
      _ ≤ (t ^ 8) ^ 17 := Nat.pow_le_pow_left hL2_t8 17
      _ = t ^ 136 := by ring
  have hB1 : 1 ≤ B := by
    have hK1 : 1 ≤ K_ep := by omega
    have hC1 : 1 ≤ C_max := by omega
    have hS1 : 1 ≤ S_log := Nat.one_le_pow 14 L₂ (by omega)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK1) hC1) hS1
  have hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200 := by
    have htree : treeThresh B u_star ^ 2 ≤ t ^ (3808 * t) := by
      dsimp [treeThresh, u_star]
      have h1 : B ^ (13 * t + 1) ≤ B ^ (14 * t) := Nat.pow_le_pow_right hB1 (by omega)
      calc (B ^ (13 * t + 1)) ^ 2 ≤ (B ^ (14 * t)) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = B ^ (28 * t) := by ring
        _ ≤ (t ^ 136) ^ (28 * t) := Nat.pow_le_pow_left hB_le (28 * t)
        _ = t ^ (3808 * t) := by ring
    have hKep_t3 : K_ep ≤ t ^ 3 := by
      calc K_ep ≤ 5 * t ^ 2 := hKep_5t2
        _ ≤ t * t ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = t ^ 3 := by ring
    have hprod_le : K_ep * (treeThresh B u_star ^ 2 + 1) ≤ t ^ (3816 * t) := by
      have h1 : 1 ≤ t ^ (3808 * t) := Nat.one_le_pow _ t (by omega)
      have h2 : treeThresh B u_star ^ 2 + 1 ≤ 2 * t ^ (3808 * t) := by omega
      have h3 : 2 * t ^ (3808 * t) ≤ t * t ^ (3808 * t) := Nat.mul_le_mul_right _ (by omega)
      calc K_ep * (treeThresh B u_star ^ 2 + 1) ≤ t ^ 3 * (t * t ^ (3808 * t)) := Nat.mul_le_mul hKep_t3 (le_trans h2 h3)
        _ = t ^ (3808 * t + 4) := by ring
        _ ≤ t ^ (3816 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have ht_2pow : t ≤ 2 ^ t := (Nat.lt_two_pow_self (n := t)).le
    have hpow_2 : t ^ (3816 * t) ≤ 2 ^ (3816 * t ^ 2) := by
      calc t ^ (3816 * t) ≤ (2 ^ t) ^ (3816 * t) := Nat.pow_le_pow_left ht_2pow (3816 * t)
        _ = 2 ^ (3816 * t ^ 2) := by ring
    have hexp_le : 3816 * t ^ 2 + 20 ≤ L₂ - 2 := by
      have h1 : 3816 * t ^ 2 + 22 ≤ t ^ 4 := by nlinarith
      omega
    have h2pow_mul : 2 ^ 20 * 2 ^ (3816 * t ^ 2) ≤ k_s := by
      rw [← pow_add, show 20 + 3816 * t ^ 2 = 3816 * t ^ 2 + 20 by omega]
      exact le_trans (Nat.pow_le_pow_right (by decide) hexp_le) h2pow_k
    have hmul_k : 2 ^ 20 * (K_ep * (treeThresh B u_star ^ 2 + 1)) ≤ k_s :=
      le_trans (Nat.mul_le_mul_left _ (le_trans hprod_le hpow_2)) h2pow_mul
    omega
  have hdev_thresh :
      (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100 := by
    have hsq_nat : 200 * (Nat.sqrt m_s * L₂) ≤ k_s := by
      have hm_le_k : m_s ≤ k_s := by omega
      have hms_sq : (Nat.sqrt m_s) ^ 2 ≤ k_s := le_trans (by simpa [sq] using Nat.sqrt_le m_s) hm_le_k
      have h4L2 : 40000 * L₂ ^ 2 ≤ k_s := by
        have h1 : 40000 * L₂ ^ 2 ≤ L₂ ^ 8 := by
          have hL40 : 40000 ≤ L₂ ^ 6 := by have ha : 100 ^ 6 ≤ L₂ ^ 6 := Nat.pow_le_pow_left (by omega) 6; omega
          calc 40000 * L₂ ^ 2 ≤ L₂ ^ 6 * L₂ ^ 2 := Nat.mul_le_mul_right _ hL40
            _ = L₂ ^ 8 := by ring
        exact le_trans h1 hpow8_k
      have hsq : (200 * (Nat.sqrt m_s * L₂)) ^ 2 ≤ k_s ^ 2 := by
        calc (200 * (Nat.sqrt m_s * L₂)) ^ 2 = (Nat.sqrt m_s) ^ 2 * (40000 * L₂ ^ 2) := by ring
          _ ≤ k_s * k_s := Nat.mul_le_mul hms_sq h4L2
          _ = k_s ^ 2 := by ring
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
    have hc_nat : 200 * ((C_max + 4) * L₂ ^ 3) ≤ k_s := by
      have h1 : 200 * ((C_max + 4) * L₂ ^ 3) ≤ 2400 * L₂ ^ 4 := by
        have hC : C_max + 4 ≤ 12 * L₂ := by dsimp [C_max]; omega
        calc 200 * ((C_max + 4) * L₂ ^ 3) ≤ 200 * ((12 * L₂) * L₂ ^ 3) :=
              Nat.mul_le_mul_left 200 (Nat.mul_le_mul_right _ hC)
          _ = 2400 * L₂ ^ 4 := by ring
      have h2 : 2400 * L₂ ^ 4 ≤ L₂ ^ 8 := by
        have ha : 2400 ≤ L₂ ^ 4 := by have hb : 100 ^ 4 ≤ L₂ ^ 4 := Nat.pow_le_pow_left (by omega) 4; omega
        calc 2400 * L₂ ^ 4 ≤ L₂ ^ 4 * L₂ ^ 4 := Nat.mul_le_mul_right _ ha
          _ = L₂ ^ 8 := by ring
      exact le_trans (le_trans h1 h2) hpow8_k
    have hsq_r : (200 : ℝ) * ((Nat.sqrt m_s : ℝ) * (L₂ : ℝ)) ≤ (k_s : ℝ) := by exact_mod_cast hsq_nat
    have hc_r : (200 : ℝ) * ((C_max + 4 : ℝ) * (L₂ : ℝ) ^ 3) ≤ (k_s : ℝ) := by exact_mod_cast hc_nat
    linarith
  have hmain := stage_whiteCount_prob_bound (L₀ := L₀) hξ hkt hms_eq hk_big hR1
    (Nat.sqrt_pos.mpr (by omega)) rfl hL2_kc rfl rfl rfl rfl hu_gt hm_thresh hdev_thresh
  have hlt_log : k_s < 2 ^ (Nat.log 2 k_s + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) k_s
  have ht_B : t ≤ B_skip := le_trans (Nat.le_self_pow (by decide) t) ht2_le
  have hrhs := stage_prob_rhs_le_inv_two_pow (m_s := m_s) (k_s := k_s) (L₂ := L₂)
    (R_stage := R_stage) (B_skip := B_skip) (C_max := C_max)
    (S_log := S_log) (K_ep := K_ep) (P_exp := P_exp) (t := t)
    (by omega) hlt_log rfl hL2_100 rfl rfl hKep_L2 ht_B ht4_le htP
  exact le_trans hmain hrhs

def stageK (N : ℕ) : ℕ → ℕ
  | 0 => N
  | s + 1 => stageK N s - 2 * ((99 * stageK N s) / 200)

def stageM (N s : ℕ) : ℕ := (99 * stageK N s) / 200

def stageT (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => stageT N s + 2 * stageM N s

def stageSumM (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => stageSumM N s + stageM N s

theorem stageT_eq_two_mul_stageSumM (N s : ℕ) : stageT N s = 2 * stageSumM N s := by
  induction s with
  | zero => rfl
  | succ s ih => simp only [stageT, stageSumM]; omega

theorem stageT_add_stageK (N s : ℕ) : stageT N s + stageK N s = N := by
  induction s with
  | zero => simp [stageT, stageK]
  | succ s ih =>
    simp only [stageT, stageK, stageM]
    have h2m : 2 * ((99 * stageK N s) / 200) ≤ stageK N s := by omega
    omega

theorem N_le_hundred_pow_mul_stageK (N s : ℕ) : N ≤ 100 ^ s * stageK N s := by
  induction s with
  | zero => simp [stageK]
  | succ s ih =>
    have hstep : stageK N s ≤ 100 * stageK N (s + 1) := by
      simp only [stageK]
      have h100 : 100 * (2 * ((99 * stageK N s) / 200)) ≤ 99 * stageK N s := by omega
      omega
    calc N ≤ 100 ^ s * stageK N s := ih
      _ ≤ 100 ^ s * (100 * stageK N (s + 1)) := Nat.mul_le_mul_left _ hstep
      _ = 100 ^ (s + 1) * stageK N (s + 1) := by ring

theorem stage_nat_exponent_ineq {A P_exp q g E_low : ℕ}
    (hP : P_exp = 32 * A + 32)
    (hE : E_low ≤ 16 * A * (q + 1)) (h4g : 4 * g ≤ q) (hq : 4 ≤ q) :
    E_low + g ≤ P_exp * (q - g) := by
  have hg_lt : g ≤ q + 1 := by omega
  have h2qm : q + 1 ≤ 2 * (q - g) := by omega
  have h1 : E_low + g ≤ (16 * A + 1) * (q + 1) := by nlinarith
  have h2 : (16 * A + 1) * (q + 1) ≤ 16 * (A + 1) * (q + 1) := by nlinarith
  have h3 : 16 * (A + 1) * (q + 1) ≤ P_exp * (q - g) := by
    have hP_eq : P_exp = 16 * (A + 1) * 2 := by omega
    calc 16 * (A + 1) * (q + 1) ≤ 16 * (A + 1) * (2 * (q - g)) := Nat.mul_le_mul_left (16 * (A + 1)) h2qm
      _ = P_exp * (q - g) := by rw [hP_eq]; ring
  exact le_trans (le_trans h1 h2) h3

theorem stage_nat_kr_ineq {A K1 R_stage q E_low : ℕ}
    (hR : R_stage = 128 * K1 * (A + 1) + 1)
    (hE : E_low ≤ 16 * A * (q + 1)) (hq : 4 ≤ q) :
    K1 * E_low ≤ ((q + 1) / 4) * R_stage := by
  have hq8 : q + 1 ≤ 8 * ((q + 1) / 4) := by omega
  calc K1 * E_low ≤ K1 * (16 * A * (q + 1)) := Nat.mul_le_mul_left K1 hE
    _ ≤ K1 * (16 * A * (8 * ((q + 1) / 4))) := Nat.mul_le_mul_left K1 (Nat.mul_le_mul_left (16 * A) hq8)
    _ = ((q + 1) / 4) * (128 * K1 * A) := by ring
    _ ≤ ((q + 1) / 4) * R_stage := by
        refine Nat.mul_le_mul_left ((q + 1) / 4) ?_
        have : 128 * K1 * A ≤ 128 * K1 * (A + 1) + 1 := by nlinarith
        omega

def stageFactor (N s L : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) (cs_s : List ℕ) : ℝ :=
  if whiteCount N (stageT N s) L ξ cs_s < R_stage then W else 1 / 2

def stageProd (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) : ℕ → List ℕ → ℝ
  | 0, _ => 1
  | s + 1, cs =>
      stageProd N ξ R_stage W s (cs.take (stageSumM N s)) *
        stageFactor N s ((cs.take (stageSumM N s)).sum) ξ R_stage W (cs.drop (stageSumM N s))

def stageGoodCount (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | s + 1, cs =>
      stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) +
        (if R_stage ≤ whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
            (cs.drop (stageSumM N s)) then 1 else 0)

private theorem stageGoodCount_le (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage s : ℕ) (cs : List ℕ) :
    stageGoodCount N ξ R_stage s cs ≤ s := by
  induction s generalizing cs with
  | zero => exact le_rfl
  | succ s ih =>
    simp only [stageGoodCount]
    have h1 := ih (cs.take (stageSumM N s))
    split_ifs <;> omega

theorem stageGoodCount_mul_R_le_whiteCount (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage s : ℕ)
    (cs : List ℕ) (hlen : stageSumM N s ≤ cs.length) :
    stageGoodCount N ξ R_stage s cs * R_stage ≤ whiteCount N 0 0 ξ cs := by
  induction s generalizing cs with
  | zero => simp [stageGoodCount]
  | succ s ih =>
    have hsm_le : stageSumM N s ≤ stageSumM N (s + 1) := by simp [stageSumM]
    have hs_len : stageSumM N s ≤ (cs.take (stageSumM N s)).length := by simp; omega
    have ih' := ih (cs.take (stageSumM N s)) hs_len
    have hp_len : (cs.take (stageSumM N s)).length = stageSumM N s := by simp; omega
    have hsplit : whiteCount N 0 0 ξ cs =
        whiteCount N 0 0 ξ (cs.take (stageSumM N s)) +
          whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ (cs.drop (stageSumM N s)) := by
      conv_lhs => rw [← List.take_append_drop (stageSumM N s) cs]
      rw [whiteCount_append, hp_len, zero_add, zero_add, stageT_eq_two_mul_stageSumM]
    rw [hsplit]
    simp only [stageGoodCount]
    split_ifs with hR
    · calc (stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) + 1) * R_stage
          = stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) * R_stage + R_stage := by ring
        _ ≤ whiteCount N 0 0 ξ (cs.take (stageSumM N s)) +
              whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ (cs.drop (stageSumM N s)) :=
            Nat.add_le_add ih' hR
    · calc (stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) + 0) * R_stage
          = stageGoodCount N ξ R_stage s (cs.take (stageSumM N s)) * R_stage := by ring
        _ ≤ whiteCount N 0 0 ξ (cs.take (stageSumM N s)) +
              whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ (cs.drop (stageSumM N s)) :=
            le_trans ih' (Nat.le_add_right _ _)

theorem stageProd_eq_pow (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) (s : ℕ)
    (cs : List ℕ) :
    stageProd N ξ R_stage W s cs =
      W ^ (s - stageGoodCount N ξ R_stage s cs) *
        (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs) := by
  induction s generalizing cs with
  | zero => simp [stageProd, stageGoodCount]
  | succ s ih =>
    simp only [stageProd, stageGoodCount, stageFactor]
    rw [ih (cs.take (stageSumM N s))]
    set g := stageGoodCount N ξ R_stage s (cs.take (stageSumM N s))
    have hg_le : g ≤ s := stageGoodCount_le N ξ R_stage s (cs.take (stageSumM N s))
    by_cases hR : R_stage ≤ whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
        (cs.drop (stageSumM N s))
    · have hnot : ¬ whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
          (cs.drop (stageSumM N s)) < R_stage := by omega
      simp only [hR, hnot, ↓reduceIte]
      rw [show (s + 1) - (g + 1) = s - g by omega, pow_succ]
      ring
    · have hlt : whiteCount N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
          (cs.drop (stageSumM N s)) < R_stage := by omega
      simp only [hR, hlt, ↓reduceIte, add_zero]
      rw [show (s + 1) - g = (s - g) + 1 by omega, pow_succ]
      ring

theorem stageProd_bounds (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) (hW1 : 1 ≤ W)
    (s : ℕ) (cs : List ℕ) :
    0 ≤ stageProd N ξ R_stage W s cs ∧ stageProd N ξ R_stage W s cs ≤ W ^ s := by
  rw [stageProd_eq_pow]
  have h1 : 0 ≤ W ^ (s - stageGoodCount N ξ R_stage s cs) := pow_nonneg (by linarith) _
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs) := by positivity
  refine ⟨mul_nonneg h1 h2, ?_⟩
  have ha : W ^ (s - stageGoodCount N ξ R_stage s cs) ≤ W ^ s := pow_le_pow_right₀ hW1 (Nat.sub_le s _)
  have hb : (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc W ^ (s - stageGoodCount N ξ R_stage s cs) * (1 / 2 : ℝ) ^ (stageGoodCount N ξ R_stage s cs)
      ≤ W ^ s * 1 := mul_le_mul ha hb h2 (pow_nonneg (by linarith) s)
    _ = W ^ s := mul_one _

theorem stageProd_expect_le_one
    {N R_stage P_exp q : ℕ} {ξ : ZMod (3 ^ N)} (hN1 : 1 ≤ N) (hξ : ¬ 3 ∣ ξ.val)
    (hR1 : 1 ≤ R_stage)
    (hq : ∀ s < q, max (100 + kc710) (2 ^ (P_exp + 24 + Nat.ceil c1_710) + 4 * R_stage + 40) ≤
      Nat.sqrt (Nat.sqrt (Nat.log 2 (stageK N s) + 2))) :
    geomPairTupleExpect (stageSumM N q) (stageProd N ξ R_stage ((2 : ℝ) ^ P_exp) q) ≤ 1 := by
  let W : ℝ := (2 : ℝ) ^ P_exp
  have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
  induction q with
  | zero => simp only [stageSumM, stageProd, geomPairTupleExpect]; exact le_rfl
  | succ q ih =>
    have ih' := ih fun s hs => hq s (Nat.lt_succ_of_lt hs)
    have hlast := hq q (Nat.lt_succ_self q)
    simp only [stageSumM]
    have heq :
        geomPairTupleExpect (stageSumM N q + stageM N q) (stageProd N ξ R_stage W (q + 1)) =
          geomPairTupleExpect (stageSumM N q + stageM N q) (fun cs =>
            stageProd N ξ R_stage W q (cs.take (stageSumM N q)) *
              stageFactor N q ((cs.take (stageSumM N q)).sum) ξ R_stage W
                (cs.drop (stageSumM N q))) := rfl
    rw [heq]
    have happ := geomPairTupleExpect_append_nonneg_mul (stageSumM N q) (stageM N q)
      (W ^ q) W 1 (stageProd N ξ R_stage W q)
      (fun cs₁ cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂)
      (fun cs₁ _ _ => stageProd_bounds N ξ R_stage W hW1 q cs₁)
      (fun cs₁ cs₂ _ _ _ _ => by dsimp only [stageFactor]; split_ifs <;> constructor <;> linarith)
      (fun cs₁ _ _ => by
        have hwhite_shift : ∀ cs₂ : List ℕ,
            whiteCount N (stageT N q) cs₁.sum ξ cs₂ =
              whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ := fun cs₂ => by
          simpa using whiteCount_shift_L N (stageT N q) cs₁.sum 0 ξ cs₂
        have hξ' : ¬ 3 ∣ (ξ * (halfMod3Pow N) ^ cs₁.sum).val := not_three_dvd_mul_halfMod3Pow hN1 hξ
        have hst := stage_whiteCount_le_inv_two_pow (L₀ := 0) hξ' (stageT_add_stageK N q) rfl hR1 hlast
        have hrewrite :
            geomPairTupleExpect (stageM N q) (fun cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂) =
              1 / 2 + (W - 1 / 2) * geomPairTupleExpect (stageM N q) (fun cs₂ =>
                if whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage
                then (1 : ℝ) else 0) := by
          have hcon :
              geomPairTupleExpect (stageM N q) (fun cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂) =
                geomPairTupleExpect (stageM N q) (fun cs₂ =>
                  1 / 2 + (W - 1 / 2) * (if whiteCount N (stageT N q) 0
                    (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage then (1 : ℝ) else 0)) := by
            refine geomPairTupleExpect_congr_len (stageM N q) _ _ fun cs₂ _ _ => ?_
            dsimp only [stageFactor]; rw [hwhite_shift cs₂]; split_ifs <;> ring
          rw [hcon]
          have hadd := geomPairTupleExpect_add_of_bd (stageM N q) W
            (fun _ => (1 / 2 : ℝ))
            (fun cs₂ => (W - 1 / 2) * (if whiteCount N (stageT N q) 0
              (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage then (1 : ℝ) else 0))
            (fun _ _ _ => ⟨by norm_num, by linarith⟩)
            (fun _ _ _ => by split_ifs <;> constructor <;> linarith)
          rw [hadd, geomPairTupleExpect_const (stageM N q) (1 / 2), geomPairTupleExpect_mul_const]
        rw [hrewrite]
        have hW_sub : 0 ≤ W - 1 / 2 := by linarith
        have hmul_le :
            (W - 1 / 2) * geomPairTupleExpect (stageM N q) (fun cs₂ =>
              if whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage
              then (1 : ℝ) else 0) ≤ (W - 1 / 2) * (1 / 2 : ℝ) ^ (P_exp + 1) :=
          mul_le_mul_of_nonneg_left hst hW_sub
        have hW_half : (W - 1 / 2) * (1 / 2 : ℝ) ^ (P_exp + 1) ≤ 1 / 2 := by
          have hW_eq : W * (1 / 2 : ℝ) ^ (P_exp + 1) = 1 / 2 := by
            dsimp [W]; rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
          nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (P_exp + 1) by positivity]
        linarith)
      (by norm_num)
    exact le_trans happ (by linarith)

/-- **Tao (2022), Proposition 7.1 (`key` - Paired geometric upper bound):**
    Bounds `‖syracIterShiftChar‖` by `whiteBeta ^ R` plus the probability of fewer than `R` white steps. -/
theorem tao_proposition_7_1 (n t L m rem R : ℕ) (htm : t + 2 * m ≤ n) (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftChar n t L (2 * m + rem) ξ‖ ≤
      whiteBeta ^ R +
        geomPairTupleExpect m (fun cs => if whiteCount n t L ξ cs < R then 1 else 0) :=
  norm_syracIterChar_shift_le_pair_expect n t L m rem R htm ξ

private theorem geomTupleExpect_const_c (m : ℕ) (c : ℂ) :
    geomTupleExpect m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [geomTupleExpect]
    simp_rw [ih]
    unfold geomExpect
    have hmul : (fun r : ℕ => (1 / 2 : ℂ) ^ (r + 1) * c) =
        fun r : ℕ => c * (1 / 2 : ℂ) ^ (r + 1) := by funext r; ring
    rw [hmul, tsum_mul_left]
    have hsum_real : (∑' r : ℕ, (1 / 2 : ℝ) ^ (r + 1)) = 1 := by
      have hsh : (fun r : ℕ => (1 / 2 : ℝ) ^ (r + 1)) = fun r => (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ r := by
        funext r; rw [pow_succ']
      rw [hsh, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have hsum_c : (∑' r : ℕ, (1 / 2 : ℂ) ^ (r + 1)) = 1 := by
      have hcm : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
      have hc : (fun r : ℕ => (((1 / 2 : ℝ) ^ (r + 1) : ℝ) : ℂ)) = fun r => (1 / 2 : ℂ) ^ (r + 1) := by
        funext r; rw [Complex.ofReal_pow, hcm]
      rw [← hc, ← Complex.ofReal_tsum, hsum_real, Complex.ofReal_one]
    rw [hsum_c, mul_one]

private theorem geomTupleExpect_append_c (a b : ℕ) (G : List ℕ → ℂ) :
    geomTupleExpect (a + b) G =
      geomTupleExpect a (fun l₁ => geomTupleExpect b (fun l₂ => G (l₁ ++ l₂))) := by
  induction a generalizing G with
  | zero => simp only [zero_add, List.nil_append, geomTupleExpect]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [geomTupleExpect]
    unfold geomExpect
    congr 1; funext r; congr 1
    exact ih (fun l => G ((r + 1) :: l))

theorem syracIterCharAt_eq_of_le {N m : ℕ} (hNm : N ≤ m) (ξ : ZMod (3 ^ N)) :
    syracIterCharAt N m ξ = syracIterChar N ξ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hNm
  unfold syracIterCharAt syracIterChar
  rw [geomTupleExpect_append_c N r _]
  refine geomTupleExpect_congr_len N _ _ fun l₁ hl₁ => ?_
  have hcongr :
      (fun l₂ : List ℕ =>
        stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) (l₁ ++ l₂))) =
      fun _ => stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) l₁) := by
    funext l₂
    rw [syracIterOffset_append, hl₁]
    have h3z : ((3 : ZMod (3 ^ N)) ^ N) = 0 := by
      norm_cast; rw [ZMod.natCast_self]
    simp [h3z]
  rw [hcongr]
  exact geomTupleExpect_const_c r (stdChar (3 ^ N) (ξ * syracIterOffset (halfMod3Pow N) l₁))

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7Proposition117.lean | Approved | 2026-12-07 -/
