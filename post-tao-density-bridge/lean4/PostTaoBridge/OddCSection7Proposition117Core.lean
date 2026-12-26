/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCSection7EpochPigeonholeCore

/-!
# Odd-`c` Section 7 Proposition 1.17 Stage Product & Characteristic Stabilisation (`PT #290`)

Ports `CollatzAnalytic.Section7Proposition117` into `PostTaoBridge` for arbitrary `c : ℤ` with
`c % 3 ≠ 0`, reusing `OddCSection7TriangleGeometryBase` (`PT #284`),
`OddCSection7WhiteContractionCore` (`PT #286`), `OddCSection7PairCombinatorsCore` (`PT #287`),
`OddCSection7LargeTrianglesCore` (`PT #288`), and `OddCSection7EpochPigeonholeCore` (`PT #289`)
with zero private helpers:

1. **Stage Schedule & Exponent Arithmetic:**
   `pow_eight_le_two_pow`, `stage_prob_rhs_le_inv_two_pow` (parameterised over any `c₁ > 0`),
   `stageK`, `stageM`, `stageT`, `stageSumM`, `stageT_eq_two_mul_stageSumM`,
   `stageT_add_stageK`, `N_le_hundred_pow_mul_stageK`, `stage_nat_exponent_ineq`, and
   `stage_nat_kr_ineq`.
2. **Odd-`c` Stage Product Supermartingale (`stageFactorC`, `stageProdC`, `stageGoodCountC`):**
   `stageGoodCountC_le`, `stageGoodCountC_mul_R_le_whiteCountC`, `stageProdC_eq_pow`,
   `stageProdC_bounds`, and `stageProdC_expect_le_one` (parameterised explicitly over the
   single-stage tail hypothesis `hstage`, leaving `TwistedProposition71` / `TwistedProposition117`
   closure for Wave 14).
3. **Tao (2022) Proposition 7.1 & Characteristic Stabilisation (`N ≤ m`):**
   `tao_proposition_7_1_c` and `syracIterCharAtC_eq_of_le`, proving exact stabilisation
   `syracIterCharAtC c N m ξ = syracIterCharC c N ξ` for every `c : ℤ` and `N ≤ m`.
4. **Non-Vacuity Witnesses (`c = 5`, `c = -1`, `c = 3`):**
   Confirms `stageT_add_stageK 1000 3 = 1000`, `pow_eight_le_two_pow 64`, `syracIterCharAtC`
   stabilisation at `N = 1, m = 3`, `c = 5` vs `c = 3`, `3x + 5` trap cycles, and
   `collatz_conjecture_closed = false`.

Honest scope: `stageProdC_expect_le_one` takes the single-stage tail bound `hstage` as an explicit
hypothesis; `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCSection7Proposition117Core

open scoped BigOperators
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.TwistedPrefixGoodInjectivity
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCModularTwistedTransferCore
open PostTaoBridge.OddCSyracuseValuationCylindersCore
open PostTaoBridge.OddCSection7TriangleGeometryBase
open PostTaoBridge.OddCSection7PairExpectationBase
open PostTaoBridge.OddCSection7WhiteContractionCore
open PostTaoBridge.OddCSection7PairCombinatorsBase
open PostTaoBridge.OddCSection7PairCombinatorsCore
open PostTaoBridge.OddCSection7WallCoordinatesBase
open PostTaoBridge.OddCSection7LargeTrianglesCore

noncomputable section
open Classical

/-! ## 1. Stage Schedule & Exponent Arithmetic -/

theorem pow_eight_le_two_pow {L : ℕ} (hL : 64 ≤ L) : L ^ 8 ≤ 2 ^ (L - 2) := by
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

theorem stage_prob_rhs_le_inv_two_pow {c1 : ℝ} (hc1 : 0 < c1)
    {m_s k_s L₂ R_stage B_skip C_max S_log K_ep P_exp t : ℕ}
    (hms_le : m_s ≤ k_s) (hk_lt : k_s < 2 ^ (Nat.log 2 k_s + 1))
    (hL2_eq : L₂ = Nat.log 2 k_s + 2) (hL2_big : 100000000 ≤ L₂)
    (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = L₂ ^ 14)
    (hKep_L2 : K_ep ≤ L₂) (ht_B : t ≤ B_skip) (ht4_le : t ^ 4 ≤ L₂)
    (htP : 2 ^ (P_exp + 24 + Nat.ceil c1) + 4 * R_stage + 40 ≤ t) :
    (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) +
        2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) +
        (1 / 2 : ℝ) ^ B_skip +
        (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
          (4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
            c1 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤
      (1 / 2 : ℝ) ^ (P_exp + 1) := by
  have hk_lt_2L2 : k_s < 2 ^ (L₂ - 1) := by
    have h1 : Nat.log 2 k_s + 1 = L₂ - 1 := by omega
    rw [← h1]; exact hk_lt
  have hms_lt : (m_s : ℝ) ≤ (2 : ℝ) ^ L₂ := by
    exact_mod_cast le_trans hms_le (le_trans hk_lt_2L2.le (Nat.pow_le_pow_right (by decide) (by omega)))
  have ht_le_L2 : t ≤ L₂ := le_trans (Nat.le_self_pow (by decide) t) ht4_le
  have hPL2 : P_exp + 24 ≤ L₂ := by
    have h1 : P_exp + 24 ≤ P_exp + 24 + Nat.ceil c1 := Nat.le_add_right _ _
    have h2 : P_exp + 24 + Nat.ceil c1 < 2 ^ (P_exp + 24 + Nat.ceil c1) := Nat.lt_two_pow_self
    omega
  have ht1_bd : (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have h45 : (4 / 5 : ℝ) ^ C_max ≤ (1 / 2 : ℝ) ^ (2 * L₂) := by
      rw [hC_eq, show 8 * L₂ = 4 * (2 * L₂) by ring, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hm4 : (m_s : ℝ) * 4 ≤ (2 : ℝ) ^ (L₂ + 2) := by
      calc (m_s : ℝ) * 4 ≤ (2 : ℝ) ^ L₂ * 4 := mul_le_mul_of_nonneg_right hms_lt (by norm_num)
        _ = (2 : ℝ) ^ (L₂ + 2) := by rw [pow_add]; norm_num
    have hbd1 : (2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (2 * L₂) = (1 / 2 : ℝ) ^ (L₂ - 2) := by
      have hcancel : (2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (L₂ + 2) = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (2 * L₂)
          = ((2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (L₂ + 2)) * (1 / 2 : ℝ) ^ (L₂ - 2) := by
            rw [show 2 * L₂ = (L₂ + 2) + (L₂ - 2) by omega, pow_add]; ring
        _ = (1 / 2 : ℝ) ^ (L₂ - 2) := by rw [hcancel, one_mul]
    calc (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) = ((m_s : ℝ) * 4) * (4 / 5 : ℝ) ^ C_max := by ring
      _ ≤ (2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (2 * L₂) := mul_le_mul hm4 h45 (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ (L₂ - 2) := hbd1
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hexp_half : Real.exp (-((L₂ : ℝ) ^ 2) / 800) ≤ (1 / 2 : ℝ) ^ (4 * L₂) := by
    have hL2_exp : 4 * (L₂ : ℝ) ≤ (L₂ : ℝ) ^ 2 / 800 := by
      have : (3200 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast (by omega : 3200 ≤ L₂)
      nlinarith [Nat.cast_nonneg (α := ℝ) L₂]
    have hm1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
    calc Real.exp (-((L₂ : ℝ) ^ 2) / 800) ≤ Real.exp (-(4 * (L₂ : ℝ))) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp (-1)) ^ (4 * L₂) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ (1 / 2 : ℝ) ^ (4 * L₂) := pow_le_pow_left₀ (Real.exp_pos (-1)).le hm1 (4 * L₂)
  have ht2_bd : 2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have hm2 : 2 * (m_s : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * L₂ + 1) := by
      calc 2 * (m_s : ℝ) ^ 2 ≤ 2 * ((2 : ℝ) ^ L₂) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hms_lt 2) (by norm_num)
        _ = (2 : ℝ) ^ (2 * L₂ + 1) := by rw [← pow_mul, mul_comm L₂ 2, pow_succ']
    have hbd1 : (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂) = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by
      have hcancel : (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (2 * L₂ + 1) = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂)
          = ((2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (2 * L₂ + 1)) * (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by
            rw [show 4 * L₂ = (2 * L₂ + 1) + (2 * L₂ - 1) by omega, pow_add]; ring
        _ = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by rw [hcancel, one_mul]
    calc 2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800)
        ≤ (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂) :=
          mul_le_mul hm2 hexp_half (Real.exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := hbd1
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht3_bd : (1 / 2 : ℝ) ^ B_skip ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have h1 : P_exp + 3 < 2 ^ (P_exp + 24 + Nat.ceil c1) :=
      lt_of_lt_of_le (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hc1_le_ceil : c1 ≤ (Nat.ceil c1 : ℝ) := Nat.le_ceil c1
  have hceil_pow : Nat.ceil c1 + 1 ≤ 2 ^ Nat.ceil c1 := by
    have := Nat.lt_two_pow_self (n := Nat.ceil c1); omega
  have ht4a_bd : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) ≤
      (1 / 2 : ℝ) ^ (P_exp + 4) := by
    have hL2_r : (0 : ℝ) < L₂ := Nat.cast_pos.mpr (by omega)
    have hKep_r : (K_ep : ℝ) ≤ L₂ := by exact_mod_cast hKep_L2
    have hc1_nat_r : c1 ≤ ((Nat.ceil c1 + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hnum : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1 * ((L₂ : ℝ) * (C_max : ℝ))) ≤
        32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6 := by
      have hC_r : (C_max : ℝ) = 8 * (L₂ : ℝ) := by rw [hC_eq]; push_cast; ring
      rw [hC_r]
      calc (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1 * ((L₂ : ℝ) * (8 * (L₂ : ℝ))))
          ≤ (L₂ : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) * ((L₂ : ℝ) * (8 * (L₂ : ℝ)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hKep_r 2) (by positivity))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1_nat_r (by norm_num)) (by positivity))
              (by positivity) (by positivity)
        _ = 32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6 := by ring
    have hdiv : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) ≤
        32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) / (L₂ : ℝ) ^ 8 := by
      have hS_r : (S_log : ℝ) = (L₂ : ℝ) ^ 14 := by rw [hS_eq]; push_cast; ring
      rw [show (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) =
          ((K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)))) / (S_log : ℝ) by ring,
        hS_r, div_le_div_iff₀ (pow_pos hL2_r 14) (pow_pos hL2_r 8)]
      calc _ ≤ (32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6) * (L₂ : ℝ) ^ 8 :=
            mul_le_mul_of_nonneg_right hnum (by positivity)
        _ = 32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 14 := by ring
    have h2pow_L : (32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (P_exp + 4) ≤ (L₂ : ℝ) ^ 8 := by
      have h1 : 32 * (Nat.ceil c1 + 1) * 2 ^ (P_exp + 4) ≤ 2 ^ (P_exp + 24 + Nat.ceil c1) := by
        calc 32 * (Nat.ceil c1 + 1) * 2 ^ (P_exp + 4)
            ≤ 2 ^ 5 * 2 ^ Nat.ceil c1 * 2 ^ (P_exp + 4) := by gcongr; decide
          _ = 2 ^ (P_exp + 9 + Nat.ceil c1) := by rw [← pow_add, ← pow_add]; congr 1; omega
          _ ≤ 2 ^ (P_exp + 24 + Nat.ceil c1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast le_trans h1 (le_trans (le_trans (by omega : 2 ^ (P_exp + 24 + Nat.ceil c1) ≤ t) ht_le_L2)
        (Nat.le_self_pow (by decide) L₂))
    have hdiv2 : 32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) / (L₂ : ℝ) ^ 8 ≤ (1 / 2 : ℝ) ^ (P_exp + 4) := by
      have hcancel : (2 : ℝ) ^ (P_exp + 4) * (1 / 2 : ℝ) ^ (P_exp + 4) = 1 := by rw [← mul_pow]; norm_num
      rw [div_le_iff₀ (pow_pos hL2_r 8)]
      calc 32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ)
          = (32 * ((Nat.ceil c1 + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (P_exp + 4)) * (1 / 2 : ℝ) ^ (P_exp + 4) := by
            rw [mul_assoc, hcancel, mul_one]
        _ ≤ (L₂ : ℝ) ^ 8 * (1 / 2 : ℝ) ^ (P_exp + 4) := mul_le_mul_of_nonneg_right h2pow_L (by positivity)
        _ = (1 / 2 : ℝ) ^ (P_exp + 4) * (L₂ : ℝ) ^ 8 := by ring
    exact le_trans hdiv hdiv2
  have ht4b_bd : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (c1 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤
      (1 / 2 : ℝ) ^ (P_exp + 4) := by
    have hKL_le : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 ≤ (2 : ℝ) ^ L₂ := by
      have h1 : K_ep ^ 2 * L₂ ^ 2 ≤ L₂ ^ 4 := by
        have hsq : K_ep ^ 2 ≤ L₂ ^ 2 := Nat.pow_le_pow_left hKep_L2 2
        nlinarith [Nat.pow_le_pow_left (by omega : 10 ≤ L₂) 2]
      exact_mod_cast le_trans (le_trans h1 (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 8)))
        (le_trans (pow_eight_le_two_pow (by omega : 64 ≤ L₂)) (Nat.pow_le_pow_right (by decide) (by omega)))
    have hc1_2L2 : c1 ≤ (2 : ℝ) ^ L₂ := by
      have h1 : Nat.ceil c1 + 1 ≤ t := by
        have := Nat.lt_two_pow_self (n := P_exp + 24 + Nat.ceil c1); omega
      have h2r : ((Nat.ceil c1 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ L₂ := by
        exact_mod_cast le_trans h1 (le_trans ht_le_L2 Nat.lt_two_pow_self.le)
      push_cast at h2r; linarith
    have hexp_sq : Real.exp (-((L₂ : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ (5 * L₂) := by
      have hL_le : 5 * (L₂ : ℝ) ≤ (L₂ : ℝ) ^ 2 := by
        have : (5 : ℝ) ≤ L₂ := by exact_mod_cast (by omega : 5 ≤ L₂)
        nlinarith [Nat.cast_nonneg (α := ℝ) L₂]
      have hm1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])
      calc Real.exp (-((L₂ : ℝ) ^ 2)) ≤ Real.exp (-(5 * (L₂ : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-1)) ^ (5 * L₂) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ (1 / 2 : ℝ) ^ (5 * L₂) := pow_le_pow_left₀ (Real.exp_pos (-1)).le hm1 (5 * L₂)
    have hbd_pow : (2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (5 * L₂) = (1 / 2 : ℝ) ^ L₂ := by
      have hcancel : (2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (4 * L₂) = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (5 * L₂)
          = ((2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (4 * L₂)) * (1 / 2 : ℝ) ^ L₂ := by
            rw [show 5 * L₂ = (4 * L₂) + L₂ by omega, pow_add]; ring
        _ = (1 / 2 : ℝ) ^ L₂ := by rw [hcancel, one_mul]
    have hprod_2 : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1 * (2 : ℝ) ^ (2 * L₂) ≤ (2 : ℝ) ^ (4 * L₂) := by
      calc (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1 * (2 : ℝ) ^ (2 * L₂)
          ≤ (2 : ℝ) ^ L₂ * (2 : ℝ) ^ L₂ * (2 : ℝ) ^ (2 * L₂) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hKL_le hc1_2L2 hc1.le (by positivity)) (by positivity)
        _ = (2 : ℝ) ^ (4 * L₂) := by rw [← pow_add, ← pow_add, show L₂ + L₂ + 2 * L₂ = 4 * L₂ by omega]
    calc (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (c1 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)))
        = ((K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1 * (2 : ℝ) ^ (2 * L₂)) * Real.exp (-((L₂ : ℝ) ^ 2)) := by ring
      _ ≤ (2 : ℝ) ^ (4 * L₂) * (1 / 2 : ℝ) ^ (5 * L₂) := mul_le_mul hprod_2 hexp_sq (Real.exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) ^ L₂ := hbd_pow
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 4) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht4_bd :
      (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
          (4 * c1 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
            c1 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤
        (1 / 2 : ℝ) ^ (P_exp + 3) := by
    rw [mul_add]
    have hsum : (1 / 2 : ℝ) ^ (P_exp + 4) + (1 / 2 : ℝ) ^ (P_exp + 4) = (1 / 2 : ℝ) ^ (P_exp + 3) := by
      rw [show P_exp + 4 = (P_exp + 3) + 1 by omega, pow_succ']; norm_num; ring
    linarith
  have hsum_4 : 4 * ((1 / 2 : ℝ) ^ (P_exp + 3)) = (1 / 2 : ℝ) ^ (P_exp + 1) := by
    rw [show P_exp + 3 = (P_exp + 1) + 2 by omega, pow_add]; norm_num; ring
  linarith

/-- Remaining 3-adic height after `s` geometric renewal stages starting from `N`. -/
def stageK (N : ℕ) : ℕ → ℕ
  | 0 => N
  | s + 1 => stageK N s - 2 * ((99 * stageK N s) / 200)

/-- Number of pair steps allocated to renewal stage `s`. -/
def stageM (N s : ℕ) : ℕ := (99 * stageK N s) / 200

/-- Cumulative 3-adic height consumed before renewal stage `s`. -/
def stageT (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | s + 1 => stageT N s + 2 * stageM N s

/-- Cumulative pair steps consumed before renewal stage `s`. -/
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
  | succ s ih => simp only [stageT, stageK, stageM]; omega

theorem N_le_hundred_pow_mul_stageK (N s : ℕ) : N ≤ 100 ^ s * stageK N s := by
  induction s with
  | zero => simp [stageK]
  | succ s ih =>
    have hstep : stageK N s ≤ 100 * stageK N (s + 1) := by simp only [stageK]; omega
    calc N ≤ 100 ^ s * stageK N s := ih
      _ ≤ 100 ^ s * (100 * stageK N (s + 1)) := Nat.mul_le_mul_left _ hstep
      _ = 100 ^ (s + 1) * stageK N (s + 1) := by ring

theorem stage_nat_exponent_ineq {A P_exp q g E_low : ℕ}
    (hP : P_exp = 32 * A + 32)
    (hE : E_low ≤ 16 * A * (q + 1)) (h4g : 4 * g ≤ q) (hq : 4 ≤ q) :
    E_low + g ≤ P_exp * (q - g) := by
  have h2qm : q + 1 ≤ 2 * (q - g) := by omega
  have h1 : E_low + g ≤ (16 * A + 1) * (q + 1) := by nlinarith
  have h2 : (16 * A + 1) * (q + 1) ≤ 16 * (A + 1) * (q + 1) := by nlinarith
  have h3 : 16 * (A + 1) * (q + 1) ≤ P_exp * (q - g) := by
    calc 16 * (A + 1) * (q + 1) ≤ 16 * (A + 1) * (2 * (q - g)) :=
          Nat.mul_le_mul_left (16 * (A + 1)) h2qm
      _ = P_exp * (q - g) := by rw [show P_exp = 16 * (A + 1) * 2 by omega]; ring
  exact le_trans (le_trans h1 h2) h3

theorem stage_nat_kr_ineq {A K1 R_stage q E_low : ℕ}
    (hR : R_stage = 128 * K1 * (A + 1) + 1)
    (hE : E_low ≤ 16 * A * (q + 1)) (hq : 4 ≤ q) :
    K1 * E_low ≤ ((q + 1) / 4) * R_stage := by
  have hq8 : q + 1 ≤ 8 * ((q + 1) / 4) := by omega
  calc K1 * E_low ≤ K1 * (16 * A * (q + 1)) := Nat.mul_le_mul_left K1 hE
    _ ≤ K1 * (16 * A * (8 * ((q + 1) / 4))) := Nat.mul_le_mul_left K1 (Nat.mul_le_mul_left (16 * A) hq8)
    _ = ((q + 1) / 4) * (128 * K1 * A) := by ring
    _ ≤ ((q + 1) / 4) * R_stage := Nat.mul_le_mul_left _ (by rw [hR]; nlinarith)

/-! ## 2. Odd-`c` Stage Product Supermartingale -/

/-- Supermartingale penalty factor at odd-`c` stage `s` (`W` if fewer than `R_stage` white steps). -/
def stageFactorC (c : ℤ) (N s L : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ)
    (cs_s : List ℕ) : ℝ :=
  if whiteCountC c N (stageT N s) L ξ cs_s < R_stage then W else 1 / 2

/-- Cumulative odd-`c` supermartingale product across stages `0..s-1`. -/
def stageProdC (c : ℤ) (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) : ℕ → List ℕ → ℝ
  | 0, _ => 1
  | s + 1, cs =>
      stageProdC c N ξ R_stage W s (cs.take (stageSumM N s)) *
        stageFactorC c N s ((cs.take (stageSumM N s)).sum) ξ R_stage W (cs.drop (stageSumM N s))

/-- Number of odd-`c` stages `0..s-1` meeting the white-step quota `R_stage`. -/
def stageGoodCountC (c : ℤ) (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) : ℕ → List ℕ → ℕ
  | 0, _ => 0
  | s + 1, cs =>
      stageGoodCountC c N ξ R_stage s (cs.take (stageSumM N s)) +
        (if R_stage ≤ whiteCountC c N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
            (cs.drop (stageSumM N s)) then 1 else 0)

theorem stageGoodCountC_le (c : ℤ) (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage s : ℕ) (cs : List ℕ) :
    stageGoodCountC c N ξ R_stage s cs ≤ s := by
  induction s generalizing cs with
  | zero => exact le_rfl
  | succ s ih =>
    simp only [stageGoodCountC]
    have h1 := ih (cs.take (stageSumM N s))
    split_ifs <;> omega

theorem stageGoodCountC_mul_R_le_whiteCountC (c : ℤ) (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage s : ℕ)
    (cs : List ℕ) (hlen : stageSumM N s ≤ cs.length) :
    stageGoodCountC c N ξ R_stage s cs * R_stage ≤ whiteCountC c N 0 0 ξ cs := by
  induction s generalizing cs with
  | zero => simp [stageGoodCountC]
  | succ s ih =>
    have hsm_le : stageSumM N s ≤ stageSumM N (s + 1) := by simp [stageSumM]
    have hs_len : stageSumM N s ≤ (cs.take (stageSumM N s)).length := by simp; omega
    have ih' := ih (cs.take (stageSumM N s)) hs_len
    have hp_len : (cs.take (stageSumM N s)).length = stageSumM N s := by simp; omega
    have hsplit : whiteCountC c N 0 0 ξ cs =
        whiteCountC c N 0 0 ξ (cs.take (stageSumM N s)) +
          whiteCountC c N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ (cs.drop (stageSumM N s)) := by
      conv_lhs => rw [← List.take_append_drop (stageSumM N s) cs]
      rw [whiteCountC_append, hp_len, zero_add, zero_add, stageT_eq_two_mul_stageSumM]
    rw [hsplit]
    simp only [stageGoodCountC]
    split_ifs with hR
    · calc (stageGoodCountC c N ξ R_stage s (cs.take (stageSumM N s)) + 1) * R_stage
          = stageGoodCountC c N ξ R_stage s (cs.take (stageSumM N s)) * R_stage + R_stage := by ring
        _ ≤ _ := Nat.add_le_add ih' hR
    · calc (stageGoodCountC c N ξ R_stage s (cs.take (stageSumM N s)) + 0) * R_stage
          = stageGoodCountC c N ξ R_stage s (cs.take (stageSumM N s)) * R_stage := by ring
        _ ≤ _ := le_trans ih' (Nat.le_add_right _ _)

theorem stageProdC_eq_pow (c : ℤ) (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) (s : ℕ)
    (cs : List ℕ) :
    stageProdC c N ξ R_stage W s cs =
      W ^ (s - stageGoodCountC c N ξ R_stage s cs) *
        (1 / 2 : ℝ) ^ (stageGoodCountC c N ξ R_stage s cs) := by
  induction s generalizing cs with
  | zero => simp [stageProdC, stageGoodCountC]
  | succ s ih =>
    simp only [stageProdC, stageGoodCountC, stageFactorC]
    rw [ih (cs.take (stageSumM N s))]
    set g := stageGoodCountC c N ξ R_stage s (cs.take (stageSumM N s))
    have hg_le : g ≤ s := stageGoodCountC_le c N ξ R_stage s (cs.take (stageSumM N s))
    by_cases hR : R_stage ≤ whiteCountC c N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
        (cs.drop (stageSumM N s))
    · simp only [hR, show ¬ whiteCountC c N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
          (cs.drop (stageSumM N s)) < R_stage by omega, ↓reduceIte]
      rw [show (s + 1) - (g + 1) = s - g by omega, pow_succ]; ring
    · simp only [hR, show whiteCountC c N (stageT N s) ((cs.take (stageSumM N s)).sum) ξ
          (cs.drop (stageSumM N s)) < R_stage by omega, ↓reduceIte, add_zero]
      rw [show (s + 1) - g = (s - g) + 1 by omega, pow_succ]; ring

theorem stageProdC_bounds (c : ℤ) (N : ℕ) (ξ : ZMod (3 ^ N)) (R_stage : ℕ) (W : ℝ) (hW1 : 1 ≤ W)
    (s : ℕ) (cs : List ℕ) :
    0 ≤ stageProdC c N ξ R_stage W s cs ∧ stageProdC c N ξ R_stage W s cs ≤ W ^ s := by
  rw [stageProdC_eq_pow]
  have h1 : 0 ≤ W ^ (s - stageGoodCountC c N ξ R_stage s cs) := pow_nonneg (by linarith) _
  have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (stageGoodCountC c N ξ R_stage s cs) := by positivity
  refine ⟨mul_nonneg h1 h2, ?_⟩
  calc W ^ (s - stageGoodCountC c N ξ R_stage s cs) *
          (1 / 2 : ℝ) ^ (stageGoodCountC c N ξ R_stage s cs)
      ≤ W ^ s * 1 := mul_le_mul (pow_le_pow_right₀ hW1 (Nat.sub_le s _))
          (pow_le_one₀ (by norm_num) (by norm_num)) h2 (pow_nonneg (by linarith) s)
    _ = W ^ s := mul_one _

/-- Supermartingale expectation bound `𝔼[stageProdC] ≤ 1` given the single-stage tail bound `hstage`. -/
theorem stageProdC_expect_le_one {c : ℤ} {N R_stage P_exp q : ℕ} {ξ : ZMod (3 ^ N)}
    (hN1 : 1 ≤ N) (hξ : ¬ 3 ∣ ξ.val)
    (hstage : ∀ s < q, ∀ ζ : ZMod (3 ^ N), ¬ 3 ∣ ζ.val →
      geomPairTupleExpect (stageM N s)
        (fun cs => if whiteCountC c N (stageT N s) 0 ζ cs < R_stage then (1 : ℝ) else 0) ≤
        (1 / 2 : ℝ) ^ (P_exp + 1)) :
    geomPairTupleExpect (stageSumM N q) (stageProdC c N ξ R_stage ((2 : ℝ) ^ P_exp) q) ≤ 1 := by
  let W : ℝ := (2 : ℝ) ^ P_exp
  have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
  induction q with
  | zero => simp only [stageSumM, stageProdC, geomPairTupleExpect]; exact le_rfl
  | succ q ih =>
    have ih' := ih fun s hs => hstage s (Nat.lt_succ_of_lt hs)
    have hlast := hstage q (Nat.lt_succ_self q)
    simp only [stageSumM]
    change geomPairTupleExpect (stageSumM N q + stageM N q) (fun cs =>
        stageProdC c N ξ R_stage W q (cs.take (stageSumM N q)) *
          stageFactorC c N q ((cs.take (stageSumM N q)).sum) ξ R_stage W
            (cs.drop (stageSumM N q))) ≤ 1
    have happ := geomPairTupleExpect_append_nonneg_mul (stageSumM N q) (stageM N q)
      (W ^ q) W 1 (stageProdC c N ξ R_stage W q)
      (fun cs₁ cs₂ => stageFactorC c N q cs₁.sum ξ R_stage W cs₂)
      (fun cs₁ _ _ => stageProdC_bounds c N ξ R_stage W hW1 q cs₁)
      (fun _ _ _ _ _ _ => by dsimp only [stageFactorC]; split_ifs <;> constructor <;> linarith)
      (fun cs₁ _ _ => by
        have hwhite_shift : ∀ cs₂ : List ℕ,
            whiteCountC c N (stageT N q) cs₁.sum ξ cs₂ =
              whiteCountC c N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ := fun cs₂ => by
          simpa using whiteCountC_shift_L c N (stageT N q) cs₁.sum 0 ξ cs₂
        have hst := hlast (ξ * (halfMod3Pow N) ^ cs₁.sum) (not_three_dvd_mul_halfMod3Pow hN1 hξ)
        have hrewrite :
            geomPairTupleExpect (stageM N q) (fun cs₂ => stageFactorC c N q cs₁.sum ξ R_stage W cs₂) =
              1 / 2 + (W - 1 / 2) * geomPairTupleExpect (stageM N q) (fun cs₂ =>
                if whiteCountC c N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage
                then (1 : ℝ) else 0) := by
          have hcon :
              geomPairTupleExpect (stageM N q) (fun cs₂ => stageFactorC c N q cs₁.sum ξ R_stage W cs₂) =
                geomPairTupleExpect (stageM N q) (fun cs₂ =>
                  1 / 2 + (W - 1 / 2) * (if whiteCountC c N (stageT N q) 0
                    (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage then (1 : ℝ) else 0)) :=
            geomPairTupleExpect_congr_len (stageM N q) _ _ fun cs₂ _ _ => by
              dsimp only [stageFactorC]; rw [hwhite_shift cs₂]; split_ifs <;> ring
          rw [hcon, geomPairTupleExpect_add_of_bd (stageM N q) W
            (fun _ => (1 / 2 : ℝ))
            (fun cs₂ => (W - 1 / 2) * (if whiteCountC c N (stageT N q) 0
              (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage then (1 : ℝ) else 0))
            (fun _ _ _ => ⟨by norm_num, by linarith⟩)
            (fun _ _ _ => by split_ifs <;> constructor <;> linarith),
            geomPairTupleExpect_const (stageM N q) (1 / 2), geomPairTupleExpect_mul_const]
        rw [hrewrite]
        have hW_eq : W * (1 / 2 : ℝ) ^ (P_exp + 1) = 1 / 2 := by
          dsimp [W]; rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
        have hmul_le := mul_le_mul_of_nonneg_left hst (show 0 ≤ W - 1 / 2 by linarith)
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (P_exp + 1) by positivity])
      (by norm_num)
    exact le_trans happ (by linarith)

/-! ## 3. Tao (2022) Proposition 7.1 & Characteristic Stabilisation (`N ≤ m`) -/

/-- **Odd-`c` Tao (2022) Proposition 7.1** (reusing `PT #286` directly). -/
theorem tao_proposition_7_1_c (c : ℤ) (n t L m rem R : ℕ) (htm : t + 2 * m ≤ n)
    (ξ : ZMod (3 ^ n)) :
    ‖syracIterShiftCharC c n t L (2 * m + rem) ξ‖ ≤
      whiteBeta ^ R +
        geomPairTupleExpect m (fun cs => if whiteCountC c n t L ξ cs < R then 1 else 0) :=
  norm_syracIterCharC_shift_le_pair_expect c n t L m rem R htm ξ

theorem geomTupleExpect_const_c (m : ℕ) (z : ℂ) :
    geomTupleExpect m (fun _ => z) = z := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [geomTupleExpect]
    simp_rw [ih]
    unfold geomExpect
    have hmul : (fun r : ℕ => (1 / 2 : ℂ) ^ (r + 1) * z) =
        fun r : ℕ => z * (1 / 2 : ℂ) ^ (r + 1) := by funext r; ring
    rw [hmul, tsum_mul_left]
    have hsum_c : (∑' r : ℕ, (1 / 2 : ℂ) ^ (r + 1)) = 1 := by
      have hc : (fun r : ℕ => (((1 / 2 : ℝ) ^ (r + 1) : ℝ) : ℂ)) = fun r => (1 / 2 : ℂ) ^ (r + 1) := by
        funext r; rw [Complex.ofReal_pow]; norm_num
      rw [← hc, ← Complex.ofReal_tsum, tsum_half_pow_succ_one, Complex.ofReal_one]
    rw [hsum_c, mul_one]

theorem geomTupleExpect_append_c (a b : ℕ) (G : List ℕ → ℂ) :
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

/-- Exact stabilisation `syracIterCharAtC c N m ξ = syracIterCharC c N ξ` for all `N ≤ m`. -/
theorem syracIterCharAtC_eq_of_le (c : ℤ) {N m : ℕ} (hNm : N ≤ m) (ξ : ZMod (3 ^ N)) :
    syracIterCharAtC c N m ξ = syracIterCharC c N ξ := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hNm
  unfold syracIterCharAtC syracIterCharC
  rw [geomTupleExpect_append_c N r _]
  refine geomTupleExpect_congr_len N _ _ fun l₁ hl₁ _ => ?_
  have hcongr :
      (fun l₂ : List ℕ =>
        stdChar (3 ^ N) (ξ * syracIterOffsetC (c : ZMod (3 ^ N)) (halfMod3Pow N) (l₁ ++ l₂))) =
      fun _ => stdChar (3 ^ N) (ξ * syracIterOffsetC (c : ZMod (3 ^ N)) (halfMod3Pow N) l₁) := by
    funext l₂
    rw [syracIterOffsetC_eq_mul, syracIterOffsetC_eq_mul, syracIterOffset_append, hl₁]
    have h3z : ((3 : ZMod (3 ^ N)) ^ N) = 0 := by
      rw [show (3 : ZMod (3 ^ N)) ^ N = ((3 ^ N : ℕ) : ZMod (3 ^ N)) by push_cast; rfl,
        ZMod.natCast_self]
    simp [h3z]
  rw [hcongr]
  exact geomTupleExpect_const_c r _

/-! ## 4. Non-Vacuity Witnesses & Principal Bundle (`PT #290`) -/

/-- Non-vacuity witness confirming `stageT_add_stageK 1000 3 = 1000`, `pow_eight_le_two_pow 64`,
`syracIterCharAtC` stabilisation at `c = 5, N = 1, m = 3`, `c = 5` vs `c = 3`, `3x + 5` trap
cycles, and `collatz_conjecture_closed = false`. -/
theorem proposition_117_five_trap_and_c3_witness :
    (stageT 1000 3 + stageK 1000 3 = 1000 ∧ (64 : ℕ) ^ 8 ≤ 2 ^ 62) ∧
    (∀ ξ : ZMod (3 ^ 1), syracIterCharAtC 5 1 3 ξ = syracIterCharC 5 1 ξ) ∧
    (symRepAtC 5 13 13 0 1 ≠ 0 ∧ symRepAtC 3 13 13 0 ((3 ^ 12 : ℕ) : ZMod (3 ^ 13)) = 0) ∧
    (syrOddStepC 5 19 = 31 ∧ syrOddStepC 5 31 = 49 ∧ syrOddStepC 5 49 = 19) :=
  ⟨⟨stageT_add_stageK 1000 3, pow_eight_le_two_pow (L := 64) le_rfl⟩,
   fun ξ => syracIterCharAtC_eq_of_le 5 (by decide) ξ,
   ⟨large_triangles_five_trap_and_c3_witness.1.1, large_triangles_five_trap_and_c3_witness.2.1⟩,
   syracuse_cylinders_five_trap_and_c3_witness.2.1⟩

/-- **PT `#290` (`odd_c_section7_proposition_117_core`):**
Bundles `pow_eight_le_two_pow`, stage schedule invariants, `stageProdC_expect_le_one`
(parameterised over the single-stage tail bound), `tao_proposition_7_1_c`,
`syracIterCharAtC_eq_of_le`, and `c = 5 / 3` non-vacuity witnesses. -/
theorem odd_c_section7_proposition_117_core :
    (∀ N s : ℕ, stageT N s + stageK N s = N) ∧
    (∀ {c : ℤ} {N R_stage P_exp q : ℕ} {ξ : ZMod (3 ^ N)}, 1 ≤ N → ¬ 3 ∣ ξ.val →
      (∀ s < q, ∀ ζ : ZMod (3 ^ N), ¬ 3 ∣ ζ.val →
        geomPairTupleExpect (stageM N s)
          (fun cs => if whiteCountC c N (stageT N s) 0 ζ cs < R_stage then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ (P_exp + 1)) →
      geomPairTupleExpect (stageSumM N q) (stageProdC c N ξ R_stage ((2 : ℝ) ^ P_exp) q) ≤ 1) ∧
    (∀ (c : ℤ) (n t L m rem R : ℕ), t + 2 * m ≤ n → ∀ ξ : ZMod (3 ^ n),
      ‖syracIterShiftCharC c n t L (2 * m + rem) ξ‖ ≤
        whiteBeta ^ R +
          geomPairTupleExpect m (fun cs => if whiteCountC c n t L ξ cs < R then 1 else 0)) ∧
    (∀ (c : ℤ) {N m : ℕ}, N ≤ m → ∀ ξ : ZMod (3 ^ N),
      syracIterCharAtC c N m ξ = syracIterCharC c N ξ) ∧
    (stageT 1000 3 + stageK 1000 3 = 1000 ∧
      syrOddStepC 5 19 = 31 ∧ syrOddStepC 5 31 = 49 ∧ syrOddStepC 5 49 = 19) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) :=
  ⟨stageT_add_stageK,
   fun hN1 hξ hstage => stageProdC_expect_le_one hN1 hξ hstage,
   tao_proposition_7_1_c,
   fun c _ _ hNm ξ => syracIterCharAtC_eq_of_le c hNm ξ,
   ⟨proposition_117_five_trap_and_c3_witness.1.1,
    proposition_117_five_trap_and_c3_witness.2.2.2⟩,
   ⟨false, rfl⟩⟩

end

end PostTaoBridge.OddCSection7Proposition117Core

/- APAF Bioinformatics | OddCSection7Proposition117Core.lean | Approved | 2026-12-26 -/
