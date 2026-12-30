/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.Section7SubDoubleExpProp73
import CollatzAnalytic.Section7Proposition117
import CollatzAnalytic.TwistedProposition117

/-!
# `CollatzAnalytic.Section7SubDoubleExpProp117`

Proves the sub-doubly-exponential uniform twisted Proposition 1.17 (`SB #726`):
`‖syracTwistedCharAt θ N m ξ‖ ≤ exp(c₀ * A^(5/2)) * N^(-A)` uniformly over all
`A ≥ 1`, `1 ≤ N`, `N - m ≤ stageK N (⌊log₂ N / 16⌋)`, primitive `¬ 3 ∣ ξ.val`,
and all twists `θ : ℝ`.

Re-exports `stage_whiteCount_prob_bound_gen` from `Section7SubDoubleExpProp73`.
Zero `MeasureTheory`, zero `sorryAx`, zero `native_decide`, zero `maxHeartbeats`,
and zero legacy hub imports (`#613`/`#614`/`#689`).
-/

namespace CollatzAnalytic

open scoped BigOperators
open Filter Topology CollatzLean
noncomputable section
open Classical

/-- Sub-doubly-exponential quantitative twisted `3`-adic Fourier decay (`C_out(A) ≤ exp(c₀ * A^(5/2))`). -/
def SubDoubleExpTwistedFourierDecay : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℕ, 1 ≤ A → ∀ N m : ℕ, 1 ≤ N → N ≤ m →
    ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ,
      ‖syracTwistedCharAt θ N m ξ‖ ≤
        Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) * (N : ℝ) ^ (-(A : ℝ))

private theorem pow_4m3_six_le_two_pow {m : ℕ} (hm : 64 ≤ m) : (4 * m + 3) ^ 6 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h10 : 10 * (4 * (m + 1) + 3) ≤ 11 * (4 * m + 3) := by omega
    have h11 : (11 : ℕ) ^ 6 < 2 * 10 ^ 6 := by decide
    have hstep : 10 ^ 6 * (4 * (m + 1) + 3) ^ 6 ≤ 10 ^ 6 * 2 ^ (m + 1) := by
      calc 10 ^ 6 * (4 * (m + 1) + 3) ^ 6 = (10 * (4 * (m + 1) + 3)) ^ 6 := by ring
        _ ≤ (11 * (4 * m + 3)) ^ 6 := Nat.pow_le_pow_left h10 6
        _ = 11 ^ 6 * (4 * m + 3) ^ 6 := by ring
        _ ≤ (2 * 10 ^ 6) * (4 * m + 3) ^ 6 := Nat.mul_le_mul_right _ h11.le
        _ ≤ (2 * 10 ^ 6) * 2 ^ m := Nat.mul_le_mul_left _ ih
        _ = 10 ^ 6 * 2 ^ (m + 1) := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_left hstep (by decide)

private theorem subde_pow_eight_le_two_pow {L : ℕ} (hL : 64 ≤ L) : L ^ 8 ≤ 2 ^ (L - 2) := by
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ L hL ih =>
    have h12 : 12 * (L + 1) ≤ 13 * L := by omega
    have h13 : (13 : ℕ) ^ 8 < 2 * 12 ^ 8 := by decide
    have hsub : L + 1 - 2 = (L - 2) + 1 := by omega
    have hstep : 12 ^ 8 * (L + 1) ^ 8 ≤ 12 ^ 8 * 2 ^ (L + 1 - 2) := by
      calc 12 ^ 8 * (L + 1) ^ 8 = (12 * (L + 1)) ^ 8 := by ring
        _ ≤ (13 * L) ^ 8 := Nat.pow_le_pow_left h12 8
        _ = 13 ^ 8 * L ^ 8 := by ring
        _ ≤ (2 * 12 ^ 8) * L ^ 8 := Nat.mul_le_mul_right _ h13.le
        _ ≤ (2 * 12 ^ 8) * 2 ^ (L - 2) := Nat.mul_le_mul_left _ ih
        _ = 12 ^ 8 * 2 ^ ((L - 2) + 1) := by rw [pow_succ']; ring
        _ = 12 ^ 8 * 2 ^ (L + 1 - 2) := by rw [hsub]
    exact Nat.le_of_mul_le_mul_left hstep (by decide)

private theorem subde_cancel_two_pow {a b : ℕ} (hab : a ≤ b) :
    (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b = (1 / 2 : ℝ) ^ (b - a) := by
  have hc : (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a = 1 := by rw [← mul_pow]; norm_num
  have hb : b = a + (b - a) := by omega
  calc (2 : ℝ) ^ a * (1 / 2 : ℝ) ^ b
      = (2 : ℝ) ^ a * ((1 / 2 : ℝ) ^ a * (1 / 2 : ℝ) ^ (b - a)) := by
          conv_lhs => rw [hb]
          rw [pow_add]
    _ = ((2 : ℝ) ^ a * (1 / 2 : ℝ) ^ a) * (1 / 2 : ℝ) ^ (b - a) := by ring
    _ = (1 / 2 : ℝ) ^ (b - a) := by rw [hc, one_mul]

private theorem subde_exp_neg_le_half_pow {x : ℝ} {n : ℕ} (h : (n : ℝ) ≤ x) :
    Real.exp (-x) ≤ (1 / 2 : ℝ) ^ n := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hm1 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2e
  calc Real.exp (-x) ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (-1)) ^ n := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (Real.exp_pos (-1)).le hm1 n

private theorem subde_stage_prob_rhs_le
    {m_s k_s L₂ B_skip C_max S_log K_ep P_exp E_S E_q : ℕ}
    (hms_le : m_s ≤ k_s) (hk_lt : k_s < 2 ^ (Nat.log 2 k_s + 1))
    (hL2_eq : L₂ = Nat.log 2 k_s + 2) (hL2_big : 3200 ≤ L₂)
    (hC_eq : C_max = 8 * L₂) (hS_eq : S_log = 2 ^ E_S) (hEq_eq : E_q = E_S / 4)
    (hB_eq : B_skip = P_exp + 3) (hKep_L2 : K_ep ≤ L₂) (hc1_L2 : Nat.ceil c1_710 + 1 ≤ L₂)
    (hL2_6 : L₂ ^ 6 ≤ 2 ^ (2 * E_q)) (hP_ES : P_exp + 9 + Nat.ceil c1_710 ≤ E_S / 2)
    (hP_L2 : P_exp + 5 ≤ L₂) :
    (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) +
        2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) +
        (1 / 2 : ℝ) ^ B_skip +
        (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
          (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
            c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤
      (1 / 2 : ℝ) ^ (P_exp + 1) := by
  have hk_lt_2L2 : k_s < 2 ^ (L₂ - 1) := by rwa [show L₂ - 1 = Nat.log 2 k_s + 1 by omega]
  have hms_lt : (m_s : ℝ) ≤ (2 : ℝ) ^ L₂ := by
    exact_mod_cast le_trans hms_le (le_trans hk_lt_2L2.le (Nat.pow_le_pow_right (by decide) (by omega)))
  have ht1 : (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have h45 : (4 / 5 : ℝ) ^ C_max ≤ (1 / 2 : ℝ) ^ (2 * L₂) := by
      rw [hC_eq, show 8 * L₂ = 4 * (2 * L₂) by ring, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hm4 : (m_s : ℝ) * 4 ≤ (2 : ℝ) ^ (L₂ + 2) := by
      calc (m_s : ℝ) * 4 ≤ (2 : ℝ) ^ L₂ * 4 := mul_le_mul_of_nonneg_right hms_lt (by norm_num)
        _ = (2 : ℝ) ^ (L₂ + 2) := by rw [pow_add]; norm_num
    calc (m_s : ℝ) * (4 * (4 / 5 : ℝ) ^ C_max) = ((m_s : ℝ) * 4) * (4 / 5 : ℝ) ^ C_max := by ring
      _ ≤ (2 : ℝ) ^ (L₂ + 2) * (1 / 2 : ℝ) ^ (2 * L₂) := mul_le_mul hm4 h45 (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) ^ (L₂ - 2) := by
          rw [subde_cancel_two_pow (by omega : L₂ + 2 ≤ 2 * L₂), show 2 * L₂ - (L₂ + 2) = L₂ - 2 by omega]
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht2 : 2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800) ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by
    have hm2 : 2 * (m_s : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * L₂ + 1) := by
      calc 2 * (m_s : ℝ) ^ 2 ≤ 2 * ((2 : ℝ) ^ L₂) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hms_lt 2) (by norm_num)
        _ = (2 : ℝ) ^ (2 * L₂ + 1) := by rw [← pow_mul, mul_comm L₂ 2, pow_succ']
    have hexp : Real.exp (-((L₂ : ℝ) ^ 2) / 800) ≤ (1 / 2 : ℝ) ^ (4 * L₂) := by
      rw [show -((L₂ : ℝ) ^ 2) / 800 = -((L₂ : ℝ) ^ 2 / 800) by ring]
      exact subde_exp_neg_le_half_pow (by
        have : (3200 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast hL2_big
        push_cast; nlinarith)
    calc 2 * ((m_s : ℝ) ^ 2) * Real.exp (-((L₂ : ℝ) ^ 2) / 800)
        ≤ (2 : ℝ) ^ (2 * L₂ + 1) * (1 / 2 : ℝ) ^ (4 * L₂) :=
          mul_le_mul hm2 hexp (Real.exp_pos _).le (by positivity)
      _ = (1 / 2 : ℝ) ^ (2 * L₂ - 1) := by
          rw [subde_cancel_two_pow (by omega : 2 * L₂ + 1 ≤ 4 * L₂), show 4 * L₂ - (2 * L₂ + 1) = 2 * L₂ - 1 by omega]
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht3 : (1 / 2 : ℝ) ^ B_skip ≤ (1 / 2 : ℝ) ^ (P_exp + 3) := by rw [hB_eq]
  have ht4a : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) ≤
      (1 / 2 : ℝ) ^ (P_exp + 4) := by
    have hKep_r : (K_ep : ℝ) ≤ L₂ := by exact_mod_cast hKep_L2
    have hc1_r : c1_710 ≤ ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil c1_710]
    have hnum : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ))) ≤
        32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6 := by
      rw [hC_eq]; push_cast
      have := c1_710_pos
      calc (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (8 * (L₂ : ℝ))))
          ≤ (L₂ : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
              (4 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * ((L₂ : ℝ) * (8 * (L₂ : ℝ)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hKep_r 2) (by positivity))
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc1_r (by norm_num)) (by positivity))
              (by positivity) (by positivity)
        _ = 32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6 := by ring
        _ = 32 * ((Nat.ceil c1_710 : ℝ) + 1) * (L₂ : ℝ) ^ 6 := by rw [Nat.cast_add, Nat.cast_one]
    have hnat_bd : 32 * (Nat.ceil c1_710 + 1) * L₂ ^ 6 * 2 ^ (P_exp + 4) ≤ 2 ^ E_S := by
      have hceil_p : Nat.ceil c1_710 + 1 ≤ 2 ^ Nat.ceil c1_710 := by
        have := Nat.lt_two_pow_self (n := Nat.ceil c1_710); omega
      calc 32 * (Nat.ceil c1_710 + 1) * L₂ ^ 6 * 2 ^ (P_exp + 4)
          = (32 * (Nat.ceil c1_710 + 1) * 2 ^ (P_exp + 4)) * L₂ ^ 6 := by ring
        _ ≤ (2 ^ 5 * 2 ^ Nat.ceil c1_710 * 2 ^ (P_exp + 4)) * 2 ^ (2 * E_q) :=
            Nat.mul_le_mul (by gcongr; decide) hL2_6
        _ = 2 ^ (P_exp + 9 + Nat.ceil c1_710 + 2 * E_q) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
        _ ≤ 2 ^ E_S := Nat.pow_le_pow_right (by decide) (by omega)
    have hS_pos : (0 : ℝ) < (S_log : ℝ) := by rw [hS_eq]; positivity
    have hmul_r : 32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6 ≤
        (1 / 2 : ℝ) ^ (P_exp + 4) * (S_log : ℝ) := by
      have h1 : (32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6) * (2 : ℝ) ^ (P_exp + 4) ≤ (S_log : ℝ) := by
        rw [hS_eq]; exact_mod_cast hnat_bd
      have hc : (2 : ℝ) ^ (P_exp + 4) * (1 / 2 : ℝ) ^ (P_exp + 4) = 1 := by rw [← mul_pow]; norm_num
      calc 32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6
          = ((32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6) * (2 : ℝ) ^ (P_exp + 4)) *
              (1 / 2 : ℝ) ^ (P_exp + 4) := by
              rw [show (32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6) * (2 : ℝ) ^ (P_exp + 4) *
                  (1 / 2 : ℝ) ^ (P_exp + 4) =
                (32 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) * (L₂ : ℝ) ^ 6) *
                  ((2 : ℝ) ^ (P_exp + 4) * (1 / 2 : ℝ) ^ (P_exp + 4)) by ring, hc, mul_one]
        _ ≤ (S_log : ℝ) * (1 / 2 : ℝ) ^ (P_exp + 4) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (1 / 2 : ℝ) ^ (P_exp + 4) * (S_log : ℝ) := by ring
    rw [show (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ)) =
        ((K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)))) / (S_log : ℝ) by ring,
      div_le_iff₀ hS_pos]
    exact le_trans hnum hmul_r
  have ht4b : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤
      (1 / 2 : ℝ) ^ (P_exp + 4) := by
    have hKL_c1 : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1_710 ≤ (2 : ℝ) ^ L₂ := by
      have h1 : K_ep ^ 2 * L₂ ^ 2 * (Nat.ceil c1_710 + 1) ≤ L₂ ^ 8 := by
        calc K_ep ^ 2 * L₂ ^ 2 * (Nat.ceil c1_710 + 1)
            ≤ L₂ ^ 2 * L₂ ^ 2 * L₂ := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hKep_L2 2)) hc1_L2
          _ = L₂ ^ 5 := by ring
          _ ≤ L₂ ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
      have h2 := le_trans h1 (le_trans (subde_pow_eight_le_two_pow (by omega))
        (Nat.pow_le_pow_right (by decide) (by omega : L₂ - 2 ≤ L₂)))
      have hc1_r : c1_710 ≤ ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil c1_710]
      calc (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1_710
          ≤ (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * ((Nat.ceil c1_710 + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hc1_r (by positivity)
        _ ≤ (2 : ℝ) ^ L₂ := by exact_mod_cast h2
    have hexp : Real.exp (-((L₂ : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ (5 * L₂) :=
      subde_exp_neg_le_half_pow (by
        have : (5 : ℝ) ≤ (L₂ : ℝ) := by exact_mod_cast (by omega : 5 ≤ L₂)
        push_cast; nlinarith)
    calc (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * (c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2)))
        = (((K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 * c1_710) * (2 : ℝ) ^ (2 * L₂)) * Real.exp (-((L₂ : ℝ) ^ 2)) := by ring
      _ ≤ ((2 : ℝ) ^ L₂ * (2 : ℝ) ^ (2 * L₂)) * (1 / 2 : ℝ) ^ (5 * L₂) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hKL_c1 (by positivity)) hexp (Real.exp_pos _).le (by positivity)
      _ = (2 : ℝ) ^ (3 * L₂) * (1 / 2 : ℝ) ^ (5 * L₂) := by rw [← pow_add, show L₂ + 2 * L₂ = 3 * L₂ by omega]
      _ = (1 / 2 : ℝ) ^ (2 * L₂) := by
          rw [subde_cancel_two_pow (by omega : 3 * L₂ ≤ 5 * L₂), show 5 * L₂ - 3 * L₂ = 2 * L₂ by omega]
      _ ≤ (1 / 2 : ℝ) ^ (P_exp + 4) := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have ht4 : (K_ep : ℝ) ^ 2 * (L₂ : ℝ) ^ 2 *
        (4 * c1_710 * ((L₂ : ℝ) * (C_max : ℝ)) / (S_log : ℝ) +
          c1_710 * (2 : ℝ) ^ (2 * L₂) * Real.exp (-((L₂ : ℝ) ^ 2))) ≤
      (1 / 2 : ℝ) ^ (P_exp + 3) := by
    rw [mul_add]
    have hs : (1 / 2 : ℝ) ^ (P_exp + 4) + (1 / 2 : ℝ) ^ (P_exp + 4) = (1 / 2 : ℝ) ^ (P_exp + 3) := by
      rw [show P_exp + 4 = (P_exp + 3) + 1 by omega, pow_succ']; norm_num; ring
    linarith
  have hs4 : 4 * ((1 / 2 : ℝ) ^ (P_exp + 3)) = (1 / 2 : ℝ) ^ (P_exp + 1) := by
    rw [show P_exp + 3 = (P_exp + 1) + 2 by omega, pow_add]; norm_num; ring
  linarith

private def subdeEMin (P_exp r : ℕ) : ℕ :=
  max (max 256 (kc710 + 2))
    (max (2 * (P_exp + 10 + Nat.ceil c1_710)) (24 * (Nat.log 2 r + 2)))

private def subdeLCut (K_ep P_exp r : ℕ) : ℕ :=
  max (max 3200 (max K_ep (Nat.ceil c1_710 + 2))) (r * subdeEMin P_exp r)

/-- Decoupled stage white-count tail bound achieving `≤ (1 / 2)^(P_exp + 1)` once
`subdeLCut K_ep P_exp r ≤ Nat.log 2 k_s + 2`, yielding sub-doubly-exponential `C_out(A)`. -/
private theorem stage_whiteCount_subde_le_inv_two_pow
    {N t_s L₀ m_s k_s R_stage P_exp : ℕ}
    {ξ : ZMod (3 ^ N)} (hξ : ¬ 3 ∣ ξ.val)
    (hkt : t_s + k_s = N) (hms_eq : m_s = (99 * k_s) / 200) (hR1 : 1 ≤ R_stage)
    (hL_cut : let B_skip := P_exp + 3; let K_ep := 4 + 4 * R_stage + B_skip;
      let r := 4 * (Nat.sqrt (32 * K_ep) + 2);
      subdeLCut K_ep P_exp r ≤ Nat.log 2 k_s + 2) :
    geomPairTupleExpect m_s
        (fun cs => if whiteCount N t_s L₀ ξ cs < R_stage then (1 : ℝ) else 0) ≤
      (1 / 2 : ℝ) ^ (P_exp + 1) := by
  let L₂ : ℕ := Nat.log 2 k_s + 2
  let B_skip : ℕ := P_exp + 3
  let K_ep : ℕ := 4 + 4 * R_stage + B_skip
  let u_star : ℕ := Nat.sqrt (32 * K_ep) + 1
  let r : ℕ := 4 * (u_star + 1)
  let E_S : ℕ := L₂ / r
  let E_q : ℕ := E_S / 4
  let C_max : ℕ := 8 * L₂
  let S_log : ℕ := 2 ^ E_S
  let B : ℕ := 16 * K_ep * C_max * S_log
  have hL_cut' : subdeLCut K_ep P_exp r ≤ L₂ := by
    dsimp only [L₂, B_skip, K_ep, r, u_star] at hL_cut ⊢
    exact hL_cut
  have hcut1 : max 3200 (max K_ep (Nat.ceil c1_710 + 2)) ≤ L₂ :=
    le_trans (le_max_left _ _) hL_cut'
  have hcut2 : r * subdeEMin P_exp r ≤ L₂ :=
    le_trans (le_max_right _ _) hL_cut'
  have hL2_3200 : 3200 ≤ L₂ := le_trans (le_max_left _ _) hcut1
  have hKep_L2 : K_ep ≤ L₂ := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hcut1)
  have hc1_L2 : Nat.ceil c1_710 + 1 ≤ L₂ := by
    have := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hcut1); omega
  have hES_ge : subdeEMin P_exp r ≤ E_S :=
    (Nat.le_div_iff_mul_le (by dsimp [r]; omega)).mpr (by rw [mul_comm]; exact hcut2)
  have hES_256 : 256 ≤ E_S := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hES_ge)
  have hES_kc : kc710 + 2 ≤ E_S := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hES_ge)
  have hES_P : 2 * (P_exp + 10 + Nat.ceil c1_710) ≤ E_S :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hES_ge)
  have hES_r : 24 * (Nat.log 2 r + 2) ≤ E_S :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hES_ge)
  have hES_le_4Eq : E_S ≤ 4 * E_q + 3 := by dsimp [E_q]; omega
  have hEq_ge_64 : 64 ≤ E_q := by dsimp [E_q]; omega
  have hEq_ge_6r : 6 * (Nat.log 2 r + 2) ≤ E_q := by dsimp [E_q]; omega
  have hS_ge : max 2 kc710 ≤ S_log := by
    have hlt : E_S ≤ 2 ^ E_S := Nat.lt_two_pow_self.le; omega
  have hL2_kc : max 1000 kc710 ≤ L₂ := by
    have : E_S ≤ L₂ := Nat.div_le_self L₂ r; omega
  have hk_ne : k_s ≠ 0 := by intro hk0; subst hk0; simp [L₂] at hL2_3200
  have h2pow_k : 2 ^ (L₂ - 2) ≤ k_s := by
    change 2 ^ Nat.log 2 k_s ≤ k_s; exact Nat.pow_log_le_self 2 hk_ne
  have hpow8_k : L₂ ^ 8 ≤ k_s := le_trans (subde_pow_eight_le_two_pow (by omega)) h2pow_k
  have hk_big : 20000 ≤ k_s := by
    have h1 : 3200 ^ 8 ≤ L₂ ^ 8 := Nat.pow_le_pow_left hL2_3200 8
    exact le_trans (by decide : 20000 ≤ 3200 ^ 8) (le_trans h1 hpow8_k)
  have hu_gt : 32 * K_ep < u_star ^ 2 := by
    simpa [u_star, sq] using Nat.lt_succ_sqrt (32 * K_ep)
  have hL2_6 : L₂ ^ 6 ≤ 2 ^ (2 * E_q) := by
    have hES6 : E_S ^ 6 ≤ 2 ^ E_q :=
      le_trans (Nat.pow_le_pow_left hES_le_4Eq 6)
        (pow_4m3_six_le_two_pow hEq_ge_64)
    have h2r_lt : 2 * r ≤ 2 ^ (Nat.log 2 r + 2) := by
      have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) r
      have h2 := Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)
      rw [← pow_succ'] at h2
      exact h2.le
    have h2r6 : (2 * r) ^ 6 ≤ 2 ^ E_q := by
      calc (2 * r) ^ 6 ≤ (2 ^ (Nat.log 2 r + 2)) ^ 6 := Nat.pow_le_pow_left h2r_lt 6
        _ = 2 ^ (6 * (Nat.log 2 r + 2)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ E_q := Nat.pow_le_pow_right (by decide) hEq_ge_6r
    have hL2_lt : L₂ ≤ 2 * r * E_S := by
      have hdiv : L₂ < r * (E_S + 1) := by
        have h1 := Nat.lt_div_mul_add (a := L₂) (by dsimp [r]; omega : 0 < r)
        dsimp [E_S]
        calc L₂ < L₂ / r * r + r := h1
          _ = r * (L₂ / r + 1) := by ring
      have hre : r * (E_S + 1) ≤ 2 * r * E_S :=
        (Nat.mul_le_mul_left r (by omega : E_S + 1 ≤ 2 * E_S)).trans_eq (by ring)
      exact hdiv.le.trans hre
    calc L₂ ^ 6 ≤ (2 * r * E_S) ^ 6 := Nat.pow_le_pow_left hL2_lt 6
      _ = (2 * r) ^ 6 * E_S ^ 6 := by ring
      _ ≤ 2 ^ E_q * 2 ^ E_q := Nat.mul_le_mul h2r6 hES6
      _ = 2 ^ (2 * E_q) := by rw [← pow_add, two_mul]
  have hL2_3 : L₂ ^ 3 ≤ 2 ^ E_q :=
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by
      calc (L₂ ^ 3) ^ 2 = L₂ ^ 6 := by ring
        _ ≤ 2 ^ (2 * E_q) := hL2_6
        _ = (2 ^ E_q) ^ 2 := by rw [← pow_mul, mul_comm])
  have hm_thresh : K_ep * ((treeThresh B u_star) ^ 2 + 1) ≤ m_s / 200 := by
    have hB_bd : B ≤ 2 ^ (E_q + E_S) := by
      have h128 : 128 * K_ep * L₂ ≤ L₂ ^ 3 := by
        calc 128 * K_ep * L₂ ≤ L₂ * L₂ * L₂ :=
              Nat.mul_le_mul_right L₂ (Nat.mul_le_mul (by omega) hKep_L2)
          _ = L₂ ^ 3 := by ring
      calc B = 128 * K_ep * L₂ * 2 ^ E_S := by dsimp [B, C_max, S_log]; ring
        _ ≤ 2 ^ E_q * 2 ^ E_S := Nat.mul_le_mul_right _ (le_trans h128 hL2_3)
        _ = 2 ^ (E_q + E_S) := (pow_add 2 E_q E_S).symm
    have h20K : 2 ^ 20 * K_ep ≤ 2 ^ E_q := by
      have h1 : 2 ^ 20 ≤ L₂ ^ 2 := by
        have := Nat.pow_le_pow_left hL2_3200 2
        exact le_trans (by decide : 2 ^ 20 ≤ 3200 ^ 2) this
      exact le_trans (by calc 2 ^ 20 * K_ep ≤ L₂ ^ 2 * L₂ := Nat.mul_le_mul h1 hKep_L2
        _ = L₂ ^ 3 := by ring) hL2_3
    have htree_sq : (treeThresh B u_star) ^ 2 + 1 ≤ 2 * 2 ^ (2 * (u_star + 1) * (E_q + E_S)) := by
      change (B ^ (u_star + 1)) ^ 2 + 1 ≤ _
      have hle : (B ^ (u_star + 1)) ^ 2 ≤ 2 ^ (2 * (u_star + 1) * (E_q + E_S)) := by
        calc (B ^ (u_star + 1)) ^ 2 = B ^ (2 * (u_star + 1)) := by ring
          _ ≤ (2 ^ (E_q + E_S)) ^ (2 * (u_star + 1)) := Nat.pow_le_pow_left hB_bd _
          _ = 2 ^ (2 * (u_star + 1) * (E_q + E_S)) := by rw [← pow_mul, mul_comm]
      have h1 : 1 ≤ 2 ^ (2 * (u_star + 1) * (E_q + E_S)) := Nat.one_le_pow _ 2 (by decide)
      omega
    have hexp_le : 1 + E_q + 2 * (u_star + 1) * (E_q + E_S) ≤ L₂ - 2 := by
      have haux : ∀ (l rr u es eq : ℕ), 12 ≤ l → 4 * (u + 1) = rr → 8 ≤ rr →
          rr * es ≤ l → 4 * eq ≤ es → 1 + eq + 2 * (u + 1) * (eq + es) ≤ l - 2 := by
        intro l rr u es eq hl hr hr8 hres heq
        have h2es : 2 * es ≤ rr * es := Nat.mul_le_mul_right es (by omega)
        have hmul : 8 * (2 * (u + 1) * (eq + es)) = rr * (4 * eq + 4 * es) := by
          rw [← hr]; ring
        have h5 : rr * (4 * eq + 4 * es) ≤ 5 * (rr * es) := by
          calc rr * (4 * eq + 4 * es) ≤ rr * (es + 4 * es) :=
                Nat.mul_le_mul_left rr (Nat.add_le_add_right heq _)
            _ = 5 * (rr * es) := by ring
        have h8 : 8 * (1 + eq + 2 * (u + 1) * (eq + es)) ≤ 8 * (l - 2) := by
          calc 8 * (1 + eq + 2 * (u + 1) * (eq + es))
              = 8 + 2 * (4 * eq) + 8 * (2 * (u + 1) * (eq + es)) := by ring
            _ ≤ 8 + 2 * es + 5 * (rr * es) := by omega
            _ ≤ 8 + rr * es + 5 * (rr * es) := by omega
            _ ≤ 8 + 6 * l := by omega
            _ ≤ 8 * (l - 2) := by omega
        omega
      exact haux L₂ r u_star E_S E_q (by omega) rfl (by dsimp [r, u_star]; omega)
        (by simpa [mul_comm] using Nat.div_mul_le_self L₂ r) (Nat.mul_div_le E_S 4)
    have hmul_k : 2 ^ 20 * (K_ep * ((treeThresh B u_star) ^ 2 + 1)) ≤ k_s := by
      calc 2 ^ 20 * (K_ep * ((treeThresh B u_star) ^ 2 + 1))
          = (2 ^ 20 * K_ep) * ((treeThresh B u_star) ^ 2 + 1) := by ring
        _ ≤ 2 ^ E_q * (2 * 2 ^ (2 * (u_star + 1) * (E_q + E_S))) := Nat.mul_le_mul h20K htree_sq
        _ = 2 ^ (1 + E_q + 2 * (u_star + 1) * (E_q + E_S)) := by
            rw [← mul_assoc, mul_comm (2 ^ E_q) 2, ← pow_succ', ← pow_add]; congr 1; omega
        _ ≤ 2 ^ (L₂ - 2) := Nat.pow_le_pow_right (by decide) hexp_le
        _ ≤ k_s := h2pow_k
    omega
  have hdev_thresh :
      (Nat.sqrt m_s : ℝ) * (L₂ : ℝ) + ((C_max + 4) * L₂ ^ 3 : ℝ) ≤ (k_s : ℝ) / 100 := by
    have hsq_nat : 200 * (Nat.sqrt m_s * L₂) ≤ k_s := by
      have hms_sq : (Nat.sqrt m_s) ^ 2 ≤ k_s :=
        le_trans (by simpa [sq] using Nat.sqrt_le m_s) (by omega : m_s ≤ k_s)
      have h4L2 : 40000 * L₂ ^ 2 ≤ k_s := by
        have hL40 : 40000 ≤ L₂ ^ 6 :=
          le_trans (by decide : 40000 ≤ 3200 ^ 6) (Nat.pow_le_pow_left hL2_3200 6)
        exact le_trans (by calc 40000 * L₂ ^ 2 ≤ L₂ ^ 6 * L₂ ^ 2 := Nat.mul_le_mul_right _ hL40
          _ = L₂ ^ 8 := by ring) hpow8_k
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (by
        calc (200 * (Nat.sqrt m_s * L₂)) ^ 2 = (Nat.sqrt m_s) ^ 2 * (40000 * L₂ ^ 2) := by ring
          _ ≤ k_s * k_s := Nat.mul_le_mul hms_sq h4L2
          _ = k_s ^ 2 := by ring)
    have hc_nat : 200 * ((C_max + 4) * L₂ ^ 3) ≤ k_s := by
      have h1 : 200 * ((C_max + 4) * L₂ ^ 3) ≤ 2400 * L₂ ^ 4 := by
        have hC : C_max + 4 ≤ 12 * L₂ := by dsimp [C_max]; omega
        calc 200 * ((C_max + 4) * L₂ ^ 3) ≤ 200 * ((12 * L₂) * L₂ ^ 3) :=
              Nat.mul_le_mul_left 200 (Nat.mul_le_mul_right _ hC)
          _ = 2400 * L₂ ^ 4 := by ring
      have h2 : 2400 * L₂ ^ 4 ≤ L₂ ^ 8 := by
        have ha : 2400 ≤ L₂ ^ 4 :=
          le_trans (by decide : 2400 ≤ 3200 ^ 4) (Nat.pow_le_pow_left hL2_3200 4)
        calc 2400 * L₂ ^ 4 ≤ L₂ ^ 4 * L₂ ^ 4 := Nat.mul_le_mul_right _ ha
          _ = L₂ ^ 8 := by ring
      exact le_trans (le_trans h1 h2) hpow8_k
    have hsq_r : (200 : ℝ) * ((Nat.sqrt m_s : ℝ) * (L₂ : ℝ)) ≤ (k_s : ℝ) := by exact_mod_cast hsq_nat
    have hc_r : (200 : ℝ) * ((C_max + 4 : ℝ) * (L₂ : ℝ) ^ 3) ≤ (k_s : ℝ) := by exact_mod_cast hc_nat
    linarith
  have hmain := stage_whiteCount_prob_bound_gen (L₀ := L₀) hξ hkt hms_eq hk_big hR1
    (by dsimp [B_skip]; omega) rfl hL2_kc rfl hS_ge rfl rfl hu_gt hm_thresh hdev_thresh
  have hrhs := subde_stage_prob_rhs_le (m_s := m_s) (k_s := k_s) (L₂ := L₂)
    (B_skip := B_skip) (C_max := C_max) (S_log := S_log) (K_ep := K_ep)
    (P_exp := P_exp) (E_S := E_S) (E_q := E_q)
    (by omega) (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k_s) rfl hL2_3200 rfl rfl rfl rfl
    hKep_L2 hc1_L2 hL2_6 (by omega) (by omega)
  exact le_trans hmain hrhs

private theorem stageProd_subde_expect_le_one
    {N R_stage P_exp q : ℕ} {ξ : ZMod (3 ^ N)} (hN1 : 1 ≤ N) (hξ : ¬ 3 ∣ ξ.val)
    (hR1 : 1 ≤ R_stage)
    (hq : ∀ s < q, let B_skip := P_exp + 3; let K_ep := 4 + 4 * R_stage + B_skip;
      let r := 4 * (Nat.sqrt (32 * K_ep) + 2);
      subdeLCut K_ep P_exp r ≤ Nat.log 2 (stageK N s) + 2) :
    geomPairTupleExpect (stageSumM N q) (stageProd N ξ R_stage ((2 : ℝ) ^ P_exp) q) ≤ 1 := by
  let W : ℝ := (2 : ℝ) ^ P_exp
  have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
  induction q with
  | zero => simp only [stageSumM, stageProd, geomPairTupleExpect]; exact le_rfl
  | succ q ih =>
    have ih' := ih fun s hs => hq s (Nat.lt_succ_of_lt hs)
    have hlast := hq q (Nat.lt_succ_self q)
    simp only [stageSumM]
    have happ := geomPairTupleExpect_append_nonneg_mul (stageSumM N q) (stageM N q)
      (W ^ q) W 1 (stageProd N ξ R_stage W q)
      (fun cs₁ cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂)
      (fun cs₁ _ _ => stageProd_bounds N ξ R_stage W hW1 q cs₁)
      (fun _ _ _ _ _ _ => by dsimp only [stageFactor]; split_ifs <;> constructor <;> linarith)
      (fun cs₁ _ _ => by
        have hwhite_shift : ∀ cs₂ : List ℕ,
            whiteCount N (stageT N q) cs₁.sum ξ cs₂ =
              whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ := fun cs₂ => by
          simpa using whiteCount_shift_L N (stageT N q) cs₁.sum 0 ξ cs₂
        have hξ' : ¬ 3 ∣ (ξ * (halfMod3Pow N) ^ cs₁.sum).val :=
          not_three_dvd_mul_halfMod3Pow hN1 hξ
        have hst : geomPairTupleExpect (stageM N q)
            (fun cs₂ => if whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage
              then (1 : ℝ) else 0) ≤ (1 / 2 : ℝ) ^ (P_exp + 1) :=
          stage_whiteCount_subde_le_inv_two_pow (L₀ := 0) hξ' (stageT_add_stageK N q) rfl hR1 hlast
        have hrewrite :
            geomPairTupleExpect (stageM N q) (fun cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂) =
              1 / 2 + (W - 1 / 2) * geomPairTupleExpect (stageM N q) (fun cs₂ =>
                if whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage
                then (1 : ℝ) else 0) := by
          have hcon := geomPairTupleExpect_congr_len (stageM N q)
            (fun cs₂ => stageFactor N q cs₁.sum ξ R_stage W cs₂)
            (fun cs₂ => 1 / 2 + (W - 1 / 2) *
              (if whiteCount N (stageT N q) 0 (ξ * (halfMod3Pow N) ^ cs₁.sum) cs₂ < R_stage then (1 : ℝ) else 0))
            fun cs₂ _ _ => by dsimp only [stageFactor]; rw [hwhite_shift cs₂]; split_ifs <;> ring
          rw [hcon, geomPairTupleExpect_add_of_bd (stageM N q) W (fun _ => (1 / 2 : ℝ)) _
              (fun _ _ _ => ⟨by norm_num, by linarith⟩)
              (fun _ _ _ => by split_ifs <;> constructor <;> linarith),
            geomPairTupleExpect_const (stageM N q) (1 / 2), geomPairTupleExpect_mul_const]
        rw [hrewrite]
        have hmul_le := mul_le_mul_of_nonneg_left hst (by linarith : 0 ≤ W - 1 / 2)
        have hW_eq : W * (1 / 2 : ℝ) ^ (P_exp + 1) = 1 / 2 := by
          dsimp [W]; rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (P_exp + 1) by positivity])
      (by norm_num)
    exact le_trans happ (by linarith)

private lemma subde_lcut_bound (K1 A : ℕ) (hA1 : 1 ≤ A) :
    let c_K : ℕ := 1024 * K1 + 100
    let c_r : ℝ := 4 * (Real.sqrt (32 * (c_K : ℝ)) + 2)
    let c_r_nat : ℕ := Nat.ceil c_r + 1
    let c_E : ℕ := max (max 256 (kc710 + 2))
      (max (2 * (74 + Nat.ceil c1_710)) (24 * (Nat.log 2 c_r_nat + 4)))
    let c_L : ℝ := max (max 3200 (max (c_K : ℝ) ((Nat.ceil c1_710 + 2 : ℕ) : ℝ))) (c_r * (c_E : ℝ))
    let R_stage : ℕ := 128 * K1 * (A + 1) + 1
    let P_exp : ℕ := 32 * A + 32
    let B_skip : ℕ := P_exp + 3
    let K_ep : ℕ := 4 + 4 * R_stage + B_skip
    let r : ℕ := 4 * (Nat.sqrt (32 * K_ep) + 2)
    (subdeLCut K_ep P_exp r : ℝ) ≤ c_L * (A : ℝ) ^ ((3 : ℝ) / 2) ∧ 3200 ≤ subdeLCut K_ep P_exp r := by
  intro c_K c_r c_r_nat c_E c_L R_stage P_exp B_skip K_ep r
  have hA_r1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
  have hA_sq : (1 : ℝ) ≤ Real.sqrt (A : ℝ) := Real.one_le_sqrt.mpr hA_r1
  have hA32_eq : (A : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt (A : ℝ) * (A : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one (by positivity : (A : ℝ) ≠ 0)]; congr 1; norm_num
  have hA_le_32 : (A : ℝ) ≤ (A : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [hA32_eq]; exact le_mul_of_one_le_left (by positivity) hA_sq
  have h1_le_32 : (1 : ℝ) ≤ (A : ℝ) ^ ((3 : ℝ) / 2) := le_trans hA_r1 hA_le_32
  have hKep_le : K_ep ≤ c_K * A := by
    have hA2 : A + 1 ≤ 2 * A := by omega
    dsimp [K_ep, R_stage, B_skip, P_exp, c_K]; nlinarith
  have hr_le : (r : ℝ) ≤ c_r * Real.sqrt (A : ℝ) := by
    have hsq : (Nat.sqrt (32 * K_ep) : ℝ) ≤ Real.sqrt (32 * (c_K : ℝ) * (A : ℝ)) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hnat : (Nat.sqrt (32 * K_ep)) ^ 2 ≤ 32 * c_K * A :=
        le_trans (by simpa [sq] using Nat.sqrt_le (32 * K_ep)) (by nlinarith)
      exact_mod_cast hnat
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 32 * (c_K : ℝ))] at hsq
    have hr_cast : (r : ℝ) = 4 * ((Nat.sqrt (32 * K_ep) : ℝ) + 2) := by dsimp [r]; push_cast; ring
    rw [hr_cast]; dsimp [c_r]; nlinarith
  have hr_nat : r ≤ c_r_nat * A := by
    have h1 : (r : ℝ) ≤ c_r * (A : ℝ) := hr_le.trans (mul_le_mul_of_nonneg_left
      (by rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩) (by positivity))
    have h2 : c_r ≤ (c_r_nat : ℝ) := by dsimp [c_r_nat]; push_cast; linarith [Nat.le_ceil c_r]
    exact_mod_cast h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have hE_le : subdeEMin P_exp r ≤ c_E * A := by
    have hlog_r : Nat.log 2 r ≤ Nat.log 2 c_r_nat + 1 + A := by
      have hlt : r < 2 ^ (Nat.log 2 c_r_nat + 1 + A) := by
        rw [pow_add]
        exact lt_of_le_of_lt hr_nat (Nat.mul_lt_mul_of_lt_of_le
          (Nat.lt_pow_succ_log_self (by decide) c_r_nat) Nat.lt_two_pow_self.le (by positivity))
      by_contra hnot
      have hge : 2 ^ (Nat.log 2 c_r_nat + 1 + A) ≤ 2 ^ Nat.log 2 r :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpow := Nat.pow_log_le_self 2 (by dsimp [r]; omega : r ≠ 0)
      omega
    have ht1 : 256 ≤ c_E * A :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_mul_of_pos_right _ hA1)
    have ht2 : kc710 + 2 ≤ c_E * A :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.le_mul_of_pos_right _ hA1)
    have ht3 : 2 * (P_exp + 10 + Nat.ceil c1_710) ≤ c_E * A := by
      have h1 : 2 * (P_exp + 10 + Nat.ceil c1_710) ≤ 2 * (74 + Nat.ceil c1_710) * A := by
        dsimp [P_exp]; nlinarith
      exact h1.trans (Nat.mul_le_mul_right A (le_trans (le_max_left _ _) (le_max_right _ _)))
    have ht4 : 24 * (Nat.log 2 r + 2) ≤ c_E * A := by
      have h1 : 24 * (Nat.log 2 r + 2) ≤ 24 * (Nat.log 2 c_r_nat + 4) * A := by nlinarith
      exact h1.trans (Nat.mul_le_mul_right A (le_trans (le_max_right _ _) (le_max_right _ _)))
    exact max_le (max_le ht1 ht2) (max_le ht3 ht4)
  refine ⟨?_, le_trans (le_max_left _ _) (le_max_left _ _)⟩
  have hrE : (r * subdeEMin P_exp r : ℝ) ≤ c_L * (A : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (r * subdeEMin P_exp r : ℝ) = (r : ℝ) * (subdeEMin P_exp r : ℝ) := by ring
      _ ≤ (c_r * Real.sqrt (A : ℝ)) * ((c_E : ℝ) * (A : ℝ)) :=
          mul_le_mul hr_le (by exact_mod_cast hE_le) (by positivity) (by positivity)
      _ = (c_r * (c_E : ℝ)) * (A : ℝ) ^ ((3 : ℝ) / 2) := by rw [hA32_eq]; ring
      _ ≤ c_L * (A : ℝ) ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hL1 : (3200 : ℝ) ≤ c_L * (A : ℝ) ^ ((3 : ℝ) / 2) :=
    (le_mul_of_one_le_right (by norm_num) h1_le_32).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (by positivity))
  have hL2 : (K_ep : ℝ) ≤ c_L * (A : ℝ) ^ ((3 : ℝ) / 2) :=
    ((by exact_mod_cast hKep_le : (K_ep : ℝ) ≤ (c_K : ℝ) * (A : ℝ)).trans
      (mul_le_mul_of_nonneg_left hA_le_32 (by positivity))).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        (by positivity))
  have hL3 : ((Nat.ceil c1_710 + 2 : ℕ) : ℝ) ≤ c_L * (A : ℝ) ^ ((3 : ℝ) / 2) :=
    (le_mul_of_one_le_right (by positivity) h1_le_32).trans
      (mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        (by positivity))
  change ((max (max 3200 (max K_ep (Nat.ceil c1_710 + 2))) (r * subdeEMin P_exp r) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max, Nat.cast_max, Nat.cast_max, Nat.cast_mul, Nat.cast_ofNat]
  exact max_le (max_le hL1 (max_le hL2 hL3)) hrE

/-- **Sub-Gap Sub-Doubly-Exponential Twisted Proposition 1.17 (`SB #726`):**
Uniformly over all `A ≥ 1`, `1 ≤ N`, `N - m ≤ stageK N (⌊log₂ N / 16⌋)`,
primitive `¬ 3 ∣ ξ.val`, and all halving-sum twists `θ : ℝ`:
`‖syracTwistedCharAt θ N m ξ‖ ≤ exp(c₀ * A^(5/2)) * N^(-A)`. -/
theorem tao_twisted_proposition_1_17_subdouble_exp_subgap :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ A : ℕ, 1 ≤ A → ∀ N m : ℕ, 1 ≤ N →
      N - m ≤ stageK N ((Nat.log 2 N) / 16) →
      ∀ ξ : ZMod (3 ^ N), ¬ 3 ∣ ξ.val → ∀ θ : ℝ,
        ‖syracTwistedCharAt θ N m ξ‖ ≤
          Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) * (N : ℝ) ^ (-(A : ℝ)) := by
  obtain ⟨K_β, hK_β_le⟩ :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one whiteBeta_pos_lt_one.1.le
      whiteBeta_pos_lt_one.2).eventually
      (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) |>.exists_forall_of_atTop
  let K1 : ℕ := max 1 K_β
  have hK1_le : whiteBeta ^ K1 ≤ 1 / 2 := hK_β_le K1 (le_max_right _ _)
  let c_K : ℕ := 1024 * K1 + 100
  let c_r : ℝ := 4 * (Real.sqrt (32 * (c_K : ℝ)) + 2)
  let c_r_nat : ℕ := Nat.ceil c_r + 1
  let c_E : ℕ := max (max 256 (kc710 + 2))
    (max (2 * (74 + Nat.ceil c1_710)) (24 * (Nat.log 2 c_r_nat + 4)))
  let c_L : ℝ := max (max 3200 (max (c_K : ℝ) ((Nat.ceil c1_710 + 2 : ℕ) : ℝ))) (c_r * (c_E : ℝ))
  let c₀ : ℝ := 16 * c_L + 66
  have hcL_pos : 0 < c_L := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨c₀, by dsimp [c₀]; positivity, fun A hA1 N m hN1 hNm ξ hξ θ => ?_⟩
  let R_stage : ℕ := 128 * K1 * (A + 1) + 1
  let P_exp : ℕ := 32 * A + 32
  let B_skip : ℕ := P_exp + 3
  let K_ep : ℕ := 4 + 4 * R_stage + B_skip
  let r : ℕ := 4 * (Nat.sqrt (32 * K_ep) + 2)
  let L_cut : ℕ := subdeLCut K_ep P_exp r
  let N₀ : ℕ := 2 ^ (16 * L_cut + 64)
  have ⟨hL_le_A32, hL_3200⟩ := subde_lcut_bound K1 A hA1
  have hCout_le_exp : (2 : ℝ) ^ ((16 * L_cut + 64) * A + 2) ≤
      Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow_e : (2 : ℝ) ^ ((16 * L_cut + 64) * A + 2) ≤
        Real.exp (((16 * L_cut + 64) * A + 2 : ℕ) : ℝ) := by
      calc _ ≤ (Real.exp 1) ^ ((16 * L_cut + 64) * A + 2) := pow_le_pow_left₀ (by norm_num) h2e _
        _ = Real.exp (((16 * L_cut + 64) * A + 2 : ℕ) : ℝ) := by
            rw [← Real.exp_nat_mul]; ring_nf
    refine hpow_e.trans (Real.exp_le_exp.mpr ?_)
    have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA1
    have hA1_r : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
    have hA32_mul : (A : ℝ) ^ ((3 : ℝ) / 2) * (A : ℝ) = (A : ℝ) ^ ((5 : ℝ) / 2) := by
      rw [← Real.rpow_add_one hA_pos.ne']; congr 1; norm_num
    have hA_le_52 : (A : ℝ) ≤ (A : ℝ) ^ ((5 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hA1_r (by norm_num : (1 : ℝ) ≤ 5 / 2)
    have h1_le_52 : (1 : ℝ) ≤ (A : ℝ) ^ ((5 : ℝ) / 2) := le_trans hA1_r hA_le_52
    push_cast
    calc (16 * (L_cut : ℝ) + 64) * (A : ℝ) + 2
        = 16 * (L_cut : ℝ) * (A : ℝ) + 64 * (A : ℝ) + 2 := by ring
      _ ≤ 16 * (c_L * (A : ℝ) ^ ((3 : ℝ) / 2)) * (A : ℝ) + 64 * (A : ℝ) + 2 := by gcongr
      _ = 16 * c_L * (A : ℝ) ^ ((5 : ℝ) / 2) + 64 * (A : ℝ) + 2 := by
          rw [mul_assoc 16 (c_L * (A : ℝ) ^ ((3 : ℝ) / 2)) (A : ℝ),
            mul_assoc c_L ((A : ℝ) ^ ((3 : ℝ) / 2)) (A : ℝ), hA32_mul]; ring
      _ ≤ 16 * c_L * (A : ℝ) ^ ((5 : ℝ) / 2) + 64 * (A : ℝ) ^ ((5 : ℝ) / 2) +
            2 * (A : ℝ) ^ ((5 : ℝ) / 2) := by linarith
      _ = c₀ * (A : ℝ) ^ ((5 : ℝ) / 2) := by dsimp [c₀]; ring
  have hred : syracTwistedCharAt θ N m ξ = syracTwistedShiftChar θ N 0 0 m ξ := by
    simp [syracTwistedCharAt, syracTwistedShiftChar]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  by_cases hN_small : N < N₀
  · have h1 := norm_syracTwistedShiftChar_le_one θ N 0 0 m ξ
    have hpowA : (N : ℝ) ^ (A : ℝ) ≤ (N₀ : ℝ) ^ A := by
      rw [Real.rpow_natCast]; exact pow_le_pow_left₀ hN_pos.le (by exact_mod_cast hN_small.le) A
    have hrpow : (1 : ℝ) ≤ (N₀ : ℝ) ^ A * (N : ℝ) ^ (-(A : ℝ)) := by
      rw [Real.rpow_neg hN_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hN_pos _)]
      exact hpowA
    have hN0_le : (N₀ : ℝ) ^ A ≤ Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) := by
      refine le_trans ?_ hCout_le_exp
      have heq : (N₀ : ℝ) ^ A = (2 : ℝ) ^ ((16 * L_cut + 64) * A) := by
        dsimp [N₀]; push_cast; rw [← pow_mul]
      rw [heq]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc ‖syracTwistedCharAt θ N m ξ‖ = ‖syracTwistedShiftChar θ N 0 0 m ξ‖ := by rw [hred]
      _ ≤ 1 := h1
      _ ≤ (N₀ : ℝ) ^ A * (N : ℝ) ^ (-(A : ℝ)) := hrpow
      _ ≤ Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) * (N : ℝ) ^ (-(A : ℝ)) :=
          mul_le_mul_of_nonneg_right hN0_le (Real.rpow_nonneg hN_pos.le _)
  · have hN_ge : N₀ ≤ N := Nat.not_lt.mp hN_small
    set q : ℕ := (Nat.log 2 N) / 16
    have hlog_ge : 16 * L_cut + 64 ≤ Nat.log 2 N := by
      by_contra hnot
      have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
      have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : Nat.log 2 N + 1 ≤ 16 * L_cut + 64)
      omega
    have hq_ge : 4 ≤ q := by dsimp [q]; omega
    have hLcut_le_q : L_cut ≤ q := by dsimp [q]; omega
    have hstage_req : ∀ s < q, L_cut ≤ Nat.log 2 (stageK N s) + 2 := by
      intro s hs
      have hN_k : 2 ^ (7 * q + L_cut) ≤ 2 ^ (7 * q) * stageK N s := by
        have h100 : 100 ^ s ≤ 2 ^ (7 * q) := by
          calc 100 ^ s ≤ (2 ^ 7) ^ s := Nat.pow_le_pow_left (by decide : 100 ≤ 2 ^ 7) s
            _ = 2 ^ (7 * s) := by rw [← pow_mul]
            _ ≤ 2 ^ (7 * q) := Nat.pow_le_pow_right (by decide) (by omega)
        calc 2 ^ (7 * q + L_cut) ≤ 2 ^ Nat.log 2 N := Nat.pow_le_pow_right (by decide) (by omega)
          _ ≤ N := Nat.pow_log_le_self 2 (by omega)
          _ ≤ 100 ^ s * stageK N s := N_le_hundred_pow_mul_stageK N s
          _ ≤ 2 ^ (7 * q) * stageK N s := Nat.mul_le_mul_right _ h100
      rw [pow_add] at hN_k
      have h2L_k : 2 ^ L_cut ≤ stageK N s :=
        Nat.le_of_mul_le_mul_left hN_k (pow_pos (by decide) (7 * q))
      have hLcut_log : L_cut ≤ Nat.log 2 (stageK N s) := by
        by_contra hnot
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (stageK N s)
        have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : Nat.log 2 (stageK N s) + 1 ≤ L_cut)
        omega
      omega
    let W : ℝ := (2 : ℝ) ^ P_exp
    have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
    let m_tot : ℕ := stageSumM N q
    let rem : ℕ := m - 2 * m_tot
    have hm_tot_le : 2 * m_tot ≤ N := by
      rw [← stageT_eq_two_mul_stageSumM N q]; have := stageT_add_stageK N q; omega
    have hm_tot_le_m : 2 * m_tot ≤ m := by
      have htk := stageT_add_stageK N q
      rw [stageT_eq_two_mul_stageSumM N q] at htk; omega
    let R_total : ℕ := ((q + 1) / 4) * R_stage
    have htri := tao_twisted_proposition_7_1 θ N 0 0 m_tot rem R_total (by omega) ξ
    rw [show 2 * m_tot + rem = m by omega] at htri
    have hexp_one : geomPairTupleExpect m_tot (stageProd N ξ R_stage W q) ≤ 1 :=
      stageProd_subde_expect_le_one hN1 hξ (by omega) hstage_req
    let E_low : ℕ := A * (Nat.log 2 N + 1)
    have h_Elow_le : E_low ≤ 16 * A * (q + 1) := by
      have hlog_lt : Nat.log 2 N + 1 ≤ 16 * (q + 1) := by dsimp [q]; omega
      calc E_low = A * (Nat.log 2 N + 1) := rfl
        _ ≤ A * (16 * (q + 1)) := Nat.mul_le_mul_left A hlog_lt
        _ = 16 * A * (q + 1) := by ring
    have hmarkov_mono :
        geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) ≤
          (1 / 2 : ℝ) ^ E_low * geomPairTupleExpect m_tot (stageProd N ξ R_stage W q) := by
      have h1 := geomPairTupleExpect_mono_of_bd m_tot (W ^ q)
        (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0)
        (fun cs => (1 / 2 : ℝ) ^ E_low * stageProd N ξ R_stage W q cs)
        (fun _ _ _ => by split_ifs <;> norm_num)
        (fun cs hlen _ => by
          by_cases hwc : whiteCount N 0 0 ξ cs < R_total
          · simp only [hwc, ↓reduceIte]
            have hgd := stageGoodCount_mul_R_le_whiteCount N ξ R_stage q cs (le_of_eq hlen.symm)
            have hgd_lt : stageGoodCount N ξ R_stage q cs < (q + 1) / 4 := by
              by_contra hnot
              have h1 := Nat.mul_le_mul_right R_stage (Nat.not_lt.mp hnot); omega
            set g := stageGoodCount N ξ R_stage q cs
            have h2pow : (2 : ℝ) ^ (E_low + g) ≤ (2 : ℝ) ^ (P_exp * (q - g)) :=
              pow_le_pow_right₀ (by norm_num) (stage_nat_exponent_ineq rfl h_Elow_le (by omega) hq_ge)
            rw [stageProd_eq_pow]
            change (1 : ℝ) ≤ (1 / 2 : ℝ) ^ E_low * (W ^ (q - g) * (1 / 2 : ℝ) ^ g)
            rw [show W ^ (q - g) = (2 : ℝ) ^ (P_exp * (q - g)) by dsimp [W]; rw [← pow_mul],
              show (1 / 2 : ℝ) ^ E_low = ((2 : ℝ) ^ E_low)⁻¹ by simp [one_div],
              show (1 / 2 : ℝ) ^ g = ((2 : ℝ) ^ g)⁻¹ by simp [one_div],
              show ((2 : ℝ) ^ E_low)⁻¹ * ((2 : ℝ) ^ (P_exp * (q - g)) * ((2 : ℝ) ^ g)⁻¹) =
                (2 : ℝ) ^ (P_exp * (q - g)) / (2 : ℝ) ^ (E_low + g) by rw [pow_add]; ring]
            exact (one_le_div (by positivity)).mpr h2pow
          · simp only [hwc, ↓reduceIte]
            exact mul_nonneg (by positivity) (stageProd_bounds N ξ R_stage W hW1 q cs).1)
        (fun cs _ _ => le_trans
          (mul_le_mul_of_nonneg_left (stageProd_bounds N ξ R_stage W hW1 q cs).2 (by positivity))
          (mul_le_of_le_one_left (pow_nonneg (by linarith) q) (pow_le_one₀ (by norm_num) (by norm_num))))
      rwa [geomPairTupleExpect_mul_const] at h1
    have hmarkov_le := le_trans hmarkov_mono (mul_le_of_le_one_right (by positivity) hexp_one)
    have hbeta_le : whiteBeta ^ R_total ≤ (1 / 2 : ℝ) ^ E_low := by
      calc whiteBeta ^ R_total ≤ whiteBeta ^ (K1 * E_low) :=
            pow_le_pow_of_le_one whiteBeta_pos_lt_one.1.le whiteBeta_pos_lt_one.2.le
              (stage_nat_kr_ineq rfl h_Elow_le hq_ge)
        _ = (whiteBeta ^ K1) ^ E_low := by rw [pow_mul]
        _ ≤ (1 / 2 : ℝ) ^ E_low := pow_le_pow_left₀ (pow_nonneg whiteBeta_pos_lt_one.1.le K1) hK1_le E_low
    have hhalf_rpow : (1 / 2 : ℝ) ^ E_low ≤ (N : ℝ) ^ (-(A : ℝ)) := by
      have hN_lt : (N : ℝ) < (2 : ℝ) ^ (Nat.log 2 N + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (by decide) N
      have h_inv : (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) ≤ (N : ℝ)⁻¹ := by
        rw [show (1 / 2 : ℝ) ^ (Nat.log 2 N + 1) = ((2 : ℝ) ^ (Nat.log 2 N + 1))⁻¹ by simp [one_div]]
        exact inv_anti₀ hN_pos hN_lt.le
      calc (1 / 2 : ℝ) ^ E_low = ((1 / 2 : ℝ) ^ (Nat.log 2 N + 1)) ^ A := by
            dsimp [E_low]; rw [mul_comm, pow_mul]
        _ ≤ ((N : ℝ)⁻¹) ^ A := pow_le_pow_left₀ (by positivity) h_inv A
        _ = (N : ℝ) ^ (-(A : ℝ)) := by rw [Real.rpow_neg hN_pos.le, Real.rpow_natCast, inv_pow]
    have h2_le_exp : (2 : ℝ) ≤ Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) :=
      le_trans (by exact_mod_cast Nat.le_self_pow (by omega : (16 * L_cut + 64) * A + 2 ≠ 0) 2) hCout_le_exp
    calc ‖syracTwistedCharAt θ N m ξ‖
        = ‖syracTwistedShiftChar θ N 0 0 m ξ‖ := by rw [hred]
      _ ≤ whiteBeta ^ R_total +
            geomPairTupleExpect m_tot (fun cs => if whiteCount N 0 0 ξ cs < R_total then (1 : ℝ) else 0) := htri
      _ ≤ (1 / 2 : ℝ) ^ E_low + (1 / 2 : ℝ) ^ E_low := add_le_add hbeta_le hmarkov_le
      _ ≤ (N : ℝ) ^ (-(A : ℝ)) + (N : ℝ) ^ (-(A : ℝ)) := add_le_add hhalf_rpow hhalf_rpow
      _ = 2 * (N : ℝ) ^ (-(A : ℝ)) := by ring
      _ ≤ Real.exp (c₀ * (A : ℝ) ^ ((5 : ℝ) / 2)) * (N : ℝ) ^ (-(A : ℝ)) :=
          mul_le_mul_of_nonneg_right h2_le_exp (Real.rpow_nonneg hN_pos.le _)

/-- Sub-doubly-exponential uniform twisted Proposition 1.17 (`N ≤ m`). -/
theorem tao_twisted_proposition_1_17_subdouble_exp : SubDoubleExpTwistedFourierDecay := by
  obtain ⟨c₀, hc0, h⟩ := tao_twisted_proposition_1_17_subdouble_exp_subgap
  exact ⟨c₀, hc0, fun A hA N m hN hNm ξ hξ θ => h A hA N m hN (by omega) ξ hξ θ⟩

end
end CollatzAnalytic

/- APAF Bioinformatics | Section7SubDoubleExpProp117.lean | Approved | 2026-12-28 -/
