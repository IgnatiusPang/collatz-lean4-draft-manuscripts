/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SubpolynomialNaturalDensityRelay
import PostTaoBridge.FixedFloorCheckpointHierarchy

/-!
# Campaign 11 Part 3: Unconditional Quasi-Polylogarithmic Natural Density `1`

Diagonalises `odd_fixed_floor_checkpoint_hierarchy` and `even_to_odd_fixed_floor_dyadic_lift`
(`FixedFloorCheckpointHierarchy.lean`) at `r(K) = 8 * (Nat.log 2 K + 1)` and
`m₀(K) = 2 ^ 24 * (Nat.log 2 K + 1) ^ 2` to prove `unconditional_collatz_quasi_polylog_nat_density_one`:

For `f(n) = Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))`:
1. Strict dominance witness past `2 ^ 27`: `∃ N₀ > 2 ^ 27, ∀ n ≥ N₀, f n < exp ((log n) ^ (63 / 64))`;
2. Super-polynomial dyadic-shell decay `2 ^ (-((Nat.log 2 K + 1) ^ 2 : ℝ))` for all `K ≥ 4`;
3. `HasDyadicShellDecay (collatzExceptionalSet f)`;
4. `HasNaturalDensityZero (collatzExceptionalSet f)`;
5. `HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ)))`.
-/

namespace PostTaoBridge.QuasiPolylogCheckpointRelay

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.FixedFloorCheckpointHierarchy

/-! ## 1. Diagonalisation Bounds & Asymptotic Dominance Over `exp((log n)^(63/64))` -/

private lemma two_mul_nine_pow_eight_le : 2 * 9 ^ 8 ≤ 10 ^ 8 := by decide

lemma diag_guard_holds (K m : ℕ) (hmK : m ≤ K) :
    let v := Nat.log 2 K
    let r := 8 * (v + 1)
    let m₀ := 2 ^ 24 * (v + 1) ^ 2
    9 ^ (r + 1) * m ≤ 10 ^ (r + 1) * m₀ := by
  intro v r m₀
  have hm_lt : m < 2 ^ (v + 1) := by
    by_cases hK : K = 0
    · subst hK
      simp only [Nat.le_zero] at hmK
      subst hmK
      simp [v]
    · exact lt_of_le_of_lt hmK (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K)
  have hm₀_pos : 1 ≤ m₀ := by
    have : 1 ≤ (v + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    dsimp only [m₀]
    exact Nat.mul_pos (by decide : 0 < 2 ^ 24) this
  have hpow_cmp : (9 ^ 8) ^ (v + 1) * 2 ^ (v + 1) ≤ (10 ^ 8) ^ (v + 1) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by rw [mul_comm]; exact two_mul_nine_pow_eight_le) (v + 1)
  have h9r : 9 ^ (r + 1) * m ≤ 9 * (9 ^ 8) ^ (v + 1) * 2 ^ (v + 1) := by
    have hr_eq : r + 1 = 1 + 8 * (v + 1) := by dsimp [r]; omega
    rw [hr_eq, pow_add, pow_one, pow_mul]
    exact Nat.mul_le_mul_left _ hm_lt.le
  calc 9 ^ (r + 1) * m
      ≤ 9 * (9 ^ 8) ^ (v + 1) * 2 ^ (v + 1) := h9r
    _ = 9 * ((9 ^ 8) ^ (v + 1) * 2 ^ (v + 1)) := by ring
    _ ≤ 9 * (10 ^ 8) ^ (v + 1) := Nat.mul_le_mul_left 9 hpow_cmp
    _ ≤ 10 * 10 ^ (8 * (v + 1)) := by rw [← pow_mul]; exact Nat.mul_le_mul_right _ (by decide)
    _ = 10 ^ (r + 1) := by rw [← pow_succ']
    _ ≤ 10 ^ (r + 1) * m₀ := Nat.le_mul_of_pos_right _ hm₀_pos

lemma diag_exp_absorption (K : ℕ) :
    let v := Nat.log 2 K
    let r := 8 * (v + 1)
    let m₀ : ℕ := 2 ^ 24 * (v + 1) ^ 2
    4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
        (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(((v + 1) ^ 2 : ℕ) : ℝ)) := by
  intro v r m₀
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (v + 1) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) K)
  have hbase_le : (2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (15 + 2 * (v + 1)) := by
    have hsq : ((K + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (v + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hK1_le 2
    have hsq2 : ((2 : ℝ) ^ (v + 1)) ^ 2 = (2 : ℝ) ^ (2 * (v + 1)) := by
      rw [← pow_mul]; congr 1; ring
    rw [hsq2] at hsq
    calc (2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2
        ≤ (2 : ℝ) ^ 15 * (2 : ℝ) ^ (2 * (v + 1)) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (2 : ℝ) ^ (15 + 2 * (v + 1)) := (pow_add _ _ _).symm
  have hpow_le : ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) ≤
      (2 : ℝ) ^ ((15 + 2 * (v + 1)) * (r + 1)) := by
    have h1 := pow_le_pow_left₀ (by positivity) hbase_le (r + 1)
    rwa [← pow_mul] at h1
  have hm0_div : ((m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) = ((256 * (v + 1) ^ 2 : ℕ) : ℝ) := by
    have hnat : m₀ = 256 * (v + 1) ^ 2 * 2 ^ 16 := by
      dsimp only [m₀]
      rw [show (256 : ℕ) = 2 ^ 8 by decide]
      ring
    rw [hnat, Nat.cast_mul]
    exact mul_div_cancel_right₀ _ (by positivity)
  have hexp_nat : 2 + (15 + 2 * (v + 1)) * (r + 1) + (v + 1) ^ 2 ≤ 256 * (v + 1) ^ 2 := by
    dsimp only [r]
    set u := v + 1
    have hu : 1 ≤ u := Nat.succ_pos v
    have hu_sq : u ≤ u ^ 2 := by simpa [sq] using Nat.le_mul_self u
    have hu1_sq : 1 ≤ u ^ 2 := Nat.one_le_pow 2 u hu
    have hexp_eq : 2 + (15 + 2 * u) * (8 * u + 1) + u ^ 2 = 17 * u ^ 2 + 122 * u + 17 := by ring
    have hm1 : 122 * u ≤ 122 * u ^ 2 := Nat.mul_le_mul_left 122 hu_sq
    have hm2 : 17 ≤ 17 * u ^ 2 := by simpa using Nat.mul_le_mul_left 17 hu1_sq
    omega
  have hexp_R : ((2 + (15 + 2 * (v + 1)) * (r + 1) : ℕ) : ℝ) - ((m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) ≤
      -(((v + 1) ^ 2 : ℕ) : ℝ) := by
    rw [hm0_div]
    have hR : ((2 + (15 + 2 * (v + 1)) * (r + 1) : ℕ) : ℝ) + (((v + 1) ^ 2 : ℕ) : ℝ) ≤
        ((256 * (v + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hexp_nat
    linarith
  have h4_eq : (4 : ℝ) * (2 : ℝ) ^ ((15 + 2 * (v + 1)) * (r + 1)) =
      (2 : ℝ) ^ (2 + (15 + 2 * (v + 1)) * (r + 1)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_add]
  calc 4 * ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
        (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))
      ≤ 4 * (2 : ℝ) ^ ((15 + 2 * (v + 1)) * (r + 1)) *
          (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (by positivity)
    _ = (2 : ℝ) ^ (2 + (15 + 2 * (v + 1)) * (r + 1)) *
          (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by rw [h4_eq]
    _ = (2 : ℝ) ^ (((2 + (15 + 2 * (v + 1)) * (r + 1) : ℕ) : ℝ) -
          ((m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add (by norm_num), neg_div, sub_eq_add_neg]
    _ ≤ (2 : ℝ) ^ (-(((v + 1) ^ 2 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_R

lemma two_pow_m0_le_quasi_polylog (K n : ℕ) (hK : 4 ≤ K)
    (hn_lo : 2 ^ K ≤ n) :
    let v := Nat.log 2 K
    let m₀ := 2 ^ 24 * (v + 1) ^ 2
    ((2 ^ m₀ : ℕ) : ℝ) ≤ Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ)) := by
  intro v m₀
  have h2m0_eq : ((2 ^ m₀ : ℕ) : ℝ) = Real.exp ((m₀ : ℝ) * Real.log 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) m₀,
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2m0_eq]
  apply Real.exp_le_exp.mpr
  have hv_ge : 2 ≤ v := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hK
  have h2v_le_K : 2 ^ v ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hlogn_ge : (2 : ℝ) ^ (v - 1) ≤ Real.log (n : ℝ) := by
    have h2K_le : (2 : ℝ) ^ K ≤ (n : ℝ) := by exact_mod_cast hn_lo
    have h1 : Real.log ((2 : ℝ) ^ K) ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) h2K_le
    rw [Real.log_pow] at h1
    have hK_ge_2v : (2 : ℝ) ^ v ≤ (K : ℝ) := by exact_mod_cast h2v_le_K
    have h2v_mul : (2 : ℝ) ^ (v - 1) = (2 : ℝ) ^ v * (1 / 2 : ℝ) := by
      have hv1 : v = (v - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
      conv_rhs => rw [hv1, pow_succ]
      ring
    have hmul : (2 : ℝ) ^ v * (1 / 2 : ℝ) ≤ (K : ℝ) * Real.log 2 :=
      mul_le_mul hK_ge_2v (le_of_lt real_log_two_ge_half) (by norm_num) (by positivity)
    linarith [h1, h2v_mul, hmul]
  have hloglog_ge : ((v - 1 : ℕ) : ℝ) / 2 ≤ Real.log (Real.log (n : ℝ)) := by
    have h1 : Real.log ((2 : ℝ) ^ (v - 1)) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log (by positivity) hlogn_ge
    rw [Real.log_pow] at h1
    have hmul : ((v - 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ≤ ((v - 1 : ℕ) : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left (le_of_lt real_log_two_ge_half) (Nat.cast_nonneg _)
    linarith [h1, hmul]
  have hv_lin : (v + 1 : ℝ) ≤ 6 * Real.log (Real.log (n : ℝ)) := by
    have hnat : v + 1 ≤ 3 * (v - 1) := by omega
    have hR : ((v + 1 : ℕ) : ℝ) ≤ 3 * ((v - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR
    linarith
  have hv_sq : ((v + 1 : ℝ)) ^ 2 ≤ 36 * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ) := by
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (v + 1 : ℝ)) hv_lin 2
    have h6sq : (6 : ℝ) ^ 2 = 36 := by norm_num
    have hrpow2 : (Real.log (Real.log (n : ℝ))) ^ (2 : ℕ) =
        (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    rw [mul_pow, h6sq, hrpow2] at hsq
    exact hsq
  have hm0_R : (m₀ : ℝ) = (2 ^ 24 : ℝ) * (v + 1 : ℝ) ^ 2 := by
    dsimp only [m₀]; push_cast; ring
  calc (m₀ : ℝ) * Real.log 2 ≤ (m₀ : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt real_log_two_lt_one) (Nat.cast_nonneg _)
    _ = (2 ^ 24 : ℝ) * (v + 1 : ℝ) ^ 2 := by rw [mul_one, hm0_R]
    _ ≤ (2 ^ 24 : ℝ) * (36 * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hv_sq (by positivity)
    _ ≤ (2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ) := by
        have h36 : (2 ^ 24 : ℝ) * 36 ≤ (2 ^ 30 : ℝ) := by norm_num
        have hloglog_nn : 0 ≤ Real.log (Real.log (n : ℝ)) := by
          have hv1 : (1 : ℕ) ≤ v - 1 := by omega
          have h1 : (1 : ℝ) ≤ ((v - 1 : ℕ) : ℝ) := by exact_mod_cast hv1
          linarith
        have hnn : 0 ≤ (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ) := Real.rpow_nonneg hloglog_nn 2
        have hmul := mul_le_mul_of_nonneg_right h36 hnn
        linarith

private lemma quasi_polylog_lt_subexp_eventually :
    ∃ N₀ : ℕ, 2 ^ 27 < N₀ ∧ ∀ n ≥ N₀,
      Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ)) <
        Real.exp ((Real.log (n : ℝ)) ^ (63 / 64 : ℝ)) := by
  let A : ℝ := ((2 ^ 35 : ℕ) : ℝ)
  have hA_gt1 : 1 < A := by
    have h1lt : (1 : ℕ) < 2 ^ 35 := Nat.one_lt_pow (by decide) (by decide)
    exact Nat.cast_lt.mpr h1lt
  have hA_pos : 0 < A := zero_lt_one.trans hA_gt1
  refine ⟨Nat.ceil (Real.exp (A ^ 4)), ?_, fun n hn => ?_⟩
  · have h27_35 : ((2 ^ 27 : ℕ) : ℝ) < A :=
      Nat.cast_lt.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 27 < 35))
    have hA_le_A4 : A ≤ A ^ 4 := by
      simpa using pow_le_pow_right₀ hA_gt1.le (by decide : 1 ≤ 4)
    have hlt_exp : ((2 ^ 27 : ℕ) : ℝ) < Real.exp (A ^ 4) := by
      have hexp := Real.add_one_le_exp (A ^ 4)
      linarith [h27_35, hA_le_A4, hexp]
    exact Nat.cast_lt.mp (hlt_exp.trans_le (Nat.le_ceil _))
  · apply Real.exp_lt_exp.mpr
    let x : ℝ := Real.log (n : ℝ)
    have hx_ge : A ^ 4 ≤ x := by
      have hn_R : Real.exp (A ^ 4) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hn_R
      exact (Real.le_log_iff_exp_le hn_pos).mpr hn_R
    have hx_pos : 0 < x := lt_of_lt_of_le (pow_pos hA_pos 4) hx_ge
    have h1_le_x : 1 ≤ x := (one_le_pow₀ hA_gt1.le).trans hx_ge
    have hlogx_bd : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
      have hxa : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
      rw [Real.log_rpow hx_pos] at hxa
      linarith
    have hlogx_sq : (Real.log x) ^ (2 : ℝ) ≤ 16 * x ^ (1 / 2 : ℝ) := by
      have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg h1_le_x
      have hsq := pow_le_pow_left₀ hlogx_nn hlogx_bd 2
      have hpow2 : (4 * x ^ (1 / 4 : ℝ)) ^ 2 = 16 * x ^ (1 / 2 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]
        norm_num
      have hlhs : (Real.log x) ^ (2 : ℕ) = (Real.log x) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      rw [hlhs, hpow2] at hsq
      exact hsq
    have hA_le_xq : A ≤ x ^ (1 / 4 : ℝ) := by
      have h1 : (A ^ 4) ^ (1 / 4 : ℝ) ≤ x ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hA_pos.le 4) hx_ge (by norm_num)
      have h2 : (A ^ 4) ^ (1 / 4 : ℝ) = A := by
        rw [← Real.rpow_natCast A 4, ← Real.rpow_mul hA_pos.le]
        norm_num
      rwa [h2] at h1
    have hx_quarter_le : x ^ (1 / 4 : ℝ) ≤ x ^ (31 / 64 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1_le_x (by norm_num)
    have hsplit_63 : x ^ (1 / 2 : ℝ) * x ^ (31 / 64 : ℝ) = x ^ (63 / 64 : ℝ) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have h16_eq : (2 ^ 30 : ℝ) * (16 * x ^ (1 / 2 : ℝ)) =
        ((2 ^ 34 : ℕ) : ℝ) * x ^ (1 / 2 : ℝ) := by
      have hnat_mul : (2 ^ 30 : ℝ) * 16 = ((2 ^ 34 : ℕ) : ℝ) := by
        have hnat : 2 ^ 30 * 16 = 2 ^ 34 := by decide
        calc (2 ^ 30 : ℝ) * 16 = ((2 ^ 30 * 16 : ℕ) : ℝ) := by norm_num
          _ = ((2 ^ 34 : ℕ) : ℝ) := by rw [hnat]
      rw [← mul_assoc, hnat_mul]
    have h34_lt_A : ((2 ^ 34 : ℕ) : ℝ) < A :=
      Nat.cast_lt.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 34 < 35))
    calc (2 ^ 30 : ℝ) * (Real.log x) ^ (2 : ℝ)
        ≤ (2 ^ 30 : ℝ) * (16 * x ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogx_sq (by positivity)
      _ = ((2 ^ 34 : ℕ) : ℝ) * x ^ (1 / 2 : ℝ) := h16_eq
      _ < A * x ^ (1 / 2 : ℝ) :=
          mul_lt_mul_of_pos_right h34_lt_A (Real.rpow_pos_of_pos hx_pos _)
      _ ≤ x ^ (31 / 64 : ℝ) * x ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (hA_le_xq.trans hx_quarter_le) (by positivity)
      _ = x ^ (63 / 64 : ℝ) := by rw [mul_comm, hsplit_63]

/-! ## 2. Principal Declaration: `unconditional_collatz_quasi_polylog_nat_density_one` -/

/-- **Principal Declaration 5 (`unconditional_collatz_quasi_polylog_nat_density_one`):**
Diagonalises `odd_fixed_floor_checkpoint_hierarchy` and `even_to_odd_fixed_floor_dyadic_lift`
to prove unconditional strict Natural Density `1` (`HasDyadicShellDecay`, `HasNaturalDensityZero`,
and `HasNatDensityOne`) at the quasi-polylogarithmic threshold
`f(n) = Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))`, together with a
strict asymptotic dominance witness past `2 ^ 27` below Campaign 10's `exp ((log n) ^ (63 / 64))`. -/
theorem unconditional_collatz_quasi_polylog_nat_density_one :
    let f : ℕ → ℝ := fun n => Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
    (∃ N₀ : ℕ, 2 ^ 27 < N₀ ∧ ∀ n ≥ N₀, f n < Real.exp ((Real.log (n : ℝ)) ^ (63 / 64 : ℝ))) ∧
    (∀ K : ℕ, 4 ≤ K →
      dyadicShellDensity (collatzExceptionalSet f) K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
    HasDyadicShellDecay (collatzExceptionalSet f) ∧
    HasNaturalDensityZero (collatzExceptionalSet f) ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))) := by
  intro f
  have hdom := quasi_polylog_lt_subexp_eventually
  have hshell : ∀ K : ℕ, 4 ≤ K →
      dyadicShellDensity (collatzExceptionalSet f) K ≤
        (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) := by
    intro K hK
    let v := Nat.log 2 K
    let r := 8 * (v + 1)
    let m₀ := 2 ^ 24 * (v + 1) ^ 2
    have hm₀_ge : 4096 ≤ m₀ := by
      have h1 : 1 ≤ (v + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      dsimp only [m₀]; omega
    have hsub : dyadicShell (collatzExceptionalSet f) K ⊆
        dyadicShell (collatzExceptionalSet (fun _ : ℕ => ((2 ^ m₀ : ℕ) : ℝ))) K := by
      intro n hn
      rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn ⊢
      rcases hn with ⟨⟨hn_lo, hn_hi⟩, hn1, hn_exc⟩
      refine ⟨⟨hn_lo, hn_hi⟩, hn1, ?_⟩
      exact lt_of_le_of_lt (two_pow_m0_le_quasi_polylog K n hK hn_lo) hn_exc
    have hdens_le : dyadicShellDensity (collatzExceptionalSet f) K ≤
        dyadicShellDensity (collatzExceptionalSet (fun _ : ℕ => ((2 ^ m₀ : ℕ) : ℝ))) K := by
      unfold dyadicShellDensity
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
    have hodd_bd : ∀ m : ℕ, m ≤ K →
        (((oddDyadicShell (m + 1)).filter (fun u : ℕ => 2 ^ m₀ < collatzOrbitMin u)).card : ℝ) ≤
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
      fun m hmK => odd_fixed_floor_checkpoint_hierarchy r K m₀ m hm₀_ge hmK (diag_guard_holds K m hmK)
    have hlift := even_to_odd_fixed_floor_dyadic_lift m₀ K
      (((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1))
      ((2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) (by positivity) (by positivity) hodd_bd
    exact hdens_le.trans (hlift.trans (diag_exp_absorption K))
  have hdecay : HasDyadicShellDecay (collatzExceptionalSet f) := by
    rw [HasDyadicShellDecay, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M₀, hM₀⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)) |> fun ht => Metric.tendsto_atTop.mp ht ε hε
    refine ⟨max 4 (2 ^ M₀), fun K hK => ?_⟩
    have hK4 : 4 ≤ K := le_trans (le_max_left _ _) hK
    have hK_M0 : 2 ^ M₀ ≤ K := le_trans (le_max_right _ _) hK
    have hv_ge : M₀ ≤ (Nat.log 2 K + 1) ^ 2 := by
      have hlog : M₀ ≤ Nat.log 2 K :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hK_M0
      have h1 : 1 ≤ Nat.log 2 K + 1 := by omega
      calc M₀ ≤ Nat.log 2 K + 1 := by omega
        _ ≤ (Nat.log 2 K + 1) ^ 2 := by nlinarith
    have hm0 := hM₀ ((Nat.log 2 K + 1) ^ 2) hv_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm0
    have hb := hshell K hK4
    have hrew : (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) =
        (1 / 2 : ℝ) ^ ((Nat.log 2 K + 1) ^ 2) := by
      rw [← Real.rpow_natCast (1 / 2 : ℝ), one_div, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num)]
    rw [hrew] at hb
    have hnn : 0 ≤ dyadicShellDensity (collatzExceptionalSet f) K := by
      unfold dyadicShellDensity; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hb.trans_lt hm0
  have hnat0 : HasNaturalDensityZero (collatzExceptionalSet f) :=
    dyadic_shell_decay_implies_natural_density_zero (collatzExceptionalSet f) hdecay
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))) := by
    have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))} = collatzExceptionalSet f := by
      ext n; simp [collatzExceptionalSet]
    unfold HasNatDensityOne
    rwa [hP_eq]
  exact ⟨hdom, hshell, hdecay, hnat0, hnat1⟩

end PostTaoBridge.QuasiPolylogCheckpointRelay

/- APAF Bioinformatics | QuasiPolylogCheckpointRelay.lean | Approved | 2026-12-06 -/
