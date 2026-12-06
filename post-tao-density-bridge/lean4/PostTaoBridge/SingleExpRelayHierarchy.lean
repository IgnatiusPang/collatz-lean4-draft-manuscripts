/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SuffixMomentAndPointwiseFiber
import PostTaoBridge.SubpolynomialNaturalDensityRelay

/-!
# Campaign 10 Part 2A: Single-Exponential Odd-Shell & Dyadic-Shell Hierarchy

Eliminates all three doubly-exponential bottlenecks (`L ↦ 2*L + 9` Gaussian sum drift,
`L^2` Cauchy-Schwarz squaring, and per-leg even-shell round-tripping) to establish:
1. `odd_single_exponential_relay_hierarchy`: pure odd-shell inductive decay with exponent
   denominator `2^(4*r + 14)` and prefactor `2^(16 + 10*r)`;
2. `multileg_single_exponential_dyadic_shell_hierarchy`: single final even lift giving
   `dyadicShellDensity (collatzExceptionalSet (fun n => n ^ ((9/10)^(r+1)))) K ≤ 2^(18+10*r) * 2^(-K / 2^(5*r+15))`.
-/

namespace PostTaoBridge.LogPowerSubexpNaturalDensityRelay

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.MultiLegKorecPreExhaustionRelay
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SuffixMomentAndPointwiseFiber

/-! ## 1. Opaque-Parameter Arithmetic & Exponential-Absorption Helpers -/

private lemma succ_mul_pow_le_two_pow_base (r : ℕ) :
    (27 + 10 * r) * 2 ^ (4 * r + 18) ≤ 2 ^ (26 + 10 * r) := by
  induction r with
  | zero =>
      have hpow : 2 ^ 26 = 256 * 2 ^ 18 := by
        rw [show 26 = 8 + 18 by decide, pow_add]; norm_num
      have hmul : (27 : ℕ) * 2 ^ 18 ≤ 256 * 2 ^ 18 := Nat.mul_le_mul_right _ (by decide)
      simp only [Nat.mul_zero, Nat.zero_add, hpow]
      exact hmul
  | succ r ih =>
      have hstep : 27 + 10 * (r + 1) ≤ 64 * (27 + 10 * r) := by omega
      have hpow_m : 2 ^ (4 * (r + 1) + 18) = 16 * 2 ^ (4 * r + 18) := by
        rw [show 4 * (r + 1) + 18 = (4 * r + 18) + 4 by omega, pow_add]; ring
      have hpow_r : 2 ^ (26 + 10 * (r + 1)) = 1024 * 2 ^ (26 + 10 * r) := by
        rw [show 26 + 10 * (r + 1) = (26 + 10 * r) + 10 by omega, pow_add]; ring
      calc (27 + 10 * (r + 1)) * 2 ^ (4 * (r + 1) + 18)
          = (27 + 10 * (r + 1)) * (16 * 2 ^ (4 * r + 18)) := by rw [hpow_m]
        _ ≤ (64 * (27 + 10 * r)) * (16 * 2 ^ (4 * r + 18)) := Nat.mul_le_mul_right _ hstep
        _ = 1024 * ((27 + 10 * r) * 2 ^ (4 * r + 18)) := by ring
        _ ≤ 1024 * 2 ^ (26 + 10 * r) := Nat.mul_le_mul_left 1024 ih
        _ = 2 ^ (26 + 10 * (r + 1)) := hpow_r.symm

private lemma succ_mul_pow_le_two_pow_step (P u : ℕ) (h : (u + 1) * P ≤ 2 ^ u) :
    (u + 2) * P ≤ 2 ^ (u + 1) := by
  have h2 : u + 2 ≤ 2 * (u + 1) := by omega
  calc (u + 2) * P ≤ (2 * (u + 1)) * P := Nat.mul_le_mul_right P h2
    _ = 2 * ((u + 1) * P) := Nat.mul_assoc 2 (u + 1) P
    _ ≤ 2 * 2 ^ u := Nat.mul_le_mul_left 2 h
    _ = 2 ^ (u + 1) := (pow_succ' 2 u).symm

private lemma succ_mul_pow_le_two_pow_gen (k P : ℕ) (hbase : (k + 1) * P ≤ 2 ^ k) :
    ∀ d : ℕ, (k + d + 1) * P ≤ 2 ^ (k + d) := by
  intro d
  induction d with
  | zero => simpa using hbase
  | succ d ih =>
      have heq1 : k + (d + 1) + 1 = (k + d) + 2 := by omega
      have heq2 : k + (d + 1) = (k + d) + 1 := by omega
      rw [heq1, heq2]
      exact succ_mul_pow_le_two_pow_step P (k + d) ih

private lemma succ_mul_pow_le_two_pow (r u : ℕ) (hu : 26 + 10 * r ≤ u) :
    (u + 1) * 2 ^ (4 * r + 18) ≤ 2 ^ u := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hu
  have hbase : ((26 + 10 * r) + 1) * 2 ^ (4 * r + 18) ≤ 2 ^ (26 + 10 * r) := by
    rw [show (26 + 10 * r) + 1 = 27 + 10 * r by omega]
    exact succ_mul_pow_le_two_pow_base r
  have hgen := succ_mul_pow_le_two_pow_gen (26 + 10 * r) (2 ^ (4 * r + 18)) hbase d
  rwa [← hd] at hgen

private lemma m_mul_rpow_absorb_step (r m : ℕ)
    (hm : (26 + 10 * r) * 2 ^ (4 * r + 18) ≤ m) :
    (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 17) : ℕ) : ℝ)) ≤
      (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ)) := by
  let D := 2 ^ (4 * r + 18)
  let u := m / D
  have hu_ge : 26 + 10 * r ≤ u := (Nat.le_div_iff_mul_le (by positivity : 0 < D)).mpr hm
  have hm_le_nat : m ≤ 2 ^ u := by
    have hdiv : m ≤ (u + 1) * D := by
      have hdm : m / D * D + m % D = m := Nat.div_add_mod' m D
      have hmod := Nat.mod_lt m (by positivity : 0 < D)
      have h1 : m ≤ u * D + D := by dsimp [u]; omega
      linarith [show (u + 1) * D = u * D + D by ring]
    exact hdiv.trans (succ_mul_pow_le_two_pow r u hu_ge)
  have hu_le_R : (u : ℝ) ≤ (m : ℝ) / (D : ℝ) := by
    have hmul : u * D ≤ m := Nat.div_mul_le_self m D
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast hmul)
  have hm_le_rpow : (m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ)) := by
    have h1 : (m : ℝ) ≤ (2 : ℝ) ^ u := by exact_mod_cast hm_le_nat
    have h2 : (2 : ℝ) ^ u ≤ (2 : ℝ) ^ ((m : ℝ) / (D : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) u]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hu_le_R
    exact h1.trans h2
  have hD_eq : ((2 ^ (4 * r + 18) : ℕ) : ℝ) = 2 * ((2 ^ (4 * r + 17) : ℕ) : ℝ) := by
    rw [show 4 * r + 18 = (4 * r + 17) + 1 by omega, pow_succ']; push_cast; ring
  have hexp : -(m : ℝ) / ((2 ^ (4 * r + 17) : ℕ) : ℝ) + (m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ) =
      -(m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ) := by
    rw [hD_eq]; ring
  calc (m : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 17) : ℕ) : ℝ))
      ≤ (2 : ℝ) ^ ((m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ)) *
          (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 17) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hm_le_rpow (by positivity)
    _ = (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 17) : ℕ) : ℝ) + (m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ)) := by
        rw [← Real.rpow_add (by norm_num), add_comm]
    _ = (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ)) := by rw [hexp]

private lemma single_exp_small_m_closure (r m : ℕ)
    (hm_lt : m < (26 + 10 * r) * 2 ^ (4 * r + 18)) :
    (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
        (u : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 2)) < (collatzOrbitMin u : ℝ))).card : ℝ) ≤
      (2 ^ (26 + 10 * r) : ℝ) * (2 : ℝ) ^ m *
        (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ)) := by
  have hcard : ((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
      (u : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 2)) < (collatzOrbitMin u : ℝ))).card ≤ 2 ^ m := by
    have h1 := Finset.card_filter_le (oddDyadicShell (m + 1))
      (fun u : ℕ => (u : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 2)) < (collatzOrbitMin u : ℝ))
    have h2 : (oddDyadicShell (m + 1)).card ≤ (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card := by
      rw [oddDyadicShell, Nat.add_sub_cancel]
      exact Finset.card_filter_le _ _
    have h3 : (Finset.Ico (2 ^ m) (2 ^ (m + 1))).card = 2 ^ m := by
      rw [Nat.card_Ico, pow_succ', Nat.two_mul, Nat.add_sub_cancel]
    exact le_trans h1 (le_trans h2 h3.le)
  have hdiv_le : (m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ) ≤ ((26 + 10 * r : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hm_lt.le
  have hpow_ge : (1 : ℝ) ≤ (2 ^ (26 + 10 * r) : ℝ) *
      (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ)) := by
    have hexp : (-((26 + 10 * r : ℕ) : ℝ)) ≤ -(m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ) := by
      rw [neg_div]; exact neg_le_neg hdiv_le
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    have hprod : (2 ^ (26 + 10 * r) : ℝ) * (2 : ℝ) ^ (-((26 + 10 * r : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    linarith [mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (2 ^ (26 + 10 * r) : ℝ))]
  calc (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          (u : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 2)) < (collatzOrbitMin u : ℝ))).card : ℝ)
      ≤ (2 : ℝ) ^ m := by exact_mod_cast hcard
    _ = (2 : ℝ) ^ m * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ m * ((2 ^ (26 + 10 * r) : ℝ) *
          (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_ge (by positivity)
    _ = (2 ^ (26 + 10 * r) : ℝ) * (2 : ℝ) ^ m *
          (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ)) := by ring

private lemma slice_exponent_gain_le (L m H k_tgt : ℕ) (hk : m / 2 ≤ k_tgt)
    (hH : H = m / 2 ^ (L + 3)) :
    (2 * H : ℝ) - (k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ) ≤ 1 - (m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ) := by
  have h2H_le : (2 * H : ℝ) ≤ (m : ℝ) / (4 * ((2 ^ L : ℕ) : ℝ)) := by
    have h1 : 2 * (H : ℝ) = 2 * ((m / 2 ^ (L + 3) : ℕ) : ℝ) := by rw [hH]
    have h2 : ((m / 2 ^ (L + 3) : ℕ) : ℝ) ≤ (m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self m (2 ^ (L + 3))
    have h8 : ((2 ^ (L + 3) : ℕ) : ℝ) = 8 * ((2 ^ L : ℕ) : ℝ) := by
      rw [pow_add]; push_cast; ring
    rw [show (2 * H : ℝ) = 2 * (H : ℝ) by norm_num, h1]
    calc 2 * ((m / 2 ^ (L + 3) : ℕ) : ℝ)
        ≤ 2 * ((m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = (m : ℝ) / (4 * ((2 ^ L : ℕ) : ℝ)) := by rw [h8]; ring
  have hk_ge : (m : ℝ) / (2 * ((2 ^ L : ℕ) : ℝ)) - 1 ≤ (k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ) := by
    have hnat : m ≤ 2 * (m / 2) + 1 := by omega
    have hR : (m : ℝ) / 2 - 1 ≤ (k_tgt : ℝ) := by
      have hmR : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      have hkR : ((m / 2 : ℕ) : ℝ) ≤ (k_tgt : ℝ) := by exact_mod_cast hk
      linarith
    have h2L_pos : (0 : ℝ) < ((2 ^ L : ℕ) : ℝ) := by positivity
    have h1L : 1 / ((2 ^ L : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one h2L_pos]; exact_mod_cast Nat.one_le_pow L 2 (by decide)
    have hdiv := div_le_div_of_nonneg_right hR h2L_pos.le
    calc (m : ℝ) / (2 * ((2 ^ L : ℕ) : ℝ)) - 1
        ≤ (m : ℝ) / (2 * ((2 ^ L : ℕ) : ℝ)) - 1 / ((2 ^ L : ℕ) : ℝ) := by linarith
      _ = ((m : ℝ) / 2 - 1) / ((2 ^ L : ℕ) : ℝ) := by ring
      _ ≤ (k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ) := hdiv
  have h8 : ((2 ^ (L + 3) : ℕ) : ℝ) = 8 * ((2 ^ L : ℕ) : ℝ) := by
    rw [pow_add]; push_cast; ring
  have halg : (m : ℝ) / (4 * ((2 ^ L : ℕ) : ℝ)) - ((m : ℝ) / (2 * ((2 ^ L : ℕ) : ℝ)) - 1) =
      1 - (m : ℝ) / (4 * ((2 ^ L : ℕ) : ℝ)) := by ring
  have hm_div_cmp : (m : ℝ) / (8 * ((2 ^ L : ℕ) : ℝ)) ≤ (m : ℝ) / (4 * ((2 ^ L : ℕ) : ℝ)) := by
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg m) (by positivity) ?_
    have hnn : (0 : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by positivity
    linarith
  rw [h8]
  linarith

private lemma odd_slice_card_bound (m L q t H S k_tgt M_S : ℕ)
    (C_r θr θr1 : ℝ)
    (_hm_220 : 220 ≤ m)
    (hq : q = m / 22)
    (ht : t = 10 * q)
    (hH : H = m / 2 ^ (L + 3))
    (_h2H_le_q : 2 * H ≤ q)
    (hS_lo : 19 * q ≤ S)
    (hS_hi : S ≤ m - 2)
    (hM_eq : M_S = 2 ^ (S + 2 * H) / 3 ^ t + 1)
    (hk_eq : k_tgt = Nat.log 2 ((3 ^ t * 2 ^ m) / 2 ^ S))
    (hθr1_eq : θr1 = (9 / 10 : ℝ) * θr)
    (hθr_pos : 0 < θr)
    (hC_nn : 0 ≤ C_r)
    (hwin_drop : ∀ x ∈ oddDyadicShell (m + 1),
      syrHalvingTuple t x ∈ goodSuffixSlice t S H →
      ((Nat.iterate syrOddStep t x : ℕ) : ℝ) < (2 : ℝ) ^ ((9 / 10 : ℝ) * (m : ℝ)) ∧
      m / 2 ≤ k_tgt ∧
      Nat.iterate syrOddStep t x ∈
        oddDyadicShell (k_tgt + 1) ∪ oddDyadicShell (k_tgt + 2) ∪ oddDyadicShell (k_tgt + 3))
    (ih : ∀ k : ℕ,
      (((oddDyadicShell (k + 1)).filter (fun y : ℕ =>
          (y : ℝ) ^ θr < (collatzOrbitMin y : ℝ))).card : ℝ) ≤
        C_r * (2 : ℝ) ^ k * (2 : ℝ) ^ (-(k : ℝ) / ((2 ^ L : ℕ) : ℝ))) :
    (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
        syrHalvingTuple t u ∈ goodSuffixSlice t S H ∧ (u : ℝ) ^ θr1 < (collatzOrbitMin u : ℝ))).card : ℝ) ≤
      28 * C_r * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
  let S_slice := (oddDyadicShell (m + 1)).filter (fun u => syrHalvingTuple t u ∈ goodSuffixSlice t S H)
  let E_bad := fun k : ℕ => (oddDyadicShell (k + 1)).filter (fun y : ℕ => (y : ℝ) ^ θr < (collatzOrbitMin y : ℝ))
  let Y_bad := E_bad k_tgt ∪ E_bad (k_tgt + 1) ∪ E_bad (k_tgt + 2)
  have hM_pos : 1 ≤ M_S := by rw [hM_eq]; exact Nat.succ_le_succ (Nat.zero_le _)
  have hS_pos : ∀ u ∈ S_slice, 1 ≤ u := by
    intro u hu
    rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu
    exact le_trans (Nat.one_le_pow _ _ (by decide)) hu.1.1.1
  have hS_sum : ∀ u ∈ S_slice, (syrHalvingTuple t u).sum = S := by
    intro u hu
    have hg := (Finset.mem_filter.mp hu).2
    rw [goodSuffixSlice, Finset.mem_filter] at hg
    exact hg.2.1
  have hS_lt : ∀ u ∈ S_slice, syracuseTupleC (syrHalvingTuple t u) < M_S * 3 ^ t := by
    intro u hu
    have hg := (Finset.mem_filter.mp hu).2
    rw [goodSuffixSlice, Finset.mem_filter] at hg
    have hdm : 2 ^ (S + 2 * H) / 3 ^ t * 3 ^ t + 2 ^ (S + 2 * H) % 3 ^ t = 2 ^ (S + 2 * H) :=
      Nat.div_add_mod' _ _
    have hmod := Nat.mod_lt (2 ^ (S + 2 * H)) (by positivity : 0 < 3 ^ t)
    have hlt_M : 2 ^ (S + 2 * H) < M_S * 3 ^ t := by
      rw [hM_eq, Nat.add_mul, one_mul]
      linarith [hdm, hmod]
    exact lt_trans hg.2.2 hlt_M
  have hfib := (syracuse_pointwise_fiber_bound S_slice Y_bad t S M_S hM_pos hS_pos hS_sum hS_lt).2
  have hE_sub :
      (oddDyadicShell (m + 1)).filter (fun u =>
        syrHalvingTuple t u ∈ goodSuffixSlice t S H ∧ (u : ℝ) ^ θr1 < (collatzOrbitMin u : ℝ)) ⊆
        S_slice.filter (fun u => Nat.iterate syrOddStep t u ∈ Y_bad) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hx with ⟨hx_odd, hgood, hx_exc⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx_odd, hgood⟩, ?_⟩
    have hx_mem := hx_odd
    rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hx_mem
    have hx_pos : 1 ≤ x := le_trans (Nat.one_le_pow _ _ (by decide)) hx_mem.1.1
    have hxw := hwin_drop x hx_odd hgood
    let y := Nat.iterate syrOddStep t x
    have hy_rpow_lt : (y : ℝ) ^ θr < ((2 : ℝ) ^ ((9 / 10 : ℝ) * (m : ℝ))) ^ θr :=
      Real.rpow_lt_rpow (Nat.cast_nonneg y) hxw.1 hθr_pos
    have hrhs_eq : ((2 : ℝ) ^ ((9 / 10 : ℝ) * (m : ℝ))) ^ θr = (2 : ℝ) ^ (θr1 * (m : ℝ)) := by
      rw [← Real.rpow_mul (by norm_num), hθr1_eq]; ring_nf
    have hθr1_nn : 0 ≤ θr1 := by rw [hθr1_eq]; positivity
    have h2m_le_x : (2 : ℝ) ^ (θr1 * (m : ℝ)) ≤ (x : ℝ) ^ θr1 := by
      have h1 : (2 : ℝ) ^ m ≤ (x : ℝ) := by exact_mod_cast hx_mem.1.1
      have h2 := Real.rpow_le_rpow (by positivity) h1 hθr1_nn
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num), mul_comm (m : ℝ)] at h2
      exact h2
    have hmin_le : collatzOrbitMin x ≤ collatzOrbitMin y :=
      ((collatzOrbitMin_syrOddStep_and_pow2_dominance x t 0).2.2.2 hx_pos hx_mem.2).2.2
    have hy_exc : (y : ℝ) ^ θr < (collatzOrbitMin y : ℝ) := by
      have hminR : (collatzOrbitMin x : ℝ) ≤ (collatzOrbitMin y : ℝ) := Nat.cast_le.mpr hmin_le
      linarith [hy_rpow_lt, hrhs_eq, h2m_le_x, hx_exc]
    have hy_sh := hxw.2.2
    rw [Finset.mem_union, Finset.mem_union] at hy_sh ⊢
    rcases hy_sh with (h1 | h2) | h3
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨h1, hy_exc⟩))
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨h2, hy_exc⟩))
    · exact Or.inr (Finset.mem_filter.mpr ⟨h3, hy_exc⟩)
  have hE_le_MY :
      ((oddDyadicShell (m + 1)).filter (fun u =>
        syrHalvingTuple t u ∈ goodSuffixSlice t S H ∧
        (u : ℝ) ^ θr1 < (collatzOrbitMin u : ℝ))).card ≤ M_S * Y_bad.card :=
    (Finset.card_le_card hE_sub).trans hfib
  have h3t_le_2SH : 3 ^ t ≤ 2 ^ (S + 2 * H) := by
    have h3_10 : (3 ^ 10 : ℕ) ≤ 2 ^ 19 := by decide
    calc 3 ^ t = (3 ^ 10) ^ q := by rw [ht, pow_mul]
      _ ≤ (2 ^ 19) ^ q := Nat.pow_le_pow_left h3_10 q
      _ = 2 ^ (19 * q) := by rw [← pow_mul]
      _ ≤ 2 ^ (S + 2 * H) := Nat.pow_le_pow_right (by decide) (by omega)
  have hMS_mul : M_S * 3 ^ t ≤ 2 * 2 ^ (S + 2 * H) := by
    have h1 : (M_S - 1) * 3 ^ t ≤ 2 ^ (S + 2 * H) := by
      rw [hM_eq, Nat.add_sub_cancel]; exact Nat.div_mul_le_self _ _
    have hMeq : M_S * 3 ^ t = (M_S - 1) * 3 ^ t + 3 ^ t := by
      calc M_S * 3 ^ t = ((M_S - 1) + 1) * 3 ^ t := by rw [Nat.sub_add_cancel hM_pos]
        _ = (M_S - 1) * 3 ^ t + 3 ^ t := by rw [Nat.add_mul, one_mul]
    calc M_S * 3 ^ t = (M_S - 1) * 3 ^ t + 3 ^ t := hMeq
      _ ≤ 2 ^ (S + 2 * H) + 2 ^ (S + 2 * H) := Nat.add_le_add h1 h3t_le_2SH
      _ = 2 * 2 ^ (S + 2 * H) := by ring
  have hk_ge : m / 2 ≤ k_tgt := by
    have h3_10_lo : 2 ^ 15 ≤ 3 ^ 10 := by decide
    have h3t_lo : 2 ^ (15 * q) ≤ 3 ^ t := by
      rw [ht]; calc 2 ^ (15 * q) = (2 ^ 15) ^ q := by rw [pow_mul]
        _ ≤ (3 ^ 10) ^ q := Nat.pow_le_pow_left h3_10_lo q
        _ = 3 ^ (10 * q) := by rw [← pow_mul]
    have hdiv_ge : 2 ^ (m / 2) ≤ (3 ^ t * 2 ^ m) / 2 ^ S := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have hexp : m / 2 + S ≤ 15 * q + m := by
        subst hq
        clear hk_eq hM_eq hH ht hwin_drop ih
        omega
      calc 2 ^ (m / 2) * 2 ^ S = 2 ^ (m / 2 + S) := (pow_add _ _ _).symm
        _ ≤ 2 ^ (15 * q + m) := Nat.pow_le_pow_right (by decide) hexp
        _ = 2 ^ (15 * q) * 2 ^ m := by rw [pow_add]
        _ ≤ 3 ^ t * 2 ^ m := Nat.mul_le_mul_right _ h3t_lo
    rw [hk_eq]
    exact (Nat.le_log_iff_pow_le (by decide : 1 < 2)
      (lt_of_lt_of_le (by positivity) hdiv_ge).ne').mpr hdiv_ge
  have hk2S_le : 2 ^ k_tgt * 2 ^ S ≤ 3 ^ t * 2 ^ m := by
    have hS_le_m : S ≤ m := le_trans hS_hi (Nat.sub_le m 2)
    have hdiv_pos : 0 < (3 ^ t * 2 ^ m) / 2 ^ S :=
      Nat.div_pos (le_trans (Nat.pow_le_pow_right (by decide) hS_le_m)
        (Nat.le_mul_of_pos_left _ (by positivity))) (by positivity)
    rw [hk_eq]
    exact (Nat.le_div_iff_mul_le (by positivity)).mp (Nat.pow_log_le_self 2 hdiv_pos.ne')
  have hMS_2k : M_S * 2 ^ k_tgt ≤ 2 * 2 ^ m * 2 ^ (2 * H) := by
    have hpos32 : 0 < 3 ^ t * 2 ^ S := by positivity
    have hstep : (3 ^ t * 2 ^ S) * (M_S * 2 ^ k_tgt) ≤ (3 ^ t * 2 ^ S) * (2 * 2 ^ m * 2 ^ (2 * H)) := by
      calc (3 ^ t * 2 ^ S) * (M_S * 2 ^ k_tgt)
          = (M_S * 3 ^ t) * (2 ^ k_tgt * 2 ^ S) := by ring
        _ ≤ (2 * 2 ^ (S + 2 * H)) * (3 ^ t * 2 ^ m) := Nat.mul_le_mul hMS_mul hk2S_le
        _ = (3 ^ t * 2 ^ S) * (2 * 2 ^ m * 2 ^ (2 * H)) := by rw [pow_add]; ring
    exact Nat.le_of_mul_le_mul_left hstep hpos32
  have hY_bd : (Y_bad.card : ℝ) ≤
      7 * C_r * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
    have hd : ∀ d : ℕ, d ≤ 2 → ((E_bad (k_tgt + d)).card : ℝ) ≤
        C_r * (2 : ℝ) ^ d * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
      intro d _
      have hih := ih (k_tgt + d)
      have hpow_le : (2 : ℝ) ^ (-((k_tgt + d : ℕ) : ℝ) / ((2 ^ L : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hle : (k_tgt : ℝ) ≤ ((k_tgt + d : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right k_tgt d
        have hdiv := div_le_div_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ ((2 ^ L : ℕ) : ℝ))
        rw [neg_div, neg_div]
        exact neg_le_neg hdiv
      calc ((E_bad (k_tgt + d)).card : ℝ)
          ≤ C_r * (2 : ℝ) ^ (k_tgt + d) * (2 : ℝ) ^ (-((k_tgt + d : ℕ) : ℝ) / ((2 ^ L : ℕ) : ℝ)) := hih
        _ ≤ C_r * ((2 : ℝ) ^ k_tgt * (2 : ℝ) ^ d) * (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
            rw [pow_add]; exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = C_r * (2 : ℝ) ^ d * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by ring
    have hunion_nat : Y_bad.card ≤
        (E_bad k_tgt).card + (E_bad (k_tgt + 1)).card + (E_bad (k_tgt + 2)).card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hunion_R : (Y_bad.card : ℝ) ≤
        ((E_bad k_tgt).card : ℝ) + ((E_bad (k_tgt + 1)).card : ℝ) + ((E_bad (k_tgt + 2)).card : ℝ) := by
      exact_mod_cast hunion_nat
    have hd0 := hd 0 (by decide)
    have hd1 := hd 1 (by decide)
    have hd2 := hd 2 (by decide)
    norm_num [Nat.cast_pow] at hd0 hd1 hd2
    have hsum_bd' : ((E_bad k_tgt).card : ℝ) + ((E_bad (k_tgt + 1)).card : ℝ) +
        ((E_bad (k_tgt + 2)).card : ℝ) ≤
        7 * C_r * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
      calc ((E_bad k_tgt).card : ℝ) + ((E_bad (k_tgt + 1)).card : ℝ) + ((E_bad (k_tgt + 2)).card : ℝ)
          ≤ C_r * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ)) +
              C_r * 2 * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ)) +
              C_r * 4 * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by
            push_cast at hd0 hd1 hd2 ⊢; linarith
        _ = 7 * C_r * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by ring
    exact hunion_R.trans hsum_bd'
  have hexp_gain := slice_exponent_gain_le L m H k_tgt hk_ge hH
  have hpow_gain : (2 : ℝ) ^ (2 * H) * (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ)) ≤
      2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * H), ← Real.rpow_add (by norm_num),
      neg_div, ← sub_eq_add_neg]
    have hexp_gain' : ((2 * H : ℕ) : ℝ) - (k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ) ≤
        1 - (m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hexp_gain
    have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_gain'
    have hrhs : (2 : ℝ) ^ (1 - (m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) =
        2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one, ← neg_div]
    exact h1.trans_eq hrhs
  have hE_R : (((oddDyadicShell (m + 1)).filter (fun u =>
      syrHalvingTuple t u ∈ goodSuffixSlice t S H ∧ (u : ℝ) ^ θr1 < (collatzOrbitMin u : ℝ))).card : ℝ) ≤
      (M_S : ℝ) * (Y_bad.card : ℝ) := by exact_mod_cast hE_le_MY
  have hMS_2k_R : (M_S : ℝ) * (2 : ℝ) ^ k_tgt ≤ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * H) := by
    exact_mod_cast hMS_2k
  calc (((oddDyadicShell (m + 1)).filter (fun u =>
          syrHalvingTuple t u ∈ goodSuffixSlice t S H ∧
          (u : ℝ) ^ θr1 < (collatzOrbitMin u : ℝ))).card : ℝ)
      ≤ (M_S : ℝ) * (Y_bad.card : ℝ) := hE_R
    _ ≤ (M_S : ℝ) * (7 * C_r * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hY_bd (Nat.cast_nonneg _)
    _ = 7 * C_r * ((M_S : ℝ) * (2 : ℝ) ^ k_tgt) * (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ)) := by ring
    _ ≤ 7 * C_r * (2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (2 * H)) *
          (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMS_2k_R (by positivity)) (by positivity)
    _ = 14 * C_r * (2 : ℝ) ^ m * ((2 : ℝ) ^ (2 * H) * (2 : ℝ) ^ (-(k_tgt : ℝ) / ((2 ^ L : ℕ) : ℝ))) := by ring
    _ ≤ 14 * C_r * (2 : ℝ) ^ m * (2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow_gain (by positivity)
    _ = 28 * C_r * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by ring

private lemma odd_inductive_step_large_m (r m : ℕ)
    (ih : ∀ k : ℕ,
      (((oddDyadicShell (k + 1)).filter (fun u : ℕ =>
          (u : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)) < (collatzOrbitMin u : ℝ))).card : ℝ) ≤
        (2 ^ (16 + 10 * r) : ℝ) * (2 : ℝ) ^ k *
          (2 : ℝ) ^ (-(k : ℝ) / ((2 ^ (4 * r + 14) : ℕ) : ℝ)))
    (hm_ge : (26 + 10 * r) * 2 ^ (4 * r + 18) ≤ m) :
    (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
        (u : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 2)) < (collatzOrbitMin u : ℝ))).card : ℝ) ≤
      (2 ^ (26 + 10 * r) : ℝ) * (2 : ℝ) ^ m *
        (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ)) := by
  let L := 4 * r + 14
  let C_r : ℝ := (2 ^ (16 + 10 * r) : ℝ)
  have hm_220 : 220 ≤ m := by
    have h1 : 220 ≤ 26 * 2 ^ 18 := by decide
    have h2 : 26 * 2 ^ 18 ≤ (26 + 10 * r) * 2 ^ (4 * r + 18) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
    exact le_trans (le_trans h1 h2) hm_ge
  let q := m / 22
  let t := 10 * q
  let B0 := t / 16 + 1
  let H := m / 2 ^ (L + 3)
  have h2H_le_q : 2 * H ≤ q := by
    have h2L : 2 ^ 17 ≤ 2 ^ (L + 3) := Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
    have hdiv : m / 2 ^ (L + 3) ≤ m / 2 ^ 17 := Nat.div_le_div_left h2L (by positivity)
    dsimp only [H, q]
    omega
  have hwin := goodSuffixSlice_drop_and_odd_window m H hm_220 h2H_le_q
  let θr : ℝ := (9 / 10 : ℝ) ^ (r + 1)
  let θr1 : ℝ := (9 / 10 : ℝ) ^ (r + 2)
  have hθr1_eq : θr1 = (9 / 10 : ℝ) * θr := by dsimp [θr, θr1]; rw [pow_succ]; ring
  let E_odd := (oddDyadicShell (m + 1)).filter (fun u : ℕ => (u : ℝ) ^ θr1 < (collatzOrbitMin u : ℝ))
  let E_sum_out := (oddDyadicShell (m + 1)).filter (fun u : ℕ =>
    ¬ (2 * t - B0 ≤ (syrHalvingTuple t u).sum ∧ (syrHalvingTuple t u).sum ≤ 2 * t + B0))
  let E_suf_hi := (oddDyadicShell (m + 1)).filter (fun u : ℕ =>
    (syrHalvingTuple t u).sum ≤ m - 2 ∧
    2 ^ ((syrHalvingTuple t u).sum + 2 * H) ≤ syracuseTupleC (syrHalvingTuple t u))
  let E_slice : ℕ → Finset ℕ := fun S =>
    (oddDyadicShell (m + 1)).filter (fun u : ℕ =>
      syrHalvingTuple t u ∈ goodSuffixSlice t S H ∧ (u : ℝ) ^ θr1 < (collatzOrbitMin u : ℝ))
  have hpart : E_odd ⊆ E_sum_out ∪ E_suf_hi ∪ (Finset.Icc (2 * t - B0) (2 * t + B0)).biUnion E_slice := by
    intro u hu
    dsimp only [E_odd, E_sum_out, E_suf_hi, E_slice] at hu ⊢
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion] at hu ⊢
    by_cases hsum : 2 * t - B0 ≤ (syrHalvingTuple t u).sum ∧ (syrHalvingTuple t u).sum ≤ 2 * t + B0
    · have hsum_m2 : (syrHalvingTuple t u).sum ≤ m - 2 := le_trans hsum.2 hwin.1
      by_cases hC : syracuseTupleC (syrHalvingTuple t u) < 2 ^ ((syrHalvingTuple t u).sum + 2 * H)
      · refine Or.inr ⟨(syrHalvingTuple t u).sum, Finset.mem_Icc.mpr hsum, hu.1, ?_, hu.2⟩
        have hu_mem := hu.1
        rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_mem
        have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_mem.1.1
        rw [goodSuffixSlice, Finset.mem_filter, posTuplesLe_mem_iff]
        exact ⟨⟨syrHalvingTuple_length t u, syrHalvingTuple_pos hu_pos hu_mem.2, le_rfl⟩, rfl, hC⟩
      · exact Or.inl (Or.inr ⟨hu.1, hsum_m2, Nat.not_lt.mp hC⟩)
    · exact Or.inl (Or.inl ⟨hu.1, hsum⟩)
  have hslice_bd : ∀ S ∈ Finset.Icc (2 * t - B0) (2 * t + B0),
      ((E_slice S).card : ℝ) ≤ 28 * C_r * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
    intro S hS
    exact odd_slice_card_bound m L q t H S (Nat.log 2 ((3 ^ t * 2 ^ m) / 2 ^ S))
      (2 ^ (S + 2 * H) / 3 ^ t + 1) C_r θr θr1 hm_220 rfl rfl rfl h2H_le_q
      (le_trans hwin.2.1 (Finset.mem_Icc.mp hS).1) (le_trans (Finset.mem_Icc.mp hS).2 hwin.1)
      rfl rfl hθr1_eq (by positivity) (by positivity)
      (fun x hx hgood =>
        let hw := hwin.2.2 S hS x hx hgood
        ⟨hw.2.1, hw.2.2.1, hw.2.2.2.2⟩)
      ih
  have hm1_ge2 : 2 ≤ m + 1 := by omega
  have hshell_card_le : ((oddDyadicShell (m + 1)).card : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
    rw [oddDyadicShell_card_local hm1_ge2, Nat.succ_sub_succ_eq_sub]
    push_cast; rfl
  have hpow_m1 : (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ m := by
    have hm1 : (m - 1) + 1 = m := by omega
    calc (2 : ℝ) ^ (m - 1) * 2 = (2 : ℝ) ^ ((m - 1) + 1) := (pow_succ (2 : ℝ) (m - 1)).symm
      _ = (2 : ℝ) ^ m := by rw [hm1]
  have hinv_H : (1 : ℝ) / (2 : ℝ) ^ H ≤ 2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
    have hexp : (m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ) - 1 ≤ (H : ℝ) := by
      have hdm : m / 2 ^ (L + 3) * 2 ^ (L + 3) + m % 2 ^ (L + 3) = m := Nat.div_add_mod' _ _
      have hmod := Nat.mod_lt m (by positivity : 0 < 2 ^ (L + 3))
      have h1 : m ≤ H * 2 ^ (L + 3) + 2 ^ (L + 3) := by dsimp [H]; omega
      have h1R : (m : ℝ) ≤ (H : ℝ) * ((2 ^ (L + 3) : ℕ) : ℝ) + ((2 ^ (L + 3) : ℕ) : ℝ) := by
        exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
      linarith
    have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast] at h2
    have hinv := one_div_le_one_div_of_le (by positivity) h2
    have hrneg : (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) =
        1 / (2 : ℝ) ^ ((m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
      rw [neg_div, Real.rpow_neg (by norm_num), ← one_div]
    rw [hrneg]
    calc (1 : ℝ) / (2 : ℝ) ^ H
        ≤ 1 / ((2 : ℝ) ^ ((m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) / 2) := hinv
      _ = 2 * (1 / (2 : ℝ) ^ ((m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))) := by ring
  have hsuf_bd : (E_suf_hi.card : ℝ) ≤ 14 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
    have ht := oddDyadicShell_suffix_height_sqrt_moment_tail m t (m - 2) H (by omega) (by omega)
    calc (E_suf_hi.card : ℝ)
        ≤ ((oddDyadicShell (m + 1)).card : ℝ) * (14 / (2 : ℝ) ^ H) := ht
      _ ≤ (2 : ℝ) ^ (m - 1) * (14 * (2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)))) := by
          refine mul_le_mul hshell_card_le ?_ (by positivity) (by positivity)
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_H (by norm_num)
      _ = 14 * ((2 : ℝ) ^ (m - 1) * 2) * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by ring
      _ = 14 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by rw [hpow_m1]
  have hsum_bd : (E_sum_out.card : ℝ) ≤ 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
    have hch := oddDyadicShell_sum_outside_window_tail m t (by omega)
      (le_trans hwin.1 (Nat.sub_le_sub_left (by decide : 1 ≤ 2) m))
    have hH_le_B : H ≤ B0 / 128 := by
      have h2L : 2 ^ 17 ≤ 2 ^ (L + 3) := Nat.pow_le_pow_right (by decide) (by dsimp [L]; omega)
      have hdiv : m / 2 ^ (L + 3) ≤ m / 2 ^ 17 := Nat.div_le_div_left h2L (by positivity)
      dsimp only [H, B0, t, q]
      omega
    have hinv_B : (1 : ℝ) / (2 : ℝ) ^ (B0 / 128) ≤
        2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
      have h1 : (1 : ℝ) / (2 : ℝ) ^ (B0 / 128) ≤ (1 : ℝ) / (2 : ℝ) ^ H :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.pow_le_pow_right (by decide) hH_le_B)
      exact h1.trans hinv_H
    calc (E_sum_out.card : ℝ)
        ≤ ((oddDyadicShell (m + 1)).card : ℝ) * (2 / (2 : ℝ) ^ (B0 / 128)) := hch
      _ ≤ (2 : ℝ) ^ (m - 1) * (2 * (2 * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)))) := by
          refine mul_le_mul hshell_card_le ?_ (by positivity) (by positivity)
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_B (by norm_num)
      _ = 2 * ((2 : ℝ) ^ (m - 1) * 2) * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by ring
      _ = 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by rw [hpow_m1]
  have hIcc_le : ((Finset.Icc (2 * t - B0) (2 * t + B0)).card : ℝ) ≤ (m : ℝ) := by
    have h1 : (Finset.Icc (2 * t - B0) (2 * t + B0)).card ≤ 2 * B0 + 1 := by
      rw [Nat.card_Icc]; omega
    have h2 : 2 * B0 + 1 ≤ m := by dsimp [B0, t, q]; omega
    exact_mod_cast h1.trans h2
  have hsum_slice : ∑ S ∈ Finset.Icc (2 * t - B0) (2 * t + B0), ((E_slice S).card : ℝ) ≤
      28 * C_r * (m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
    calc ∑ S ∈ Finset.Icc (2 * t - B0) (2 * t + B0), ((E_slice S).card : ℝ)
        ≤ ∑ _S ∈ Finset.Icc (2 * t - B0) (2 * t + B0),
            28 * C_r * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) :=
          Finset.sum_le_sum hslice_bd
      _ = ((Finset.Icc (2 * t - B0) (2 * t + B0)).card : ℝ) *
            (28 * C_r * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (28 * C_r * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hIcc_le (by positivity)
      _ = 28 * C_r * (m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by ring
  have htot_nat : E_odd.card ≤ E_sum_out.card + E_suf_hi.card +
      ∑ S ∈ Finset.Icc (2 * t - B0) (2 * t + B0), (E_slice S).card := by
    have h1 := Finset.card_le_card hpart
    have h2 := Finset.card_union_le (E_sum_out ∪ E_suf_hi)
      ((Finset.Icc (2 * t - B0) (2 * t + B0)).biUnion E_slice)
    have h3 := Finset.card_union_le E_sum_out E_suf_hi
    have h4 := Finset.card_biUnion_le (s := Finset.Icc (2 * t - B0) (2 * t + B0)) (t := E_slice)
    omega
  have htot_R : (E_odd.card : ℝ) ≤ (E_sum_out.card : ℝ) + (E_suf_hi.card : ℝ) +
      ∑ S ∈ Finset.Icc (2 * t - B0) (2 * t + B0), ((E_slice S).card : ℝ) := by
    exact_mod_cast htot_nat
  have hC_ge1 : (1 : ℝ) ≤ C_r := by dsimp [C_r]; exact_mod_cast Nat.one_le_pow _ 2 (by decide)
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have h14_le : 14 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) ≤
      14 * C_r * (m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
    have hCm : 1 ≤ C_r * (m : ℝ) := one_le_mul_of_one_le_of_one_le hC_ge1 hm_ge1
    calc 14 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))
        = 14 * 1 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by ring
      _ ≤ 14 * (C_r * (m : ℝ)) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm (by norm_num)) (by positivity))
            (by positivity)
      _ = 14 * C_r * (m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by ring
  have h2_le : 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) ≤
      2 * C_r * (m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by
    have hCm : 1 ≤ C_r * (m : ℝ) := one_le_mul_of_one_le_of_one_le hC_ge1 hm_ge1
    calc 2 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ))
        = 2 * 1 * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by ring
      _ ≤ 2 * (C_r * (m : ℝ)) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCm (by norm_num)) (by positivity))
            (by positivity)
      _ = 2 * C_r * (m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (L + 3) : ℕ) : ℝ)) := by ring
  have habs := m_mul_rpow_absorb_step r m hm_ge
  have hL3 : L + 3 = 4 * r + 17 := rfl
  rw [hL3] at hsuf_bd hsum_bd hsum_slice h14_le h2_le
  calc (E_odd.card : ℝ)
      ≤ 44 * C_r * (2 : ℝ) ^ m *
          ((m : ℝ) * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 17) : ℕ) : ℝ))) := by
        linarith
    _ ≤ 44 * C_r * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ ≤ (2 ^ (26 + 10 * r) : ℝ) * (2 : ℝ) ^ m *
          (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 18) : ℕ) : ℝ)) := by
        have h44 : (44 : ℝ) * C_r ≤ (2 ^ (26 + 10 * r) : ℝ) := by
          have hCeq : (2 ^ (26 + 10 * r) : ℝ) = 1024 * C_r := by
            dsimp [C_r]; rw [show 26 + 10 * r = (16 + 10 * r) + 10 by omega, pow_add]; norm_num; ring
          rw [hCeq]; linarith [hC_ge1]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h44 (by positivity)) (by positivity)

/-! ## 2. Pure Odd-Shell Single-Exponential Relay & Single Final Even Lift -/

/-- **Principal Declaration 3 (`odd_single_exponential_relay_hierarchy`):**
By chaining `syracuse_pointwise_fiber_bound` and `oddDyadicShell_suffix_height_sqrt_moment_tail`
strictly across odd dyadic shells without per-leg Cauchy-Schwarz squaring or even-shell round-trips,
establishes single-exponential decay in `r`:
`oddDyadicShell (m + 1)` exceptions at threshold `(9 / 10)^(r + 1)` have cardinality at most
`2^(16 + 10*r) * 2^m * 2^(-m / 2^(4*r + 14))`. -/
theorem odd_single_exponential_relay_hierarchy :
    ∀ (r m : ℕ),
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          (u : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)) < (collatzOrbitMin u : ℝ))).card : ℝ) ≤
        (2 ^ (16 + 10 * r) : ℝ) * (2 : ℝ) ^ m *
          (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ (4 * r + 14) : ℕ) : ℝ)) := by
  intro r
  induction r with
  | zero =>
      intro m
      have h0 := odd_base_case_decay m
      have hpow_eq : -(1 / (2 ^ 14 : ℕ) : ℝ) * (m : ℝ) =
          -(m : ℝ) / ((2 ^ (4 * 0 + 14) : ℕ) : ℝ) := by
        norm_num; ring
      simpa only [Nat.mul_zero, Nat.zero_add, pow_one, ← hpow_eq] using h0
  | succ r ih =>
      intro m
      have hstep : 16 + 10 * (r + 1) = 26 + 10 * r := by omega
      have hL_eq : 4 * (r + 1) + 14 = 4 * r + 18 := by omega
      have hθ_eq : (r + 1) + 1 = r + 2 := by omega
      rw [hstep, hL_eq, hθ_eq]
      by_cases hm : m < (26 + 10 * r) * 2 ^ (4 * r + 18)
      · exact single_exp_small_m_closure r m hm
      · exact odd_inductive_step_large_m r m ih (Nat.not_lt.mp hm)

/-- **Principal Declaration 4 (`multileg_single_exponential_dyadic_shell_hierarchy`):**
Applying `even_to_odd_dyadic_shell_power_lift` once at the final leg `r` upgrades
`odd_single_exponential_relay_hierarchy` to all integers `[2^K, 2^(K + 1))`:
`dyadicShellDensity (collatzExceptionalSet (fun n => n ^ ((9 / 10)^(r + 1)))) K ≤ 2^(18 + 10*r) * 2^(-K / 2^(5*r + 15))`. -/
theorem multileg_single_exponential_dyadic_shell_hierarchy :
    ∀ (r K : ℕ),
      dyadicShellDensity
          (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)))) K ≤
        (2 ^ (18 + 10 * r) : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / ((2 ^ (5 * r + 15) : ℕ) : ℝ)) := by
  intro r K
  have hθ_pos : (0 : ℝ) < (9 / 10 : ℝ) ^ (r + 1) := by positivity
  have hθ_lt : (9 / 10 : ℝ) ^ (r + 1) < 1 :=
    pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hδ_pos : (0 : ℝ) < 1 / ((2 ^ (4 * r + 14) : ℕ) : ℝ) := by positivity
  have hδ_le : 1 / ((2 ^ (4 * r + 14) : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow (4 * r + 14) 2 (by decide)
  have hodd : ∀ m : ℕ,
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          (u : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)) < (collatzOrbitMin u : ℝ))).card : ℝ) ≤
        (2 ^ (16 + 10 * r) : ℝ) * (2 : ℝ) ^ m *
          (2 : ℝ) ^ (-(1 / ((2 ^ (4 * r + 14) : ℕ) : ℝ)) * (m : ℝ)) := by
    intro m
    have h0 := odd_single_exponential_relay_hierarchy r m
    have hexp : -(m : ℝ) / ((2 ^ (4 * r + 14) : ℕ) : ℝ) =
        -(1 / ((2 ^ (4 * r + 14) : ℕ) : ℝ)) * (m : ℝ) := by ring
    rwa [← hexp]
  have hlift := even_to_odd_dyadic_shell_power_lift ((9 / 10 : ℝ) ^ (r + 1))
    (1 / ((2 ^ (4 * r + 14) : ℕ) : ℝ)) (2 ^ (16 + 10 * r) : ℝ)
    hθ_pos hθ_lt hδ_pos hδ_le (by positivity) hodd K
  have hC : 4 * (2 ^ (16 + 10 * r) : ℝ) = (2 ^ (18 + 10 * r) : ℝ) := by
    rw [show 18 + 10 * r = (16 + 10 * r) + 2 by omega, pow_add]; norm_num; ring
  have h5_eq : ((2 ^ (5 * r + 15) : ℕ) : ℝ) =
      ((2 ^ (r + 1) : ℕ) : ℝ) * ((2 ^ (4 * r + 14) : ℕ) : ℝ) := by
    exact_mod_cast (show 2 ^ (5 * r + 15) = 2 ^ (r + 1) * 2 ^ (4 * r + 14) by
      rw [← pow_add, show (r + 1) + (4 * r + 14) = 5 * r + 15 by omega])
  have hhalf_le : (1 / 2 : ℝ) ^ (r + 1) ≤ (9 / 10 : ℝ) ^ (r + 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (r + 1)
  have hpow : (2 : ℝ) ^ (-((9 / 10 : ℝ) ^ (r + 1) * (1 / ((2 ^ (4 * r + 14) : ℕ) : ℝ))) * (K : ℝ)) ≤
      (2 : ℝ) ^ (-(K : ℝ) / ((2 ^ (5 * r + 15) : ℕ) : ℝ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hcmp : 1 / ((2 ^ (5 * r + 15) : ℕ) : ℝ) ≤
        (9 / 10 : ℝ) ^ (r + 1) * (1 / ((2 ^ (4 * r + 14) : ℕ) : ℝ)) := by
      calc 1 / ((2 ^ (5 * r + 15) : ℕ) : ℝ)
          = (1 / 2 : ℝ) ^ (r + 1) * (1 / ((2 ^ (4 * r + 14) : ℕ) : ℝ)) := by
            rw [h5_eq, one_div_pow]; push_cast; ring
        _ ≤ (9 / 10 : ℝ) ^ (r + 1) * (1 / ((2 ^ (4 * r + 14) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hhalf_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_right hcmp hK_nn
    have hrew1 : (1 / ((2 ^ (5 * r + 15) : ℕ) : ℝ)) * (K : ℝ) =
        (K : ℝ) / ((2 ^ (5 * r + 15) : ℕ) : ℝ) := by ring
    rw [hrew1] at hmul
    rw [neg_div]
    linarith
  calc dyadicShellDensity
        (collatzExceptionalSet (fun n => (n : ℝ) ^ ((9 / 10 : ℝ) ^ (r + 1)))) K
      ≤ 4 * (2 ^ (16 + 10 * r) : ℝ) *
          (2 : ℝ) ^ (-((9 / 10 : ℝ) ^ (r + 1) * (1 / ((2 ^ (4 * r + 14) : ℕ) : ℝ))) * (K : ℝ)) := hlift
    _ ≤ (2 ^ (18 + 10 * r) : ℝ) * (2 : ℝ) ^ (-(K : ℝ) / ((2 ^ (5 * r + 15) : ℕ) : ℝ)) := by
        rw [hC]; exact mul_le_mul_of_nonneg_left hpow (by positivity)

end PostTaoBridge.LogPowerSubexpNaturalDensityRelay

/- APAF Bioinformatics | SingleExpRelayHierarchy.lean | Approved | 2026-12-06 -/
