/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.SuffixMomentAndPointwiseFiber
import PostTaoBridge.QuasiPolylogCheckpointRelay

/-!
# Campaign 12 Track 12B Part 2: Simultaneous `O(log n)` Stopping Time & Quasi-Polylog Density `1`

Tracks explicit `collatzShortcut` step budgets through the windowed-checkpoint `r`-induction
(`odd_fixed_floor_linear_stopping_time_hierarchy`) and `v₂`-coset lift to prove
`unconditional_collatz_linear_stopping_time_quasi_polylog_density_one`:

In full **Natural Density `1`** (`HasDyadicShellDecay`, `HasNaturalDensityZero`, and
`HasNatDensityOne`), every positive integer `n ≥ 1` outside the exceptional set satisfies
`(Nat.iterate collatzShortcut t n : ℝ) ≤ Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))`
within linear step count `t ≤ 10 * Nat.log 2 n + 10`.
-/

namespace PostTaoBridge.LinearStoppingTimeQuasiPolylog

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SuffixMomentAndPointwiseFiber
open PostTaoBridge.WindowedSuffixCheckpoint
open PostTaoBridge.FixedFloorCheckpointHierarchy
open PostTaoBridge.QuasiPolylogCheckpointRelay

/-! ## 1. Odd-Shell Linear Stopping-Time Slice & `r`-Induction Hierarchy -/

private lemma odd_stop_empty_below (m₀ k : ℕ) (hkm : k < m₀) :
    (oddDyadicShell (k + 1)).filter (fun u : ℕ =>
      ∀ t ≤ 10 * k, 2 ^ m₀ < Nat.iterate collatzShortcut t u) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico,
    Nat.add_sub_cancel] at hu
  have h0 := hu.2 0 (Nat.zero_le _)
  rw [Function.iterate_zero_apply] at h0
  have hu_lt : u < 2 ^ m₀ := lt_of_lt_of_le hu.1.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
  omega

private lemma slice_stop_fixed_floor_card_bound (m₀ m s S_val k_tgt : ℕ)
    (P : ℝ) (hP_ge1 : 1 ≤ P) (hm : 4096 ≤ m)
    (hs_lo : 10 * (m / 22) - 8 * (m / 512) ≤ s) (hs_hi : s ≤ 10 * (m / 22))
    (hS_lo : 2 * s - (s / 16 + 1) ≤ S_val) (hS_hi : S_val ≤ 2 * s + (s / 16 + 1))
    (hk_eq : k_tgt = Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val))
    (hy_bd : ∀ d : ℕ, d ≤ 2 →
      (((oddDyadicShell (k_tgt + d + 1)).filter (fun y : ℕ =>
          ∀ t₂ ≤ 10 * (k_tgt + d), 2 ^ m₀ < Nat.iterate collatzShortcut t₂ y)).card : ℝ) ≤
        P * (2 : ℝ) ^ (k_tgt + d) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) :
    (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
        (syrHalvingTuple s u).sum = S_val ∧
        syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ S_val ∧
        ∀ t ≤ 10 * m, 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ) ≤
      119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
  have _hP := hP_ge1
  have hdrop := checkpoint_drop_and_window m s S_val hm hs_lo hs_hi hS_lo hS_hi
  dsimp only at hdrop
  rw [← hk_eq] at hdrop
  rcases hdrop with ⟨_, _, hk10, hk2S_le, hy_sh⟩
  let S_slice := (oddDyadicShell (m + 1)).filter (fun u =>
    (syrHalvingTuple s u).sum = S_val ∧ syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ S_val)
  let E_y : ℕ → Finset ℕ := fun k => (oddDyadicShell (k + 1)).filter (fun y : ℕ =>
    ∀ t₂ ≤ 10 * k, 2 ^ m₀ < Nat.iterate collatzShortcut t₂ y)
  let Y_bad : Finset ℕ := E_y k_tgt ∪ E_y (k_tgt + 1) ∪ E_y (k_tgt + 2)
  let M_cap := (16 * 2 ^ S_val) / 3 ^ s + 1
  have hS_pos : ∀ u ∈ S_slice, 1 ≤ u := by
    intro u hu
    rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu
    exact le_trans (Nat.one_le_pow _ _ (by decide)) hu.1.1.1
  have hS_sum : ∀ u ∈ S_slice, (syrHalvingTuple s u).sum = S_val := fun u hu =>
    (Finset.mem_filter.mp hu).2.1
  have hS_lt : ∀ u ∈ S_slice, syracuseTupleC (syrHalvingTuple s u) < M_cap * 3 ^ s := by
    intro u hu
    have h1 := (Finset.mem_filter.mp hu).2.2
    have hdm : (16 * 2 ^ S_val) / 3 ^ s * 3 ^ s + (16 * 2 ^ S_val) % 3 ^ s = 16 * 2 ^ S_val :=
      Nat.div_add_mod' _ _
    have hmod := Nat.mod_lt (16 * 2 ^ S_val) (by positivity : 0 < 3 ^ s)
    have hcap : 16 * 2 ^ S_val < M_cap * 3 ^ s := by
      dsimp only [M_cap]; rw [Nat.add_mul, one_mul]; omega
    exact lt_trans h1 hcap
  have hfib := (syracuse_pointwise_fiber_bound S_slice Y_bad s S_val M_cap
    (Nat.succ_le_succ (Nat.zero_le _)) hS_pos hS_sum hS_lt).2
  have hsub : (oddDyadicShell (m + 1)).filter (fun u =>
      (syrHalvingTuple s u).sum = S_val ∧
      syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ S_val ∧
      ∀ t ≤ 10 * m, 2 ^ m₀ < Nat.iterate collatzShortcut t u) ⊆
      S_slice.filter (fun u => Nat.iterate syrOddStep s u ∈ Y_bad) := by
    intro u hu
    rw [Finset.mem_filter] at hu ⊢
    rcases hu with ⟨hu_sh, hsum_u, hC_u, hstop_u⟩
    refine ⟨Finset.mem_filter.mpr ⟨hu_sh, hsum_u, hC_u⟩, ?_⟩
    have hu_mem := hu_sh
    rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_mem
    have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_mem.1.1
    have hy_in := hy_sh u hu_sh hsum_u hC_u
    have hS_le_m : S_val ≤ m := by omega
    have hiter_S : Nat.iterate collatzShortcut S_val u = Nat.iterate syrOddStep s u := by
      rw [← hsum_u]
      exact iterate_collatzShortcut_halvingTuple_sum s u hu_pos hu_mem.2
    have hy_not_le : ∀ d : ℕ, d ≤ 2 →
        ∀ t₂ ≤ 10 * (k_tgt + d), 2 ^ m₀ < Nat.iterate collatzShortcut t₂ (Nat.iterate syrOddStep s u) := by
      intro d hd t₂ ht₂
      have ht_le : t₂ + S_val ≤ 10 * m := by omega
      have hst := hstop_u (t₂ + S_val) ht_le
      rwa [Function.iterate_add_apply, hiter_S] at hst
    rw [Finset.mem_union, Finset.mem_union] at hy_in ⊢
    rcases hy_in with (hy1 | hy2) | hy3
    · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hy1, hy_not_le 0 (by decide)⟩))
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hy2, hy_not_le 1 (by decide)⟩))
    · exact Or.inr (Finset.mem_filter.mpr ⟨hy3, hy_not_le 2 (by decide)⟩)
  have hcard_le : ((oddDyadicShell (m + 1)).filter (fun u =>
      (syrHalvingTuple s u).sum = S_val ∧
      syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ S_val ∧
      ∀ t ≤ 10 * m, 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card ≤ M_cap * Y_bad.card :=
    (Finset.card_le_card hsub).trans hfib
  have hM_3s : M_cap * 3 ^ s ≤ 17 * 2 ^ S_val := by
    have hdiv_le : (16 * 2 ^ S_val) / 3 ^ s * 3 ^ s ≤ 16 * 2 ^ S_val := Nat.div_mul_le_self _ _
    dsimp only [M_cap]; rw [Nat.add_mul, one_mul]; omega
  have hM_2k : M_cap * 2 ^ k_tgt ≤ 17 * 2 ^ m := by
    have hpos32 : 0 < 3 ^ s * 2 ^ S_val := by positivity
    have hstep : (3 ^ s * 2 ^ S_val) * (M_cap * 2 ^ k_tgt) ≤
        (3 ^ s * 2 ^ S_val) * (17 * 2 ^ m) := by
      calc (3 ^ s * 2 ^ S_val) * (M_cap * 2 ^ k_tgt)
          = (M_cap * 3 ^ s) * (2 ^ k_tgt * 2 ^ S_val) := by ring
        _ ≤ (17 * 2 ^ S_val) * (3 ^ s * 2 ^ m) := Nat.mul_le_mul hM_3s hk2S_le
        _ = (3 ^ s * 2 ^ S_val) * (17 * 2 ^ m) := by ring
    exact Nat.le_of_mul_le_mul_left hstep hpos32
  have hY_bd : (Y_bad.card : ℝ) ≤
      7 * P * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
    have hunion : Y_bad.card ≤
        (E_y k_tgt).card + (E_y (k_tgt + 1)).card + (E_y (k_tgt + 2)).card :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hR : (Y_bad.card : ℝ) ≤
        ((E_y k_tgt).card : ℝ) + ((E_y (k_tgt + 1)).card : ℝ) + ((E_y (k_tgt + 2)).card : ℝ) := by
      exact_mod_cast hunion
    have h0 := hy_bd 0 (by decide)
    have h1 := hy_bd 1 (by decide)
    have h2 := hy_bd 2 (by decide)
    norm_num [pow_add] at h0 h1 h2 ⊢
    linarith
  have hcard_R : (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
      (syrHalvingTuple s u).sum = S_val ∧
      syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ S_val ∧
      ∀ t ≤ 10 * m, 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ) ≤
      (M_cap : ℝ) * (Y_bad.card : ℝ) := by
    exact_mod_cast hcard_le
  have hM2k_R : (M_cap : ℝ) * (2 : ℝ) ^ k_tgt ≤ 17 * (2 : ℝ) ^ m := by exact_mod_cast hM_2k
  calc (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          (syrHalvingTuple s u).sum = S_val ∧
          syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ S_val ∧
          ∀ t ≤ 10 * m, 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ)
      ≤ (M_cap : ℝ) * (Y_bad.card : ℝ) := hcard_R
    _ ≤ (M_cap : ℝ) * (7 * P * (2 : ℝ) ^ k_tgt * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hY_bd (Nat.cast_nonneg _)
    _ = 7 * P * ((M_cap : ℝ) * (2 : ℝ) ^ k_tgt) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by ring
    _ ≤ 7 * P * (17 * (2 : ℝ) ^ m) * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM2k_R (by positivity)) (by positivity)
    _ = 119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by ring

/-- **Principal Declaration 1 (`odd_fixed_floor_linear_stopping_time_hierarchy`):**
Proves by `induction r` on `r : ℕ` that for every fixed orbit floor `2 ^ m₀` (`4096 ≤ m₀`) and every
`m ≤ K` obeying `9 ^ (r + 1) * m ≤ 10 ^ (r + 1) * m₀`, the odd-shell exceptional set refusing to hit
`≤ 2 ^ m₀` within `10 * m` `collatzShortcut` steps has cardinality at most
`(2 ^ 15 * (K + 1) ^ 2) ^ (r + 1) * 2 ^ m * 2 ^ (-(m₀ : ℝ) / 2 ^ 16)`. -/
theorem odd_fixed_floor_linear_stopping_time_hierarchy :
    ∀ (r K m₀ m : ℕ), 4096 ≤ m₀ → m ≤ K →
      9 ^ (r + 1) * m ≤ 10 ^ (r + 1) * m₀ →
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          ∀ t ≤ 10 * m, 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ) ≤
        ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
          (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
  intro r
  induction r with
  | zero =>
    intro K m₀ m hm₀ hmK hguard
    by_cases hm_lt : m < m₀
    · rw [odd_stop_empty_below m₀ m hm_lt, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hm_ge : 4096 ≤ m := le_trans hm₀ (Nat.not_lt.mp hm_lt)
      have hguard0 : 9 * m ≤ 10 * m₀ := by simpa using hguard
      let q := m / 22
      let t := 10 * q
      let w := m / 512
      let W := 8 * w
      let t₀ := t - W
      have hpart : (oddDyadicShell (m + 1)).filter (fun u : ℕ =>
            ∀ t_s ≤ 10 * m, 2 ^ m₀ < Nat.iterate collatzShortcut t_s u) ⊆
          (oddDyadicShell (m + 1)).filter (fun u => ¬ (
            (∀ s ∈ Finset.Icc t₀ t,
              2 * s - (s / 16 + 1) ≤ (syrHalvingTuple s u).sum ∧
              (syrHalvingTuple s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
            (∃ s ∈ Finset.Icc t₀ t,
              syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum))) := by
        intro u hu
        rw [Finset.mem_filter] at hu ⊢
        refine ⟨hu.1, fun ⟨hsum_all, s, hs, hC_lt⟩ => ?_⟩
        rw [Finset.mem_Icc] at hs
        have hdrop := checkpoint_drop_and_window m s (syrHalvingTuple s u).sum hm_ge
          hs.1 hs.2 (hsum_all s (Finset.mem_Icc.mpr hs)).1 (hsum_all s (Finset.mem_Icc.mpr hs)).2
        dsimp only at hdrop
        set k_tgt := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ (syrHalvingTuple s u).sum)
        have hk_lt_m0 : k_tgt + 2 < m₀ := by omega
        have hy_sh := hdrop.2.2.2.2 u hu.1 rfl hC_lt
        have hu_mem := hu.1
        rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_mem
        have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_mem.1.1
        have hS_le_m : (syrHalvingTuple s u).sum ≤ 10 * m := by
          have hs_hi : s ≤ 10 * (m / 22) := hs.2
          have hsum_hi := (hsum_all s (Finset.mem_Icc.mpr hs)).2
          omega
        have hstop_s := hu.2 (syrHalvingTuple s u).sum hS_le_m
        rw [iterate_collatzShortcut_halvingTuple_sum s u hu_pos hu_mem.2] at hstop_s
        have hy_lt : Nat.iterate syrOddStep s u < 2 ^ m₀ := by
          rw [Finset.mem_union, Finset.mem_union] at hy_sh
          rcases hy_sh with (h1 | h2) | h3
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h1
            exact lt_of_lt_of_le h1.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h2
            exact lt_of_lt_of_le h2.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
          · rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at h3
            exact lt_of_lt_of_le h3.1.2 (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have hwin := checkpoint_window_telescoping_and_tail_bound m hm_ge
      have hcard_R : (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          ∀ t_s ≤ 10 * m, 2 ^ m₀ < Nat.iterate collatzShortcut t_s u)).card : ℝ) ≤
          ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) :=
        (Nat.cast_le.mpr (Finset.card_le_card hpart)).trans hwin
      have h2m40 : ((2 * m + 40 : ℕ) : ℝ) ≤ ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ 1 := by
        have hK1 : 1 ≤ K + 1 := by omega
        have hnat : 2 * m + 40 ≤ 2 ^ 15 * (K + 1) ^ 2 := by
          calc 2 * m + 40 ≤ 2 * K + 40 := by omega
            _ ≤ 42 * (K + 1) := by omega
            _ ≤ 42 * (K + 1) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
            _ ≤ 2 ^ 15 * (K + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        have heq_cast : ((2 ^ 15 * (K + 1) ^ 2 : ℕ) : ℝ) =
            ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ 1 := by
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_one]
        exact (Nat.cast_le.mpr hnat).trans_eq heq_cast
      have hexp_le : (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) ≤
          (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hm0_le_m : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.not_lt.mp hm_lt
        have h216 : ((2 ^ 16 : ℕ) : ℝ) = 2 * ((2 ^ 15 : ℕ) : ℝ) := by
          rw [show 16 = 15 + 1 by decide, pow_succ']; push_cast; ring
        rw [h216]
        linarith [div_le_div_of_nonneg_right hm0_le_m (by positivity : (0 : ℝ) ≤ 2 * ((2 ^ 15 : ℕ) : ℝ))]
      calc (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
              ∀ t_s ≤ 10 * m, 2 ^ m₀ < Nat.iterate collatzShortcut t_s u)).card : ℝ)
          ≤ ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) := hcard_R
        _ ≤ ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ 1 * (2 : ℝ) ^ m *
              (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2m40 (by positivity)) hexp_le
              (by positivity) (by positivity)
  | succ r ih =>
    intro K m₀ m hm₀ hmK hguard
    by_cases hm_lt : m < m₀
    · rw [odd_stop_empty_below m₀ m hm_lt, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hm_ge : 4096 ≤ m := le_trans hm₀ (Nat.not_lt.mp hm_lt)
      let P : ℝ := ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1)
      have hP_ge1 : 1 ≤ P := by
        have h1 : (1 : ℝ) ≤ (2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K + 1)
          nlinarith [show (1 : ℝ) ≤ (2 ^ 15 : ℝ) by norm_num]
        exact one_le_pow₀ h1
      let q := m / 22
      let t := 10 * q
      let w := m / 512
      let W := 8 * w
      let t₀ := t - W
      let S_shell := oddDyadicShell (m + 1)
      let E_bad := S_shell.filter (fun u => ∀ t_s ≤ 10 * m, 2 ^ m₀ < Nat.iterate collatzShortcut t_s u)
      let E_win := S_shell.filter (fun u => ¬ (
        (∀ s ∈ Finset.Icc t₀ t,
          2 * s - (s / 16 + 1) ≤ (syrHalvingTuple s u).sum ∧
          (syrHalvingTuple s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
        (∃ s ∈ Finset.Icc t₀ t,
          syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)))
      let E_pair : ℕ × ℕ → Finset ℕ := fun p =>
        S_shell.filter (fun u =>
          (syrHalvingTuple p.1 u).sum = p.2 ∧
          syracuseTupleC (syrHalvingTuple p.1 u) < 16 * 2 ^ p.2 ∧
          ∀ t_s ≤ 10 * m, 2 ^ m₀ < Nat.iterate collatzShortcut t_s u)
      let B_box := (Finset.Icc t₀ t).biUnion fun s =>
        (Finset.Icc (2 * s - (s / 16 + 1)) (2 * s + (s / 16 + 1))).image (fun S_val => (s, S_val))
      have hpart : E_bad ⊆ E_win ∪ B_box.biUnion E_pair := by
        intro u hu
        dsimp only [E_bad] at hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_union]
        by_cases hgood : (∀ s ∈ Finset.Icc t₀ t,
            2 * s - (s / 16 + 1) ≤ (syrHalvingTuple s u).sum ∧
            (syrHalvingTuple s u).sum ≤ 2 * s + (s / 16 + 1)) ∧
            (∃ s ∈ Finset.Icc t₀ t,
            syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)
        · right
          rcases hgood with ⟨hsum_all, s, hs, hC_lt⟩
          rw [Finset.mem_biUnion]
          refine ⟨(s, (syrHalvingTuple s u).sum), ?_, ?_⟩
          · rw [Finset.mem_biUnion]
            exact ⟨s, hs, Finset.mem_image.mpr ⟨_, Finset.mem_Icc.mpr (hsum_all s hs), rfl⟩⟩
          · exact Finset.mem_filter.mpr ⟨hu.1, rfl, hC_lt, hu.2⟩
        · exact Or.inl (Finset.mem_filter.mpr ⟨hu.1, hgood⟩)
      have hpair_bd : ∀ p ∈ B_box,
          ((E_pair p).card : ℝ) ≤ 119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
        rintro ⟨s, S_val⟩ hp
        dsimp only [B_box] at hp
        rw [Finset.mem_biUnion] at hp
        rcases hp with ⟨s', hs', hp_img⟩
        rw [Finset.mem_image] at hp_img
        rcases hp_img with ⟨S', hS', heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq.symm
        rw [Finset.mem_Icc] at hs' hS'
        let k_tgt := Nat.log 2 ((3 ^ s * 2 ^ m) / 2 ^ S_val)
        refine slice_stop_fixed_floor_card_bound m₀ m s S_val k_tgt P hP_ge1 hm_ge
          hs'.1 hs'.2 hS'.1 hS'.2 rfl (fun d hd => ?_)
        by_cases hk_lt : k_tgt + d < m₀
        · rw [odd_stop_empty_below m₀ (k_tgt + d) hk_lt, Finset.card_empty, Nat.cast_zero]
          positivity
        · have hdrop := (checkpoint_drop_and_window m s S_val hm_ge hs'.1 hs'.2 hS'.1 hS'.2).2.2.1
          have hk10 : 10 * (k_tgt + d) ≤ 9 * m := by dsimp only [k_tgt] at hdrop ⊢; omega
          have hk_K : k_tgt + d ≤ K := by omega
          have hguard_k : 9 ^ (r + 1) * (k_tgt + d) ≤ 10 ^ (r + 1) * m₀ := by
            have hpow_mul : 9 ^ (r + 2) * m ≤ 10 ^ (r + 2) * m₀ := hguard
            have hstep : 10 * (9 ^ (r + 1) * (k_tgt + d)) ≤ 10 * (10 ^ (r + 1) * m₀) := by
              calc 10 * (9 ^ (r + 1) * (k_tgt + d)) = 9 ^ (r + 1) * (10 * (k_tgt + d)) := by ring
                _ ≤ 9 ^ (r + 1) * (9 * m) := Nat.mul_le_mul_left _ hk10
                _ = 9 ^ (r + 2) * m := by rw [pow_succ]; ring
                _ ≤ 10 ^ (r + 2) * m₀ := hpow_mul
                _ = 10 * (10 ^ (r + 1) * m₀) := by rw [pow_succ]; ring
            omega
          exact ih K m₀ (k_tgt + d) hm₀ hk_K hguard_k
      have hB_card : (B_box.card : ℝ) ≤ 2 * ((K + 1 : ℕ) : ℝ) ^ 2 := by
        have hlen_s : (Finset.Icc t₀ t).card ≤ K + 1 := by
          rw [Nat.card_Icc]; dsimp [t₀, t, W, w, q]; omega
        have h_each : ∀ s ∈ Finset.Icc t₀ t,
            ((Finset.Icc (2 * s - (s / 16 + 1)) (2 * s + (s / 16 + 1))).image
              (fun S_val => (s, S_val))).card ≤ 2 * (K + 1) := by
          intro s hs
          rw [Finset.mem_Icc] at hs
          refine (Finset.card_image_le).trans ?_
          rw [Nat.card_Icc]; dsimp [t₀, t, W, w, q] at hs; omega
        have htot : B_box.card ≤ (Finset.Icc t₀ t).card * (2 * (K + 1)) := by
          calc B_box.card ≤ ∑ s ∈ Finset.Icc t₀ t,
                ((Finset.Icc (2 * s - (s / 16 + 1)) (2 * s + (s / 16 + 1))).image
                  (fun S_val => (s, S_val))).card := Finset.card_biUnion_le
            _ ≤ ∑ _s ∈ Finset.Icc t₀ t, (2 * (K + 1)) := Finset.sum_le_sum h_each
            _ = (Finset.Icc t₀ t).card * (2 * (K + 1)) := by rw [Finset.sum_const, smul_eq_mul]
        have hnat : B_box.card ≤ 2 * (K + 1) ^ 2 := by
          calc B_box.card ≤ (K + 1) * (2 * (K + 1)) :=
                le_trans htot (Nat.mul_le_mul_right _ hlen_s)
            _ = 2 * (K + 1) ^ 2 := by ring
        exact_mod_cast hnat
      have hwin_bd : (E_win.card : ℝ) ≤
          ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
        have h1 := checkpoint_window_telescoping_and_tail_bound m hm_ge
        have hexp_le : (2 : ℝ) ^ (-(m : ℝ) / ((2 ^ 15 : ℕ) : ℝ)) ≤
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hm0_le_m : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.not_lt.mp hm_lt
          have h216 : ((2 ^ 16 : ℕ) : ℝ) = 2 * ((2 ^ 15 : ℕ) : ℝ) := by
            rw [show 16 = 15 + 1 by decide, pow_succ']; push_cast; ring
          rw [h216]
          linarith [div_le_div_of_nonneg_right hm0_le_m (by positivity : (0 : ℝ) ≤ 2 * ((2 ^ 15 : ℕ) : ℝ))]
        exact h1.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
      have htot_nat : E_bad.card ≤ E_win.card + ∑ p ∈ B_box, (E_pair p).card :=
        (Finset.card_le_card hpart).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _))
      have htot_R : (E_bad.card : ℝ) ≤ (E_win.card : ℝ) + ∑ p ∈ B_box, ((E_pair p).card : ℝ) := by
        exact_mod_cast htot_nat
      have hsum_pair : ∑ p ∈ B_box, ((E_pair p).card : ℝ) ≤
          238 * ((K + 1 : ℕ) : ℝ) ^ 2 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
        calc ∑ p ∈ B_box, ((E_pair p).card : ℝ)
            ≤ ∑ _p ∈ B_box, 119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
              Finset.sum_le_sum hpair_bd
          _ = (B_box.card : ℝ) * (119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * ((K + 1 : ℕ) : ℝ) ^ 2) *
                (119 * P * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) :=
              mul_le_mul_of_nonneg_right hB_card (by positivity)
          _ = 238 * ((K + 1 : ℕ) : ℝ) ^ 2 * P * (2 : ℝ) ^ m *
                (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by ring
      have hwin_absorb : ((2 * m + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P := by
        have hnat : 2 * m + 40 ≤ 42 * (K + 1) ^ 2 := by
          have : 1 ≤ K + 1 := by omega
          calc 2 * m + 40 ≤ 2 * K + 40 := by omega
            _ ≤ 42 * (K + 1) := by omega
            _ ≤ 42 * (K + 1) ^ 2 := by nlinarith
        have hR : ((2 * m + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
        calc ((2 * m + 40 : ℕ) : ℝ) ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * 1 := by linarith
          _ ≤ 42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P := mul_le_mul_of_nonneg_left hP_ge1 (by positivity)
      have hwin_step :
          ((2 * m + 40 : ℕ) : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) ≤
            (42 * ((K + 1 : ℕ) : ℝ) ^ 2 * P) * (2 : ℝ) ^ m *
              (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwin_absorb (by positivity))
          (by positivity)
      have hpow_r : ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1 + 1) =
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) * P := by rw [pow_succ']
      have hcoeff : (280 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2 * P ≤
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) * P := by
        have hK_nn : (0 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ 2 * P := by positivity
        have h280 : (280 : ℝ) ≤ (2 ^ 15 : ℝ) := by norm_num
        have hm1 := mul_le_mul_of_nonneg_right h280 hK_nn
        linarith
      have hfin_mul : (280 * ((K + 1 : ℕ) : ℝ) ^ 2 * P) * (2 : ℝ) ^ m *
            (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) ≤
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1 + 1) *
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) := by
        rw [hpow_r]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity))
          (by positivity)
      linarith [htot_R, hwin_bd, hsum_pair, hwin_step, hfin_mul]

/-! ## 2. Dyadic Shell Lift & Main Linear Stopping-Time Theorem -/

private lemma even_to_odd_stop_lift (m₀ K : ℕ) (f : ℕ → ℝ) (E : Set ℕ) (C ρ : ℝ) (hC_nn : 0 ≤ C)
    (hρ_nn : 0 ≤ ρ)
    (hE_spec : ∀ n ∈ E, 1 ≤ n ∧ ∀ t ≤ 10 * Nat.log 2 n + 10,
      f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ))
    (hfloor : ∀ n : ℕ, 2 ^ K ≤ n → ((2 ^ m₀ : ℕ) : ℝ) ≤ f n)
    (hodd_bd : ∀ m : ℕ, m ≤ K →
      (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          ∀ t ≤ 10 * m, 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ) ≤
        C * (2 : ℝ) ^ m * ρ) :
    dyadicShellDensity E K ≤ 4 * C * ρ := by
  let fiber : ℕ → Finset ℕ := fun a => (dyadicShell E K).filter (fun n => v2 n = a)
  have hpart : dyadicShell E K = (Finset.range (K + 1)).biUnion fiber := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, fiber]
    constructor
    · intro hn
      have hn_mem := hn
      rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn_mem
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hn_mem.1.1
      have hv_lt : v2 n < K + 1 := by
        have hdvd : 2 ^ v2 n ∣ n := two_pow_v2_dvd hn_pos
        have hle : 2 ^ v2 n ≤ n := Nat.le_of_dvd hn_pos hdvd
        have hpow_lt : 2 ^ v2 n < 2 ^ (K + 1) := lt_of_le_of_lt hle hn_mem.1.2
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
      exact ⟨v2 n, hv_lt, hn, rfl⟩
    · rintro ⟨_, _, hn, _⟩
      exact hn
  have hfiber_bd : ∀ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) ≤ C * (2 : ℝ) ^ (K - a) * ρ := by
    intro a ha
    rw [Finset.mem_range] at ha
    have ha_le : a ≤ K := Nat.lt_succ_iff.mp ha
    have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' ha_le]
    have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by
      rw [← pow_add]; congr 1; omega
    have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈
        (oddDyadicShell (K - a + 1)).filter (fun u : ℕ =>
          ∀ t_u ≤ 10 * (K - a), 2 ^ m₀ < Nat.iterate collatzShortcut t_u u) := by
      intro n hn
      rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_E⟩, hvn⟩
      obtain ⟨hn_pos, hn_exc⟩ := hE_spec n hn_E
      have hdvd_n : 2 ^ a ∣ n := by rw [← hvn]; exact two_pow_v2_dvd hn_pos
      have hu_odd : (n / 2 ^ a) % 2 = 1 := by rw [← hvn]; exact div_two_pow_v2_odd hn_pos
      have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hdvd_n
      have hu_lo : 2 ^ (K - a) ≤ n / 2 ^ a := by
        have h1 : 2 ^ a * 2 ^ (K - a) ≤ 2 ^ a * (n / 2 ^ a) := by rw [← h2Ka, hn_eq]; exact hn_lo
        exact Nat.le_of_mul_le_mul_left h1 (by positivity)
      have hu_hi : n / 2 ^ a < 2 ^ (K - a + 1) := by
        have h1 : 2 ^ a * (n / 2 ^ a) < 2 ^ a * 2 ^ (K - a + 1) := by rw [hn_eq, ← h2Ka1]; exact hn_hi
        exact Nat.lt_of_mul_lt_mul_left h1
      have hlog_n : Nat.log 2 n = K := Nat.log_eq_of_pow_le_of_lt_pow hn_lo hn_hi
      have hfn_ge : ((2 ^ m₀ : ℕ) : ℝ) ≤ f n := hfloor n hn_lo
      have hu_exc_all : ∀ t_u ≤ 10 * (K - a), 2 ^ m₀ < Nat.iterate collatzShortcut t_u (n / 2 ^ a) := by
        intro t_u ht_u
        have ht_n : t_u + a ≤ 10 * Nat.log 2 n + 10 := by rw [hlog_n]; omega
        have hstep := hn_exc (t_u + a) ht_n
        have hiter : Nat.iterate collatzShortcut (t_u + a) n = Nat.iterate collatzShortcut t_u (n / 2 ^ a) := by
          calc Nat.iterate collatzShortcut (t_u + a) n
              = Nat.iterate collatzShortcut t_u (Nat.iterate collatzShortcut a (2 ^ a * (n / 2 ^ a))) := by
                  rw [Function.iterate_add_apply, hn_eq]
            _ = Nat.iterate collatzShortcut t_u (n / 2 ^ a) := by
                  rw [iterate_collatzShortcut_pow2_mul]
        rw [hiter] at hstep
        exact Nat.cast_lt.mp (lt_of_le_of_lt hfn_ge hstep)
      rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico]
      simp only [Nat.add_sub_cancel]
      exact ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hu_exc_all⟩
    have hinj : Set.InjOn (fun n => n / 2 ^ a) (fiber a : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      dsimp only [fiber] at hn₁ hn₂
      rw [Finset.mem_coe, Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
      have hd₁ : 2 ^ a ∣ n₁ := by rw [← hn₁.2]; exact two_pow_v2_dvd (hE_spec n₁ hn₁.1.2).1
      have hd₂ : 2 ^ a ∣ n₂ := by rw [← hn₂.2]; exact two_pow_v2_dvd (hE_spec n₂ hn₂.1.2).1
      change n₁ / 2 ^ a = n₂ / 2 ^ a at heq
      calc n₁ = 2 ^ a * (n₁ / 2 ^ a) := (Nat.mul_div_cancel' hd₁).symm
        _ = 2 ^ a * (n₂ / 2 ^ a) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' hd₂
    have hcard_le : ((fiber a).card : ℝ) ≤
        (((oddDyadicShell (K - a + 1)).filter (fun u : ℕ =>
          ∀ t_u ≤ 10 * (K - a), 2 ^ m₀ < Nat.iterate collatzShortcut t_u u)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps hinj
    exact hcard_le.trans (hodd_bd (K - a) (Nat.sub_le K a))
  have hsum_pow : ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
    have hnat : ∑ a ∈ Finset.range (K + 1), 2 ^ (K - a) ≤ 2 * 2 ^ K := by
      have hsum_eq : ∑ a ∈ Finset.range (K + 1), 2 ^ (K - a) =
          ∑ b ∈ Finset.range (K + 1), 2 ^ b := by
        refine Finset.sum_nbij' (fun a => K - a) (fun b => K - b) ?_ ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
        · intro b hb; rw [Finset.mem_range] at hb ⊢; omega
        · intro a ha; rw [Finset.mem_range] at ha; omega
        · intro b hb; rw [Finset.mem_range] at hb; omega
        · intro _ _; rfl
      rw [hsum_eq]
      have hgeom : ∀ n : ℕ, ∑ b ∈ Finset.range (n + 1), 2 ^ b + 1 = 2 ^ (n + 1) := by
        intro n
        induction n with
        | zero => decide
        | succ k ih =>
          rw [Finset.sum_range_succ]
          have : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by rw [pow_succ']; ring
          omega
      have hgeomK := hgeom K
      rw [pow_succ'] at hgeomK; omega
    exact_mod_cast hnat
  have htot_card : ((dyadicShell E K).card : ℝ) ≤ 2 * C * (2 : ℝ) ^ K * ρ := by
    have hnat_card : (dyadicShell E K).card ≤ ∑ a ∈ Finset.range (K + 1), (fiber a).card := by
      rw [hpart]; exact Finset.card_biUnion_le
    have hR_card : ((dyadicShell E K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by
      exact_mod_cast hnat_card
    calc ((dyadicShell E K).card : ℝ)
        ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := hR_card
      _ ≤ ∑ a ∈ Finset.range (K + 1), C * (2 : ℝ) ^ (K - a) * ρ := Finset.sum_le_sum hfiber_bd
      _ = (C * ρ) * ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      _ ≤ (C * ρ) * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hsum_pow (mul_nonneg hC_nn hρ_nn)
      _ = 2 * C * (2 : ℝ) ^ K * ρ := by ring
  unfold dyadicShellDensity
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  rw [div_le_iff₀ h2K_pos]
  calc ((dyadicShell E K).card : ℝ)
      ≤ 2 * C * (2 : ℝ) ^ K * ρ := htot_card
    _ ≤ 4 * C * ρ * (2 : ℝ) ^ K := by
        have hnn : 0 ≤ C * (2 : ℝ) ^ K * ρ := by positivity
        nlinarith

/-- **Principal Declaration 2 (`unconditional_collatz_linear_stopping_time_quasi_polylog_density_one`):**
Proves unconditionally that almost all `n : ℕ` (`HasNatDensityOne` together with
`HasDyadicShellDecay` and `HasNaturalDensityZero` of the exceptional set) drop below
`exp (2 ^ 30 * (log (log n)) ^ 2)` within **linear stopping time** `t ≤ 10 * Nat.log 2 n + 10`. -/
theorem unconditional_collatz_linear_stopping_time_quasi_polylog_density_one :
    let f : ℕ → ℝ := fun n => Real.exp ((2 ^ 30 : ℝ) * (Real.log (Real.log (n : ℝ))) ^ (2 : ℝ))
    let E_stop : Set ℕ := {n : ℕ | 1 ≤ n ∧
      ∀ t ≤ 10 * Nat.log 2 n + 10, f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ)}
    (∀ K : ℕ, 4 ≤ K →
      dyadicShellDensity E_stop K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ))) ∧
    HasDyadicShellDecay E_stop ∧
    HasNaturalDensityZero E_stop ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
      ∀ t ≤ 10 * Nat.log 2 n + 10, f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ))) := by
  intro f E_stop
  have hshell : ∀ K : ℕ, 4 ≤ K →
      dyadicShellDensity E_stop K ≤ (2 : ℝ) ^ (-(((Nat.log 2 K + 1) ^ 2 : ℕ) : ℝ)) := by
    intro K hK
    let v := Nat.log 2 K
    let r := 8 * (v + 1)
    let m₀ := 2 ^ 24 * (v + 1) ^ 2
    have hm₀_ge : 4096 ≤ m₀ := by
      have h1 : 1 ≤ (v + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      dsimp only [m₀]; omega
    have hodd_bd : ∀ m : ℕ, m ≤ K →
        (((oddDyadicShell (m + 1)).filter (fun u : ℕ =>
          ∀ t ≤ 10 * m, 2 ^ m₀ < Nat.iterate collatzShortcut t u)).card : ℝ) ≤
          ((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1) *
            (2 : ℝ) ^ m * (2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ)) :=
      fun m hmK => odd_fixed_floor_linear_stopping_time_hierarchy r K m₀ m hm₀_ge hmK
        (diag_guard_holds K m hmK)
    have hlift := even_to_odd_stop_lift m₀ K f E_stop
      (((2 ^ 15 : ℝ) * ((K + 1 : ℕ) : ℝ) ^ 2) ^ (r + 1))
      ((2 : ℝ) ^ (-(m₀ : ℝ) / ((2 ^ 16 : ℕ) : ℝ))) (by positivity) (by positivity)
      (fun n hn => hn)
      (fun n hn => two_pow_m0_le_quasi_polylog K n hK hn) hodd_bd
    exact hlift.trans (diag_exp_absorption K)
  have hdecay : HasDyadicShellDecay E_stop := by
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
    have hnn : 0 ≤ dyadicShellDensity E_stop K := by unfold dyadicShellDensity; positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hb.trans_lt hm0
  have hnat0 : HasNaturalDensityZero E_stop :=
    dyadic_shell_decay_implies_natural_density_zero E_stop hdecay
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧
      ∀ t ≤ 10 * Nat.log 2 n + 10, f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ))) := by
    have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧
        ∀ t ≤ 10 * Nat.log 2 n + 10, f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ))} = E_stop := by
      ext n; simp [E_stop]
    unfold HasNatDensityOne
    rwa [hP_eq]
  exact ⟨hshell, hdecay, hnat0, hnat1⟩

end PostTaoBridge.LinearStoppingTimeQuasiPolylog

/- APAF Bioinformatics | LinearStoppingTimeQuasiPolylog.lean | Approved | 2026-12-06 -/
