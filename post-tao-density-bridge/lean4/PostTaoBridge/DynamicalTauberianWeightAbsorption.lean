/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.DynamicalTauberianWindowCore

/-!
# Campaign 12 Track 12B Part 1B: Dynamical Tauberian Bridge & Weight Absorption

Formalises the three principal weight-absorption theorems using `DynamicalTauberianWindowCore`:
1. `collatz_orbit_multiwindow_cesaro_tauberian_bound`: unconditional multi-window dynamical
   Tauberian inequality bounding `dyadicShellDensity (collatzExceptionalSet f) K` via
   `logDensityAt (collatzExceptionalSet f) (2 ^ (K + 1) - 1)` for every `Monotone f`, with the
   `sparseDyadicUnion` sharpness witness (`dyadicShellDensity = 1`, `logDensity ~ (j + 1) / 2^j`).
2. `quant_log_density_sqrt_log_upgrades_to_nat_density_one`: upgrades quantitative logarithmic
   density decay `o(1 / (√K * (Nat.log 2 K + 1)^2))` to `HasDyadicShellDecay`,
   `HasNaturalDensityZero`, and full `HasNatDensityOne`.
3. `markov_probability_weight_absorption_hierarchy`: structural formalisation of Level-1
   (`C₀ > 1` -> polylogarithmic floor shrinkage) and Level-2 (`C₀ = 1` with summable slack ->
   arbitrary diverging floor `f(n) → ∞`) Markov probability-kernel absorption recursions.
-/

namespace PostTaoBridge.DynamicalTauberianWeightAbsorption

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SyracusePreExhaustionCoalescence
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.SuffixMomentAndPointwiseFiber
open PostTaoBridge.WindowedSuffixCheckpoint
open PostTaoBridge.FixedFloorCheckpointHierarchy

/-! ## 1. Extracted Multiplier & Odd-Shell Multi-Window Density Bound -/

lemma taub_delta_sqrt_bound (K m : ℕ) (hK : 2 ^ 25 ≤ K) (hKm : K / 2 ≤ m) (hmK : m ≤ K) :
    (1 / (taubL m : ℝ)) * (((taubW m + 1 : ℕ) : ℝ) * 115 * (2 * ((K + 1 : ℕ) : ℝ))) ≤
      (2 ^ 35 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 := by
  have hm : 2 ^ 24 ≤ m := by omega
  obtain ⟨_, hm_div25, _, _, _, hL1, hLmul, _, _⟩ := taub_param_bounds m hm
  let v := Nat.log 2 K + 1
  have hm_pos : 0 < m := by omega
  have hv_m_le : (taubVm m : ℝ) ≤ (v : ℝ) :=
    Nat.cast_le.mpr (Nat.add_le_add_right (Nat.log_mono_right hmK) 1)
  have hv_ge1 : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by dsimp [v]; omega : 1 ≤ v)
  have hm_div_R : (m : ℝ) / (taubMdiv m : ℝ) ≤ 64 * Real.sqrt (K : ℝ) * (v : ℝ) := by
    have hsq_pos : (0 : ℝ) < (taubMdiv m : ℝ) := by exact_mod_cast (by omega : 0 < taubMdiv m)
    have hm_div_sq : (m : ℝ) < 4096 * (taubVm m : ℝ) * (taubMdiv m : ℝ) ^ 2 := by
      have hm_lt1 : m / (1024 * taubVm m) < (taubMdiv m + 1) ^ 2 := by
        simpa [taubMdiv, sq] using Nat.lt_succ_sqrt (m / (1024 * taubVm m))
      have hdm := Nat.div_add_mod m (1024 * taubVm m)
      have hmod := Nat.mod_lt m (by dsimp [taubVm]; positivity : 0 < 1024 * taubVm m)
      have hm_nat : m < 1024 * taubVm m * (taubMdiv m + 1) ^ 2 := by
        have : (taubMdiv m + 1) ^ 2 = (taubMdiv m + 1) * (taubMdiv m + 1) := sq _
        nlinarith
      have hm1_le : (taubMdiv m + 1) ^ 2 ≤ (2 * taubMdiv m) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hm_nat2 : m < 4096 * taubVm m * taubMdiv m ^ 2 := by
        calc m < 1024 * taubVm m * (taubMdiv m + 1) ^ 2 := hm_nat
          _ ≤ 1024 * taubVm m * (2 * taubMdiv m) ^ 2 := Nat.mul_le_mul_left _ hm1_le
          _ = 4096 * taubVm m * taubMdiv m ^ 2 := by ring
      exact_mod_cast hm_nat2
    have hdiv_sq : ((m : ℝ) / (taubMdiv m : ℝ)) ^ 2 ≤ (64 * Real.sqrt (K : ℝ) * (v : ℝ)) ^ 2 := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      have hsqK : Real.sqrt (K : ℝ) ^ 2 = (K : ℝ) := Real.sq_sqrt (Nat.cast_nonneg K)
      have hmK_R : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast hmK
      have hv_sq : (taubVm m : ℝ) ≤ (v : ℝ) ^ 2 := by nlinarith [hv_m_le]
      calc (m : ℝ) ^ 2 = (m : ℝ) * (m : ℝ) := by ring
        _ ≤ (K : ℝ) * (4096 * (taubVm m : ℝ) * (taubMdiv m : ℝ) ^ 2) :=
            mul_le_mul hmK_R hm_div_sq.le (by positivity) (by positivity)
        _ ≤ (K : ℝ) * (4096 * (v : ℝ) ^ 2 * (taubMdiv m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hv_sq (by norm_num)) (by positivity)) (by positivity)
        _ = (64 * Real.sqrt (K : ℝ) * (v : ℝ)) ^ 2 * (taubMdiv m : ℝ) ^ 2 := by
            rw [mul_pow, mul_pow, hsqK]; ring
    exact le_of_sq_le_sq hdiv_sq (by positivity)
  have hK_ge1 : (1 : ℝ) ≤ Real.sqrt (K : ℝ) :=
    Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (by omega : 1 ≤ K))
  have hdelta_R : (taubDelta m : ℝ) ≤ 2205 * Real.sqrt (K : ℝ) * (v : ℝ) := by
    have hdelta_nat : taubDelta m ≤ 2048 * taubVm m + 2 * (m / taubMdiv m) + 25 := by
      have hdiv_38 : (3 * m / 8) / taubMdiv m ≤ 3 * (m / taubMdiv m) / 8 + 1 := by
        have hd_pos : 0 < taubMdiv m := by omega
        have hm_lt : m < taubMdiv m * (m / taubMdiv m + 1) := by
          have hda := Nat.div_add_mod m (taubMdiv m)
          have hmod := Nat.mod_lt m hd_pos
          rw [Nat.mul_add_one]
          omega
        have h3q : 3 * (m / taubMdiv m) + 3 ≤ 8 * (3 * (m / taubMdiv m) / 8 + 2) := by omega
        have hmul : 3 * m / 8 < (3 * (m / taubMdiv m) / 8 + 2) * taubMdiv m := by
          have h1 : 8 * (3 * m / 8) ≤ 3 * m := Nat.mul_div_le (3 * m) 8
          nlinarith
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hd_pos).mpr hmul)
      dsimp [taubDelta, taubW, taubBmax]; omega
    have hdiv_R : ((m / taubMdiv m : ℕ) : ℝ) ≤ (m : ℝ) / (taubMdiv m : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < taubMdiv m))]
      exact_mod_cast Nat.div_mul_le_self m (taubMdiv m)
    have h_cast : (taubDelta m : ℝ) ≤ 2048 * (taubVm m : ℝ) + 2 * ((m / taubMdiv m : ℕ) : ℝ) + 25 := by
      exact_mod_cast hdelta_nat
    have h25_R : (25 : ℝ) ≤ 25 * Real.sqrt (K : ℝ) * (v : ℝ) := by nlinarith [hK_ge1]
    have h2048_R : 2048 * (taubVm m : ℝ) ≤ 2048 * Real.sqrt (K : ℝ) * (v : ℝ) := by nlinarith [hK_ge1, hv_m_le]
    have hm_2R : 2 * ((m / taubMdiv m : ℕ) : ℝ) ≤ 128 * Real.sqrt (K : ℝ) * (v : ℝ) := by
      linarith [hdiv_R, hm_div_R]
    linarith [h_cast, h2048_R, hm_2R, h25_R]
  have hL_pos : (0 : ℝ) < (taubL m : ℝ) := by exact_mod_cast hL1
  have hm_R_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hL_inv : (1 : ℝ) / (taubL m : ℝ) ≤ 9 * (taubDelta m : ℝ) / (m : ℝ) := by
    have h1 : (m : ℝ) ≤ 9 * ((taubL m : ℝ) * (taubDelta m : ℝ)) := by
      exact_mod_cast le_trans (by omega : m ≤ 9 * (m / 8)) (Nat.mul_le_mul_left 9 hLmul)
    rw [div_le_div_iff₀ hL_pos hm_R_pos]; linarith
  have hW1_R : ((taubW m + 1 : ℕ) : ℝ) ≤ 2049 * (v : ℝ) := by
    have : taubW m + 1 ≤ 2049 * v := by
      have hlog : Nat.log 2 m ≤ Nat.log 2 K := Nat.log_mono_right (b := 2) hmK
      calc taubW m + 1 = 2048 * taubVm m + 1 := by simp only [taubW]; ring
        _ ≤ 2048 * v + 1 := Nat.add_le_add_right
            (Nat.mul_le_mul_left 2048 (Nat.add_le_add_right hlog 1)) 1
        _ ≤ 2048 * v + v := Nat.add_le_add_left (Nat.succ_pos _) _
        _ = 2049 * v := by ring
    exact_mod_cast this
  have hK1_R : ((K + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 3 * m)
  calc (1 / (taubL m : ℝ)) * (((taubW m + 1 : ℕ) : ℝ) * 115 * (2 * ((K + 1 : ℕ) : ℝ)))
      ≤ (9 * (2205 * Real.sqrt (K : ℝ) * (v : ℝ)) / (m : ℝ)) *
          ((2049 * (v : ℝ)) * 115 * (2 * (3 * (m : ℝ)))) := by
        refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
        · exact hL_inv.trans (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hdelta_R (by norm_num)) (by positivity))
        · exact mul_le_mul (mul_le_mul_of_nonneg_right hW1_R (by norm_num))
            (mul_le_mul_of_nonneg_left hK1_R (by norm_num)) (by positivity) (by positivity)
    _ = (9 * 2205 * 2049 * 115 * 6 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 := by
        have hm_ne : (m : ℝ) ≠ 0 := hm_R_pos.ne'
        field_simp; ring
    _ ≤ (2 ^ 35 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)

private lemma taub_odd_shell_density_bound (K m : ℕ) (hK : 2 ^ 25 ≤ K) (hKm : K / 2 ≤ m)
    (hmK : m ≤ K) (f : ℕ → ℝ) (hf : Monotone f) :
    let E := collatzExceptionalSet f
    (((oddDyadicShell (m + 1)).filter (· ∈ E)).card : ℝ) ≤
      (2 ^ 35 : ℝ) * (2 : ℝ) ^ m * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
        logDensityAt E (2 ^ (K + 1) - 1) +
      34 * (2 : ℝ) ^ m / ((K + 1 : ℕ) : ℝ) := by
  intro E
  have hm : 2 ^ 24 ≤ m := by omega
  obtain ⟨_, _, _, _, _, hL1, _, _, hm_lt⟩ := taub_param_bounds m hm
  let S_sh := oddDyadicShell (m + 1)
  let E_odd := S_sh.filter (· ∈ E)
  let E_good := E_odd.filter (fun u => u ∉ taubBadAll m)
  have hbad := taub_odd_shell_bad_event_bound m hm
  have hsplit : E_odd.card ≤ E_good.card + (taubBadAll m).card := by
    refine (Finset.card_le_card fun u hu => ?_).trans (Finset.card_union_le _ _)
    by_cases hb : u ∈ taubBadAll m
    · exact Finset.mem_union.mpr (Or.inr hb)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hu, hb⟩))
  let K_win : ℕ → Finset ℕ := fun j =>
    (Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m)).biUnion fun s =>
      (S_sh.filter (fun u => u ∈ E ∧ 2 * s - taubBmax m ≤ (syrHalvingTuple s u).sum ∧
        (syrHalvingTuple s u).sum ≤ 2 * s + taubBmax m ∧
        syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)).image
        (fun u => Nat.log 2 (Nat.iterate syrOddStep s u))
  have hK_win_sub : ∀ j ∈ Finset.range (taubL m), K_win j ⊆ Finset.Ico 5 m := by
    intro j hj k hk; rw [Finset.mem_range] at hj
    dsimp only [K_win] at hk; rw [Finset.mem_biUnion] at hk; rcases hk with ⟨s, hs, himg⟩
    rw [Finset.mem_image] at himg; rcases himg with ⟨u, hu, rfl⟩; rw [Finset.mem_filter] at hu
    have hs_I : s ∈ Finset.Icc (m / 8) (m / 8 + m / 4) := by
      rw [Finset.mem_Icc] at hs ⊢
      have hLd : (j + 1) * taubDelta m ≤ taubL m * taubDelta m := Nat.mul_le_mul_right _ hj
      have hLm' : taubL m * taubDelta m ≤ m / 4 := Nat.div_mul_le_self _ _
      change taubL m * taubDelta m ≤ m / 4 at hLm'
      have hW_le : taubW m ≤ taubDelta m := by dsimp [taubDelta]; omega
      rw [Nat.add_one_mul] at hLd; omega
    have h4 := taub_target_shell_in_ico hm f hf (Finset.mem_filter.mpr ⟨hu.1, hu.2.1⟩)
      hs_I hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2
    exact Finset.mem_Ico.mpr ⟨h4.1, h4.2.1⟩
  have hK_win_disj : (Finset.range (taubL m) : Set ℕ).PairwiseDisjoint K_win := by
    intro j₁ hj₁ j₂ hj₂ hne; refine Finset.disjoint_left.mpr fun k hk₁ hk₂ => ?_
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    dsimp only [K_win] at hk₁ hk₂; rw [Finset.mem_biUnion] at hk₁ hk₂
    rcases hk₁ with ⟨s₁, hs₁, himg₁⟩; rcases hk₂ with ⟨s₂, hs₂, himg₂⟩
    rw [Finset.mem_image] at himg₁ himg₂; rcases himg₁ with ⟨u₁, hu₁, heq₁⟩; rcases himg₂ with ⟨u₂, hu₂, heq₂⟩
    rw [Finset.mem_filter] at hu₁ hu₂
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := taub_window_disjoint_y hm hj₁ hj₂ hlt hs₁ hs₂ hu₁.1 hu₂.1
        ⟨hu₁.2.2.1, hu₁.2.2.2.1⟩ ⟨hu₂.2.2.1, hu₂.2.2.2.1⟩ hu₂.2.2.2.2
      omega
    · have h1 := taub_window_disjoint_y hm hj₂ hj₁ hlt hs₂ hs₁ hu₂.1 hu₁.1
        ⟨hu₂.2.2.1, hu₂.2.2.2.1⟩ ⟨hu₁.2.2.1, hu₁.2.2.2.1⟩ hu₁.2.2.2.2
      omega
  have hgood_j : ∀ j ∈ Finset.range (taubL m), (E_good.card : ℝ) ≤
      ((taubW m + 1 : ℕ) : ℝ) * 115 * (2 : ℝ) ^ m * ∑ k ∈ K_win j, dyadicShellDensity E k := by
    intro j hj; rw [Finset.mem_range] at hj
    let t₀ := m / 8 + j * taubDelta m
    have hwin_sub : E_good ⊆ (Finset.Icc t₀ (t₀ + taubW m)).biUnion fun s =>
        (K_win j).biUnion fun k =>
          ((dyadicShell E k).filter (· ∈ oddDyadicShell (k + 1))).biUnion fun y =>
            S_sh.filter (fun u => Nat.iterate syrOddStep s u = y ∧
              syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum) := by
      intro u hu; dsimp only [E_good, E_odd] at hu
      rw [Finset.mem_filter, Finset.mem_filter] at hu
      rcases hu with ⟨⟨hu_sh, hu_E⟩, hu_not⟩
      rw [mem_taubBadAll_iff] at hu_not; push Not at hu_not
      rcases hu_not hu_sh j (Finset.mem_range.mpr hj) with ⟨hsum_all, s, hs, hC_lt⟩
      have hs_I : s ∈ Finset.Icc (m / 8) (m / 8 + m / 4) := by
        rw [Finset.mem_Icc] at hs ⊢
        have hLd : (j + 1) * taubDelta m ≤ taubL m * taubDelta m := Nat.mul_le_mul_right _ hj
        have hLm' : taubL m * taubDelta m ≤ m / 4 := Nat.div_mul_le_self _ _
        change taubL m * taubDelta m ≤ m / 4 at hLm'
        have hW_le : taubW m ≤ taubDelta m := by dsimp [taubDelta]; omega
        rw [Nat.add_one_mul] at hLd; omega
      have hy4 := taub_target_shell_in_ico hm f hf (Finset.mem_filter.mpr ⟨hu_sh, hu_E⟩)
        hs_I (hsum_all s hs).1 (hsum_all s hs).2 hC_lt
      have hu_sh_mem := hu_sh
      dsimp only [S_sh] at hu_sh_mem
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_sh_mem
      have hy_odd := iterate_syrOddStep_odd s u (le_trans (Nat.one_le_pow _ _ (by decide)) hu_sh_mem.1.1) hu_sh_mem.2
      have hk_in : Nat.log 2 (Nat.iterate syrOddStep s u) ∈ K_win j :=
        Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr
          ⟨u, Finset.mem_filter.mpr ⟨hu_sh, hu_E, (hsum_all s hs).1, (hsum_all s hs).2, hC_lt⟩, rfl⟩⟩
      have hy_sh : Nat.iterate syrOddStep s u ∈
          (dyadicShell E (Nat.log 2 (Nat.iterate syrOddStep s u))).filter
            (· ∈ oddDyadicShell (Nat.log 2 (Nat.iterate syrOddStep s u) + 1)) := by
        rw [Finset.mem_filter]; refine ⟨hy4.2.2, ?_⟩
        have hdm := hy4.2.2; rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hdm
        rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]; exact ⟨hdm.1, hy_odd⟩
      exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_biUnion.mpr
        ⟨Nat.log 2 (Nat.iterate syrOddStep s u), hk_in, Finset.mem_biUnion.mpr
          ⟨Nat.iterate syrOddStep s u, hy_sh, Finset.mem_filter.mpr ⟨hu_sh, rfl, hC_lt⟩⟩⟩⟩
    have hnat_card : E_good.card ≤ ∑ s ∈ Finset.Icc t₀ (t₀ + taubW m), ∑ k ∈ K_win j,
        ∑ y ∈ (dyadicShell E k).filter (· ∈ oddDyadicShell (k + 1)),
          (S_sh.filter (fun u => Nat.iterate syrOddStep s u = y ∧
            syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)).card :=
      (Finset.card_le_card hwin_sub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)))
    have hfib_sum : ∀ s ∈ Finset.Icc t₀ (t₀ + taubW m), ∀ k ∈ K_win j,
        (∑ y ∈ (dyadicShell E k).filter (· ∈ oddDyadicShell (k + 1)),
          ((S_sh.filter (fun u => Nat.iterate syrOddStep s u = y ∧
            syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)).card : ℝ)) ≤
          115 * (2 : ℝ) ^ m * dyadicShellDensity E k := by
      intro s hs k hk
      have hk_sub := Finset.mem_Ico.mp (hK_win_sub j (Finset.mem_range.mpr hj) hk)
      rw [Finset.mem_Icc] at hs
      have hterm_y : ∀ y ∈ (dyadicShell E k).filter (· ∈ oddDyadicShell (k + 1)),
          ((S_sh.filter (fun u => Nat.iterate syrOddStep s u = y ∧
            syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)).card : ℝ) ≤
            115 * (2 : ℝ) ^ (m - k) := by
        intro y hy; rw [Finset.mem_filter] at hy
        exact_mod_cast (syracuse_joint_across_sum_pointwise_fiber_bound m s k y
          hk_sub.1 hk_sub.2 (by dsimp only [t₀] at hs; omega) hy.2).2
      have hcard_sh : (((dyadicShell E k).filter (· ∈ oddDyadicShell (k + 1))).card : ℝ) ≤
          ((dyadicShell E k).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
      have hden_eq : (2 : ℝ) ^ (m - k) * ((dyadicShell E k).card : ℝ) =
          (2 : ℝ) ^ m * dyadicShellDensity E k := by
        unfold dyadicShellDensity
        have hm_eq : m = m - k + k := (Nat.sub_add_cancel hk_sub.2.le).symm
        have h2pow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k := by conv_lhs => rw [hm_eq, pow_add]
        have hk_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
        calc (2 : ℝ) ^ (m - k) * ((dyadicShell E k).card : ℝ)
            = (2 : ℝ) ^ (m - k) * ((dyadicShell E k).card : ℝ) * ((2 : ℝ) ^ k / (2 : ℝ) ^ k) := by
              rw [div_self hk_ne, mul_one]
          _ = ((2 : ℝ) ^ (m - k) * (2 : ℝ) ^ k) * (((dyadicShell E k).card : ℝ) / (2 : ℝ) ^ k) := by ring
          _ = (2 : ℝ) ^ m * (((dyadicShell E k).card : ℝ) / (2 : ℝ) ^ k) := by rw [← h2pow]
      calc _ ≤ ∑ _y ∈ (dyadicShell E k).filter (· ∈ oddDyadicShell (k + 1)), 115 * (2 : ℝ) ^ (m - k) :=
              Finset.sum_le_sum hterm_y
        _ = (((dyadicShell E k).filter (· ∈ oddDyadicShell (k + 1))).card : ℝ) * (115 * (2 : ℝ) ^ (m - k)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((dyadicShell E k).card : ℝ) * (115 * (2 : ℝ) ^ (m - k)) := mul_le_mul_of_nonneg_right hcard_sh (by positivity)
        _ = 115 * (2 : ℝ) ^ m * dyadicShellDensity E k := by
              calc ((dyadicShell E k).card : ℝ) * (115 * (2 : ℝ) ^ (m - k))
                  = 115 * ((2 : ℝ) ^ (m - k) * ((dyadicShell E k).card : ℝ)) := by ring
                _ = 115 * ((2 : ℝ) ^ m * dyadicShellDensity E k) := by rw [hden_eq]
                _ = 115 * (2 : ℝ) ^ m * dyadicShellDensity E k := by ring
    have hR : (E_good.card : ℝ) ≤ ∑ s ∈ Finset.Icc t₀ (t₀ + taubW m), ∑ k ∈ K_win j,
        ∑ y ∈ (dyadicShell E k).filter (· ∈ oddDyadicShell (k + 1)),
          ((S_sh.filter (fun u => Nat.iterate syrOddStep s u = y ∧
            syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)).card : ℝ) := by
      exact_mod_cast hnat_card
    have hIcc_card : (Finset.Icc t₀ (t₀ + taubW m)).card = taubW m + 1 := by rw [Nat.card_Icc]; omega
    calc (E_good.card : ℝ)
        ≤ ∑ _s ∈ Finset.Icc t₀ (t₀ + taubW m), (115 * (2 : ℝ) ^ m * ∑ k ∈ K_win j, dyadicShellDensity E k) := by
          refine hR.trans (Finset.sum_le_sum fun s hs => ?_)
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k hk => hfib_sum s hs k hk
      _ = ((taubW m + 1 : ℕ) : ℝ) * 115 * (2 : ℝ) ^ m * ∑ k ∈ K_win j, dyadicShellDensity E k := by
          rw [Finset.sum_const, hIcc_card, nsmul_eq_mul]; ring
  have hsum_L : (taubL m : ℝ) * (E_good.card : ℝ) ≤
      ((taubW m + 1 : ℕ) : ℝ) * 115 * (2 : ℝ) ^ m * ∑ k ∈ Finset.range (K + 1), dyadicShellDensity E k := by
    have h1 : (taubL m : ℝ) * (E_good.card : ℝ) ≤
        ((taubW m + 1 : ℕ) : ℝ) * 115 * (2 : ℝ) ^ m * ∑ j ∈ Finset.range (taubL m), ∑ k ∈ K_win j, dyadicShellDensity E k := by
      calc (taubL m : ℝ) * (E_good.card : ℝ) = ∑ _j ∈ Finset.range (taubL m), (E_good.card : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (taubL m),
              ((taubW m + 1 : ℕ) : ℝ) * 115 * (2 : ℝ) ^ m * ∑ k ∈ K_win j, dyadicShellDensity E k :=
            Finset.sum_le_sum hgood_j
        _ = _ := (Finset.mul_sum _ _ _).symm
    have hbi_sub : (Finset.range (taubL m)).biUnion K_win ⊆ Finset.range (K + 1) := by
      intro k hk; rw [Finset.mem_biUnion] at hk; rcases hk with ⟨j, hj, hkj⟩
      have := Finset.mem_Ico.mp (hK_win_sub j hj hkj); exact Finset.mem_range.mpr (by omega)
    have hdisj_sum : ∑ j ∈ Finset.range (taubL m), ∑ k ∈ K_win j, dyadicShellDensity E k ≤
        ∑ k ∈ Finset.range (K + 1), dyadicShellDensity E k := by
      rw [← Finset.sum_biUnion hK_win_disj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hbi_sub fun _ _ _ => by unfold dyadicShellDensity; positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hdisj_sum (by positivity))
  have hL_pos : (0 : ℝ) < (taubL m : ℝ) := by exact_mod_cast hL1
  have hlog_sum := taub_dyadicShell_sum_le_logDensityAt E K (by omega)
  have hlog_nn : 0 ≤ logDensityAt E (2 ^ (K + 1) - 1) := by
    unfold logDensityAt logWeight logNorm
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hgood_pre : (E_good.card : ℝ) ≤ (1 / (taubL m : ℝ)) *
      (((taubW m + 1 : ℕ) : ℝ) * 115 * (2 * ((K + 1 : ℕ) : ℝ))) *
      (2 : ℝ) ^ m * logDensityAt E (2 ^ (K + 1) - 1) := by
    have h2 : (E_good.card : ℝ) ≤ (1 / (taubL m : ℝ)) * (((taubW m + 1 : ℕ) : ℝ) * 115 * (2 : ℝ) ^ m *
        (2 * ((K + 1 : ℕ) : ℝ) * logDensityAt E (2 ^ (K + 1) - 1))) := by
      rw [one_div_mul_eq_div, le_div_iff₀' hL_pos]
      exact hsum_L.trans (mul_le_mul_of_nonneg_left hlog_sum (by positivity))
    linarith [show (1 / (taubL m : ℝ)) * (((taubW m + 1 : ℕ) : ℝ) * 115 * (2 : ℝ) ^ m *
        (2 * ((K + 1 : ℕ) : ℝ) * logDensityAt E (2 ^ (K + 1) - 1))) =
      (1 / (taubL m : ℝ)) * (((taubW m + 1 : ℕ) : ℝ) * 115 * (2 * ((K + 1 : ℕ) : ℝ))) *
        (2 : ℝ) ^ m * logDensityAt E (2 ^ (K + 1) - 1) by ring]
  have hgood_final : (E_good.card : ℝ) ≤
      (2 ^ 35 : ℝ) * (2 : ℝ) ^ m * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
        logDensityAt E (2 ^ (K + 1) - 1) := by
    calc (E_good.card : ℝ)
        ≤ ((2 ^ 35 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2) *
            (2 : ℝ) ^ m * logDensityAt E (2 ^ (K + 1) - 1) :=
          hgood_pre.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (taub_delta_sqrt_bound K m hK hKm hmK) (by positivity)) hlog_nn)
      _ = _ := by ring
  have hbad_K : 17 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) ≤ 34 * (2 : ℝ) ^ m / ((K + 1 : ℕ) : ℝ) := by
    have hK_le_2m : K + 1 ≤ 2 * 2 ^ taubVm m := by omega
    have h2m_le : 2 * (2 : ℝ) ^ taubVm m ≤ (2 : ℝ) ^ (3 * taubVm m) := by
      have hle : taubVm m + 1 ≤ 3 * taubVm m := by dsimp [taubVm]; omega
      have hnat : 2 * 2 ^ taubVm m ≤ 2 ^ (3 * taubVm m) := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) hle
      exact_mod_cast hnat
    have hK_pow3 : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 * taubVm m) := le_trans (by exact_mod_cast hK_le_2m) h2m_le
    calc 17 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m)
        ≤ 17 * (2 : ℝ) ^ m / ((K + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hK_pow3
      _ ≤ 34 * (2 : ℝ) ^ m / ((K + 1 : ℕ) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
  have hodd_R : (E_odd.card : ℝ) ≤ (E_good.card : ℝ) + ((taubBadAll m).card : ℝ) := by exact_mod_cast hsplit
  linarith [hodd_R, hgood_final, hbad, hbad_K]

/-! ## 2. Even-to-Odd Coset Lift & Principal Declarations 3 and 4 -/

private lemma taub_geom_two_pow_sum (N : ℕ) : ∑ b ∈ Finset.range (N + 1), 2 ^ b + 1 = 2 ^ (N + 1) := by
  induction N with
  | zero => decide
  | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega

private lemma taub_even_coset_lift (K : ℕ) (hK : 2 ^ 25 ≤ K) (f : ℕ → ℝ) (hf : Monotone f) :
    let E := collatzExceptionalSet f
    dyadicShellDensity E K ≤
      (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
        logDensityAt E (2 ^ (K + 1) - 1) +
      (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
  intro E
  let v := Nat.log 2 K + 1
  have hK_pos : 0 < K := by omega
  have hlog25 : 25 ≤ Nat.log 2 K := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hK_pos.ne').mpr hK
  have hv_le_K : 8 * v ≤ K := by
    have h1 := taub_pow2_log_ge_625_mul (Nat.log 2 K) (by omega)
    have h2 : 2 ^ Nat.log 2 K ≤ K := Nat.pow_log_le_self 2 hK_pos.ne'
    dsimp [v]; omega
  let fiber : ℕ → Finset ℕ := fun a => (dyadicShell E K).filter (fun n => v2 n = a)
  have hpart : dyadicShell E K = (Finset.range (K + 1)).biUnion fiber := by
    ext n; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, fiber]
    constructor
    · intro hn; have hm := hn; rw [dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hm
      have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos (by decide)) hm.1.1
      have hv_lt : v2 n < K + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        (lt_of_le_of_lt (Nat.le_of_dvd hn_pos (two_pow_v2_dvd hn_pos)) hm.1.2)
      exact ⟨v2 n, hv_lt, hn, rfl⟩
    · rintro ⟨_, _, hn, _⟩; exact hn
  have hfiber_good : ∀ a < 4 * v, ((fiber a).card : ℝ) ≤
      ((2 ^ 35 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) +
        34 / ((K + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (K - a) := by
    intro a ha
    have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ (oddDyadicShell (K - a + 1)).filter (· ∈ E) := by
      intro n hn
      rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_pos, hn_gt⟩, hvn⟩
      have hdvd : 2 ^ a ∣ n := by rw [← hvn]; exact two_pow_v2_dvd hn_pos
      have hu_odd : (n / 2 ^ a) % 2 = 1 := by rw [← hvn]; exact div_two_pow_v2_odd hn_pos
      have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hdvd
      have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
      have hu_lo : 2 ^ (K - a) ≤ n / 2 ^ a := Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity)
      have hu_hi : n / 2 ^ a < 2 ^ (K - a + 1) := Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)
      have hmin_le : collatzOrbitMin n ≤ collatzOrbitMin (n / 2 ^ a) :=
        calc collatzOrbitMin n = collatzOrbitMin (2 ^ a * (n / 2 ^ a)) := by rw [hn_eq]
          _ ≤ collatzOrbitMin (n / 2 ^ a) := collatzOrbitMin_pow2_mul_le a (n / 2 ^ a)
      have hu_pos : 1 ≤ n / 2 ^ a := le_trans (Nat.one_le_pow _ _ (by decide)) hu_lo
      have hu_le_n : n / 2 ^ a ≤ n := Nat.div_le_self n (2 ^ a)
      have hmin_R : (collatzOrbitMin n : ℝ) ≤ (collatzOrbitMin (n / 2 ^ a) : ℝ) := by exact_mod_cast hmin_le
      have hu_E : n / 2 ^ a ∈ E := ⟨hu_pos, by linarith [hf hu_le_n]⟩
      rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
      exact ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hu_E⟩
    have hinj : Set.InjOn (fun n => n / 2 ^ a) (fiber a : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq; dsimp only [fiber] at hn₁ hn₂
      rw [Finset.mem_coe, Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
      have hd₁ : 2 ^ a ∣ n₁ := by rw [← hn₁.2]; exact two_pow_v2_dvd hn₁.1.2.1
      have hd₂ : 2 ^ a ∣ n₂ := by rw [← hn₂.2]; exact two_pow_v2_dvd hn₂.1.2.1
      change n₁ / 2 ^ a = n₂ / 2 ^ a at heq
      calc n₁ = 2 ^ a * (n₁ / 2 ^ a) := (Nat.mul_div_cancel' hd₁).symm
        _ = 2 ^ a * (n₂ / 2 ^ a) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' hd₂
    have hcard_le : ((fiber a).card : ℝ) ≤ (((oddDyadicShell (K - a + 1)).filter (· ∈ E)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps hinj
    have hodd := taub_odd_shell_density_bound K (K - a) hK (by omega) (Nat.sub_le K a) f hf
    have hrew : (2 ^ 35 : ℝ) * (2 : ℝ) ^ (K - a) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) +
        34 * (2 : ℝ) ^ (K - a) / ((K + 1 : ℕ) : ℝ) =
      ((2 ^ 35 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) +
        34 / ((K + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (K - a) := by ring
    exact hcard_le.trans (hodd.trans_eq hrew)
  have hfiber_tail : ∀ a ∈ Finset.Ico (4 * v) (K + 1), ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
    intro a ha; rw [Finset.mem_Ico] at ha
    have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) := by
      intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_pos, _⟩, hvn⟩
      have hdvd : 2 ^ a ∣ n := by rw [← hvn]; exact two_pow_v2_dvd hn_pos
      have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hdvd
      have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
      exact Finset.mem_Ico.mpr
        ⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
          Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩
    have hinj : Set.InjOn (fun n => n / 2 ^ a) (fiber a : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq; dsimp only [fiber] at hn₁ hn₂
      rw [Finset.mem_coe, Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
      have hd₁ : 2 ^ a ∣ n₁ := by rw [← hn₁.2]; exact two_pow_v2_dvd hn₁.1.2.1
      have hd₂ : 2 ^ a ∣ n₂ := by rw [← hn₂.2]; exact two_pow_v2_dvd hn₂.1.2.1
      change n₁ / 2 ^ a = n₂ / 2 ^ a at heq
      calc n₁ = 2 ^ a * (n₁ / 2 ^ a) := (Nat.mul_div_cancel' hd₁).symm
        _ = 2 ^ a * (n₂ / 2 ^ a) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' hd₂
    have hcard_le : (fiber a).card ≤ (Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1))).card :=
      Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps hinj
    have hico_card : (Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1))).card = 2 ^ (K - a) := by
      simp [Nat.pow_succ, Nat.mul_two]
    exact_mod_cast (hcard_le.trans_eq hico_card)
  have hsum_all_two : ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
    have hnat : ∑ a ∈ Finset.range (K + 1), 2 ^ (K - a) ≤ 2 * 2 ^ K := by
      have hsum_eq : ∑ a ∈ Finset.range (K + 1), 2 ^ (K - a) = ∑ b ∈ Finset.range (K + 1), 2 ^ b := by
        refine Finset.sum_nbij' (fun a => K - a) (fun b => K - b) ?_ ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_range] at ha ⊢; omega
        · intro b hb; rw [Finset.mem_range] at hb ⊢; omega
        · intro a ha; rw [Finset.mem_range] at ha; omega
        · intro b hb; rw [Finset.mem_range] at hb; omega
        · intro _ _; rfl
      rw [hsum_eq]; have hg := taub_geom_two_pow_sum K; rw [pow_succ'] at hg; omega
    exact_mod_cast hnat
  have hsum_tail_two : ∑ a ∈ Finset.Ico (4 * v) (K + 1), (2 : ℝ) ^ (K - a) ≤
      2 * (2 : ℝ) ^ K / (2 : ℝ) ^ (4 * v) := by
    have h4v : 4 * v ≤ K := by omega
    have hnat : ∑ a ∈ Finset.Ico (4 * v) (K + 1), 2 ^ (K - a) ≤ 2 * 2 ^ (K - 4 * v) := by
      have hsum_eq : ∑ a ∈ Finset.Ico (4 * v) (K + 1), 2 ^ (K - a) =
          ∑ b ∈ Finset.range (K - 4 * v + 1), 2 ^ b := by
        refine Finset.sum_nbij' (fun a => K - a) (fun b => K - b) ?_ ?_ ?_ ?_ ?_
        · intro a ha; rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega
        · intro b hb; rw [Finset.mem_range] at hb; rw [Finset.mem_Ico]; omega
        · intro a ha; rw [Finset.mem_Ico] at ha; omega
        · intro b hb; rw [Finset.mem_range] at hb; omega
        · intro _ _; rfl
      rw [hsum_eq]; have hg := taub_geom_two_pow_sum (K - 4 * v); rw [pow_succ'] at hg; omega
    have hR : ∑ a ∈ Finset.Ico (4 * v) (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - 4 * v) := by exact_mod_cast hnat
    have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - 4 * v) * (2 : ℝ) ^ (4 * v) := by
      conv_lhs => rw [show K = (K - 4 * v) + 4 * v by omega, pow_add]
    have hne : (2 : ℝ) ^ (4 * v) ≠ 0 := by positivity
    rw [hpow]; calc _ ≤ 2 * (2 : ℝ) ^ (K - 4 * v) := hR
      _ = 2 * ((2 : ℝ) ^ (K - 4 * v) * (2 : ℝ) ^ (4 * v)) / (2 : ℝ) ^ (4 * v) := by field_simp
  have hsplit_range : Finset.range (K + 1) = Finset.range (4 * v) ∪ Finset.Ico (4 * v) (K + 1) := by
    ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdisj_range : Disjoint (Finset.range (4 * v)) (Finset.Ico (4 * v) (K + 1)) := by
    rw [Finset.disjoint_left]; intro a h1 h2; rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  let A_coef := (2 ^ 35 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) +
      34 / ((K + 1 : ℕ) : ℝ)
  have hlog_nn : 0 ≤ logDensityAt E (2 ^ (K + 1) - 1) := by
    unfold logDensityAt logWeight logNorm
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hA_nn : 0 ≤ A_coef := by dsimp [A_coef]; positivity
  have hcard_tot : ((dyadicShell E K).card : ℝ) ≤
      2 * A_coef * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ (4 * v) := by
    have hnat : (dyadicShell E K).card ≤ ∑ a ∈ Finset.range (K + 1), (fiber a).card := by
      rw [hpart]; exact Finset.card_biUnion_le
    have hR : ((dyadicShell E K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by exact_mod_cast hnat
    rw [hsplit_range, Finset.sum_union hdisj_range] at hR
    have h1 : ∑ a ∈ Finset.range (4 * v), ((fiber a).card : ℝ) ≤ 2 * A_coef * (2 : ℝ) ^ K := by
      calc ∑ a ∈ Finset.range (4 * v), ((fiber a).card : ℝ)
          ≤ ∑ a ∈ Finset.range (4 * v), A_coef * (2 : ℝ) ^ (K - a) :=
            Finset.sum_le_sum fun a ha => hfiber_good a (Finset.mem_range.mp ha)
        _ = A_coef * ∑ a ∈ Finset.range (4 * v), (2 : ℝ) ^ (K - a) := (Finset.mul_sum _ _ _).symm
        _ ≤ A_coef * ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity) hA_nn
            intro a ha; rw [Finset.mem_range] at ha ⊢; omega
        _ ≤ A_coef * (2 * (2 : ℝ) ^ K) := mul_le_mul_of_nonneg_left hsum_all_two hA_nn
        _ = 2 * A_coef * (2 : ℝ) ^ K := by ring
    have h2 : ∑ a ∈ Finset.Ico (4 * v) (K + 1), ((fiber a).card : ℝ) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ (4 * v) :=
      (Finset.sum_le_sum hfiber_tail).trans hsum_tail_two
    linarith [hR, h1, h2]
  have h4v_ge_K : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * v) := by
    have hlt_v : K + 1 ≤ 2 ^ v := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
    exact_mod_cast hlt_v.trans (Nat.pow_le_pow_right (by decide) (by dsimp [v]; omega))
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  unfold dyadicShellDensity; rw [div_le_iff₀ h2K_pos]
  have hA_expand : 2 * A_coef + 2 / (2 : ℝ) ^ (4 * v) ≤
      (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) +
      (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
    have h2v : 2 / (2 : ℝ) ^ (4 * v) ≤ 2 / ((K + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) h4v_ge_K
    have hK_const : (70 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have h36 : 2 * ((2 ^ 35 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1)) ≤
        (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) := by
      nlinarith [show (0 : ℝ) ≤ Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) by positivity]
    calc 2 * A_coef + 2 / (2 : ℝ) ^ (4 * v)
        ≤ 2 * ((2 ^ 35 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1)) +
            (70 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
          dsimp [A_coef]
          have hadd68 : 2 * ((34 : ℝ) / ((K + 1 : ℕ) : ℝ)) + 2 / ((K + 1 : ℕ) : ℝ) =
              (70 : ℝ) / ((K + 1 : ℕ) : ℝ) := by ring
          linarith [h2v, hadd68]
      _ ≤ (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) +
            (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ) := add_le_add h36 hK_const
  have hrew_prod : 2 * A_coef * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ (4 * v) =
      (2 * A_coef + 2 / (2 : ℝ) ^ (4 * v)) * (2 : ℝ) ^ K := by ring
  calc ((dyadicShell E K).card : ℝ)
      ≤ (2 * A_coef + 2 / (2 : ℝ) ^ (4 * v)) * (2 : ℝ) ^ K := hcard_tot.trans_eq hrew_prod
    _ ≤ _ := mul_le_mul_of_nonneg_right hA_expand h2K_pos.le

/-- **Principal Declaration 3 (`collatz_orbit_multiwindow_cesaro_tauberian_bound`):**
1. Unconditional multi-window dynamical Tauberian inequality for every `Monotone f : ℕ → ℝ`
   and every dyadic scale `1 ≤ K`:
   `dyadicShellDensity E_f K ≤ 2^38 * √K * (Nat.log 2 K + 1)^2 * logDensityAt E_f (2^(K+1) - 1) + 2^26 / (K + 1)`.
2. Explicit `sparseDyadicUnion` sharpness witness: `dyadicShellDensity = 1` on `k = 2^j`,
   `¬ HasNaturalDensityZero`, yet `logDensityAt (2^(2^j + 1) - 1) ≤ 4 * (j + 1) / 2^j`. -/
theorem collatz_orbit_multiwindow_cesaro_tauberian_bound (f : ℕ → ℝ) (hf : Monotone f) :
    (∀ K : ℕ, 1 ≤ K →
      dyadicShellDensity (collatzExceptionalSet f) K ≤
        (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
          logDensityAt (collatzExceptionalSet f) (2 ^ (K + 1) - 1) +
        (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ)) ∧
    ((∀ j : ℕ, dyadicShellDensity sparseDyadicUnion (2 ^ j) = 1) ∧
      ¬ HasNaturalDensityZero sparseDyadicUnion ∧
      (∀ j : ℕ, 1 ≤ j →
        logDensityAt sparseDyadicUnion (2 ^ (2 ^ j + 1) - 1) ≤
          4 * ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j)) := by
  refine ⟨fun K _ => ?_, taub_sparseDyadicUnion_shell_eq_one,
    dyadic_shell_weighted_barrier_sharpness.2.2, taub_sparseDyadicUnion_logDensity_le⟩
  by_cases hK25 : 2 ^ 25 ≤ K
  · exact taub_even_coset_lift K hK25 f hf
  · have hK_lt : K < 2 ^ 25 := Nat.not_le.mp hK25
    have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ (2 ^ 25 : ℝ) := by exact_mod_cast (by omega : K + 1 ≤ 2 ^ 25)
    have hden_le1 : dyadicShellDensity (collatzExceptionalSet f) K ≤ 1 := by
      unfold dyadicShellDensity; rw [div_le_one (by positivity)]
      have hc := Finset.card_filter_le (Finset.Ico (2 ^ K) (2 ^ (K + 1))) (· ∈ collatzExceptionalSet f)
      have heq : (Finset.Ico (2 ^ K) (2 ^ (K + 1))).card = 2 ^ K := by simp [Nat.pow_succ, Nat.mul_two]
      exact_mod_cast (hc.trans_eq heq)
    have htail_ge1 : (1 : ℝ) ≤ (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
      rw [one_le_div (by positivity)]; linarith
    have hlog_nn : 0 ≤ logDensityAt (collatzExceptionalSet f) (2 ^ (K + 1) - 1) := by
      unfold logDensityAt logWeight logNorm
      exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)
    linarith [hden_le1, htail_ge1, show (0 : ℝ) ≤ (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) *
      ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 * logDensityAt (collatzExceptionalSet f) (2 ^ (K + 1) - 1) by positivity]

/-- **Principal Declaration 4 (`quant_log_density_sqrt_log_upgrades_to_nat_density_one`):**
Unconditional upgrade criterion: for every `Monotone f : ℕ → ℝ`, if
`√K * (Nat.log 2 K + 1)^2 * logDensityAt (collatzExceptionalSet f) (2^(K + 1) - 1) → 0`
as `K → ∞`, then `collatzExceptionalSet f` obeys `HasDyadicShellDecay` and
`HasNaturalDensityZero`, so `collatzOrbitMin n ≤ f n` holds in full `HasNatDensityOne`. -/
theorem quant_log_density_sqrt_log_upgrades_to_nat_density_one (f : ℕ → ℝ) (hf : Monotone f)
    (hquant : Filter.Tendsto (fun K : ℕ =>
      Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
        logDensityAt (collatzExceptionalSet f) (2 ^ (K + 1) - 1)) Filter.atTop (nhds 0)) :
    HasDyadicShellDecay (collatzExceptionalSet f) ∧
    HasNaturalDensityZero (collatzExceptionalSet f) ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))) := by
  let E := collatzExceptionalSet f
  have hrhs1 : Filter.Tendsto (fun K : ℕ => (2 ^ 38 : ℝ) * (Real.sqrt (K : ℝ) *
      ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1))) Filter.atTop (nhds 0) := by
    simpa using hquant.const_mul (2 ^ 38 : ℝ)
  have hK_top : Filter.Tendsto (fun K : ℕ => ((K + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b; obtain ⟨n, hn⟩ := exists_nat_ge b
    exact ⟨n, fun K hK => le_trans hn (by exact_mod_cast (by omega : n ≤ K + 1))⟩
  have hrhs2 : Filter.Tendsto (fun K : ℕ => (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hK_top
  have hrhs : Filter.Tendsto (fun K : ℕ =>
      (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) +
        (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    have hadd := hrhs1.add hrhs2; simpa [mul_assoc] using hadd
  have hdecay : HasDyadicShellDecay E := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs ?_ ?_
    · exact Filter.Eventually.of_forall fun K => by unfold dyadicShellDensity; positivity
    · rw [Filter.eventually_atTop]
      exact ⟨1, fun K hK => (collatz_orbit_multiwindow_cesaro_tauberian_bound f hf).1 K hK⟩
  have hnat0 : HasNaturalDensityZero E := dyadic_shell_decay_implies_natural_density_zero E hdecay
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))) := by
    have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ f n < (collatzOrbitMin n : ℝ))} = E := by
      ext n; simp [E, collatzExceptionalSet]
    unfold HasNatDensityOne; rwa [hP_eq]
  exact ⟨hdecay, hnat0, hnat1⟩

/-! ## 3. Principal Declaration 5 (`markov_probability_weight_absorption_hierarchy`) -/

/-- **Principal Declaration 5 (`markov_probability_weight_absorption_hierarchy`):**
Pure structural formalisation of weight-absorption recursions over Markov transition kernels
`∑ k ∈ support m, p m k = 1`:
1. **Level-1 (`C₀ > 1`):** Under contraction step `δ m (r + 1) ≤ C₀ ∑ p m k δ k r + 2^(-m/B)`,
   `δ m r ≤ C₀^r * δ_top + (∑ j < r, C₀^j) * 2^(-(9/20)^r * m / B)` (`r = c * log log K`
   absorbs polylogarithmic floors `(log n)^C`).
2. **Level-2 (`C₀ = 1` with summable slack):** Under `δ_{r+1} ≤ (1 + ε_r) δ_r + η_r` with
   `∏_{j < R} (1 + ε_j) ≤ M_prod`, `δ_R ≤ M_prod * δ₀ + M_prod * ∑_{r < R} η_r`, supporting
   arbitrary diverging floors `f(n) → ∞` without `exp((log log n)^2)` blowup. -/
theorem markov_probability_weight_absorption_hierarchy :
    (∀ (support : ℕ → Finset ℕ) (p : ℕ → ℕ → ℝ) (δ : ℕ → ℕ → ℝ)
        (C₀ B δ_top : ℝ) (_hC₀ : 1 ≤ C₀) (_hB : 0 < B)
        (_hδ_top_nn : 0 ≤ δ_top) (_hδ_top : ∀ m, δ m 0 ≤ δ_top)
        (_hsupp : ∀ m k, k ∈ support m → (9 / 20 : ℝ) * (m : ℝ) ≤ (k : ℝ))
        (_hker : ∀ m, (∀ k ∈ support m, 0 ≤ p m k) ∧ ∑ k ∈ support m, p m k = 1)
        (_hrec : ∀ m r, δ m (r + 1) ≤ C₀ * (∑ k ∈ support m, p m k * δ k r) + (2 : ℝ) ^ (-(m : ℝ) / B)),
      ∀ (r m : ℕ), δ m r ≤ C₀ ^ r * δ_top +
        (∑ j ∈ Finset.range r, C₀ ^ j) * (2 : ℝ) ^ (-((9 / 20 : ℝ) ^ r * (m : ℝ) / B))) ∧
    (∀ (ε η δ_seq : ℕ → ℝ) (M_prod δ₀ : ℝ)
        (_hε_nn : ∀ r, 0 ≤ ε r) (_hη_nn : ∀ r, 0 ≤ η r)
        (_hprod : ∀ R, ∏ r ∈ Finset.range R, (1 + ε r) ≤ M_prod)
        (_hM_ge : 1 ≤ M_prod) (_hbase : δ_seq 0 ≤ δ₀) (_hδ₀_nn : 0 ≤ δ₀)
        (_hstep : ∀ r, δ_seq (r + 1) ≤ (1 + ε r) * δ_seq r + η r),
      ∀ R : ℕ, δ_seq R ≤ M_prod * δ₀ + M_prod * ∑ r ∈ Finset.range R, η r) := by
  refine ⟨?_, ?_⟩
  · intro support p δ C₀ B δ_top hC₀ hB _hδ_nn hδ_top hsupp hker hrec r
    induction r with
    | zero =>
      intro m; simpa using hδ_top m
    | succ r ih =>
      intro m
      have hsum_k : ∀ k ∈ support m, p m k * δ k r ≤ p m k * (C₀ ^ r * δ_top +
          (∑ j ∈ Finset.range r, C₀ ^ j) * (2 : ℝ) ^ (-((9 / 20 : ℝ) ^ (r + 1) * (m : ℝ) / B))) := by
        intro k hk
        have hp_nn : 0 ≤ p m k := (hker m).1 k hk
        have hexp_k : -((9 / 20 : ℝ) ^ r * (k : ℝ) / B) ≤ -((9 / 20 : ℝ) ^ (r + 1) * (m : ℝ) / B) := by
          have hk_ge := hsupp m k hk
          have hmul : (9 / 20 : ℝ) ^ (r + 1) * (m : ℝ) ≤ (9 / 20 : ℝ) ^ r * (k : ℝ) := by
            rw [pow_succ, mul_assoc]; exact mul_le_mul_of_nonneg_left hk_ge (by positivity)
          linarith [div_le_div_of_nonneg_right hmul hB.le]
        have hpow_k := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_k
        have hsum_C_nn : 0 ≤ ∑ j ∈ Finset.range r, C₀ ^ j :=
          Finset.sum_nonneg fun _ _ => pow_nonneg (by linarith) _
        have hdk := (ih k).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow_k hsum_C_nn))
        exact mul_le_mul_of_nonneg_left hdk hp_nn
      have htot_k : ∑ k ∈ support m, p m k * δ k r ≤ C₀ ^ r * δ_top +
          (∑ j ∈ Finset.range r, C₀ ^ j) * (2 : ℝ) ^ (-((9 / 20 : ℝ) ^ (r + 1) * (m : ℝ) / B)) := by
        calc ∑ k ∈ support m, p m k * δ k r
            ≤ ∑ k ∈ support m, p m k * (C₀ ^ r * δ_top +
                (∑ j ∈ Finset.range r, C₀ ^ j) * (2 : ℝ) ^ (-((9 / 20 : ℝ) ^ (r + 1) * (m : ℝ) / B))) :=
              Finset.sum_le_sum hsum_k
          _ = (∑ k ∈ support m, p m k) * (C₀ ^ r * δ_top +
                (∑ j ∈ Finset.range r, C₀ ^ j) * (2 : ℝ) ^ (-((9 / 20 : ℝ) ^ (r + 1) * (m : ℝ) / B))) :=
              (Finset.sum_mul _ _ _).symm
          _ = _ := by rw [(hker m).2, one_mul]
      have hm_tail : (2 : ℝ) ^ (-(m : ℝ) / B) ≤ (2 : ℝ) ^ (-((9 / 20 : ℝ) ^ (r + 1) * (m : ℝ) / B)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
        have hpow_le1 : (9 / 20 : ℝ) ^ (r + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hmul1 : (9 / 20 : ℝ) ^ (r + 1) * (m : ℝ) ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right hpow_le1 hm_nn
        rw [one_mul] at hmul1
        calc -(m : ℝ) / B = -((m : ℝ) / B) := neg_div B (m : ℝ)
          _ ≤ -((9 / 20 : ℝ) ^ (r + 1) * (m : ℝ) / B) :=
              neg_le_neg (div_le_div_of_nonneg_right hmul1 hB.le)
      have hC_nn : 0 ≤ C₀ := by linarith
      have hmul_C := mul_le_mul_of_nonneg_left htot_k hC_nn
      have hsum_succ : C₀ * (∑ j ∈ Finset.range r, C₀ ^ j) + 1 = ∑ j ∈ Finset.range (r + 1), C₀ ^ j := by
        rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero]
        simp_rw [← pow_succ']
      calc δ m (r + 1) ≤ C₀ * (∑ k ∈ support m, p m k * δ k r) + (2 : ℝ) ^ (-(m : ℝ) / B) := hrec m r
        _ ≤ C₀ * (C₀ ^ r * δ_top +
              (∑ j ∈ Finset.range r, C₀ ^ j) * (2 : ℝ) ^ (-((9 / 20 : ℝ) ^ (r + 1) * (m : ℝ) / B))) +
              (2 : ℝ) ^ (-((9 / 20 : ℝ) ^ (r + 1) * (m : ℝ) / B)) := add_le_add hmul_C hm_tail
        _ = C₀ ^ (r + 1) * δ_top +
              (C₀ * (∑ j ∈ Finset.range r, C₀ ^ j) + 1) *
                (2 : ℝ) ^ (-((9 / 20 : ℝ) ^ (r + 1) * (m : ℝ) / B)) := by rw [pow_succ']; ring
        _ = C₀ ^ (r + 1) * δ_top +
              (∑ j ∈ Finset.range (r + 1), C₀ ^ j) *
                (2 : ℝ) ^ (-((9 / 20 : ℝ) ^ (r + 1) * (m : ℝ) / B)) := by rw [hsum_succ]
  · intro ε η δ_seq M_prod δ₀ hε_nn hη_nn hprod _hM_ge hbase hδ₀_nn hstep R
    have hprod_ge1 : ∀ N : ℕ, 1 ≤ ∏ r ∈ Finset.range N, (1 + ε r) := by
      intro N
      induction N with
      | zero => simp
      | succ k ih => rw [Finset.prod_range_succ]; nlinarith [hε_nn k, ih]
    have hmain : ∀ N : ℕ, δ_seq N ≤
        (∏ r ∈ Finset.range N, (1 + ε r)) * (δ₀ + ∑ r ∈ Finset.range N, η r) := by
      intro N
      induction N with
      | zero => simpa using hbase
      | succ k ih =>
        have h1e_nn : 0 ≤ 1 + ε k := by linarith [hε_nn k]
        have hP1_ge1 : 1 ≤ ∏ r ∈ Finset.range (k + 1), (1 + ε r) := hprod_ge1 (k + 1)
        have hηk_nn : 0 ≤ η k := hη_nn k
        calc δ_seq (k + 1) ≤ (1 + ε k) * δ_seq k + η k := hstep k
          _ ≤ (1 + ε k) * ((∏ r ∈ Finset.range k, (1 + ε r)) * (δ₀ + ∑ r ∈ Finset.range k, η r)) + η k :=
              add_le_add (mul_le_mul_of_nonneg_left ih h1e_nn) le_rfl
          _ = (∏ r ∈ Finset.range (k + 1), (1 + ε r)) * (δ₀ + ∑ r ∈ Finset.range k, η r) + 1 * η k := by
              rw [Finset.prod_range_succ]; ring
          _ ≤ (∏ r ∈ Finset.range (k + 1), (1 + ε r)) * (δ₀ + ∑ r ∈ Finset.range k, η r) +
                (∏ r ∈ Finset.range (k + 1), (1 + ε r)) * η k :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_right hP1_ge1 hηk_nn)
          _ = (∏ r ∈ Finset.range (k + 1), (1 + ε r)) * (δ₀ + ∑ r ∈ Finset.range (k + 1), η r) := by
              rw [Finset.sum_range_succ]; ring
    have hsum_nn : 0 ≤ δ₀ + ∑ r ∈ Finset.range R, η r :=
      add_nonneg hδ₀_nn (Finset.sum_nonneg fun r _ => hη_nn r)
    calc δ_seq R ≤ (∏ r ∈ Finset.range R, (1 + ε r)) * (δ₀ + ∑ r ∈ Finset.range R, η r) := hmain R
      _ ≤ M_prod * (δ₀ + ∑ r ∈ Finset.range R, η r) := mul_le_mul_of_nonneg_right (hprod R) hsum_nn
      _ = M_prod * δ₀ + M_prod * ∑ r ∈ Finset.range R, η r := by ring

end PostTaoBridge.DynamicalTauberianWeightAbsorption

/- APAF Bioinformatics | DynamicalTauberianWeightAbsorption.lean | Approved | 2026-12-06 -/
