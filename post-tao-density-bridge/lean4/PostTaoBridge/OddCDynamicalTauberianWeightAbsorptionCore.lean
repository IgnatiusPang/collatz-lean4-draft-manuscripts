/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.DynamicalTauberianWeightAbsorption
import PostTaoBridge.OddCTimeBoundedTauberianBase
import PostTaoBridge.OddCTimeBoundedTauberianCore

/-!
# Odd-`c` Unbounded Dynamical Tauberian & Weight Absorption (`PT #280`)

Universal odd-`c` (`c : ℕ`, `c % 2 = 1`, `c % 3 ≠ 0`) lift of
`DynamicalTauberianWeightAbsorption` (`Campaign 12 Track 12B Part 1B`), strictly complementing
time-bounded `PT #277` (`OddCTimeBoundedTauberianCore`) by proving the multi-window Cesàro
dynamical Tauberian inequality and `o(1 / (√K * (Nat.log 2 K + 1)^2))` natural-density-`1`
upgrade directly on the **unbounded** global orbit-minimum exceptional set
`collatzExceptionalSetC c f` (with **no** `α > ergodicGamma` restriction and **no** hidden
`∃ K₀`), reusing `taubBadAllC_card_bound`, `odd_shell_direct_harmonic_logWeight_bound_odd_c`,
`tbTaubC_window_disjoint_y`, `taub_delta_sqrt_bound`, `erg_dyadicShell_v2_partition`,
`erg_sum_two_pow_sub`, `erg_v2_fiber_inj`, `collatzOrbitMinC_pow2_mul_le`,
`markov_probability_weight_absorption_hierarchy`, and
`time_bounded_tauberian_five_trap_and_sharpness_witness` with zero cloned helpers:

1. **`collatz_orbit_multiwindow_cesaro_tauberian_bound_odd_c`:**
   For every odd `c` (`3 ∤ c`), every `Monotone f : ℕ → ℝ`, and **every** `1 ≤ K`:
   `dyadicShellDensity E_{c,f} K ≤ 2^38 * √K * (Nat.log 2 K + 1)^2 * logDensityAt E_{c,f} (2^(K+1) - 1) + 2^26 * (Nat.log 2 c + 7) / (K + 1)`,
   paired with the `sparseDyadicUnion` sharpness witness (`dyadicShellDensity = 1`,
   `logDensityAt ≤ 4 * (j + 1) / 2^j`, `¬ HasNaturalDensityZero`).
2. **`quant_log_density_sqrt_log_upgrades_to_nat_density_one_odd_c`:**
   Upgrades `√K * (Nat.log 2 K + 1)^2 * logDensityAt E_{c,f} (2^(K+1) - 1) → 0` directly to
   `HasDyadicShellDecay E_{c,f}`, `HasNaturalDensityZero E_{c,f}`, and
   `HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ)))` for every
   `Monotone f : ℕ → ℝ`.
3. **`markov_weight_absorption_and_five_trap_witness_odd_c`:**
   Re-exports the Level-1 (`C₀ > 1`) and Level-2 (`C₀ = 1` summable-slack) Markov weight
   absorption hierarchy, certifies `3x + 5` trap-cycle membership (`{1, 19, 23}` in
   `collatzExceptionalSetC 5 (fun n => (n : ℝ) - 1)`), `c = 3` trapping
   (`3 ∈ collatzExceptionalSetC 3 (fun _ => 2)`), `5x + 1` slope contrast
   (`2 - log 5 / log 2 < 0`), and even `c = 2` halving failure
   (`collatzShortcutC 2 1 = 2`, `syrOddStepC 2 1 = 5`, `v2 (3 * 1 + 2) = 0`).

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCDynamicalTauberianWeightAbsorptionCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.DynamicalTauberianWeightAbsorption
open PostTaoBridge.ExactErgodicStoppingTimeLaw
open PostTaoBridge.FixedFloorCheckpointHierarchy
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCWindowedSuffixCheckpointCore
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCTimeBoundedTauberianBase
open PostTaoBridge.OddCTimeBoundedTauberianCore

/-! ## 1. Unbounded Odd-`c` Orbit-Minimum Step Closure & Odd-Shell Bound -/

private lemma dynTaubC_orbitMin_le_syrIter {c : ℕ} (hc_odd : c % 2 = 1)
    {s u : ℕ} (hu : 1 ≤ u) (hodd : u % 2 = 1) :
    collatzOrbitMinC c u ≤ collatzOrbitMinC c (Nat.iterate (syrOddStepC c) s u) := by
  set S := (syrHalvingTupleC c s u).sum
  set y := Nat.iterate (syrOddStepC c) s u
  have hiter_eq : Nat.iterate (collatzShortcutC c) S u = y :=
    iterate_collatzShortcutC_halvingTupleC_sum hc_odd s u hu hodd
  have hne : (Set.range (fun t : ℕ => Nat.iterate (collatzShortcutC c) t y)).Nonempty :=
    ⟨y, 0, rfl⟩
  refine le_csInf hne ?_
  rintro _ ⟨t, rfl⟩
  have hshift : Nat.iterate (collatzShortcutC c) t y =
      Nat.iterate (collatzShortcutC c) (t + S) u := by
    rw [Function.iterate_add_apply, hiter_eq]
  dsimp only
  rw [hshift]
  exact Nat.sInf_le ⟨t + S, rfl⟩

private lemma dynTaubC_step_image_in_E {c : ℕ} (hc_odd : c % 2 = 1)
    (f : ℕ → ℝ) (hf : Monotone f) {m s u : ℕ} (hm : 2 ^ 24 ≤ m)
    (hc_m : 8 * (Nat.log 2 c + 6) ≤ m)
    (hs : s ∈ Finset.Icc (m / 8) (m / 8 + m / 4))
    (hu_sh : u ∈ oddDyadicShell (m + 1))
    (hu_E : u ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f)
    (hS_lo : 2 * s - taubBmax m ≤ (syrHalvingTupleC c s u).sum)
    (hS_hi : (syrHalvingTupleC c s u).sum ≤ 2 * s + taubBmax m)
    (hC_lt : syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum) :
    Nat.log 2 c + 6 ≤ Nat.log 2 (Nat.iterate (syrOddStepC c) s u) ∧
    Nat.log 2 (Nat.iterate (syrOddStepC c) s u) < m ∧
    Nat.iterate (syrOddStepC c) s u ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f := by
  have hc_pos : 1 ≤ c := by omega
  obtain ⟨_, _, _, hB_le, _, _, _, _, _⟩ := taub_param_bounds m hm
  rw [Finset.mem_Icc] at hs
  rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_sh
  have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_sh.1.1
  set S := (syrHalvingTupleC c s u).sum
  set y := Nat.iterate (syrOddStepC c) s u
  have haff := syracuse_tuple_affine_eq_c c s u hu_pos
  have h3s_4_S : 4 * 3 ^ s ≤ 2 ^ S := by
    have h3s_le := three_pow_le_two_pow_eight_fifths s
    calc 4 * 3 ^ s ≤ 2 ^ 2 * 2 ^ (8 * (s / 5) + 7) := Nat.mul_le_mul_left 4 h3s_le
      _ = 2 ^ (8 * (s / 5) + 9) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) (by omega)
  have h16c_le : 16 * c ≤ 2 ^ (m - 1) :=
    (sixteen_mul_le_two_pow_of_log_le hc_pos (le_refl (Nat.log 2 c + 6))).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hC_c : syracuseTupleCC c (syrHalvingTupleC c s u) < 16 * c * 2 ^ S := by
    unfold syracuseTupleCC; have := Nat.mul_lt_mul_of_pos_left hC_lt hc_pos; linarith
  have hy_lt_m : y < 2 ^ m := by
    have hmul : 2 ^ S * y < 2 ^ S * 2 ^ m := by
      have h3u : 3 ^ s * u < 2 * (3 ^ s * 2 ^ m) := by
        have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        have := Nat.mul_lt_mul_of_pos_left hu_sh.1.2 (by positivity : 0 < 3 ^ s)
        rw [h2m1] at this; linarith
      have hm_split : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      have hterm1 : 2 * (3 ^ s * 2 ^ m) ≤ 2 ^ S * 2 ^ (m - 1) :=
        calc 2 * (3 ^ s * 2 ^ m) = (4 * 3 ^ s) * 2 ^ (m - 1) := by rw [hm_split]; ring
          _ ≤ 2 ^ S * 2 ^ (m - 1) := Nat.mul_le_mul_right _ h3s_4_S
      have hterm2 : 16 * c * 2 ^ S ≤ 2 ^ S * 2 ^ (m - 1) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ h16c_le
      calc 2 ^ S * y = 3 ^ s * u + syracuseTupleCC c (syrHalvingTupleC c s u) := haff
        _ < 2 * (3 ^ s * 2 ^ m) + 16 * c * 2 ^ S := Nat.add_lt_add h3u hC_c
        _ ≤ 2 ^ S * 2 ^ (m - 1) + 2 ^ S * 2 ^ (m - 1) := Nat.add_le_add hterm1 hterm2
        _ = 2 ^ S * 2 ^ m := by rw [← mul_two, hm_split]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hy_ge_c : 2 ^ (Nat.log 2 c + 6) ≤ y := Nat.le_of_mul_le_mul_left
    (calc 2 ^ S * 2 ^ (Nat.log 2 c + 6) = 2 ^ (S + (Nat.log 2 c + 6)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 3 ^ s * 2 ^ m := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 3 ^ s * u := Nat.mul_le_mul_left _ hu_sh.1.1
      _ ≤ 3 ^ s * u + syracuseTupleCC c (syrHalvingTupleC c s u) := Nat.le_add_right _ _
      _ = 2 ^ S * y := haff.symm) (by positivity)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge_c
  have hmin_le : collatzOrbitMinC c u ≤ collatzOrbitMinC c y :=
    dynTaubC_orbitMin_le_syrIter hc_odd hu_pos hu_sh.2
  have hmin_R : (collatzOrbitMinC c u : ℝ) ≤ (collatzOrbitMinC c y : ℝ) := by
    exact_mod_cast hmin_le
  exact ⟨(Nat.le_log_iff_pow_le (by decide : 1 < 2) hy_pos.ne').mpr hy_ge_c,
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hy_pos.ne').mpr hy_lt_m,
    ⟨hy_pos, by linarith [hf (lt_of_lt_of_le hy_lt_m hu_sh.1.1).le, hu_E.2]⟩⟩

private lemma dynTaubC_odd_shell_density_bound {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (f : ℕ → ℝ) (hf : Monotone f) (K m : ℕ) (hK : 2 ^ 25 ≤ K) (hKm : K / 2 ≤ m) (hmK : m ≤ K)
    (hc_m : 8 * (Nat.log 2 c + 6) ≤ m) :
    let E := OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f
    (((oddDyadicShell (m + 1)).filter (· ∈ E)).card : ℝ) ≤
      (2 ^ 35 : ℝ) * (2 : ℝ) ^ m * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
        logDensityAt E (2 ^ (K + 1) - 1) +
      34 * (2 : ℝ) ^ m / ((K + 1 : ℕ) : ℝ) := by
  intro E
  have hc_pos : 1 ≤ c := by omega
  have hm : 2 ^ 24 ≤ m := by omega
  obtain ⟨_, _, _, _, _, hL1, _, _, _⟩ := taub_param_bounds m hm
  let E_odd := (oddDyadicShell (m + 1)).filter (· ∈ E)
  let E_good := E_odd.filter (fun u => u ∉ taubBadAllC c m)
  have hbad := (taubBadAllC_card_bound hc_odd m hm).2
  have hsplit : E_odd.card ≤ E_good.card + (taubBadAllC c m).card :=
    (Finset.card_le_card fun u hu => by
      by_cases hb : u ∈ taubBadAllC c m
      · exact Finset.mem_union.mpr (Or.inr hb)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hu, hb⟩))).trans
      (Finset.card_union_le _ _)
  let F_js : ℕ → ℕ → Finset ℕ := fun j s =>
    E_good.filter (fun u => 2 * s - taubBmax m ≤ (syrHalvingTupleC c s u).sum ∧
      (syrHalvingTupleC c s u).sum ≤ 2 * s + taubBmax m ∧
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)
  let Y_win : ℕ → Finset ℕ := fun j =>
    (Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m)).biUnion fun s =>
      (F_js j s).image (Nat.iterate (syrOddStepC c) s)
  have hs_in_I : ∀ j ∈ Finset.range (taubL m),
      ∀ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
      s ∈ Finset.Icc (m / 8) (m / 8 + m / 4) := by
    intro j hj s hs; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hs ⊢
    have hLd : (j + 1) * taubDelta m ≤ taubL m * taubDelta m := Nat.mul_le_mul_right _ hj
    have hLm' : taubL m * taubDelta m ≤ m / 4 := Nat.div_mul_le_self _ _
    change taubL m * taubDelta m ≤ m / 4 at hLm'
    have hW_le : taubW m ≤ taubDelta m := by dsimp [taubDelta]; omega
    rw [Nat.add_one_mul] at hLd; omega
  have hY_win_prop : ∀ j ∈ Finset.range (taubL m), ∀ y ∈ Y_win j,
      ∃ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
      ∃ u ∈ oddDyadicShell (m + 1),
        (2 * s - taubBmax m ≤ (syrHalvingTupleC c s u).sum ∧
          (syrHalvingTupleC c s u).sum ≤ 2 * s + taubBmax m) ∧
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum ∧
        y = Nat.iterate (syrOddStepC c) s u ∧ 1 ≤ y ∧ y < 2 ^ m ∧ y ∈ E := by
    intro j hj y hy; dsimp only [Y_win] at hy; rw [Finset.mem_biUnion] at hy
    rcases hy with ⟨s, hs, himg⟩; rw [Finset.mem_image] at himg; rcases himg with ⟨u, hu, rfl⟩
    have hu_g := hu; dsimp only [F_js, E_good, E_odd] at hu_g
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hu_g
    rcases hu_g with ⟨⟨⟨hu_sh, hu_E⟩, _⟩, hS1, hS2, hC⟩
    obtain ⟨hk_lo, hkm, hyE⟩ := dynTaubC_step_image_in_E hc_odd f hf hm hc_m
      (hs_in_I j hj s hs) hu_sh hu_E hS1 hS2 hC
    have hy_pos : 1 ≤ Nat.iterate (syrOddStepC c) s u := by
      by_contra h0; have hz : Nat.iterate (syrOddStepC c) s u = 0 := by omega
      rw [hz, Nat.log_zero_right] at hk_lo; omega
    exact ⟨s, hs, u, hu_sh, ⟨hS1, hS2⟩, hC, rfl, hy_pos,
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega)).mp hkm, hyE⟩
  have hY_disj : (Finset.range (taubL m) : Set ℕ).PairwiseDisjoint Y_win := by
    intro j₁ hj₁ j₂ hj₂ hne; refine Finset.disjoint_left.mpr fun y hy₁ hy₂ => ?_
    rw [Finset.mem_coe] at hj₁ hj₂
    obtain ⟨s₁, hs₁, u₁, hu₁, hS₁, hC₁, hy1_eq, _⟩ := hY_win_prop j₁ hj₁ y hy₁
    obtain ⟨s₂, hs₂, u₂, hu₂, hS₂, hC₂, hy2_eq, _⟩ := hY_win_prop j₂ hj₂ y hy₂
    rw [Finset.mem_range] at hj₁ hj₂
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := tbTaubC_window_disjoint_y hc_pos hm hc_m hj₁ hj₂ hlt hs₁ hs₂ hu₁ hu₂ hS₁ hS₂ hC₂
      rw [← hy1_eq, ← hy2_eq] at h1; omega
    · have h1 := tbTaubC_window_disjoint_y hc_pos hm hc_m hj₂ hj₁ hlt hs₂ hs₁ hu₂ hu₁ hS₂ hS₁ hC₁
      rw [← hy1_eq, ← hy2_eq] at h1; omega
  have hgood_j : ∀ j ∈ Finset.range (taubL m), (E_good.card : ℝ) ≤
      ((taubW m + 1 : ℕ) : ℝ) * 230 * (2 : ℝ) ^ m * ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) := by
    intro j hj
    let t₀ := m / 8 + j * taubDelta m
    have hcov : E_good ⊆ (Finset.Icc t₀ (t₀ + taubW m)).biUnion (F_js j) := by
      intro u hu; have hu' := hu; dsimp only [E_good, E_odd] at hu'
      rw [Finset.mem_filter, Finset.mem_filter] at hu'
      rcases hu' with ⟨⟨hu_sh, _⟩, hu_not⟩
      rw [mem_taubBadAllC_iff] at hu_not; push Not at hu_not
      rcases hu_not hu_sh j hj with ⟨hsum_all, s, hs, hC_lt⟩
      exact Finset.mem_biUnion.mpr ⟨s, hs,
        Finset.mem_filter.mpr ⟨hu, (hsum_all s hs).1, (hsum_all s hs).2, hC_lt⟩⟩
    have hR_card : (E_good.card : ℝ) ≤ ∑ s ∈ Finset.Icc t₀ (t₀ + taubW m), ((F_js j s).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hterm_s : ∀ s ∈ Finset.Icc t₀ (t₀ + taubW m),
        ((F_js j s).card : ℝ) ≤ 230 * (2 : ℝ) ^ m * ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) := by
      intro s hs
      have hF_sub : F_js j s ⊆ oddDyadicShell (m + 1) := fun u hu => by
        dsimp only [F_js, E_good, E_odd] at hu
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
      have hs_pos : 1 ≤ s := by have := Finset.mem_Icc.mp (hs_in_I j hj s hs); omega
      have hF_good : ∀ u ∈ F_js j s,
          Nat.log 2 c + 6 ≤ Nat.log 2 (Nat.iterate (syrOddStepC c) s u) ∧
          Nat.log 2 (Nat.iterate (syrOddStepC c) s u) < m ∧
          Nat.iterate (syrOddStepC c) s u ∈ E ∧
          syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum := by
        intro u hu; dsimp only [F_js, E_good, E_odd] at hu
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hu
        rcases dynTaubC_step_image_in_E hc_odd f hf hm hc_m (hs_in_I j hj s hs)
          hu.1.1.1 hu.1.1.2 hu.2.1 hu.2.2.1 hu.2.2.2 with ⟨h1, h2, h3⟩
        exact ⟨h1, h2, h3, hu.2.2.2⟩
      have hb := (odd_shell_direct_harmonic_logWeight_bound_odd_c
        hc_odd hc3 E m s (by omega) hs_pos (F_js j s) hF_sub hF_good).1
      exact hb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (fun y hy => Finset.mem_biUnion.mpr ⟨s, hs, hy⟩) fun _ _ _ => by positivity) (by positivity))
    have hIcc_card : (Finset.Icc t₀ (t₀ + taubW m)).card = taubW m + 1 := by rw [Nat.card_Icc]; omega
    calc (E_good.card : ℝ) ≤ ∑ s ∈ Finset.Icc t₀ (t₀ + taubW m), ((F_js j s).card : ℝ) := hR_card
      _ ≤ ∑ _s ∈ Finset.Icc t₀ (t₀ + taubW m), 230 * (2 : ℝ) ^ m * ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) :=
          Finset.sum_le_sum hterm_s
      _ = ((taubW m + 1 : ℕ) : ℝ) * 230 * (2 : ℝ) ^ m * ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) := by
          rw [Finset.sum_const, hIcc_card, nsmul_eq_mul]; ring
  have hY_bi_sub : (Finset.range (taubL m)).biUnion Y_win ⊆
      (Finset.Ico 1 (2 ^ (K + 1) - 1 + 1)).filter (· ∈ E) := by
    intro y hy; rw [Finset.mem_biUnion] at hy; rcases hy with ⟨j, hj, hyj⟩
    obtain ⟨_, _, _, _, _, _, _, hy_pos, hy_lt, hyE⟩ := hY_win_prop j hj y hyj
    have h2K1 : 2 ^ m ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hy_pos, by omega⟩, hyE⟩
  have hsum_L : (taubL m : ℝ) * (E_good.card : ℝ) ≤
      ((taubW m + 1 : ℕ) : ℝ) * 230 * (2 : ℝ) ^ m * logWeight E (2 ^ (K + 1) - 1) := by
    have h1 : (taubL m : ℝ) * (E_good.card : ℝ) ≤
        ((taubW m + 1 : ℕ) : ℝ) * 230 * (2 : ℝ) ^ m *
          ∑ j ∈ Finset.range (taubL m), ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) :=
      calc (taubL m : ℝ) * (E_good.card : ℝ) = ∑ _j ∈ Finset.range (taubL m), (E_good.card : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (taubL m), ((taubW m + 1 : ℕ) : ℝ) * 230 * (2 : ℝ) ^ m *
              ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) := Finset.sum_le_sum hgood_j
        _ = _ := (Finset.mul_sum _ _ _).symm
    have hlogW : ∑ j ∈ Finset.range (taubL m), ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) ≤
        logWeight E (2 ^ (K + 1) - 1) := by
      rw [← Finset.sum_biUnion hY_disj]; unfold logWeight; rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hY_bi_sub fun _ _ _ => by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hlogW (by positivity))
  have hK1 : 1 ≤ K + 1 := Nat.succ_le_succ (Nat.zero_le K)
  have hnorm_pos : 0 < logNorm (2 ^ (K + 1) - 1) := by
    have := (dyadic_shell_logWeight_bounds E 0 (K + 1)).2.1 hK1
    linarith [show (0 : ℝ) < ((K + 1 : ℕ) : ℝ) / 2 by positivity]
  have hW_nn : 0 ≤ logWeight E (2 ^ (K + 1) - 1) := by
    unfold logWeight; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hdiv_log : logWeight E (2 ^ (K + 1) - 1) ≤
      ((K + 1 : ℕ) : ℝ) * logDensityAt E (2 ^ (K + 1) - 1) := by
    unfold logDensityAt; rw [← div_le_iff₀' (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))]
    exact div_le_div_of_nonneg_left hW_nn hnorm_pos
      ((dyadic_shell_logWeight_bounds E 0 (K + 1)).2.2 hK1)
  have hL_pos : (0 : ℝ) < (taubL m : ℝ) := by exact_mod_cast hL1
  have hgood_pre : (E_good.card : ℝ) ≤
      (1 / (taubL m : ℝ)) * (((taubW m + 1 : ℕ) : ℝ) * 115 * (2 * ((K + 1 : ℕ) : ℝ))) *
        (2 : ℝ) ^ m * logDensityAt E (2 ^ (K + 1) - 1) := by
    have h2 : (taubL m : ℝ) * (E_good.card : ℝ) ≤
        ((taubW m + 1 : ℕ) : ℝ) * 230 * (2 : ℝ) ^ m *
          (((K + 1 : ℕ) : ℝ) * logDensityAt E (2 ^ (K + 1) - 1)) :=
      hsum_L.trans (mul_le_mul_of_nonneg_left hdiv_log (by positivity))
    rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hL_pos]
    linarith
  have hlog_nn : 0 ≤ logDensityAt E (2 ^ (K + 1) - 1) := by
    unfold logDensityAt logWeight logNorm
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hgood_final : (E_good.card : ℝ) ≤
      (2 ^ 35 : ℝ) * (2 : ℝ) ^ m * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
        logDensityAt E (2 ^ (K + 1) - 1) :=
    (hgood_pre.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (taub_delta_sqrt_bound K m hK hKm hmK) (by positivity)) hlog_nn)).trans_eq (by ring)
  have hbad_K : 17 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) ≤ 34 * (2 : ℝ) ^ m / ((K + 1 : ℕ) : ℝ) := by
    have hK_le_2m : K + 1 ≤ 2 * 2 ^ taubVm m := by
      have hm_lt : m < 2 ^ taubVm m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
      omega
    have h2m_le : 2 * (2 : ℝ) ^ taubVm m ≤ (2 : ℝ) ^ (3 * taubVm m) := by
      have hle : taubVm m + 1 ≤ 3 * taubVm m := by dsimp [taubVm]; omega
      exact_mod_cast (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hle :
        2 * 2 ^ taubVm m ≤ 2 ^ (3 * taubVm m))
    calc 17 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m)
        ≤ 17 * (2 : ℝ) ^ m / ((K + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (le_trans (by exact_mod_cast hK_le_2m) h2m_le)
      _ ≤ 34 * (2 : ℝ) ^ m / ((K + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity])
            (by positivity)
  have hodd_R : (E_odd.card : ℝ) ≤ (E_good.card : ℝ) + ((taubBadAllC c m).card : ℝ) := by
    exact_mod_cast hsplit
  linarith [hodd_R, hgood_final, hbad, hbad_K]

/-! ## 2. All-`K` Odd-`c` Unbounded Tauberian Bound & Log-to-Natural-Density-`1` Upgrade -/

/-- Unbounded odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) multi-window Cesàro dynamical Tauberian
inequality valid for **every** `Monotone f : ℕ → ℝ` and **every** dyadic scale `1 ≤ K`
(no `α > ergodicGamma` restriction and no hidden `∃ K₀`), paired with the `sparseDyadicUnion`
sharpness witness. -/
theorem collatz_orbit_multiwindow_cesaro_tauberian_bound_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (f : ℕ → ℝ) (hf : Monotone f) :
    let E := OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f
    (∀ K : ℕ, 1 ≤ K →
      dyadicShellDensity E K ≤
        (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
          logDensityAt E (2 ^ (K + 1) - 1) +
        (2 ^ 26 : ℝ) * ((Nat.log 2 c + 7 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ∧
    ((∀ j : ℕ, dyadicShellDensity sparseDyadicUnion (2 ^ j) = 1) ∧
      ¬ HasNaturalDensityZero sparseDyadicUnion ∧
      (∀ j : ℕ, 1 ≤ j →
        logDensityAt sparseDyadicUnion (2 ^ (2 ^ j + 1) - 1) ≤
          4 * ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j)) := by
  intro E
  have hsharp := (collatz_orbit_multiwindow_cesaro_tauberian_bound f hf).2
  refine ⟨fun K _ => ?_, hsharp⟩
  let K_thr : ℕ := max (2 ^ 25) (16 * (Nat.log 2 c + 6))
  have hlog_nn : 0 ≤ logDensityAt E (2 ^ (K + 1) - 1) := by
    unfold logDensityAt logWeight logNorm
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)
  by_cases hK : K_thr ≤ K
  · have hK25 : 2 ^ 25 ≤ K := le_trans (le_max_left _ _) hK
    have hKc : 16 * (Nat.log 2 c + 6) ≤ K := le_trans (le_max_right _ _) hK
    let v := Nat.log 2 K + 1
    have hlog25 : 25 ≤ Nat.log 2 K :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hK25
    have hv_le_K : 8 * v ≤ K := by
      have h1 := taub_pow2_log_ge_625_mul (Nat.log 2 K) (by omega)
      have h2 : 2 ^ Nat.log 2 K ≤ K := Nat.pow_log_le_self 2 (by omega)
      dsimp [v]; omega
    have hE_pos : ∀ n ∈ E, 1 ≤ n := fun _ hn => hn.1
    let fiber : ℕ → Finset ℕ := fun a => (dyadicShell E K).filter (fun n => v2 n = a)
    have hfiber_good : ∀ a < 4 * v, ((fiber a).card : ℝ) ≤
        ((2 ^ 35 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) +
          34 / ((K + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (K - a) := by
      intro a ha
      have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ (oddDyadicShell (K - a + 1)).filter (· ∈ E) := by
        intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
        rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_pos, hn_gt⟩, hvn⟩
        have hn_eq : 2 ^ a * (n / 2 ^ a) = n :=
          Nat.mul_div_cancel' (by rw [← hvn]; exact two_pow_v2_dvd hn_pos)
        have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
        have hu_lo : 2 ^ (K - a) ≤ n / 2 ^ a :=
          Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity)
        have hu_hi : n / 2 ^ a < 2 ^ (K - a + 1) :=
          Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)
        have hu_pos : 1 ≤ n / 2 ^ a := le_trans (Nat.one_le_pow _ _ (by decide)) hu_lo
        have hmin_le : collatzOrbitMinC c n ≤ collatzOrbitMinC c (n / 2 ^ a) := by
          have h := collatzOrbitMinC_pow2_mul_le c a (n / 2 ^ a); rwa [hn_eq] at h
        have hmin_R : (collatzOrbitMinC c n : ℝ) ≤ (collatzOrbitMinC c (n / 2 ^ a) : ℝ) := by
          exact_mod_cast hmin_le
        have hu_E : n / 2 ^ a ∈ E :=
          ⟨hu_pos, by linarith [hf (Nat.div_le_self n (2 ^ a)), hn_gt]⟩
        rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
        exact ⟨⟨⟨hu_lo, hu_hi⟩, by rw [← hvn]; exact div_two_pow_v2_odd hn_pos⟩, hu_E⟩
      have hcard_le : ((fiber a).card : ℝ) ≤
          (((oddDyadicShell (K - a + 1)).filter (· ∈ E)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps
          (erg_v2_fiber_inj E K a hE_pos))
      exact hcard_le.trans ((dynTaubC_odd_shell_density_bound hc_odd hc3 f hf K (K - a) hK25
        (by omega) (Nat.sub_le K a) (by omega)).trans_eq (by ring))
    have hfiber_tail : ∀ a ∈ Finset.Ico (4 * v) (K + 1), ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
      intro a ha; rw [Finset.mem_Ico] at ha
      have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) := by
        intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
        rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_pos, _⟩, hvn⟩
        have hn_eq : 2 ^ a * (n / 2 ^ a) = n :=
          Nat.mul_div_cancel' (by rw [← hvn]; exact two_pow_v2_dvd hn_pos)
        have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
        exact Finset.mem_Ico.mpr
          ⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
            Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩
      have hc := Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (erg_v2_fiber_inj E K a hE_pos)
      rw [Nat.card_Ico, pow_succ', two_mul, Nat.add_sub_cancel] at hc
      exact_mod_cast hc
    let A_coef := (2 ^ 35 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) +
        34 / ((K + 1 : ℕ) : ℝ)
    have hA_nn : 0 ≤ A_coef := by dsimp [A_coef]; positivity
    have hsplit_r : Finset.range (K + 1) = Finset.range (4 * v) ∪ Finset.Ico (4 * v) (K + 1) := by
      ext a; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj_r : Disjoint (Finset.range (4 * v)) (Finset.Ico (4 * v) (K + 1)) :=
      Finset.disjoint_left.mpr fun a h1 h2 => by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hR : ((dyadicShell E K).card : ℝ) ≤
        (∑ a ∈ Finset.range (4 * v), ((fiber a).card : ℝ)) +
          ∑ a ∈ Finset.Ico (4 * v) (K + 1), ((fiber a).card : ℝ) := by
      exact_mod_cast (by
        rw [erg_dyadicShell_v2_partition E K, hsplit_r]
        exact Finset.card_biUnion_le.trans (Finset.sum_union hdisj_r).le :
        (dyadicShell E K).card ≤ _)
    have h1 : ∑ a ∈ Finset.range (4 * v), ((fiber a).card : ℝ) ≤ 2 * A_coef * (2 : ℝ) ^ K :=
      calc ∑ a ∈ Finset.range (4 * v), ((fiber a).card : ℝ)
          ≤ ∑ a ∈ Finset.range (4 * v), A_coef * (2 : ℝ) ^ (K - a) :=
            Finset.sum_le_sum fun a ha => hfiber_good a (Finset.mem_range.mp ha)
        _ = A_coef * ∑ a ∈ Finset.range (4 * v), (2 : ℝ) ^ (K - a) := (Finset.mul_sum _ _ _).symm
        _ ≤ A_coef * (2 * (2 : ℝ) ^ K) :=
            mul_le_mul_of_nonneg_left (erg_sum_two_pow_sub K (4 * v) (by omega)) hA_nn
        _ = 2 * A_coef * (2 : ℝ) ^ K := by ring
    have h2 : ∑ a ∈ Finset.Ico (4 * v) (K + 1), ((fiber a).card : ℝ) ≤
        2 * (2 : ℝ) ^ K / (2 : ℝ) ^ (4 * v) := by
      have hsub : ∑ a ∈ Finset.Ico (4 * v) (K + 1), (2 : ℝ) ^ (K - a) =
          ∑ b ∈ Finset.range (K - 4 * v + 1), (2 : ℝ) ^ (K - 4 * v - b) :=
        Finset.sum_nbij' (fun a => a - 4 * v) (fun b => 4 * v + b)
          (fun a ha => by rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega)
          (fun b hb => by rw [Finset.mem_range] at hb; rw [Finset.mem_Ico]; omega)
          (fun a ha => by rw [Finset.mem_Ico] at ha; omega)
          (fun b _ => by omega)
          (fun a ha => by rw [Finset.mem_Ico] at ha; congr 1; omega)
      have hgeom : ∑ a ∈ Finset.Ico (4 * v) (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - 4 * v) := by
        rw [hsub]; exact erg_sum_two_pow_sub (K - 4 * v) (K - 4 * v + 1) le_rfl
      have hpow : (2 : ℝ) ^ K = (2 : ℝ) ^ (K - 4 * v) * (2 : ℝ) ^ (4 * v) := by
        conv_lhs => rw [show K = (K - 4 * v) + 4 * v by omega, pow_add]
      have hne : (2 : ℝ) ^ (4 * v) ≠ 0 := by positivity
      exact (Finset.sum_le_sum hfiber_tail).trans (hgeom.trans_eq (by rw [hpow]; field_simp [hne]))
    have h4v_ge_K : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (4 * v) := by
      have hlt_v : K + 1 ≤ 2 ^ v := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
      exact_mod_cast hlt_v.trans (Nat.pow_le_pow_right (by decide) (by dsimp [v]; omega))
    unfold dyadicShellDensity; rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ K)]
    have hA_expand : 2 * A_coef + 2 / (2 : ℝ) ^ (4 * v) ≤
        (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) +
        (2 ^ 26 : ℝ) * ((Nat.log 2 c + 7 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) := by
      have h2v : 2 / (2 : ℝ) ^ (4 * v) ≤ 2 / ((K + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h4v_ge_K
      have hK_const : (70 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤
          (2 ^ 26 : ℝ) * ((Nat.log 2 c + 7 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right
          (by have hc7 : (1 : ℝ) ≤ ((Nat.log 2 c + 7 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 c + 7)
              nlinarith)
          (by positivity)
      have h36 : 2 * ((2 ^ 35 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1)) ≤
          (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) := by
        nlinarith [show (0 : ℝ) ≤ Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) by positivity]
      have hadd68 : 2 * ((34 : ℝ) / ((K + 1 : ℕ) : ℝ)) + 2 / ((K + 1 : ℕ) : ℝ) =
          (70 : ℝ) / ((K + 1 : ℕ) : ℝ) := by ring
      dsimp [A_coef] at *; linarith
    have htot : ((dyadicShell E K).card : ℝ) ≤
        2 * A_coef * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ (4 * v) := by
      linarith [hR, h1, h2]
    calc ((dyadicShell E K).card : ℝ)
        ≤ (2 * A_coef + 2 / (2 : ℝ) ^ (4 * v)) * (2 : ℝ) ^ K := htot.trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right hA_expand (by positivity)
  · have hK_lt : K < K_thr := Nat.not_le.mp hK
    have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ (2 ^ 26 : ℝ) * ((Nat.log 2 c + 7 : ℕ) : ℝ) := by
      have hnat : K + 1 ≤ 2 ^ 26 * (Nat.log 2 c + 7) := by
        have h1 : K_thr ≤ 2 ^ 26 * (Nat.log 2 c + 7) := by
          dsimp [K_thr]; omega
        omega
      exact_mod_cast hnat
    have hden_le1 : dyadicShellDensity E K ≤ 1 := by
      unfold dyadicShellDensity; rw [div_le_one (by positivity)]
      have hc := Finset.card_filter_le (Finset.Ico (2 ^ K) (2 ^ (K + 1))) (· ∈ E)
      have heq : (Finset.Ico (2 ^ K) (2 ^ (K + 1))).card = 2 ^ K := by
        simp [Nat.pow_succ, Nat.mul_two]
      exact_mod_cast (hc.trans_eq heq)
    have htail_ge1 : (1 : ℝ) ≤ (2 ^ 26 : ℝ) * ((Nat.log 2 c + 7 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) := by
      rw [one_le_div (by positivity)]; exact hK1_le
    linarith [hden_le1, htail_ge1,
      show (0 : ℝ) ≤ (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) *
        ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) by positivity]

/-- Unbounded odd-`c` (`3 ∤ c`) upgrade criterion: for every `Monotone f : ℕ → ℝ`,
`√K * (Nat.log 2 K + 1)^2 * logDensityAt E_{c,f} (2^(K + 1) - 1) → 0` implies
`HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne` for
`collatzOrbitMinC c n ≤ f n` (strictly stronger than time-bounded `PT #277`). -/
theorem quant_log_density_sqrt_log_upgrades_to_nat_density_one_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0) (f : ℕ → ℝ) (hf : Monotone f)
    (hquant : Filter.Tendsto (fun K : ℕ =>
      Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
        logDensityAt (OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f)
          (2 ^ (K + 1) - 1)) Filter.atTop (nhds 0)) :
    let E := OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f
    HasDyadicShellDecay E ∧
    HasNaturalDensityZero E ∧
    HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))) := by
  intro E
  have hK_top : Filter.Tendsto (fun K : ℕ => ((K + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b; obtain ⟨n, hn⟩ := exists_nat_ge b
    exact ⟨n, fun K hK => le_trans hn (by exact_mod_cast (by omega : n ≤ K + 1))⟩
  have hrhs : Filter.Tendsto (fun K : ℕ =>
      (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
        logDensityAt E (2 ^ (K + 1) - 1) +
        (2 ^ 26 : ℝ) * ((Nat.log 2 c + 7 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    simpa [mul_assoc] using (hquant.const_mul (2 ^ 38 : ℝ)).add (tendsto_const_nhds.div_atTop hK_top)
  have hdecay : HasDyadicShellDecay E := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hrhs
    (Filter.Eventually.of_forall fun _ => by unfold dyadicShellDensity; positivity)
    (Filter.eventually_atTop.mpr ⟨1, fun K hK =>
      (collatz_orbit_multiwindow_cesaro_tauberian_bound_odd_c hc_odd hc3 f hf).1 K hK⟩)
  have hnat0 : HasNaturalDensityZero E := dyadic_shell_decay_implies_natural_density_zero E hdecay
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))) := by
    have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))} = E := by
      ext n; simp [E, OddCFixedFloorCheckpointCore.collatzExceptionalSetC]
    unfold HasNatDensityOne; rwa [hP_eq]
  exact ⟨hdecay, hnat0, hnat1⟩

/-! ## 3. `3x + 5` Trap Cycles, `5x + 1` Contrast, Sharpness, & Principal `#280` -/

/-- Certified `3x + 5` unbounded orbit-minimum trap-cycle membership (`{1, 19, 23}`),
`c = 3` trapping, `5x + 1` expanding slope contrast, and even `c = 2` halving failure. -/
theorem dyn_tauberian_five_trap_and_sharpness_witness :
    (1 ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC 5 (fun n => (n : ℝ) - 1) ∧
      19 ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC 5 (fun n => (n : ℝ) - 1) ∧
      23 ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC 5 (fun n => (n : ℝ) - 1) ∧
      3 ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC 3 (fun _ => 2)) ∧
    (0 < PostTaoBridge.ErgodicStoppingWindowCore.ergodicGamma ∧
      2 - Real.log 5 / Real.log 2 < 0) ∧
    (collatzShortcutC 2 1 = 2 ∧ syrOddStepC 2 1 = 5 ∧
      PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 1 + 2) = 0) := by
  have htb := time_bounded_tauberian_five_trap_and_sharpness_witness
  have hmin5 : ∀ x ∈ ({1, 19, 23} : Finset ℕ), ∀ t : ℕ,
      x ≤ Nat.iterate (collatzShortcutC 5) t x := by
    intro x hx t
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hmod_cyc : ∀ n S : ℕ, 1 ≤ S → Nat.iterate (collatzShortcutC 5) S n = n →
        ∀ k : ℕ, Nat.iterate (collatzShortcutC 5) k n = Nat.iterate (collatzShortcutC 5) (k % S) n := by
      intro n S _ hper k
      have hmul : ∀ q r : ℕ, Nat.iterate (collatzShortcutC 5) (r + q * S) n =
          Nat.iterate (collatzShortcutC 5) r n := fun q r => by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, ← add_assoc, Function.iterate_add_apply, hper, ih]
      conv_lhs => rw [← (show k % S + (k / S) * S = k by rw [mul_comm]; exact Nat.mod_add_div k S)]
      exact hmul (k / S) (k % S)
    rcases hx with rfl | rfl | rfl
    · rw [hmod_cyc 1 3 (by decide) (by decide) t]
      have : t % 3 < 3 := Nat.mod_lt t (by decide)
      interval_cases (t % 3) <;> decide
    · rw [hmod_cyc 19 5 (by decide) (by decide) t]
      have : t % 5 < 5 := Nat.mod_lt t (by decide)
      interval_cases (t % 5) <;> decide
    · rw [hmod_cyc 23 5 (by decide) (by decide) t]
      have : t % 5 < 5 := Nat.mod_lt t (by decide)
      interval_cases (t % 5) <;> decide
  have hm_ge : ∀ c x : ℕ, (∀ t : ℕ, x ≤ Nat.iterate (collatzShortcutC c) t x) →
      x ≤ collatzOrbitMinC c x := fun c x h =>
    le_csInf ⟨x, 0, rfl⟩ (by rintro _ ⟨t, rfl⟩; exact h t)
  have hmin3 : ∀ t : ℕ, 3 ≤ Nat.iterate (collatzShortcutC 3) t 3 := fun t => by
    have hcyc : ∀ k : ℕ, Nat.iterate (collatzShortcutC 3) k 3 = if k % 2 = 0 then 3 else 6 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]
        by_cases h : k % 2 = 0
        · simp only [h, (show (k + 1) % 2 ≠ 0 by omega), ↓reduceIte]; decide
        · simp only [h, (show (k + 1) % 2 = 0 by omega), ↓reduceIte]; decide
    rw [hcyc t]; split_ifs <;> decide
  have h1 : (1 : ℝ) - 1 < (collatzOrbitMinC 5 1 : ℝ) := by
    have : (1 : ℝ) ≤ (collatzOrbitMinC 5 1 : ℝ) := by
      exact_mod_cast hm_ge 5 1 (hmin5 1 (by decide))
    linarith
  have h19 : (19 : ℝ) - 1 < (collatzOrbitMinC 5 19 : ℝ) := by
    have : (19 : ℝ) ≤ (collatzOrbitMinC 5 19 : ℝ) := by
      exact_mod_cast hm_ge 5 19 (hmin5 19 (by decide))
    linarith
  have h23 : (23 : ℝ) - 1 < (collatzOrbitMinC 5 23 : ℝ) := by
    have : (23 : ℝ) ≤ (collatzOrbitMinC 5 23 : ℝ) := by
      exact_mod_cast hm_ge 5 23 (hmin5 23 (by decide))
    linarith
  have h3 : (2 : ℝ) < (collatzOrbitMinC 3 3 : ℝ) := by
    have : (3 : ℝ) ≤ (collatzOrbitMinC 3 3 : ℝ) := by exact_mod_cast hm_ge 3 3 hmin3
    linarith
  exact ⟨⟨⟨by decide, h1⟩, ⟨by decide, h19⟩, ⟨by decide, h23⟩, ⟨by decide, h3⟩⟩,
    htb.2.1, htb.2.2.2⟩

/-- **PT `#280` (`odd_c_dynamical_tauberian_weight_absorption_core`):**
Universal odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) lift of `DynamicalTauberianWeightAbsorption`
(`Campaign 12 Track 12B Part 1B`), bundling the all-`K ≥ 1` unbounded global-minimum
multi-window Cesàro dynamical Tauberian inequality (explicit `(Nat.log 2 c + 7) / (K + 1)`
remainder, no `α > ergodicGamma` restriction), the `o(1 / (√K * (Nat.log 2 K + 1)^2))`
log-density upgrade to `HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne`
for every `Monotone f : ℕ → ℝ`, the Level-1/Level-2 Markov weight-absorption hierarchy,
`sparseDyadicUnion` / `3x + 5` / `5x + 1` / `c = 3` / even-`c` sharpness witnesses, and
`collatz_conjecture_closed = false`. -/
theorem odd_c_dynamical_tauberian_weight_absorption_core :
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      ∀ (f : ℕ → ℝ), Monotone f →
        let E := OddCFixedFloorCheckpointCore.collatzExceptionalSetC c f
        (∀ K : ℕ, 1 ≤ K →
          dyadicShellDensity E K ≤
            (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
              logDensityAt E (2 ^ (K + 1) - 1) +
            (2 ^ 26 : ℝ) * ((Nat.log 2 c + 7 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ∧
        (Filter.Tendsto (fun K : ℕ =>
          Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
            logDensityAt E (2 ^ (K + 1) - 1)) Filter.atTop (nhds 0) →
          HasDyadicShellDecay E ∧
          HasNaturalDensityZero E ∧
          HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ f n < (collatzOrbitMinC c n : ℝ))))) ∧
    ((∀ j : ℕ, dyadicShellDensity sparseDyadicUnion (2 ^ j) = 1) ∧
      ¬ HasNaturalDensityZero sparseDyadicUnion ∧
      (∀ j : ℕ, 1 ≤ j →
        logDensityAt sparseDyadicUnion (2 ^ (2 ^ j + 1) - 1) ≤
          4 * ((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ j)) ∧
    ((∀ (support : ℕ → Finset ℕ) (p : ℕ → ℕ → ℝ) (δ : ℕ → ℕ → ℝ)
        (C₀ B δ_top : ℝ), 1 ≤ C₀ → 0 < B → 0 ≤ δ_top → (∀ m, δ m 0 ≤ δ_top) →
        (∀ m k, k ∈ support m → (9 / 20 : ℝ) * (m : ℝ) ≤ (k : ℝ)) →
        (∀ m, (∀ k ∈ support m, 0 ≤ p m k) ∧ ∑ k ∈ support m, p m k = 1) →
        (∀ m r, δ m (r + 1) ≤ C₀ * (∑ k ∈ support m, p m k * δ k r) + (2 : ℝ) ^ (-(m : ℝ) / B)) →
        ∀ (r m : ℕ), δ m r ≤ C₀ ^ r * δ_top +
          (∑ j ∈ Finset.range r, C₀ ^ j) * (2 : ℝ) ^ (-((9 / 20 : ℝ) ^ r * (m : ℝ) / B))) ∧
      (∀ (ε η δ_seq : ℕ → ℝ) (M_prod δ₀ : ℝ),
        (∀ r, 0 ≤ ε r) → (∀ r, 0 ≤ η r) →
        (∀ R, ∏ r ∈ Finset.range R, (1 + ε r) ≤ M_prod) →
        1 ≤ M_prod → δ_seq 0 ≤ δ₀ → 0 ≤ δ₀ →
        (∀ r, δ_seq (r + 1) ≤ (1 + ε r) * δ_seq r + η r) →
        ∀ R : ℕ, δ_seq R ≤ M_prod * δ₀ + M_prod * ∑ r ∈ Finset.range R, η r)) ∧
    (1 ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC 5 (fun n => (n : ℝ) - 1) ∧
      19 ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC 5 (fun n => (n : ℝ) - 1) ∧
      23 ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC 5 (fun n => (n : ℝ) - 1) ∧
      3 ∈ OddCFixedFloorCheckpointCore.collatzExceptionalSetC 3 (fun _ => 2) ∧
      2 - Real.log 5 / Real.log 2 < 0 ∧
      collatzShortcutC 2 1 = 2 ∧ syrOddStepC 2 1 = 5 ∧
      PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 1 + 2) = 0) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hw := dyn_tauberian_five_trap_and_sharpness_witness
  have hsh := (collatz_orbit_multiwindow_cesaro_tauberian_bound (fun _ => 0) monotone_const).2
  exact ⟨fun _ hc_odd hc3 f hf =>
      ⟨(collatz_orbit_multiwindow_cesaro_tauberian_bound_odd_c hc_odd hc3 f hf).1,
       fun hq => quant_log_density_sqrt_log_upgrades_to_nat_density_one_odd_c hc_odd hc3 f hf hq⟩,
    hsh, markov_probability_weight_absorption_hierarchy,
    ⟨hw.1.1, hw.1.2.1, hw.1.2.2.1, hw.1.2.2.2, hw.2.1.2, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2⟩,
    ⟨false, rfl⟩⟩

end PostTaoBridge.OddCDynamicalTauberianWeightAbsorptionCore

/- APAF Bioinformatics | OddCDynamicalTauberianWeightAbsorptionCore.lean | Approved | 2026-12-26 -/
