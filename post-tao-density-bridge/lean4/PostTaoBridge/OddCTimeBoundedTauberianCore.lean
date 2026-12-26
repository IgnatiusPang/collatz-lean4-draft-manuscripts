/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.OddCTimeBoundedTauberianBase

/-!
# Odd-`c` Time-Bounded Dynamical Tauberian & Direct `1/y` Harmonic Bound (`PT #277`)

Universal odd-`c` (`c : ℕ`, `c % 2 = 1`, `c % 3 ≠ 0`) lift of
`TimeBoundedTauberianAndLogWeight` (`Campaign 13 Track 13B Part 2`), building directly on
`OddCTimeBoundedTauberianBase`:

1. **`quant_time_bounded_log_density_upgrades_to_nat_density_one_odd_c`:**
   For every odd `c` (`3 ∤ c`), every `Monotone f : ℕ → ℝ`, and every `α > ergodicGamma`
   (`τ(n) = ⌊α * log₂ n⌋₊`), establishes the multi-window time-bounded dynamical Tauberian
   inequality (`2^38 * √K * (Nat.log 2 K + 1)^2 * logDensityAt E (2^(K+1) - 1) + 2^26 / (K+1)`)
   for all `K ≥ K₀(c, α)` and upgrades `o(1 / (√K * (Nat.log 2 K + 1)^2))` logarithmic-density
   decay directly to `HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne` at the
   exact same threshold `f(n)`.
2. **`time_bounded_tauberian_five_trap_and_sharpness_witness`:**
   Certifies `3x + 5` non-dropping trap-cycle membership (`{1, 19, 23}` for all `τ`), `5x + 1`
   expanding slope contrast (`2 - log 5 / log 2 < 0` vs `0 < ergodicGamma`), `c = 3` trapping
   (`3 → 6 → 3`), and even `c = 2` halving failure (`collatzShortcutC 2 1 = 2`,
   `syrOddStepC 2 1 = 5`, `v2 (3 * 1 + 2) = 0`).
3. **Principal Declaration `#277`:** `odd_c_time_bounded_tauberian_core`
   (`collatz_conjecture_closed = false`).
-/

namespace PostTaoBridge.OddCTimeBoundedTauberianCore

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.DynamicalTauberianWeightAbsorption
open PostTaoBridge.ErgodicStoppingWindowCore
open PostTaoBridge.ExactErgodicStoppingTimeLaw
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCFixedFloorCheckpointCore
open PostTaoBridge.OddCTimeBoundedTauberianBase

/-! ## 1. Odd-`c` Multi-Window Odd-Shell Density Bound -/

private lemma tbTaubC_odd_shell_density_bound {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (f : ℕ → ℝ) (α : ℝ) (K m : ℕ) (hK : 2 ^ 25 ≤ K) (hKm : K / 2 ≤ m) (hmK : m ≤ K)
    (hc_m : 8 * (Nat.log 2 c + 6) ≤ m)
    (hstep : ∀ s ∈ Finset.Icc (m / 8) (m / 8 + m / 4), ∀ u ∈ oddDyadicShell (m + 1),
      u ∈ collatzTimeBoundedExceptionalSetC c f (fun n => Nat.floor (α * (Nat.log 2 n : ℝ))) →
      2 * s - taubBmax m ≤ (syrHalvingTupleC c s u).sum →
      (syrHalvingTupleC c s u).sum ≤ 2 * s + taubBmax m →
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum →
      Nat.log 2 c + 6 ≤ Nat.log 2 (Nat.iterate (syrOddStepC c) s u) ∧
      Nat.log 2 (Nat.iterate (syrOddStepC c) s u) < m ∧
      Nat.iterate (syrOddStepC c) s u ∈
        collatzTimeBoundedExceptionalSetC c f (fun n => Nat.floor (α * (Nat.log 2 n : ℝ)))) :
    let E := collatzTimeBoundedExceptionalSetC c f (fun n => Nat.floor (α * (Nat.log 2 n : ℝ)))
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
    obtain ⟨hk_lo, hkm, hyE⟩ := hstep s (hs_in_I j hj s hs) u hu_sh hu_E hS1 hS2 hC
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
      exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hu, (hsum_all s hs).1, (hsum_all s hs).2, hC_lt⟩⟩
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
        rcases hstep s (hs_in_I j hj s hs) u hu.1.1.1 hu.1.1.2 hu.2.1 hu.2.2.1 hu.2.2.2 with ⟨h1, h2, h3⟩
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

/-! ## 2. Odd-`c` Time-Bounded Multi-Window Tauberian Upgrade -/

/-- Universal odd-`c` (`3 ∤ c`) time-bounded multi-window dynamical Tauberian inequality and
`o(1 / (√K * (Nat.log 2 K + 1)^2))` log-density upgrade directly to `HasDyadicShellDecay`,
`HasNaturalDensityZero`, and `HasNatDensityOne` at the exact same monotone threshold `f(n)`. -/
theorem quant_time_bounded_log_density_upgrades_to_nat_density_one_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (f : ℕ → ℝ) (hf : Monotone f) (α : ℝ) (hα : ergodicGamma < α) :
    let τ : ℕ → ℕ := fun n => Nat.floor (α * (Nat.log 2 n : ℝ))
    let E := collatzTimeBoundedExceptionalSetC c f τ
    (∃ K₀ : ℕ, 2 ^ 25 ≤ K₀ ∧ ∀ K ≥ K₀,
      dyadicShellDensity E K ≤
        (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
          logDensityAt E (2 ^ (K + 1) - 1) +
        (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ)) ∧
    (Filter.Tendsto (fun K : ℕ =>
      Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
        logDensityAt E (2 ^ (K + 1) - 1)) Filter.atTop (nhds 0) →
      HasDyadicShellDecay E ∧
      HasNaturalDensityZero E ∧
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t ≤ τ n,
        f n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)))) := by
  intro τ E
  obtain ⟨m₀, _, hm0_c, hm0_step⟩ := tbTaubC_step_budget_and_image_in_E hc_odd f hf α hα
  have htaub : ∃ K₀ : ℕ, 2 ^ 25 ≤ K₀ ∧ ∀ K ≥ K₀,
      dyadicShellDensity E K ≤
        (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
          logDensityAt E (2 ^ (K + 1) - 1) +
        (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
    refine ⟨max (2 ^ 25) (2 * m₀), le_max_left _ _, fun K hK => ?_⟩
    have hK25 : 2 ^ 25 ≤ K := le_trans (le_max_left _ _) hK
    have hK_2m0 : 2 * m₀ ≤ K := le_trans (le_max_right _ _) hK
    let v := Nat.log 2 K + 1
    have hlog25 : 25 ≤ Nat.log 2 K :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr hK25
    have hv_le_K : 8 * v ≤ K := by
      have h1 := taub_pow2_log_ge_625_mul (Nat.log 2 K) (by omega)
      have h2 : 2 ^ Nat.log 2 K ≤ K := Nat.pow_log_le_self 2 (by omega)
      dsimp [v]; omega
    have hα_ge1 : 1 ≤ α := by linarith [erg_gamma_bounds.1]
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
        have hlog_n : Nat.log 2 n = K := Nat.log_eq_of_pow_le_of_lt_pow hn_lo hn_hi
        have hlog_u : Nat.log 2 (n / 2 ^ a) = K - a := Nat.log_eq_of_pow_le_of_lt_pow hu_lo hu_hi
        have hu_pos : 1 ≤ n / 2 ^ a := le_trans (Nat.one_le_pow _ _ (by decide)) hu_lo
        have hu_E : n / 2 ^ a ∈ E := by
          refine ⟨hu_pos, fun t_u ht_u => ?_⟩
          have ht_n : t_u + a ≤ τ n := by
            dsimp only [τ]; rw [hlog_n]; refine Nat.le_floor ?_
            have ht_R : (t_u : ℝ) ≤ α * ((K - a : ℕ) : ℝ) := by
              dsimp only [τ] at ht_u; rw [hlog_u] at ht_u
              exact (Nat.cast_le.mpr ht_u).trans (Nat.floor_le (by positivity))
            have ha_R : (a : ℝ) ≤ α * (a : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
            have hKa_R : ((K - a : ℕ) : ℝ) + (a : ℝ) = (K : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel (by omega : a ≤ K)
            rw [Nat.cast_add]
            calc (t_u : ℝ) + (a : ℝ) ≤ α * ((K - a : ℕ) : ℝ) + α * (a : ℝ) := add_le_add ht_R ha_R
              _ = α * (K : ℝ) := by rw [← mul_add, hKa_R]
          have hstep := hn_gt (t_u + a) ht_n
          have hiter : Nat.iterate (collatzShortcutC c) (t_u + a) n =
              Nat.iterate (collatzShortcutC c) t_u (n / 2 ^ a) := by
            rw [Function.iterate_add_apply]
            nth_rw 1 [← hn_eq]; rw [iterate_collatzShortcutC_pow2_mul]
          rw [hiter] at hstep; linarith [hf (Nat.div_le_self n (2 ^ a))]
        rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
        exact ⟨⟨⟨hu_lo, hu_hi⟩, by rw [← hvn]; exact div_two_pow_v2_odd hn_pos⟩, hu_E⟩
      have hcard_le : ((fiber a).card : ℝ) ≤
          (((oddDyadicShell (K - a + 1)).filter (· ∈ E)).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps
          (erg_v2_fiber_inj E K a hE_pos))
      exact hcard_le.trans ((tbTaubC_odd_shell_density_bound hc_odd hc3 f α K (K - a) hK25
        (by omega) (Nat.sub_le K a) (by omega) (hm0_step (K - a) (by omega))).trans_eq (by ring))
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
    have hlog_nn : 0 ≤ logDensityAt E (2 ^ (K + 1) - 1) := by
      unfold logDensityAt logWeight logNorm
      exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        (Finset.sum_nonneg fun _ _ => by positivity)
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
        (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
      have h2v : 2 / (2 : ℝ) ^ (4 * v) ≤ 2 / ((K + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) h4v_ge_K
      have hK_const : (70 : ℝ) / ((K + 1 : ℕ) : ℝ) ≤ (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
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
  refine ⟨htaub, fun hquant => ?_⟩
  rcases htaub with ⟨K₀, _, hK_bd⟩
  have hK_top : Filter.Tendsto (fun K : ℕ => ((K + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b; obtain ⟨n, hn⟩ := exists_nat_ge b
    exact ⟨n, fun K hK => le_trans hn (by exact_mod_cast (by omega : n ≤ K + 1))⟩
  have hrhs : Filter.Tendsto (fun K : ℕ =>
      (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
        logDensityAt E (2 ^ (K + 1) - 1) +
        (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    simpa [mul_assoc] using (hquant.const_mul (2 ^ 38 : ℝ)).add (tendsto_const_nhds.div_atTop hK_top)
  have hdecay : HasDyadicShellDecay E := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hrhs
    (Filter.Eventually.of_forall fun K => by unfold dyadicShellDensity; positivity)
    (Filter.eventually_atTop.mpr ⟨K₀, hK_bd⟩)
  have hnat0 : HasNaturalDensityZero E := dyadic_shell_decay_implies_natural_density_zero E hdecay
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t ≤ τ n,
      f n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ))) := by
    have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ ∀ t ≤ τ n,
        f n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ))} = E := by
      ext n; simp [E, collatzTimeBoundedExceptionalSetC]
    unfold HasNatDensityOne; rwa [hP_eq]
  exact ⟨hdecay, hnat0, hnat1⟩

/-! ## 3. `3x + 5` Trap Cycles, `5x + 1` Contrast, Sharpness, & Principal `#277` -/

/-- Certified `3x + 5` non-dropping trap-cycle membership (`{1, 19, 23}` for every `τ`),
`5x + 1` slope-reversal contrast (`2 - log 5 / log 2 < 0 < ergodicGamma`), `c = 3` trapping,
and even `c = 2` halving failure (`collatzShortcutC 2 1 = 2`, `syrOddStepC 2 1 = 5`). -/
theorem time_bounded_tauberian_five_trap_and_sharpness_witness :
    (∀ τ : ℕ → ℕ,
      1 ∈ collatzTimeBoundedExceptionalSetC 5 (fun n => (n : ℝ) - 1) τ ∧
      19 ∈ collatzTimeBoundedExceptionalSetC 5 (fun n => (n : ℝ) - 1) τ ∧
      23 ∈ collatzTimeBoundedExceptionalSetC 5 (fun n => (n : ℝ) - 1) τ ∧
      3 ∈ collatzTimeBoundedExceptionalSetC 3 (fun _ => 2) τ) ∧
    (0 < ergodicGamma ∧ 2 - Real.log 5 / Real.log 2 < 0) ∧
    (syrOddStepC 5 1 = 1 ∧ syrOddStepC 5 19 = 31 ∧ syrOddStepC 5 31 = 49 ∧
      syrOddStepC 5 49 = 19 ∧ syrOddStepC 5 23 = 37 ∧ syrOddStepC 5 37 = 29 ∧
      syrOddStepC 5 29 = 23) ∧
    (collatzShortcutC 2 1 = 2 ∧ syrOddStepC 2 1 = 5 ∧
      PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 1 + 2) = 0) := by
  have hmin5 : ∀ x ∈ ({1, 19, 23} : Finset ℕ), ∀ t : ℕ,
      x ≤ Nat.iterate (collatzShortcutC 5) t x := by
    intro x hx t
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    have hmod_cyc : ∀ n S : ℕ, 1 ≤ S → Nat.iterate (collatzShortcutC 5) S n = n →
        ∀ k : ℕ, Nat.iterate (collatzShortcutC 5) k n = Nat.iterate (collatzShortcutC 5) (k % S) n := by
      intro n S _ hper k
      have hmul : ∀ q r : ℕ, Nat.iterate (collatzShortcutC 5) (r + q * S) n =
          Nat.iterate (collatzShortcutC 5) r n := by
        intro q r; induction q with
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
  have h5_slope : 2 - Real.log 5 / Real.log 2 < 0 := by
    have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h4lt5 : 2 * Real.log 2 < Real.log 5 := by
      have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 2) (by norm_num : (2 : ℝ) ^ 2 < 5)
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    have : (2 : ℝ) < Real.log 5 / Real.log 2 := (lt_div_iff₀ hl2).mpr h4lt5
    linarith
  have hv2_5 : PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 1 + 2) = 0 := by
    rw [show 3 * 1 + 2 = 2 ^ 0 * 5 by decide]
    exact PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd 0 5 (by decide)
  have hsyr5 : ∀ x y k : ℕ, 1 ≤ x → 3 * x + 5 = 2 ^ k * y → y % 2 = 1 → syrOddStepC 5 x = y := by
    intro x y k hx heq hodd
    unfold syrOddStepC
    simp only [show x ≠ 0 by omega, ↓reduceIte, heq,
      PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2_pow_two_mul_odd k y hodd]
    exact Nat.mul_div_cancel_left y (pow_pos (by decide : 0 < 2) k)
  refine ⟨fun τ =>
      ⟨⟨by decide, fun t _ => by
          have h1 : (1 : ℝ) ≤ ((Nat.iterate (collatzShortcutC 5) t 1 : ℕ) : ℝ) := by
            exact_mod_cast hmin5 1 (by decide) t
          dsimp only; linarith [show ((1 : ℕ) : ℝ) - 1 = 0 by norm_num]⟩,
       ⟨by decide, fun t _ => by
          have h1 : (19 : ℝ) ≤ ((Nat.iterate (collatzShortcutC 5) t 19 : ℕ) : ℝ) := by
            exact_mod_cast hmin5 19 (by decide) t
          dsimp only; linarith [show ((19 : ℕ) : ℝ) - 1 = 18 by norm_num]⟩,
       ⟨by decide, fun t _ => by
          have h1 : (23 : ℝ) ≤ ((Nat.iterate (collatzShortcutC 5) t 23 : ℕ) : ℝ) := by
            exact_mod_cast hmin5 23 (by decide) t
          dsimp only; linarith [show ((23 : ℕ) : ℝ) - 1 = 22 by norm_num]⟩,
       ⟨by decide, fun t _ => by
          have h1 : (3 : ℝ) ≤ ((Nat.iterate (collatzShortcutC 3) t 3 : ℕ) : ℝ) := by
            exact_mod_cast hmin3 t
          dsimp only; linarith⟩⟩,
    ⟨lt_trans (by norm_num) erg_gamma_bounds.1, h5_slope⟩,
    ⟨hsyr5 1 1 3 (by decide) (by decide) (by decide),
     hsyr5 19 31 1 (by decide) (by decide) (by decide),
     hsyr5 31 49 1 (by decide) (by decide) (by decide),
     hsyr5 49 19 3 (by decide) (by decide) (by decide),
     hsyr5 23 37 1 (by decide) (by decide) (by decide),
     hsyr5 37 29 2 (by decide) (by decide) (by decide),
     hsyr5 29 23 2 (by decide) (by decide) (by decide)⟩,
    ⟨by decide, by unfold syrOddStepC; simp [hv2_5], hv2_5⟩⟩

/-- **PT `#277` (`odd_c_time_bounded_tauberian_core`):**
Universal odd-`c` (`c % 2 = 1`, `c % 3 ≠ 0`) lift of `TimeBoundedTauberianAndLogWeight`
(`Campaign 13 Track 13B Part 2`), bundling exact `|taubBadAllC c m| = |taubBadAll m|`, the
shell-free direct `1 / y` harmonic `logWeight` preimage bound (`≤ 230 * 2^m * logWeight`), the
multi-window time-bounded dynamical Tauberian inequality (`τ(n) = ⌊α * log₂ n⌋₊`,
`α > ergodicGamma`) and `o(1 / (√K * (Nat.log 2 K + 1)^2))` upgrade to `HasNatDensityOne` for
every `Monotone f : ℕ → ℝ`, `3x + 5` trap-cycle membership, `5x + 1` contrast, `c = 3` and
even `c = 2` sharpness witnesses, and `collatz_conjecture_closed = false`. -/
theorem odd_c_time_bounded_tauberian_core :
    (∀ c : ℕ, c % 2 = 1 → c % 3 ≠ 0 →
      (∀ m : ℕ, 2 ^ 24 ≤ m → (taubBadAllC c m).card = (taubBadAll m).card) ∧
      (∀ (E : Set ℕ) (m s : ℕ), Nat.log 2 c + 7 ≤ m → 1 ≤ s → ∀ F : Finset ℕ,
        F ⊆ oddDyadicShell (m + 1) →
        (∀ u ∈ F,
          Nat.log 2 c + 6 ≤ Nat.log 2 (Nat.iterate (syrOddStepC c) s u) ∧
          Nat.log 2 (Nat.iterate (syrOddStepC c) s u) < m ∧
          Nat.iterate (syrOddStepC c) s u ∈ E ∧
          syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum) →
        (F.card : ℝ) ≤ 230 * (2 : ℝ) ^ m * logWeight E (2 ^ m - 1)) ∧
      (∀ (f : ℕ → ℝ), Monotone f → ∀ α : ℝ, ergodicGamma < α →
        let τ : ℕ → ℕ := fun n => Nat.floor (α * (Nat.log 2 n : ℝ))
        let E := collatzTimeBoundedExceptionalSetC c f τ
        (∃ K₀ : ℕ, 2 ^ 25 ≤ K₀ ∧ ∀ K ≥ K₀,
          dyadicShellDensity E K ≤
            (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
              logDensityAt E (2 ^ (K + 1) - 1) +
            (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ)) ∧
        (Filter.Tendsto (fun K : ℕ =>
          Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
            logDensityAt E (2 ^ (K + 1) - 1)) Filter.atTop (nhds 0) →
          HasDyadicShellDecay E ∧
          HasNaturalDensityZero E ∧
          HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t ≤ τ n,
            f n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)))))) ∧
    (0 < ergodicGamma ∧ 2 - Real.log 5 / Real.log 2 < 0) ∧
    (∀ τ : ℕ → ℕ,
      1 ∈ collatzTimeBoundedExceptionalSetC 5 (fun n => (n : ℝ) - 1) τ ∧
      19 ∈ collatzTimeBoundedExceptionalSetC 5 (fun n => (n : ℝ) - 1) τ ∧
      23 ∈ collatzTimeBoundedExceptionalSetC 5 (fun n => (n : ℝ) - 1) τ ∧
      3 ∈ collatzTimeBoundedExceptionalSetC 3 (fun _ => 2) τ) ∧
    (collatzShortcutC 2 1 = 2 ∧ syrOddStepC 2 1 = 5 ∧
      PostTaoBridge.TwoThreeAdicResonanceDecoupling.v2 (3 * 1 + 2) = 0) ∧
    (∃ collatz_conjecture_closed : Bool, collatz_conjecture_closed = false) := by
  have hw := time_bounded_tauberian_five_trap_and_sharpness_witness
  exact ⟨fun _ hc_odd hc3 =>
      ⟨fun m hm => (taubBadAllC_card_bound hc_odd m hm).1,
       fun E m s hm hs F hsub hgood =>
         (odd_shell_direct_harmonic_logWeight_bound_odd_c hc_odd hc3 E m s hm hs F hsub hgood).2,
       fun f hf α hα =>
         quant_time_bounded_log_density_upgrades_to_nat_density_one_odd_c hc_odd hc3 f hf α hα⟩,
    hw.2.1, hw.1, hw.2.2.2, ⟨false, rfl⟩⟩

end PostTaoBridge.OddCTimeBoundedTauberianCore

/- APAF Bioinformatics | OddCTimeBoundedTauberianCore.lean | Approved | 2026-12-26 -/
