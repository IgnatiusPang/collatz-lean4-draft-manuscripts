/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.DynamicalTauberianWindowCore
import PostTaoBridge.DynamicalTauberianWeightAbsorption
import PostTaoBridge.ErgodicStoppingWindowCore

/-!
# Campaign 13 Track 13B Part 2: Time-Bounded Dynamical Tauberian & Direct `1/y` Harmonic Bound

Extends `DynamicalTauberianWeightAbsorption` to the **time-bounded** exceptional set
`collatzTimeBoundedExceptionalSet f τ` (`τ(n) = ⌊α * log₂ n⌋₊`, `α > 2 / (2 - log₂ 3)`):
1. **`odd_shell_direct_harmonic_logWeight_bound`:**
   Shell-free harmonic preimage bound converting `115 * 2^(m - k)` directly into
   `230 * 2^m * ∑_{y ∈ Y} 1 / y ≤ 230 * 2^m * logWeight E (2^m - 1)` via `2^(m - k) ≤ 2 * 2^m / y`.
2. **`quant_time_bounded_log_density_upgrades_to_nat_density_one`:**
   Proves the multi-window time-bounded dynamical Tauberian inequality and upgrades
   `o(1 / (√K * (Nat.log 2 K + 1)^2))` logarithmic-density decay of `E_{f, τ}` directly
   to `HasDyadicShellDecay`, `HasNaturalDensityZero`, and `HasNatDensityOne` at the exact
   same threshold `f(n)`.
-/

namespace PostTaoBridge.TimeBoundedTauberianAndLogWeight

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
open PostTaoBridge.DynamicalTauberianWeightAbsorption
open PostTaoBridge.ErgodicStoppingWindowCore

/-- Time-bounded Collatz exceptional set: positive integers `n ≥ 1` failing to satisfy
`T^t(n) ≤ f n` for any `t ≤ τ n`. -/
def collatzTimeBoundedExceptionalSet (f : ℕ → ℝ) (τ : ℕ → ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∀ t ≤ τ n, f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ)}

/-! ## 1. Direct `1 / y` Harmonic `logWeight` Preimage Bound -/

/-- **Principal Declaration 4 (`odd_shell_direct_harmonic_logWeight_bound`):**
For `6 ≤ m`, `1 ≤ s`, and any subset `F ⊆ oddDyadicShell (m + 1)` whose `s`-step Syracuse
images `y = syrOddStep^[s] u` satisfy `5 ≤ Nat.log 2 y < m`, `y ∈ E`, and bounded suffix
numerator `syracuseTupleC < 16 * 2^S`:
`(F.card : ℝ) ≤ 230 * 2^m * ∑ y ∈ F.image (syrOddStep^[s]), (1 / y)` and
`(F.card : ℝ) ≤ 230 * 2^m * logWeight E (2^m - 1)`. -/
theorem odd_shell_direct_harmonic_logWeight_bound (E : Set ℕ) (m s : ℕ)
    (_hm : 6 ≤ m) (hs : 1 ≤ s) (F : Finset ℕ)
    (hF_sub : F ⊆ oddDyadicShell (m + 1))
    (hF_good : ∀ u ∈ F,
      5 ≤ Nat.log 2 (Nat.iterate syrOddStep s u) ∧
      Nat.log 2 (Nat.iterate syrOddStep s u) < m ∧
      Nat.iterate syrOddStep s u ∈ E ∧
      syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum) :
    let Y := F.image (Nat.iterate syrOddStep s)
    (F.card : ℝ) ≤ 230 * (2 : ℝ) ^ m * ∑ y ∈ Y, (1 : ℝ) / (y : ℝ) ∧
    (F.card : ℝ) ≤ 230 * (2 : ℝ) ^ m * logWeight E (2 ^ m - 1) := by
  intro Y
  have hpart : F ⊆ Y.biUnion (fun y => F.filter (fun u => Nat.iterate syrOddStep s u = y)) := by
    intro u hu
    rw [Finset.mem_biUnion]
    exact ⟨Nat.iterate syrOddStep s u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  have hfib_y : ∀ y ∈ Y,
      ((F.filter (fun u => Nat.iterate syrOddStep s u = y)).card : ℝ) ≤
        230 * (2 : ℝ) ^ m * ((1 : ℝ) / (y : ℝ)) := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨u₀, hu₀, rfl⟩
    have hu₀_sh := hF_sub hu₀
    rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu₀_sh
    have hu₀_pos : 1 ≤ u₀ := le_trans (Nat.one_le_pow _ _ (by decide)) hu₀_sh.1.1
    have hy_odd : (Nat.iterate syrOddStep s u₀) % 2 = 1 :=
      iterate_syrOddStep_odd s u₀ hu₀_pos hu₀_sh.2
    obtain ⟨hk5, hkm, _, _⟩ := hF_good u₀ hu₀
    set y := Nat.iterate syrOddStep s u₀
    set k := Nat.log 2 y
    have hy_ge32 : 2 ^ 5 ≤ y := by
      have hpos : 0 < y := by
        by_contra h0; have hy0 : y = 0 := by omega
        dsimp only [k] at hk5; rw [hy0, Nat.log_zero_right] at hk5; omega
      calc 2 ^ 5 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk5
        _ ≤ y := Nat.pow_log_le_self 2 hpos.ne'
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge32
    have hy_sh : y ∈ oddDyadicShell (k + 1) := by
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
      exact ⟨⟨Nat.pow_log_le_self 2 hy_pos.ne', Nat.lt_pow_succ_log_self (by decide : 1 < 2) y⟩, hy_odd⟩
    have hjoint := (syracuse_joint_across_sum_pointwise_fiber_bound m s k y hk5 hkm hs hy_sh).2
    have hsub_y : F.filter (fun u => Nat.iterate syrOddStep s u = y) ⊆
        (oddDyadicShell (m + 1)).filter (fun u =>
          Nat.iterate syrOddStep s u = y ∧
          syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum) := by
      intro u hu; rw [Finset.mem_filter] at hu ⊢
      exact ⟨hF_sub hu.1, hu.2, (hF_good u hu.1).2.2.2⟩
    have hcard_nat : (F.filter (fun u => Nat.iterate syrOddStep s u = y)).card ≤ 115 * 2 ^ (m - k) :=
      (Finset.card_le_card hsub_y).trans hjoint
    have hpow_y : 2 ^ (m - k) * y ≤ 2 * 2 ^ m := by
      have hy_lt : y < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
      have hmk : 2 ^ (m - k) * 2 ^ (k + 1) = 2 * 2 ^ m := by
        calc 2 ^ (m - k) * 2 ^ (k + 1) = 2 * (2 ^ (m - k) * 2 ^ k) := by rw [pow_succ']; ring
          _ = 2 * 2 ^ (m - k + k) := by rw [← pow_add]
          _ = 2 * 2 ^ m := by rw [Nat.sub_add_cancel hkm.le]
      calc 2 ^ (m - k) * y ≤ 2 ^ (m - k) * 2 ^ (k + 1) := Nat.mul_le_mul_left _ hy_lt.le
        _ = 2 * 2 ^ m := hmk
    have h2mk_R : (2 : ℝ) ^ (m - k) ≤ 2 * (2 : ℝ) ^ m * ((1 : ℝ) / (y : ℝ)) := by
      rw [← mul_div_assoc, mul_one, le_div_iff₀ (by exact_mod_cast hy_pos : (0 : ℝ) < (y : ℝ))]
      exact_mod_cast hpow_y
    have hcard_R : ((F.filter (fun u => Nat.iterate syrOddStep s u = y)).card : ℝ) ≤
        115 * (2 : ℝ) ^ (m - k) := by exact_mod_cast hcard_nat
    calc ((F.filter (fun u => Nat.iterate syrOddStep s u = y)).card : ℝ)
        ≤ 115 * (2 * (2 : ℝ) ^ m * ((1 : ℝ) / (y : ℝ))) :=
          hcard_R.trans (mul_le_mul_of_nonneg_left h2mk_R (by norm_num))
      _ = 230 * (2 : ℝ) ^ m * ((1 : ℝ) / (y : ℝ)) := by ring
  have h1 : (F.card : ℝ) ≤ 230 * (2 : ℝ) ^ m * ∑ y ∈ Y, (1 : ℝ) / (y : ℝ) := by
    calc (F.card : ℝ) ≤ ∑ y ∈ Y, ((F.filter (fun u => Nat.iterate syrOddStep s u = y)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hpart).trans Finset.card_biUnion_le
      _ ≤ ∑ y ∈ Y, 230 * (2 : ℝ) ^ m * ((1 : ℝ) / (y : ℝ)) := Finset.sum_le_sum hfib_y
      _ = 230 * (2 : ℝ) ^ m * ∑ y ∈ Y, (1 : ℝ) / (y : ℝ) := (Finset.mul_sum _ _ _).symm
  have hY_sub : Y ⊆ (Finset.Ico 1 (2 ^ m - 1 + 1)).filter (· ∈ E) := by
    intro y hy; rw [Finset.mem_image] at hy; rcases hy with ⟨u, hu, rfl⟩
    obtain ⟨hk5, hkm, hyE, _⟩ := hF_good u hu
    have hu_sh := hF_sub hu; rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_sh
    have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_sh.1.1
    have hy_pos : 1 ≤ Nat.iterate syrOddStep s u := by
      by_contra h0; have hz : Nat.iterate syrOddStep s u = 0 := by omega
      rw [hz, Nat.log_zero_right] at hk5; omega
    have hy_lt : Nat.iterate syrOddStep s u < 2 ^ m :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : Nat.iterate syrOddStep s u ≠ 0)).mp hkm
    have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hy_pos, by omega⟩, hyE⟩
  have hlogW : ∑ y ∈ Y, (1 : ℝ) / (y : ℝ) ≤ logWeight E (2 ^ m - 1) := by
    unfold logWeight; rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg hY_sub fun _ _ _ => by positivity
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left hlogW (by positivity))⟩

/-! ## 2. Time-Bounded Multi-Window Dynamical Tauberian Upgrade -/

private lemma tbTaub_mdiv_eventually_ge (M_req : ℕ) :
    ∃ m₀ : ℕ, 2 ^ 24 ≤ m₀ ∧ ∀ m ≥ m₀, M_req ≤ taubMdiv m := by
  have h2t : ∀ t : ℕ, 10 ≤ t → t + 1 ≤ 2 ^ (t / 2) := by
    intro t ht; induction t using Nat.strong_induction_on with
    | ind t ih =>
      by_cases ht12 : t < 12
      · interval_cases t <;> decide
      · have hprev := ih (t - 2) (by omega) (by omega)
        rw [show t / 2 = (t - 2) / 2 + 1 by omega, pow_succ']; omega
  let B := 1024 * M_req ^ 2
  let b := Nat.log 2 (B + 1) + 1
  refine ⟨2 ^ (max 24 (2 * b)), Nat.pow_le_pow_right (by decide) (le_max_left _ _), fun m hm => ?_⟩
  have hm24 : 2 ^ 24 ≤ m := le_trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)) hm
  have hm_pos : 0 < m := by omega
  have hlog_ge : max 24 (2 * b) ≤ Nat.log 2 m :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hm_pos.ne').mpr hm
  have hB_le : B ≤ 2 ^ b := by
    have h1 : B + 1 < 2 ^ b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (B + 1); omega
  have hlin := h2t (Nat.log 2 m) (le_trans (by decide : 10 ≤ 24) (le_trans (le_max_left _ _) hlog_ge))
  have htb : 2 * b ≤ Nat.log 2 m := le_trans (le_max_right _ _) hlog_ge
  have hm_ge_prod : B * taubVm m ≤ m := by
    dsimp only [taubVm]
    calc B * (Nat.log 2 m + 1) ≤ 2 ^ b * 2 ^ (Nat.log 2 m / 2) := Nat.mul_le_mul hB_le hlin
      _ = 2 ^ (b + Nat.log 2 m / 2) := (pow_add _ _ _).symm
      _ ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ m := Nat.pow_log_le_self 2 hm_pos.ne'
  have hdiv : M_req ^ 2 ≤ m / (1024 * taubVm m) := by
    rw [Nat.le_div_iff_mul_le (by dsimp [taubVm]; positivity)]
    calc M_req ^ 2 * (1024 * taubVm m) = B * taubVm m := by dsimp [B]; ring
      _ ≤ m := hm_ge_prod
  dsimp only [taubMdiv]; rw [Nat.le_sqrt, ← sq]; exact hdiv

private lemma tbTaub_step_budget_and_image_in_E (f : ℕ → ℝ) (hf : Monotone f) (α : ℝ)
    (hα : ergodicGamma < α) :
    ∃ m₀ : ℕ, 2 ^ 24 ≤ m₀ ∧ ∀ m ≥ m₀,
      ∀ s ∈ Finset.Icc (m / 8) (m / 8 + m / 4),
      ∀ u ∈ oddDyadicShell (m + 1),
        u ∈ collatzTimeBoundedExceptionalSet f (fun n => Nat.floor (α * (Nat.log 2 n : ℝ))) →
        2 * s - taubBmax m ≤ (syrHalvingTuple s u).sum →
        (syrHalvingTuple s u).sum ≤ 2 * s + taubBmax m →
        syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum →
        5 ≤ Nat.log 2 (Nat.iterate syrOddStep s u) ∧
        Nat.log 2 (Nat.iterate syrOddStep s u) < m ∧
        Nat.iterate syrOddStep s u ∈
          collatzTimeBoundedExceptionalSet f (fun n => Nat.floor (α * (Nat.log 2 n : ℝ))) := by
  let ε : ℝ := α - ergodicGamma
  have hε : 0 < ε := sub_pos.mpr hα
  let gap : ℝ := 2 - Real.log 3 / Real.log 2
  have hgap_lo : (2 : ℝ) / 5 < gap := erg_gamma_bounds.2.2.1
  have hgap_pos : 0 < gap := lt_trans (by norm_num) hgap_lo
  let M_req : ℕ := max 25 (Nat.ceil (20 * (1 + α) / (ε * gap)) + 1)
  obtain ⟨m₁, hm1_24, hm1_div⟩ := tbTaub_mdiv_eventually_ge M_req
  refine ⟨max m₁ (Nat.ceil (200 * (1 + α) / (ε * gap)) + 4096), le_trans hm1_24 (le_max_left _ _), ?_⟩
  intro m hm s hs u hu_sh hu_E hS_lo hS_hi hC_lt
  have hm24 : 2 ^ 24 ≤ m := le_trans hm1_24 (le_trans (le_max_left _ _) hm)
  have hm_m1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hMdiv : M_req ≤ taubMdiv m := hm1_div m hm_m1
  obtain ⟨_, _, _, hB_le, _, _, _, _, _⟩ := taub_param_bounds m hm24
  rw [Finset.mem_Icc] at hs
  have hu_sh_mem := hu_sh
  rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_sh_mem
  have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_sh_mem.1.1
  set S := (syrHalvingTuple s u).sum
  set y := Nat.iterate syrOddStep s u
  have haff := syracuse_word_affine_identity s u hu_pos
  have h3s_4_S : 4 * 3 ^ s ≤ 2 ^ S := by
    have h3s_le := three_pow_le_two_pow_eight_fifths s
    have hS_ge : 8 * (s / 5) + 9 ≤ S := by omega
    calc 4 * 3 ^ s ≤ 2 ^ 2 * 2 ^ (8 * (s / 5) + 7) := Nat.mul_le_mul_left 4 h3s_le
      _ = 2 ^ (8 * (s / 5) + 9) := by rw [← pow_add, show 2 + (8 * (s / 5) + 7) = 8 * (s / 5) + 9 by omega]
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS_ge
  have h16_le : 16 ≤ 2 ^ (m - 1) := (by decide : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hy_lt_m : y < 2 ^ m := by
    have hmul : 2 ^ S * y < 2 ^ S * 2 ^ m := by
      have h3u : 3 ^ s * u < 2 * (3 ^ s * 2 ^ m) := by
        have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        have := Nat.mul_lt_mul_of_pos_left hu_sh_mem.1.2 (by positivity : 0 < 3 ^ s)
        rw [h2m1] at this; linarith
      have hm_split : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      have hterm1 : 2 * (3 ^ s * 2 ^ m) ≤ 2 ^ S * 2 ^ (m - 1) := by
        calc 2 * (3 ^ s * 2 ^ m) = 2 * (3 ^ s * (2 * 2 ^ (m - 1))) := by rw [hm_split]
          _ = (4 * 3 ^ s) * 2 ^ (m - 1) := by ring
          _ ≤ 2 ^ S * 2 ^ (m - 1) := Nat.mul_le_mul_right _ h3s_4_S
      have hterm2 : 16 * 2 ^ S ≤ 2 ^ S * 2 ^ (m - 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left _ h16_le
      calc 2 ^ S * y = 3 ^ s * u + syracuseTupleC (syrHalvingTuple s u) := haff
        _ < 2 * (3 ^ s * 2 ^ m) + 16 * 2 ^ S := Nat.add_lt_add h3u hC_lt
        _ ≤ 2 ^ S * 2 ^ (m - 1) + 2 ^ S * 2 ^ (m - 1) := Nat.add_le_add hterm1 hterm2
        _ = 2 ^ S * 2 ^ m := by rw [← mul_two, hm_split]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hy_ge32 : 2 ^ 5 ≤ y := by
    have hmul : 2 ^ S * 2 ^ 5 ≤ 2 ^ S * y := by
      calc 2 ^ S * 2 ^ 5 = 2 ^ (S + 5) := (pow_add _ _ _).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 3 ^ s * 2 ^ m := Nat.le_mul_of_pos_left _ (by positivity)
        _ ≤ 3 ^ s * u := Nat.mul_le_mul_left _ hu_sh_mem.1.1
        _ ≤ 3 ^ s * u + syracuseTupleC (syrHalvingTuple s u) := Nat.le_add_right _ _
        _ = 2 ^ S * y := haff.symm
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge32
  set k := Nat.log 2 y
  have hk5 : 5 ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hy_pos.ne').mpr hy_ge32
  have hkm : k < m := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hy_pos.ne').mpr hy_lt_m
  have hk_log : S + Nat.floor (α * (k : ℝ)) ≤ Nat.floor (α * (m : ℝ)) := by
    have hl2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hkS_R : (k : ℝ) + (S : ℝ) ≤ (m : ℝ) + (Real.log 3 / Real.log 2) * ((s : ℝ) + 1) := by
      have h2k_le : 2 ^ k * 2 ^ S ≤ 3 * (3 ^ s * 2 ^ m) := by
        have h3u : 3 ^ s * u < 2 * (3 ^ s * 2 ^ m) := by
          have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          have := Nat.mul_lt_mul_of_pos_left hu_sh_mem.1.2 (by positivity : 0 < 3 ^ s)
          rw [h2m1] at this; linarith
        have h16S : 16 * 2 ^ S ≤ 3 ^ s * 2 ^ m := by
          calc 16 * 2 ^ S = 2 ^ (S + 4) := by rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, add_comm]
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
            _ ≤ 3 ^ s * 2 ^ m := Nat.le_mul_of_pos_left _ (by positivity)
        have h2Sy : 2 ^ S * y < 3 * (3 ^ s * 2 ^ m) := by linarith [haff, h3u, hC_lt, h16S]
        have h2k_y : 2 ^ k ≤ y := Nat.pow_log_le_self 2 hy_pos.ne'
        calc 2 ^ k * 2 ^ S = 2 ^ S * 2 ^ k := by ring
          _ ≤ 2 ^ S * y := Nat.mul_le_mul_left _ h2k_y
          _ ≤ 3 * (3 ^ s * 2 ^ m) := h2Sy.le
      have hpow : (2 : ℝ) ^ (k + S) ≤ (3 : ℝ) ^ (s + 1) * (2 : ℝ) ^ m := by
        rw [pow_add, pow_succ']; exact_mod_cast (h2k_le.trans_eq (by ring))
      have hlog := Real.log_le_log (by positivity) hpow
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hlog
      have hdiv := (div_le_div_iff_of_pos_right hl2_pos).mpr hlog
      have hrew1 : ((k + S : ℕ) : ℝ) * Real.log 2 / Real.log 2 = (k : ℝ) + (S : ℝ) := by push_cast; field_simp
      have hrew2 : (((s + 1 : ℕ) : ℝ) * Real.log 3 + (m : ℝ) * Real.log 2) / Real.log 2 =
          (m : ℝ) + (Real.log 3 / Real.log 2) * ((s : ℝ) + 1) := by push_cast; field_simp; ring
      rwa [hrew1, hrew2] at hdiv
    have hB_s : taubBmax m ≤ (3 * s + 2) / M_req + 1 := by
      have h3m : 3 * m / 8 ≤ 3 * s + 2 := by omega
      have h1 : (3 * m / 8) / taubMdiv m ≤ (3 * s + 2) / M_req :=
        le_trans (Nat.div_le_div_right h3m) (Nat.div_le_div_left hMdiv (by dsimp [M_req]; omega))
      dsimp [taubBmax]; omega
    have hB_R : (taubBmax m : ℝ) ≤ (3 * (s : ℝ) + 2) / (M_req : ℝ) + 1 := by
      have h1 : (taubBmax m : ℝ) ≤ (((3 * s + 2) / M_req : ℕ) : ℝ) + 1 := by exact_mod_cast hB_s
      have h2 : (((3 * s + 2) / M_req : ℕ) : ℝ) ≤ (3 * (s : ℝ) + 2) / (M_req : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (M_req : ℝ))]; exact_mod_cast Nat.div_mul_le_self (3 * s + 2) M_req
      linarith
    have hk_R : (k : ℝ) ≤ (m : ℝ) - gap * (s : ℝ) + (taubBmax m : ℝ) + 2 := by
      have hR : 2 * (s : ℝ) ≤ (S : ℝ) + (taubBmax m : ℝ) := by exact_mod_cast (by omega : 2 * s ≤ S + taubBmax m)
      have hL32_lt2 : Real.log 3 / Real.log 2 < 2 := by linarith [erg_log2_3_bounds.2]
      have hsp : (Real.log 3 / Real.log 2) * ((s : ℝ) + 1) = (Real.log 3 / Real.log 2) * (s : ℝ) + Real.log 3 / Real.log 2 := by ring
      have hgap_def : gap = 2 - Real.log 3 / Real.log 2 := rfl
      linarith [hkS_R, hR, hL32_lt2, hsp]
    have hα_pos : 0 < 1 + α := by linarith [erg_gamma_bounds.1]
    have hs_ge_cut : 25 * (1 + α) / (ε * gap) ≤ (s : ℝ) := by
      have hm_ceil : Nat.ceil (200 * (1 + α) / (ε * gap)) + 8 ≤ m := by have := le_trans (le_max_right _ _) hm; omega
      have h1 : (Nat.ceil (200 * (1 + α) / (ε * gap)) : ℝ) + 8 ≤ (m : ℝ) := by exact_mod_cast hm_ceil
      have hms : (m : ℝ) ≤ 8 * (s : ℝ) + 7 := by exact_mod_cast (by omega : m ≤ 8 * s + 7)
      have h8 : 8 * (25 * (1 + α) / (ε * gap)) = 200 * (1 + α) / (ε * gap) := by ring
      linarith [Nat.le_ceil (200 * (1 + α) / (ε * gap)), h1, hms, h8]
    have hM_ge : 20 * (1 + α) / (ε * gap) ≤ (M_req : ℝ) := by
      have hM_c : Nat.ceil (20 * (1 + α) / (ε * gap)) ≤ M_req := by dsimp [M_req]; omega
      exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hM_c)
    have hslack : (1 + α) * (taubBmax m : ℝ) + 2 * α ≤ ε * gap * (s : ℝ) := by
      have hsM : (s : ℝ) / (M_req : ℝ) ≤ (s : ℝ) * (ε * gap / (20 * (1 + α))) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M_req : ℝ))]
        calc (s : ℝ) = (s : ℝ) * (ε * gap / (20 * (1 + α))) * (20 * (1 + α) / (ε * gap)) := by field_simp
          _ ≤ (s : ℝ) * (ε * gap / (20 * (1 + α))) * (M_req : ℝ) := mul_le_mul_of_nonneg_left hM_ge (by positivity)
      have h1M : (1 : ℝ) / (M_req : ℝ) ≤ 1 / 25 :=
        one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (le_max_left 25 _ : 25 ≤ M_req))
      have hB_sm : (1 + α) * (taubBmax m : ℝ) ≤
          3 * ((1 + α) * ((s : ℝ) * (ε * gap / (20 * (1 + α))))) + (1 + α) * (2 / 25 + 1) := by
        have h1 : (taubBmax m : ℝ) ≤ 3 * ((s : ℝ) / (M_req : ℝ)) + (2 / 25 + 1) := by
          rw [add_div, mul_div_assoc, div_eq_mul_one_div 2] at hB_R
          linarith [mul_le_mul_of_nonneg_left h1M (by norm_num : (0 : ℝ) ≤ 2)]
        have h2 : (1 + α) * (taubBmax m : ℝ) ≤ (1 + α) * (3 * ((s : ℝ) / (M_req : ℝ)) + (2 / 25 + 1)) :=
          mul_le_mul_of_nonneg_left h1 hα_pos.le
        nlinarith
      have h_lin : 3 * ((1 + α) * ((s : ℝ) * (ε * gap / (20 * (1 + α))))) = (3 / 20 : ℝ) * (ε * gap * (s : ℝ)) := by
        field_simp
      have h_25 : 25 * (1 + α) ≤ ε * gap * (s : ℝ) := by
        have h1 := (div_le_iff₀ (mul_pos hε hgap_pos)).mp hs_ge_cut
        linarith
      linarith
    have hgam_gap : ergodicGamma * gap = 2 := by
      unfold ergodicGamma; change (2 / gap) * gap = 2; exact div_mul_cancel₀ _ hgap_pos.ne'
    have hα_pos' : 0 ≤ α := by linarith [erg_gamma_bounds.1]
    have hmul := mul_le_mul_of_nonneg_left hk_R hα_pos'
    have hS_ub : (S : ℝ) ≤ 2 * (s : ℝ) + (taubBmax m : ℝ) := by exact_mod_cast hS_hi
    have hrew : α * ((m : ℝ) - gap * (s : ℝ) + (taubBmax m : ℝ) + 2) =
        α * (m : ℝ) - 2 * (s : ℝ) - ε * gap * (s : ℝ) + α * (taubBmax m : ℝ) + 2 * α := by
      have hα_eq : α = ergodicGamma + ε := by dsimp [ε]; ring
      calc α * ((m : ℝ) - gap * (s : ℝ) + (taubBmax m : ℝ) + 2)
          = α * (m : ℝ) - ((ergodicGamma + ε) * gap) * (s : ℝ) + α * (taubBmax m : ℝ) + 2 * α := by rw [← hα_eq]; ring
        _ = α * (m : ℝ) - (ergodicGamma * gap) * (s : ℝ) - ε * gap * (s : ℝ) + α * (taubBmax m : ℝ) + 2 * α := by ring
        _ = α * (m : ℝ) - 2 * (s : ℝ) - ε * gap * (s : ℝ) + α * (taubBmax m : ℝ) + 2 * α := by rw [hgam_gap]
    have hmain_R : (S : ℝ) + α * (k : ℝ) ≤ α * (m : ℝ) := by linarith
    refine Nat.le_floor ?_
    have hfl : (Nat.floor (α * (k : ℝ)) : ℝ) ≤ α * (k : ℝ) := Nat.floor_le (by positivity)
    rw [Nat.cast_add S]; linarith
  have hy_E : y ∈ collatzTimeBoundedExceptionalSet f (fun n => Nat.floor (α * (Nat.log 2 n : ℝ))) := by
    refine ⟨hy_pos, fun t_y ht_y => ?_⟩
    have hm_log : Nat.log 2 u = m := Nat.log_eq_of_pow_le_of_lt_pow hu_sh_mem.1.1 hu_sh_mem.1.2
    have ht_u : t_y + S ≤ Nat.floor (α * (Nat.log 2 u : ℝ)) := by
      have hty' : t_y ≤ Nat.floor (α * (k : ℝ)) := ht_y
      rw [hm_log]; omega
    have hstep := hu_E.2 (t_y + S) ht_u
    have hiter : Nat.iterate collatzShortcut (t_y + S) u = Nat.iterate collatzShortcut t_y y := by
      rw [Function.iterate_add_apply, show S = (syrHalvingTuple s u).sum from rfl,
        iterate_collatzShortcut_halvingTuple_sum s u hu_pos hu_sh_mem.2]
    have hfy : f y ≤ f u := hf (lt_of_lt_of_le hy_lt_m hu_sh_mem.1.1).le
    rw [hiter] at hstep; linarith
  exact ⟨hk5, hkm, hy_E⟩

private lemma tbTaub_odd_shell_density_bound (f : ℕ → ℝ) (α : ℝ)
    (K m : ℕ) (hK : 2 ^ 25 ≤ K) (hKm : K / 2 ≤ m) (hmK : m ≤ K)
    (hstep : ∀ s ∈ Finset.Icc (m / 8) (m / 8 + m / 4), ∀ u ∈ oddDyadicShell (m + 1),
      u ∈ collatzTimeBoundedExceptionalSet f (fun n => Nat.floor (α * (Nat.log 2 n : ℝ))) →
      2 * s - taubBmax m ≤ (syrHalvingTuple s u).sum →
      (syrHalvingTuple s u).sum ≤ 2 * s + taubBmax m →
      syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum →
      5 ≤ Nat.log 2 (Nat.iterate syrOddStep s u) ∧
      Nat.log 2 (Nat.iterate syrOddStep s u) < m ∧
      Nat.iterate syrOddStep s u ∈
        collatzTimeBoundedExceptionalSet f (fun n => Nat.floor (α * (Nat.log 2 n : ℝ)))) :
    let E := collatzTimeBoundedExceptionalSet f (fun n => Nat.floor (α * (Nat.log 2 n : ℝ)))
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
  let F_js : ℕ → ℕ → Finset ℕ := fun j s =>
    E_good.filter (fun u => 2 * s - taubBmax m ≤ (syrHalvingTuple s u).sum ∧
      (syrHalvingTuple s u).sum ≤ 2 * s + taubBmax m ∧
      syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum)
  let Y_win : ℕ → Finset ℕ := fun j =>
    (Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m)).biUnion fun s =>
      (F_js j s).image (Nat.iterate syrOddStep s)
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
      ∃ u ∈ S_sh,
        (2 * s - taubBmax m ≤ (syrHalvingTuple s u).sum ∧ (syrHalvingTuple s u).sum ≤ 2 * s + taubBmax m) ∧
        syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum ∧
        y = Nat.iterate syrOddStep s u ∧ y < 2 ^ m ∧ y ∈ E := by
    intro j hj y hy; dsimp only [Y_win] at hy; rw [Finset.mem_biUnion] at hy
    rcases hy with ⟨s, hs, himg⟩; rw [Finset.mem_image] at himg; rcases himg with ⟨u, hu, rfl⟩
    have hu_g := hu; dsimp only [F_js, E_good, E_odd] at hu_g
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hu_g
    rcases hu_g with ⟨⟨⟨hu_sh, hu_E⟩, _⟩, hS1, hS2, hC⟩
    obtain ⟨hk5, hkm, hyE⟩ := hstep s (hs_in_I j hj s hs) u hu_sh hu_E hS1 hS2 hC
    have hu_mem := hu_sh; dsimp only [S_sh] at hu_mem; rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_mem
    have hy_pos : 0 < Nat.iterate syrOddStep s u := by
      by_contra h0; have hz : Nat.iterate syrOddStep s u = 0 := by omega
      rw [hz, Nat.log_zero_right] at hk5; omega
    exact ⟨s, hs, u, hu_sh, ⟨hS1, hS2⟩, hC, rfl, (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hy_pos.ne').mp hkm, hyE⟩
  have hY_disj : (Finset.range (taubL m) : Set ℕ).PairwiseDisjoint Y_win := by
    intro j₁ hj₁ j₂ hj₂ hne; refine Finset.disjoint_left.mpr fun y hy₁ hy₂ => ?_
    rw [Finset.mem_coe] at hj₁ hj₂
    obtain ⟨s₁, hs₁, u₁, hu₁, hS₁, _, hy1_eq, _⟩ := hY_win_prop j₁ hj₁ y hy₁
    obtain ⟨s₂, hs₂, u₂, hu₂, hS₂, hC₂, hy2_eq, _⟩ := hY_win_prop j₂ hj₂ y hy₂
    rw [Finset.mem_range] at hj₁ hj₂
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := taub_window_disjoint_y hm hj₁ hj₂ hlt hs₁ hs₂ hu₁ hu₂ hS₁ hS₂ hC₂
      rw [← hy1_eq, ← hy2_eq] at h1; omega
    · obtain ⟨s₁', hs₁', u₁', hu₁', hS₁', hC₁, hy1_eq', _⟩ := hY_win_prop j₁ (Finset.mem_range.mpr hj₁) y hy₁
      have h1 := taub_window_disjoint_y hm hj₂ hj₁ hlt hs₂ hs₁' hu₂ hu₁' hS₂ hS₁' hC₁
      rw [← hy1_eq', ← hy2_eq] at h1; omega
  have hgood_j : ∀ j ∈ Finset.range (taubL m), (E_good.card : ℝ) ≤
      ((taubW m + 1 : ℕ) : ℝ) * 230 * (2 : ℝ) ^ m * ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) := by
    intro j hj
    let t₀ := m / 8 + j * taubDelta m
    have hcov : E_good ⊆ (Finset.Icc t₀ (t₀ + taubW m)).biUnion (F_js j) := by
      intro u hu; have hu' := hu; dsimp only [E_good, E_odd] at hu'
      rw [Finset.mem_filter, Finset.mem_filter] at hu'
      rcases hu' with ⟨⟨hu_sh, _⟩, hu_not⟩
      rw [mem_taubBadAll_iff] at hu_not; push Not at hu_not
      rcases hu_not hu_sh j hj with ⟨hsum_all, s, hs, hC_lt⟩
      exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_filter.mpr ⟨hu, (hsum_all s hs).1, (hsum_all s hs).2, hC_lt⟩⟩
    have hnat_card : E_good.card ≤ ∑ s ∈ Finset.Icc t₀ (t₀ + taubW m), (F_js j s).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hR_card : (E_good.card : ℝ) ≤ ∑ s ∈ Finset.Icc t₀ (t₀ + taubW m), ((F_js j s).card : ℝ) := by exact_mod_cast hnat_card
    have hterm_s : ∀ s ∈ Finset.Icc t₀ (t₀ + taubW m),
        ((F_js j s).card : ℝ) ≤ 230 * (2 : ℝ) ^ m * ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) := by
      intro s hs
      have hF_sub : F_js j s ⊆ S_sh := fun u hu => by
        dsimp only [F_js, E_good, E_odd] at hu; exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
      have hs_pos : 1 ≤ s := by have := Finset.mem_Icc.mp (hs_in_I j hj s hs); omega
      have hF_good : ∀ u ∈ F_js j s, 5 ≤ Nat.log 2 (Nat.iterate syrOddStep s u) ∧
          Nat.log 2 (Nat.iterate syrOddStep s u) < m ∧ Nat.iterate syrOddStep s u ∈ E ∧
          syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum := by
        intro u hu; dsimp only [F_js, E_good, E_odd] at hu
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hu
        rcases hstep s (hs_in_I j hj s hs) u hu.1.1.1 hu.1.1.2 hu.2.1 hu.2.2.1 hu.2.2.2 with ⟨h1, h2, h3⟩
        exact ⟨h1, h2, h3, hu.2.2.2⟩
      have hb := (odd_shell_direct_harmonic_logWeight_bound E m s (by omega) hs_pos (F_js j s) hF_sub hF_good).1
      exact hb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (fun y hy => Finset.mem_biUnion.mpr ⟨s, hs, hy⟩) fun _ _ _ => by positivity) (by positivity))
    have hIcc_card : (Finset.Icc t₀ (t₀ + taubW m)).card = taubW m + 1 := by rw [Nat.card_Icc]; omega
    calc (E_good.card : ℝ) ≤ ∑ s ∈ Finset.Icc t₀ (t₀ + taubW m), ((F_js j s).card : ℝ) := hR_card
      _ ≤ ∑ _s ∈ Finset.Icc t₀ (t₀ + taubW m), 230 * (2 : ℝ) ^ m * ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) := Finset.sum_le_sum hterm_s
      _ = ((taubW m + 1 : ℕ) : ℝ) * 230 * (2 : ℝ) ^ m * ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) := by rw [Finset.sum_const, hIcc_card, nsmul_eq_mul]; ring
  have hY_bi_sub : (Finset.range (taubL m)).biUnion Y_win ⊆ (Finset.Ico 1 (2 ^ (K + 1) - 1 + 1)).filter (· ∈ E) := by
    intro y hy; rw [Finset.mem_biUnion] at hy; rcases hy with ⟨j, hj, hyj⟩
    obtain ⟨_, _, _, _, _, _, _, hy_lt, hyE⟩ := hY_win_prop j hj y hyj
    have hy_pos : 1 ≤ y := by
      by_contra h0; have hy0 : y = 0 := by omega
      rcases hY_win_prop j hj y hyj with ⟨s, _, u, hu_sh, _, _, rfl, _⟩
      have hu_mem := hu_sh; dsimp only [S_sh] at hu_mem
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_mem
      have := @iterate_syrOddStep_pos s u (le_trans (Nat.one_le_pow _ _ (by decide)) hu_mem.1.1)
      omega
    have h2K1 : 2 ^ m ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨hy_pos, by omega⟩, hyE⟩
  have hsum_L : (taubL m : ℝ) * (E_good.card : ℝ) ≤
      ((taubW m + 1 : ℕ) : ℝ) * 230 * (2 : ℝ) ^ m * logWeight E (2 ^ (K + 1) - 1) := by
    have h1 : (taubL m : ℝ) * (E_good.card : ℝ) ≤
        ((taubW m + 1 : ℕ) : ℝ) * 230 * (2 : ℝ) ^ m *
          ∑ j ∈ Finset.range (taubL m), ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) := by
      calc (taubL m : ℝ) * (E_good.card : ℝ) = ∑ _j ∈ Finset.range (taubL m), (E_good.card : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range (taubL m), ((taubW m + 1 : ℕ) : ℝ) * 230 * (2 : ℝ) ^ m * ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) :=
            Finset.sum_le_sum hgood_j
        _ = _ := (Finset.mul_sum _ _ _).symm
    have hlogW : ∑ j ∈ Finset.range (taubL m), ∑ y ∈ Y_win j, (1 : ℝ) / (y : ℝ) ≤ logWeight E (2 ^ (K + 1) - 1) := by
      rw [← Finset.sum_biUnion hY_disj]; unfold logWeight; rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg hY_bi_sub fun _ _ _ => by positivity
    exact h1.trans (mul_le_mul_of_nonneg_left hlogW (by positivity))
  have hK1 : 1 ≤ K + 1 := Nat.succ_le_succ (Nat.zero_le K)
  have hnorm_pos : 0 < logNorm (2 ^ (K + 1) - 1) := by
    have := (dyadic_shell_logWeight_bounds E 0 (K + 1)).2.1 hK1
    have : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) / 2 := by positivity
    linarith
  have hnorm_hi : logNorm (2 ^ (K + 1) - 1) ≤ ((K + 1 : ℕ) : ℝ) :=
    (dyadic_shell_logWeight_bounds E 0 (K + 1)).2.2 hK1
  have hW_nn : 0 ≤ logWeight E (2 ^ (K + 1) - 1) := by
    unfold logWeight; exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hdiv_log : logWeight E (2 ^ (K + 1) - 1) ≤ ((K + 1 : ℕ) : ℝ) * logDensityAt E (2 ^ (K + 1) - 1) := by
    unfold logDensityAt; rw [← div_le_iff₀' (by positivity : (0 : ℝ) < ((K + 1 : ℕ) : ℝ))]
    exact div_le_div_of_nonneg_left hW_nn hnorm_pos hnorm_hi
  have hL_pos : (0 : ℝ) < (taubL m : ℝ) := by exact_mod_cast hL1
  have hgood_pre : (E_good.card : ℝ) ≤
      (1 / (taubL m : ℝ)) * (((taubW m + 1 : ℕ) : ℝ) * 115 * (2 * ((K + 1 : ℕ) : ℝ))) *
        (2 : ℝ) ^ m * logDensityAt E (2 ^ (K + 1) - 1) := by
    have h2 : (taubL m : ℝ) * (E_good.card : ℝ) ≤
        ((taubW m + 1 : ℕ) : ℝ) * 230 * (2 : ℝ) ^ m * (((K + 1 : ℕ) : ℝ) * logDensityAt E (2 ^ (K + 1) - 1)) :=
      hsum_L.trans (mul_le_mul_of_nonneg_left hdiv_log (by positivity))
    rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' hL_pos]
    linarith [h2]
  have hlog_nn : 0 ≤ logDensityAt E (2 ^ (K + 1) - 1) := by
    unfold logDensityAt logWeight logNorm
    exact div_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      (Finset.sum_nonneg fun _ _ => by positivity)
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
      exact_mod_cast (by rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hle : 2 * 2 ^ taubVm m ≤ 2 ^ (3 * taubVm m))
    have hK_pow3 : ((K + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (3 * taubVm m) := le_trans (by exact_mod_cast hK_le_2m) h2m_le
    calc 17 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m)
        ≤ 17 * (2 : ℝ) ^ m / ((K + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hK_pow3
      _ ≤ 34 * (2 : ℝ) ^ m / ((K + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]) (by positivity)
  have hodd_R : (E_odd.card : ℝ) ≤ (E_good.card : ℝ) + ((taubBadAll m).card : ℝ) := by exact_mod_cast hsplit
  linarith [hodd_R, hgood_final, hbad, hbad_K]

/-- **Principal Declaration 5 (`quant_time_bounded_log_density_upgrades_to_nat_density_one`):**
For every `Monotone f : ℕ → ℝ` and every `α > ergodicGamma` (`τ(n) = ⌊α * log₂ n⌋₊`):
1. Proves the time-bounded multi-window dynamical Tauberian inequality via direct `1/y` harmonic
   weights for all sufficiently large dyadic scales `K ≥ K₀`.
2. Upgrades quantitative `o(1 / (√K * (Nat.log 2 K + 1)^2))` logarithmic-density decay of
   `collatzTimeBoundedExceptionalSet f τ` directly to `HasDyadicShellDecay`,
   `HasNaturalDensityZero`, and full `HasNatDensityOne` at the exact same threshold `f(n)`. -/
theorem quant_time_bounded_log_density_upgrades_to_nat_density_one (f : ℕ → ℝ) (hf : Monotone f)
    (α : ℝ) (hα : ergodicGamma < α) :
    let τ : ℕ → ℕ := fun n => Nat.floor (α * (Nat.log 2 n : ℝ))
    let E := collatzTimeBoundedExceptionalSet f τ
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
      HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t ≤ τ n, f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ)))) := by
  intro τ E
  obtain ⟨m₀, hm0_24, hm0_step⟩ := tbTaub_step_budget_and_image_in_E f hf α hα
  have htaub : ∃ K₀ : ℕ, 2 ^ 25 ≤ K₀ ∧ ∀ K ≥ K₀,
      dyadicShellDensity E K ≤
        (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 *
          logDensityAt E (2 ^ (K + 1) - 1) +
        (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ) := by
    refine ⟨max (2 ^ 25) (2 * m₀), le_max_left _ _, fun K hK => ?_⟩
    have hK25 : 2 ^ 25 ≤ K := le_trans (le_max_left _ _) hK
    have hK_2m0 : 2 * m₀ ≤ K := le_trans (le_max_right _ _) hK
    let v := Nat.log 2 K + 1
    have hK_pos : 0 < K := by omega
    have hlog25 : 25 ≤ Nat.log 2 K := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hK_pos.ne').mpr hK25
    have hv_le_K : 8 * v ≤ K := by
      have h1 := taub_pow2_log_ge_625_mul (Nat.log 2 K) (by omega)
      have h2 : 2 ^ Nat.log 2 K ≤ K := Nat.pow_log_le_self 2 hK_pos.ne'
      dsimp [v]; omega
    have hα_ge1 : 1 ≤ α := by linarith [erg_gamma_bounds.1]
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
    have hfib_inj : ∀ a : ℕ, Set.InjOn (fun n => n / 2 ^ a) (fiber a : Set ℕ) := by
      intro a n₁ hn₁ n₂ hn₂ heq; dsimp only [fiber] at hn₁ hn₂
      rw [Finset.mem_coe, Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
      have hd₁ : 2 ^ a ∣ n₁ := by rw [← hn₁.2]; exact two_pow_v2_dvd hn₁.1.2.1
      have hd₂ : 2 ^ a ∣ n₂ := by rw [← hn₂.2]; exact two_pow_v2_dvd hn₂.1.2.1
      change n₁ / 2 ^ a = n₂ / 2 ^ a at heq
      calc n₁ = 2 ^ a * (n₁ / 2 ^ a) := (Nat.mul_div_cancel' hd₁).symm
        _ = 2 ^ a * (n₂ / 2 ^ a) := by rw [heq]
        _ = n₂ := Nat.mul_div_cancel' hd₂
    have hfiber_good : ∀ a < 4 * v, ((fiber a).card : ℝ) ≤
        ((2 ^ 35 : ℝ) * Real.sqrt (K : ℝ) * (v : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) +
          34 / ((K + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (K - a) := by
      intro a ha
      have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ (oddDyadicShell (K - a + 1)).filter (· ∈ E) := by
        intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
        rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_pos, hn_gt⟩, hvn⟩
        have hdvd : 2 ^ a ∣ n := by rw [← hvn]; exact two_pow_v2_dvd hn_pos
        have hu_odd : (n / 2 ^ a) % 2 = 1 := by rw [← hvn]; exact div_two_pow_v2_odd hn_pos
        have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' hdvd
        have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
        have hu_lo : 2 ^ (K - a) ≤ n / 2 ^ a := Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity)
        have hu_hi : n / 2 ^ a < 2 ^ (K - a + 1) := Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)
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
            have hKa_R : ((K - a : ℕ) : ℝ) + (a : ℝ) = (K : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : a ≤ K)
            rw [Nat.cast_add]; calc (t_u : ℝ) + (a : ℝ) ≤ α * ((K - a : ℕ) : ℝ) + α * (a : ℝ) := add_le_add ht_R ha_R
              _ = α * (K : ℝ) := by rw [← mul_add, hKa_R]
          have hstep := hn_gt (t_u + a) ht_n
          have hiter : Nat.iterate collatzShortcut (t_u + a) n = Nat.iterate collatzShortcut t_u (n / 2 ^ a) := by
            rw [Function.iterate_add_apply, ← hn_eq, Nat.mul_div_right _ (by positivity), iterate_collatzShortcut_pow2_mul]
          have hfu : f (n / 2 ^ a) ≤ f n := hf (Nat.div_le_self n (2 ^ a))
          rw [hiter] at hstep; linarith
        rw [Finset.mem_filter, oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
        exact ⟨⟨⟨hu_lo, hu_hi⟩, hu_odd⟩, hu_E⟩
      have hcard_le : ((fiber a).card : ℝ) ≤ (((oddDyadicShell (K - a + 1)).filter (· ∈ E)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (hfib_inj a)
      have hKm : K / 2 ≤ K - a := by omega
      have hm0_ka : m₀ ≤ K - a := by omega
      exact hcard_le.trans ((tbTaub_odd_shell_density_bound f α K (K - a) hK25 hKm (Nat.sub_le K a)
        (hm0_step (K - a) hm0_ka)).trans_eq (by ring))
    have hfiber_tail : ∀ a ∈ Finset.Ico (4 * v) (K + 1), ((fiber a).card : ℝ) ≤ (2 : ℝ) ^ (K - a) := by
      intro a ha; rw [Finset.mem_Ico] at ha
      have hmaps : ∀ n ∈ fiber a, n / 2 ^ a ∈ Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1)) := by
        intro n hn; rw [Finset.mem_filter, dyadicShell, Finset.mem_filter, Finset.mem_Ico] at hn
        rcases hn with ⟨⟨⟨hn_lo, hn_hi⟩, hn_pos, _⟩, hvn⟩
        have hn_eq : 2 ^ a * (n / 2 ^ a) = n := Nat.mul_div_cancel' (by rw [← hvn]; exact two_pow_v2_dvd hn_pos)
        have h2Ka : 2 ^ K = 2 ^ a * 2 ^ (K - a) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        have h2Ka1 : 2 ^ (K + 1) = 2 ^ a * 2 ^ (K - a + 1) := by rw [← pow_add]; congr 1; omega
        exact Finset.mem_Ico.mpr
          ⟨Nat.le_of_mul_le_mul_left (by rw [← h2Ka, hn_eq]; exact hn_lo) (by positivity),
            Nat.lt_of_mul_lt_mul_left (by rw [hn_eq, ← h2Ka1]; exact hn_hi)⟩
      exact_mod_cast (Finset.card_le_card_of_injOn (fun n => n / 2 ^ a) hmaps (hfib_inj a)).trans_eq
        (by simp [Nat.pow_succ, Nat.mul_two] : (Finset.Ico (2 ^ (K - a)) (2 ^ (K - a + 1))).card = 2 ^ (K - a))
    have hsum_ico : ∀ w : ℕ, w ≤ K → ∑ a ∈ Finset.Ico w (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ (K - w) := by
      intro w hw
      have hgeom : ∀ N : ℕ, ∑ b ∈ Finset.range (N + 1), 2 ^ b + 1 = 2 ^ (N + 1) := by
        intro N; induction N with | zero => decide | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
      have hnat : ∑ a ∈ Finset.Ico w (K + 1), 2 ^ (K - a) ≤ 2 * 2 ^ (K - w) := by
        have hsum_eq : ∑ a ∈ Finset.Ico w (K + 1), 2 ^ (K - a) = ∑ b ∈ Finset.range (K - w + 1), 2 ^ b := by
          refine Finset.sum_nbij' (fun a => K - a) (fun b => K - b) ?_ ?_ ?_ ?_ ?_
          · intro a ha; rw [Finset.mem_Ico] at ha; rw [Finset.mem_range]; omega
          · intro b hb; rw [Finset.mem_range] at hb; rw [Finset.mem_Ico]; omega
          · intro a ha; rw [Finset.mem_Ico] at ha; omega
          · intro b hb; rw [Finset.mem_range] at hb; omega
          · intro _ _; rfl
        rw [hsum_eq]; have hg := hgeom (K - w); rw [pow_succ'] at hg; omega
      exact_mod_cast hnat
    have hsum_all_two : ∑ a ∈ Finset.range (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K := by
      rw [show Finset.range (K + 1) = Finset.Ico 0 (K + 1) by ext a; simp]
      simpa using hsum_ico 0 (Nat.zero_le K)
    have hsum_tail_two : ∑ a ∈ Finset.Ico (4 * v) (K + 1), (2 : ℝ) ^ (K - a) ≤ 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ (4 * v) := by
      have hR := hsum_ico (4 * v) (by omega)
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
    have hcard_tot : ((dyadicShell E K).card : ℝ) ≤ 2 * A_coef * (2 : ℝ) ^ K + 2 * (2 : ℝ) ^ K / (2 : ℝ) ^ (4 * v) := by
      have hnat : (dyadicShell E K).card ≤ ∑ a ∈ Finset.range (K + 1), (fiber a).card := by
        rw [hpart]; exact Finset.card_biUnion_le
      have hR : ((dyadicShell E K).card : ℝ) ≤ ∑ a ∈ Finset.range (K + 1), ((fiber a).card : ℝ) := by exact_mod_cast hnat
      rw [hsplit_range, Finset.sum_union hdisj_range] at hR
      have h1 : ∑ a ∈ Finset.range (4 * v), ((fiber a).card : ℝ) ≤ 2 * A_coef * (2 : ℝ) ^ K := by
        calc ∑ a ∈ Finset.range (4 * v), ((fiber a).card : ℝ)
            ≤ ∑ a ∈ Finset.range (4 * v), A_coef * (2 : ℝ) ^ (K - a) := Finset.sum_le_sum fun a ha => hfiber_good a (Finset.mem_range.mp ha)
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
      have hadd68 : 2 * ((34 : ℝ) / ((K + 1 : ℕ) : ℝ)) + 2 / ((K + 1 : ℕ) : ℝ) = (70 : ℝ) / ((K + 1 : ℕ) : ℝ) := by ring
      dsimp [A_coef] at *; linarith [h2v, hK_const, h36, hadd68]
    calc ((dyadicShell E K).card : ℝ)
        ≤ (2 * A_coef + 2 / (2 : ℝ) ^ (4 * v)) * (2 : ℝ) ^ K := hcard_tot.trans_eq (by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_right hA_expand (by positivity)
  refine ⟨htaub, fun hquant => ?_⟩
  rcases htaub with ⟨K₀, _, hK_bd⟩
  have hK_top : Filter.Tendsto (fun K : ℕ => ((K + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]; intro b; obtain ⟨n, hn⟩ := exists_nat_ge b
    exact ⟨n, fun K hK => le_trans hn (by exact_mod_cast (by omega : n ≤ K + 1))⟩
  have hrhs : Filter.Tendsto (fun K : ℕ =>
      (2 ^ 38 : ℝ) * Real.sqrt (K : ℝ) * ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ 2 * logDensityAt E (2 ^ (K + 1) - 1) +
        (2 ^ 26 : ℝ) / ((K + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
    simpa [mul_assoc] using (hquant.const_mul (2 ^ 38 : ℝ)).add (tendsto_const_nhds.div_atTop hK_top)
  have hdecay : HasDyadicShellDecay E := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Filter.Eventually.of_forall fun K => by unfold dyadicShellDensity; positivity)
    (Filter.eventually_atTop.mpr ⟨K₀, hK_bd⟩)
  have hnat0 : HasNaturalDensityZero E := dyadic_shell_decay_implies_natural_density_zero E hdecay
  have hnat1 : HasNatDensityOne (fun n => ¬ (1 ≤ n ∧ ∀ t ≤ τ n, f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ))) := by
    have hP_eq : {n : ℕ | ¬ ¬ (1 ≤ n ∧ ∀ t ≤ τ n, f n < ((Nat.iterate collatzShortcut t n : ℕ) : ℝ))} = E := by
      ext n; simp [E, collatzTimeBoundedExceptionalSet]
    unfold HasNatDensityOne; rwa [hP_eq]
  exact ⟨hdecay, hnat0, hnat1⟩

end PostTaoBridge.TimeBoundedTauberianAndLogWeight

/- APAF Bioinformatics | TimeBoundedTauberianAndLogWeight.lean | Approved | 2026-12-07 -/
