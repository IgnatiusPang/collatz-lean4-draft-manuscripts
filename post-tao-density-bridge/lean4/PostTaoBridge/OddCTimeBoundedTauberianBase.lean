/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import PostTaoBridge.DynamicalTauberianWindowCore
import PostTaoBridge.DynamicalTauberianWeightAbsorption
import PostTaoBridge.TimeBoundedTauberianAndLogWeight
import PostTaoBridge.ExactErgodicStoppingTimeLaw
import PostTaoBridge.OddCWindowedSuffixCheckpointCore
import PostTaoBridge.OddCFixedFloorCheckpointCore
import PostTaoBridge.OddCLogAveragingPassOptBase

/-!
# Odd-`c` Time-Bounded Dynamical Tauberian Base (`PT #277` Part 1)

Reusable odd-`c` (`c : ℕ`, `c % 2 = 1`, `c % 3 ≠ 0`) foundations for
`OddCTimeBoundedTauberianCore`:
1. **`collatzTimeBoundedExceptionalSetC` & `taubBadAllC_card_bound`:**
   Exact cardinality invariance `|taubBadAllC c m| = |taubBadAll m|` and union tail bound.
2. **`odd_shell_direct_harmonic_logWeight_bound_odd_c`:**
   Shell-free direct `1 / y` harmonic `logWeight` preimage bound (`≤ 230 * 2^m * logWeight`).
3. **`tbTaubC_window_disjoint_y` & `tbTaubC_step_budget_and_image_in_E`:**
   Disjoint target-shell geometry and ergodic step-budget closure for `α > ergodicGamma`.

Honest scope: `collatz_conjecture_closed = false`.
-/

namespace PostTaoBridge.OddCTimeBoundedTauberianBase

open scoped BigOperators Classical
open Real
open PostTaoBridge.DyadicShellNaturalDensity
open PostTaoBridge.CondEntropyCarryFlattening
open PostTaoBridge.TwoThreeAdicResonanceDecoupling
open PostTaoBridge.SubpolynomialNaturalDensityRelay
open PostTaoBridge.FixedFloorCheckpointHierarchy
open PostTaoBridge.DynamicalTauberianWeightAbsorption
open PostTaoBridge.ErgodicStoppingWindowCore
open PostTaoBridge.ExactErgodicStoppingTimeLaw
open PostTaoBridge.TimeBoundedTauberianAndLogWeight
open PostTaoBridge.OddCHalvingTupleTransferBase
open PostTaoBridge.OddCMultiLegCoalescenceCore
open PostTaoBridge.OddCWindowedSuffixCheckpointCore
open PostTaoBridge.OddCFixedFloorCheckpointCore

/-! ## 1. Odd-`c` Time-Bounded Exceptional Set & Bad-Window Cardinality Transfer -/

/-- Odd-`c` time-bounded exceptional set: `n ≥ 1` failing `T_c^t(n) ≤ f n` for all `t ≤ τ n`. -/
def collatzTimeBoundedExceptionalSetC (c : ℕ) (f : ℕ → ℝ) (τ : ℕ → ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ ∀ t ≤ τ n, f n < ((Nat.iterate (collatzShortcutC c) t n : ℕ) : ℝ)}

/-- Odd-`c` multi-window bad event on `oddDyadicShell (m + 1)`. -/
noncomputable def taubBadAllC (c m : ℕ) : Finset ℕ :=
  (oddDyadicShell (m + 1)).filter (fun u => ∃ j ∈ Finset.range (taubL m), ¬ (
    (∀ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
      2 * s - taubBmax m ≤ (syrHalvingTupleC c s u).sum ∧
      (syrHalvingTupleC c s u).sum ≤ 2 * s + taubBmax m) ∧
    (∃ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)))

lemma mem_taubBadAllC_iff (c m u : ℕ) :
    u ∈ taubBadAllC c m ↔
      u ∈ oddDyadicShell (m + 1) ∧ ∃ j ∈ Finset.range (taubL m), ¬ (
        (∀ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
          2 * s - taubBmax m ≤ (syrHalvingTupleC c s u).sum ∧
          (syrHalvingTupleC c s u).sum ≤ 2 * s + taubBmax m) ∧
        (∃ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
          syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum)) := by
  unfold taubBadAllC
  convert Finset.mem_filter

/-- Exact cardinality invariance `|taubBadAllC c m| = |taubBadAll m|` and union tail bound. -/
theorem taubBadAllC_card_bound {c : ℕ} (hc_odd : c % 2 = 1) (m : ℕ) (hm : 2 ^ 24 ≤ m) :
    (taubBadAllC c m).card = (taubBadAll m).card ∧
      ((taubBadAllC c m).card : ℝ) ≤ 17 * (2 : ℝ) ^ m / (2 : ℝ) ^ (3 * taubVm m) := by
  obtain ⟨_, _, _, hB_le, _, hL1, _, _, _⟩ := taub_param_bounds m hm
  let T : ℕ := m / 8 + (taubL m - 1) * taubDelta m + taubW m
  have hT_le_38 : T ≤ m / 8 + m / 4 := by
    have hW_le : taubW m ≤ taubDelta m := by dsimp [taubDelta]; omega
    have hprod : (taubL m - 1) * taubDelta m + taubDelta m = taubL m * taubDelta m := by
      have := Nat.sub_add_cancel hL1
      calc (taubL m - 1) * taubDelta m + taubDelta m
          = (taubL m - 1 + 1) * taubDelta m := by rw [Nat.add_one_mul]
        _ = taubL m * taubDelta m := by rw [this]
    have hLm_le : taubL m * taubDelta m ≤ m / 4 := Nat.div_mul_le_self _ _
    dsimp only [T]; omega
  let P : List ℕ → Prop := fun ks => ∀ j ∈ Finset.range (taubL m),
    (∀ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
      2 * s - taubBmax m ≤ (ks.take s).sum ∧ (ks.take s).sum ≤ 2 * s + taubBmax m) ∧
    (∃ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
      syracuseTupleC (ks.take s) < 16 * 2 ^ (ks.take s).sum)
  have hs_le_T : ∀ j ∈ Finset.range (taubL m),
      ∀ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m), s ≤ T := by
    intro j hj s hs
    rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hs
    have hmul : j * taubDelta m ≤ (taubL m - 1) * taubDelta m :=
      Nat.mul_le_mul_right _ (by omega : j ≤ taubL m - 1)
    dsimp only [T]; omega
  have hsupp : ∀ ks : List ℕ, ks.length = T → (∀ a ∈ ks, 1 ≤ a) → P ks → ks.sum ≤ m - 1 := by
    intro ks hlen _ hP
    have hj_last : taubL m - 1 ∈ Finset.range (taubL m) := Finset.mem_range.mpr (by omega)
    have hT_mem : T ∈ Finset.Icc (m / 8 + (taubL m - 1) * taubDelta m) T :=
      Finset.mem_Icc.mpr ⟨by dsimp [T]; omega, le_rfl⟩
    have hhi := ((hP (taubL m - 1) hj_last).1 T hT_mem).2
    rw [List.take_of_length_le (by rw [hlen])] at hhi
    omega
  have heq_c : taubBadAllC c m =
      (oddDyadicShell (m + 1)).filter (fun u => ¬ P (syrHalvingTupleC c T u)) := by
    ext u
    rw [mem_taubBadAllC_iff, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨j, hj, hnot⟩ hP
      refine hnot ⟨fun s hs => ?_, ?_⟩
      · have h := (hP j hj).1 s hs
        rwa [syrHalvingTupleC_take c T s u (hs_le_T j hj s hs)] at h
      · obtain ⟨s, hs, hC⟩ := (hP j hj).2
        rw [syrHalvingTupleC_take c T s u (hs_le_T j hj s hs)] at hC
        exact ⟨s, hs, hC⟩
    · intro hnot
      by_contra hall
      apply hnot
      intro j hj
      have hjgood : (∀ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
          2 * s - taubBmax m ≤ (syrHalvingTupleC c s u).sum ∧
          (syrHalvingTupleC c s u).sum ≤ 2 * s + taubBmax m) ∧
          (∃ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
            syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum) := by
        by_contra hb; exact hall ⟨j, hj, hb⟩
      refine ⟨fun s hs => ?_, ?_⟩
      · rw [syrHalvingTupleC_take c T s u (hs_le_T j hj s hs)]; exact hjgood.1 s hs
      · obtain ⟨s, hs, hC⟩ := hjgood.2
        exact ⟨s, hs, by rwa [syrHalvingTupleC_take c T s u (hs_le_T j hj s hs)]⟩
  have heq_1 : taubBadAll m =
      (oddDyadicShell (m + 1)).filter (fun u => ¬ P (syrHalvingTuple T u)) := by
    ext u
    rw [mem_taubBadAll_iff, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨j, hj, hnot⟩ hP
      refine hnot ⟨fun s hs => ?_, ?_⟩
      · have h := (hP j hj).1 s hs
        rwa [syrHalvingTuple_take T s u (hs_le_T j hj s hs)] at h
      · obtain ⟨s, hs, hC⟩ := (hP j hj).2
        rw [syrHalvingTuple_take T s u (hs_le_T j hj s hs)] at hC
        exact ⟨s, hs, hC⟩
    · intro hnot
      by_contra hall
      apply hnot
      intro j hj
      have hjgood : (∀ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
          2 * s - taubBmax m ≤ (syrHalvingTuple s u).sum ∧
          (syrHalvingTuple s u).sum ≤ 2 * s + taubBmax m) ∧
          (∃ s ∈ Finset.Icc (m / 8 + j * taubDelta m) (m / 8 + j * taubDelta m + taubW m),
            syracuseTupleC (syrHalvingTuple s u) < 16 * 2 ^ (syrHalvingTuple s u).sum) := by
        by_contra hb; exact hall ⟨j, hj, hb⟩
      refine ⟨fun s hs => ?_, ?_⟩
      · rw [syrHalvingTuple_take T s u (hs_le_T j hj s hs)]; exact hjgood.1 s hs
      · obtain ⟨s, hs, hC⟩ := hjgood.2
        exact ⟨s, hs, by rwa [syrHalvingTuple_take T s u (hs_le_T j hj s hs)]⟩
  have hcard : (taubBadAllC c m).card = (taubBadAll m).card := by
    rw [heq_c, heq_1]
    convert oddDyadicShell_syrHalvingTupleC_pred_not_card_eq (j := T) hc_odd (by omega) P hsupp
  exact ⟨hcard, by rw [hcard]; exact taub_odd_shell_bad_event_bound m hm⟩

/-! ## 2. Direct `1 / y` Harmonic `logWeight` Preimage Bound (Odd `c`) -/

/-- Shell-free odd-`c` direct `1 / y` harmonic `logWeight` preimage bound (`3 ∤ c`,
`Nat.log 2 c + 6 ≤ Nat.log 2 y < m`). -/
theorem odd_shell_direct_harmonic_logWeight_bound_odd_c
    {c : ℕ} (hc_odd : c % 2 = 1) (hc3 : c % 3 ≠ 0)
    (E : Set ℕ) (m s : ℕ) (_hm : Nat.log 2 c + 7 ≤ m) (hs : 1 ≤ s) (F : Finset ℕ)
    (hF_sub : F ⊆ oddDyadicShell (m + 1))
    (hF_good : ∀ u ∈ F,
      Nat.log 2 c + 6 ≤ Nat.log 2 (Nat.iterate (syrOddStepC c) s u) ∧
      Nat.log 2 (Nat.iterate (syrOddStepC c) s u) < m ∧
      Nat.iterate (syrOddStepC c) s u ∈ E ∧
      syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum) :
    let Y := F.image (Nat.iterate (syrOddStepC c) s)
    (F.card : ℝ) ≤ 230 * (2 : ℝ) ^ m * ∑ y ∈ Y, (1 : ℝ) / (y : ℝ) ∧
    (F.card : ℝ) ≤ 230 * (2 : ℝ) ^ m * logWeight E (2 ^ m - 1) := by
  intro Y
  have hc_pos : 1 ≤ c := by omega
  have hpart : F ⊆ Y.biUnion (fun y => F.filter (fun u => Nat.iterate (syrOddStepC c) s u = y)) := by
    intro u hu
    rw [Finset.mem_biUnion]
    exact ⟨Nat.iterate (syrOddStepC c) s u, Finset.mem_image.mpr ⟨u, hu, rfl⟩,
      Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
  have hfib_y : ∀ y ∈ Y,
      ((F.filter (fun u => Nat.iterate (syrOddStepC c) s u = y)).card : ℝ) ≤
        230 * (2 : ℝ) ^ m * ((1 : ℝ) / (y : ℝ)) := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨u₀, hu₀, rfl⟩
    have hu₀_sh := hF_sub hu₀
    rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu₀_sh
    have hu₀_pos : 1 ≤ u₀ := le_trans (Nat.one_le_pow _ _ (by decide)) hu₀_sh.1.1
    have hy_odd : (Nat.iterate (syrOddStepC c) s u₀) % 2 = 1 :=
      iterate_syrOddStepC_odd c s u₀ hu₀_pos hu₀_sh.2
    obtain ⟨hk_lo, hkm, _, _⟩ := hF_good u₀ hu₀
    set y := Nat.iterate (syrOddStepC c) s u₀
    set k := Nat.log 2 y
    have hy_pos : 0 < y := by
      by_contra h0; have hy0 : y = 0 := by omega
      dsimp only [k] at hk_lo; rw [hy0, Nat.log_zero_right] at hk_lo; omega
    have hy_sh : y ∈ oddDyadicShell (k + 1) := by
      rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico, Nat.add_sub_cancel]
      exact ⟨⟨Nat.pow_log_le_self 2 hy_pos.ne', Nat.lt_pow_succ_log_self (by decide : 1 < 2) y⟩, hy_odd⟩
    have hc_k : 16 * c ≤ 2 ^ (k - 1) := sixteen_mul_le_two_pow_of_log_le hc_pos hk_lo
    have hjoint := (syracuse_joint_across_sum_pointwise_fiber_bound_odd_c
      hc_odd hc3 m s k y (by omega) hc_k hkm hs hy_sh).2
    have hsub_y : F.filter (fun u => Nat.iterate (syrOddStepC c) s u = y) ⊆
        (oddDyadicShell (m + 1)).filter (fun u =>
          Nat.iterate (syrOddStepC c) s u = y ∧
          syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum) := by
      intro u hu; rw [Finset.mem_filter] at hu ⊢
      exact ⟨hF_sub hu.1, hu.2, (hF_good u hu.1).2.2.2⟩
    have hcard_nat : (F.filter (fun u => Nat.iterate (syrOddStepC c) s u = y)).card ≤ 115 * 2 ^ (m - k) :=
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
    have hcard_R : ((F.filter (fun u => Nat.iterate (syrOddStepC c) s u = y)).card : ℝ) ≤
        115 * (2 : ℝ) ^ (m - k) := by exact_mod_cast hcard_nat
    calc ((F.filter (fun u => Nat.iterate (syrOddStepC c) s u = y)).card : ℝ)
        ≤ 115 * (2 * (2 : ℝ) ^ m * ((1 : ℝ) / (y : ℝ))) :=
          hcard_R.trans (mul_le_mul_of_nonneg_left h2mk_R (by norm_num))
      _ = 230 * (2 : ℝ) ^ m * ((1 : ℝ) / (y : ℝ)) := by ring
  have h1 : (F.card : ℝ) ≤ 230 * (2 : ℝ) ^ m * ∑ y ∈ Y, (1 : ℝ) / (y : ℝ) := by
    calc (F.card : ℝ) ≤ ∑ y ∈ Y, ((F.filter (fun u => Nat.iterate (syrOddStepC c) s u = y)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hpart).trans Finset.card_biUnion_le
      _ ≤ ∑ y ∈ Y, 230 * (2 : ℝ) ^ m * ((1 : ℝ) / (y : ℝ)) := Finset.sum_le_sum hfib_y
      _ = 230 * (2 : ℝ) ^ m * ∑ y ∈ Y, (1 : ℝ) / (y : ℝ) := (Finset.mul_sum _ _ _).symm
  have hY_sub : Y ⊆ (Finset.Ico 1 (2 ^ m - 1 + 1)).filter (· ∈ E) := by
    intro y hy; rw [Finset.mem_image] at hy; rcases hy with ⟨u, hu, rfl⟩
    obtain ⟨hk_lo, hkm, hyE, _⟩ := hF_good u hu
    have hy_pos : 1 ≤ Nat.iterate (syrOddStepC c) s u := by
      by_contra h0; have hz : Nat.iterate (syrOddStepC c) s u = 0 := by omega
      rw [hz, Nat.log_zero_right] at hk_lo; omega
    have hy_lt : Nat.iterate (syrOddStepC c) s u < 2 ^ m :=
      (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by omega : Nat.iterate (syrOddStepC c) s u ≠ 0)).mp hkm
    have h2m1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨hy_pos, by omega⟩, hyE⟩
  have hlogW : ∑ y ∈ Y, (1 : ℝ) / (y : ℝ) ≤ logWeight E (2 ^ m - 1) := by
    unfold logWeight; rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg hY_sub fun _ _ _ => by positivity
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left hlogW (by positivity))⟩

/-! ## 3. Odd-`c` Disjoint-Window Geometry & Step-Budget Closure -/

lemma tbTaubC_window_disjoint_y {c m j₁ j₂ s₁ s₂ u₁ u₂ : ℕ}
    (hc_pos : 1 ≤ c) (hm : 2 ^ 24 ≤ m) (hc_m : 8 * (Nat.log 2 c + 6) ≤ m)
    (_hj₁ : j₁ < taubL m) (hj₂ : j₂ < taubL m) (hjlt : j₁ < j₂)
    (hs₁ : s₁ ∈ Finset.Icc (m / 8 + j₁ * taubDelta m) (m / 8 + j₁ * taubDelta m + taubW m))
    (hs₂ : s₂ ∈ Finset.Icc (m / 8 + j₂ * taubDelta m) (m / 8 + j₂ * taubDelta m + taubW m))
    (hu₁ : u₁ ∈ oddDyadicShell (m + 1)) (hu₂ : u₂ ∈ oddDyadicShell (m + 1))
    (hS₁ : 2 * s₁ - taubBmax m ≤ (syrHalvingTupleC c s₁ u₁).sum ∧
      (syrHalvingTupleC c s₁ u₁).sum ≤ 2 * s₁ + taubBmax m)
    (hS₂ : 2 * s₂ - taubBmax m ≤ (syrHalvingTupleC c s₂ u₂).sum ∧
      (syrHalvingTupleC c s₂ u₂).sum ≤ 2 * s₂ + taubBmax m)
    (hC₂ : syracuseTupleC (syrHalvingTupleC c s₂ u₂) < 16 * 2 ^ (syrHalvingTupleC c s₂ u₂).sum) :
    Nat.log 2 (Nat.iterate (syrOddStepC c) s₂ u₂) < Nat.log 2 (Nat.iterate (syrOddStepC c) s₁ u₁) := by
  obtain ⟨_, _, _, hB_le, _, _, _, _, _⟩ := taub_param_bounds m hm
  rw [Finset.mem_Icc] at hs₁ hs₂
  rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu₁ hu₂
  have hu₁_pos : 1 ≤ u₁ := le_trans (Nat.one_le_pow _ _ (by decide)) hu₁.1.1
  have hu₂_pos : 1 ≤ u₂ := le_trans (Nat.one_le_pow _ _ (by decide)) hu₂.1.1
  have haff₁ := syracuse_tuple_affine_eq_c c s₁ u₁ hu₁_pos
  have haff₂ := syracuse_tuple_affine_eq_c c s₂ u₂ hu₂_pos
  set S₁ := (syrHalvingTupleC c s₁ u₁).sum
  set S₂ := (syrHalvingTupleC c s₂ u₂).sum
  set y₁ := Nat.iterate (syrOddStepC c) s₁ u₁
  set y₂ := Nat.iterate (syrOddStepC c) s₂ u₂
  have hs_gap : 5 * (taubBmax m + 3) ≤ s₂ - s₁ := by
    have h2 : m / 8 + (j₁ + 1) * taubDelta m ≤ s₂ :=
      le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hjlt) _) hs₂.1
    rw [Nat.add_one_mul] at h2
    have hdef : taubDelta m = taubW m + 5 * (taubBmax m + 3) := rfl
    have h3 : s₁ + 5 * (taubBmax m + 3) ≤
        m / 8 + j₁ * taubDelta m + (taubW m + 5 * (taubBmax m + 3)) := by omega
    rw [← hdef] at h3; omega
  have h_y₁_lb : 3 ^ s₁ * 2 ^ m ≤ 2 ^ (2 * s₁ + taubBmax m) * y₁ :=
    calc 3 ^ s₁ * 2 ^ m ≤ 3 ^ s₁ * u₁ := Nat.mul_le_mul_left _ hu₁.1.1
      _ ≤ 3 ^ s₁ * u₁ + syracuseTupleCC c (syrHalvingTupleC c s₁ u₁) := Nat.le_add_right _ _
      _ = 2 ^ S₁ * y₁ := haff₁.symm
      _ ≤ 2 ^ (2 * s₁ + taubBmax m) * y₁ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hS₁.2)
  have h16c_S₂ : 16 * c * 2 ^ S₂ ≤ 3 ^ s₂ * 2 ^ m := by
    have hS₂_m : S₂ + (Nat.log 2 c + 5) ≤ m := by
      have hLd : (j₂ + 1) * taubDelta m ≤ taubL m * taubDelta m := Nat.mul_le_mul_right _ hj₂
      have hLm' : taubL m * taubDelta m ≤ m / 4 := Nat.div_mul_le_self _ _
      change taubL m * taubDelta m ≤ m / 4 at hLm'
      have hW_le : taubW m ≤ taubDelta m := by dsimp [taubDelta]; omega
      rw [Nat.add_one_mul] at hLd; omega
    have h16c : 16 * c ≤ 2 ^ (Nat.log 2 c + 5) :=
      sixteen_mul_le_two_pow_of_log_le hc_pos (le_refl (Nat.log 2 c + 6))
    calc 16 * c * 2 ^ S₂ ≤ 2 ^ (Nat.log 2 c + 5) * 2 ^ S₂ := Nat.mul_le_mul_right _ h16c
      _ = 2 ^ (S₂ + (Nat.log 2 c + 5)) := by rw [← pow_add, add_comm]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hS₂_m
      _ ≤ 3 ^ s₂ * 2 ^ m := Nat.le_mul_of_pos_left _ (by positivity)
  have hC₂_c : syracuseTupleCC c (syrHalvingTupleC c s₂ u₂) < 16 * c * 2 ^ S₂ := by
    unfold syracuseTupleCC; have := Nat.mul_lt_mul_of_pos_left hC₂ hc_pos; linarith
  have h_y₂_ub : 2 ^ (2 * s₂) * y₂ < 3 * 2 ^ taubBmax m * 3 ^ s₂ * 2 ^ m := by
    have h3u₂ : 3 ^ s₂ * u₂ < 2 * (3 ^ s₂ * 2 ^ m) := by
      have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      have := Nat.mul_lt_mul_of_pos_left hu₂.1.2 (by positivity : 0 < 3 ^ s₂)
      rw [h2m1] at this; linarith
    have h2Sy₂ : 2 ^ S₂ * y₂ < 3 * (3 ^ s₂ * 2 ^ m) := by linarith [haff₂, hC₂_c, h16c_S₂, h3u₂]
    have h2B_le : 2 ^ (2 * s₂) ≤ 2 ^ taubBmax m * 2 ^ S₂ := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega : 2 * s₂ ≤ taubBmax m + S₂)
    calc 2 ^ (2 * s₂) * y₂ ≤ (2 ^ taubBmax m * 2 ^ S₂) * y₂ := Nat.mul_le_mul_right _ h2B_le
      _ = 2 ^ taubBmax m * (2 ^ S₂ * y₂) := by ring
      _ < 2 ^ taubBmax m * (3 * (3 ^ s₂ * 2 ^ m)) := Nat.mul_lt_mul_of_pos_left h2Sy₂ (by positivity)
      _ = 3 * 2 ^ taubBmax m * 3 ^ s₂ * 2 ^ m := by ring
  have hmul_comb : 3 ^ s₁ * 2 ^ (2 * s₂) * y₂ <
      3 * 2 ^ (2 * taubBmax m) * 3 ^ s₂ * 2 ^ (2 * s₁) * y₁ :=
    calc 3 ^ s₁ * 2 ^ (2 * s₂) * y₂ = 3 ^ s₁ * (2 ^ (2 * s₂) * y₂) := by ring
      _ < 3 ^ s₁ * (3 * 2 ^ taubBmax m * 3 ^ s₂ * 2 ^ m) := Nat.mul_lt_mul_of_pos_left h_y₂_ub (by positivity)
      _ = 3 * 2 ^ taubBmax m * 3 ^ s₂ * (3 ^ s₁ * 2 ^ m) := by ring
      _ ≤ 3 * 2 ^ taubBmax m * 3 ^ s₂ * (2 ^ (2 * s₁ + taubBmax m) * y₁) := Nat.mul_le_mul_left _ h_y₁_lb
      _ = 3 * 2 ^ (2 * taubBmax m) * 3 ^ s₂ * 2 ^ (2 * s₁) * y₁ := by
          rw [show 2 * taubBmax m = taubBmax m + taubBmax m by omega, pow_add, pow_add]; ring
  have hcancel : 2 ^ (2 * (s₂ - s₁)) * y₂ < 3 * 2 ^ (2 * taubBmax m) * 3 ^ (s₂ - s₁) * y₁ := by
    have hL_eq : 3 ^ s₁ * 2 ^ (2 * s₂) * y₂ =
        (3 ^ s₁ * 2 ^ (2 * s₁)) * (2 ^ (2 * (s₂ - s₁)) * y₂) := by
      rw [show 2 * s₂ = 2 * (s₂ - s₁) + 2 * s₁ by omega, pow_add]; ring
    have hR_eq : 3 * 2 ^ (2 * taubBmax m) * 3 ^ s₂ * 2 ^ (2 * s₁) * y₁ =
        (3 ^ s₁ * 2 ^ (2 * s₁)) * (3 * 2 ^ (2 * taubBmax m) * 3 ^ (s₂ - s₁) * y₁) := by
      conv_lhs => rw [show s₂ = (s₂ - s₁) + s₁ by omega, pow_add]
      ring
    rw [hL_eq, hR_eq] at hmul_comb
    exact Nat.lt_of_mul_lt_mul_left hmul_comb
  have hgap2 : 2 * (3 * 2 ^ (2 * taubBmax m) * 3 ^ (s₂ - s₁)) ≤ 2 ^ (2 * (s₂ - s₁)) := by
    have h3_le : 2 * (3 * 2 ^ (2 * taubBmax m)) ≤ 2 ^ (2 * (taubBmax m + 3)) :=
      calc 2 * (3 * 2 ^ (2 * taubBmax m))
          = 6 * 2 ^ (2 * taubBmax m) := by ring
        _ ≤ 2 ^ 6 * 2 ^ (2 * taubBmax m) := Nat.mul_le_mul_right _ (by decide)
        _ = 2 ^ (2 * (taubBmax m + 3)) := by rw [← pow_add]; congr 1; omega
    calc 2 * (3 * 2 ^ (2 * taubBmax m) * 3 ^ (s₂ - s₁))
        = 3 ^ (s₂ - s₁) * (2 * (3 * 2 ^ (2 * taubBmax m))) := by ring
      _ ≤ 3 ^ (s₂ - s₁) * 2 ^ (2 * (taubBmax m + 3)) := Nat.mul_le_mul_left _ h3_le
      _ ≤ 2 ^ (2 * (s₂ - s₁)) := taub_three_five_gap (s₂ - s₁) (taubBmax m + 3) hs_gap
  have h_y2_lt_y1 : 2 * y₂ ≤ y₁ := Nat.le_of_mul_le_mul_left
    (calc 2 ^ (2 * (s₂ - s₁)) * (2 * y₂) = 2 * (2 ^ (2 * (s₂ - s₁)) * y₂) := by ring
      _ ≤ 2 * (3 * 2 ^ (2 * taubBmax m) * 3 ^ (s₂ - s₁) * y₁) := Nat.mul_le_mul_left 2 hcancel.le
      _ = (2 * (3 * 2 ^ (2 * taubBmax m) * 3 ^ (s₂ - s₁))) * y₁ := by ring
      _ ≤ 2 ^ (2 * (s₂ - s₁)) * y₁ := Nat.mul_le_mul_right y₁ hgap2) (by positivity)
  have hy₂_pos : 0 < y₂ := Nat.pos_of_mul_pos_left (by rw [haff₂]; positivity : 0 < 2 ^ S₂ * y₂)
  have hpow_y1 : 2 ^ (Nat.log 2 y₂ + 1) ≤ y₁ := by
    have hle2 : 2 ^ Nat.log 2 y₂ ≤ y₂ := Nat.pow_log_le_self 2 hy₂_pos.ne'
    rw [pow_succ']; omega
  have hy1_pos : 0 < y₁ := lt_of_lt_of_le (by positivity) hpow_y1
  have hk_le : Nat.log 2 y₂ + 1 ≤ Nat.log 2 y₁ :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) hy1_pos.ne').mpr hpow_y1
  omega

lemma tbTaubC_step_budget_and_image_in_E {c : ℕ} (hc_odd : c % 2 = 1)
    (f : ℕ → ℝ) (hf : Monotone f) (α : ℝ) (hα : ergodicGamma < α) :
    ∃ m₀ : ℕ, 2 ^ 24 ≤ m₀ ∧ 8 * (Nat.log 2 c + 6) ≤ m₀ ∧ ∀ m ≥ m₀,
      ∀ s ∈ Finset.Icc (m / 8) (m / 8 + m / 4),
      ∀ u ∈ oddDyadicShell (m + 1),
        u ∈ collatzTimeBoundedExceptionalSetC c f (fun n => Nat.floor (α * (Nat.log 2 n : ℝ))) →
        2 * s - taubBmax m ≤ (syrHalvingTupleC c s u).sum →
        (syrHalvingTupleC c s u).sum ≤ 2 * s + taubBmax m →
        syracuseTupleC (syrHalvingTupleC c s u) < 16 * 2 ^ (syrHalvingTupleC c s u).sum →
        Nat.log 2 c + 6 ≤ Nat.log 2 (Nat.iterate (syrOddStepC c) s u) ∧
        Nat.log 2 (Nat.iterate (syrOddStepC c) s u) < m ∧
        Nat.iterate (syrOddStepC c) s u ∈
          collatzTimeBoundedExceptionalSetC c f (fun n => Nat.floor (α * (Nat.log 2 n : ℝ))) := by
  have hc_pos : 1 ≤ c := by omega
  let ε : ℝ := α - ergodicGamma
  have hε : 0 < ε := sub_pos.mpr hα
  let gap : ℝ := 2 - Real.log 3 / Real.log 2
  have hgap_lo : (2 : ℝ) / 5 < gap := erg_gamma_bounds.2.2.1
  have hgap_pos : 0 < gap := lt_trans (by norm_num) hgap_lo
  have hα_nn : 0 ≤ α := by linarith [erg_gamma_bounds.1]
  let M_req : ℕ := max 25 (Nat.ceil (20 * (1 + α) / (ε * gap)) + 1)
  obtain ⟨m₁, hm1_24, hm1_div⟩ := tbTaub_mdiv_eventually_ge M_req
  let m₀ : ℕ := max m₁ (max (Nat.ceil (200 * (1 + α) / (ε * gap)) + 4096) (8 * (Nat.log 2 c + 6) + 4096))
  refine ⟨m₀, le_trans hm1_24 (le_max_left _ _),
    le_trans (by omega) (le_trans (le_max_right _ _) (le_max_right _ _)), ?_⟩
  intro m hm s hs u hu_sh hu_E hS_lo hS_hi hC_lt
  have hm24 : 2 ^ 24 ≤ m := le_trans hm1_24 (le_trans (le_max_left _ _) hm)
  have hm_m1 : m₁ ≤ m := le_trans (le_max_left _ _) hm
  have hc_m : 8 * (Nat.log 2 c + 6) ≤ m :=
    le_trans (by omega) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hm))
  have hMdiv : M_req ≤ taubMdiv m := hm1_div m hm_m1
  obtain ⟨_, _, _, hB_le, _, _, _, _, _⟩ := taub_param_bounds m hm24
  rw [Finset.mem_Icc] at hs
  have hu_sh_mem := hu_sh
  rw [oddDyadicShell, Finset.mem_filter, Finset.mem_Ico] at hu_sh_mem
  have hu_pos : 1 ≤ u := le_trans (Nat.one_le_pow _ _ (by decide)) hu_sh_mem.1.1
  set S := (syrHalvingTupleC c s u).sum
  set y := Nat.iterate (syrOddStepC c) s u
  have haff := syracuse_tuple_affine_eq_c c s u hu_pos
  have h3s_4_S : 4 * 3 ^ s ≤ 2 ^ S := by
    have h3s_le := three_pow_le_two_pow_eight_fifths s
    have hS_ge : 8 * (s / 5) + 9 ≤ S := by omega
    calc 4 * 3 ^ s ≤ 2 ^ 2 * 2 ^ (8 * (s / 5) + 7) := Nat.mul_le_mul_left 4 h3s_le
      _ = 2 ^ (8 * (s / 5) + 9) := by rw [← pow_add, show 2 + (8 * (s / 5) + 7) = 8 * (s / 5) + 9 by omega]
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by decide) hS_ge
  have h16c_le : 16 * c ≤ 2 ^ (m - 1) :=
    (sixteen_mul_le_two_pow_of_log_le hc_pos (le_refl (Nat.log 2 c + 6))).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hC_c : syracuseTupleCC c (syrHalvingTupleC c s u) < 16 * c * 2 ^ S := by
    unfold syracuseTupleCC; have := Nat.mul_lt_mul_of_pos_left hC_lt hc_pos; linarith
  have hy_lt_m : y < 2 ^ m := by
    have hmul : 2 ^ S * y < 2 ^ S * 2 ^ m := by
      have h3u : 3 ^ s * u < 2 * (3 ^ s * 2 ^ m) := by
        have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        have := Nat.mul_lt_mul_of_pos_left hu_sh_mem.1.2 (by positivity : 0 < 3 ^ s)
        rw [h2m1] at this; linarith
      have hm_split : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
      have hterm1 : 2 * (3 ^ s * 2 ^ m) ≤ 2 ^ S * 2 ^ (m - 1) :=
        calc 2 * (3 ^ s * 2 ^ m) = 2 * (3 ^ s * (2 * 2 ^ (m - 1))) := by rw [hm_split]
          _ = (4 * 3 ^ s) * 2 ^ (m - 1) := by ring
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
      _ ≤ 3 ^ s * u := Nat.mul_le_mul_left _ hu_sh_mem.1.1
      _ ≤ 3 ^ s * u + syracuseTupleCC c (syrHalvingTupleC c s u) := Nat.le_add_right _ _
      _ = 2 ^ S * y := haff.symm) (by positivity)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_ge_c
  set k := Nat.log 2 y
  have hk_lo : Nat.log 2 c + 6 ≤ k := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hy_pos.ne').mpr hy_ge_c
  have hkm : k < m := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hy_pos.ne').mpr hy_lt_m
  have hk_log : S + Nat.floor (α * (k : ℝ)) ≤ Nat.floor (α * (m : ℝ)) := by
    have hl2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have h16c_S : 16 * c * 2 ^ S ≤ 3 ^ s * 2 ^ m :=
      calc 16 * c * 2 ^ S ≤ 2 ^ (Nat.log 2 c + 5) * 2 ^ S :=
            Nat.mul_le_mul_right _ (sixteen_mul_le_two_pow_of_log_le hc_pos (le_refl _))
        _ = 2 ^ (S + (Nat.log 2 c + 5)) := by rw [← pow_add, add_comm]
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 3 ^ s * 2 ^ m := Nat.le_mul_of_pos_left _ (by positivity)
    have h2k_le : 2 ^ k * 2 ^ S ≤ 3 * (3 ^ s * 2 ^ m) := by
      have h3u : 3 ^ s * u < 2 * (3 ^ s * 2 ^ m) := by
        have h2m1 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
        have := Nat.mul_lt_mul_of_pos_left hu_sh_mem.1.2 (by positivity : 0 < 3 ^ s)
        rw [h2m1] at this; linarith
      have h2Sy : 2 ^ S * y < 3 * (3 ^ s * 2 ^ m) := by linarith [haff, h3u, hC_c, h16c_S]
      calc 2 ^ k * 2 ^ S = 2 ^ S * 2 ^ k := by ring
        _ ≤ 2 ^ S * y := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hy_pos.ne')
        _ ≤ 3 * (3 ^ s * 2 ^ m) := h2Sy.le
    have hkS_R : (k : ℝ) + (S : ℝ) ≤ (m : ℝ) + (Real.log 3 / Real.log 2) * ((s : ℝ) + 1) := by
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
      have h1 : (3 * m / 8) / taubMdiv m ≤ (3 * s + 2) / M_req :=
        le_trans (Nat.div_le_div_right (by omega : 3 * m / 8 ≤ 3 * s + 2))
          (Nat.div_le_div_left hMdiv (by dsimp [M_req]; omega))
      dsimp [taubBmax]; omega
    have hB_R : (taubBmax m : ℝ) ≤ (3 * (s : ℝ) + 2) / (M_req : ℝ) + 1 := by
      have h1 : (taubBmax m : ℝ) ≤ (((3 * s + 2) / M_req : ℕ) : ℝ) + 1 := by exact_mod_cast hB_s
      have h2 : (((3 * s + 2) / M_req : ℕ) : ℝ) ≤ (3 * (s : ℝ) + 2) / (M_req : ℝ) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (M_req : ℝ))]
        exact_mod_cast Nat.div_mul_le_self (3 * s + 2) M_req
      linarith
    have hk_R : (k : ℝ) ≤ (m : ℝ) - gap * (s : ℝ) + (taubBmax m : ℝ) + 2 := by
      have hR : 2 * (s : ℝ) ≤ (S : ℝ) + (taubBmax m : ℝ) := by exact_mod_cast (by omega : 2 * s ≤ S + taubBmax m)
      have hL32_lt2 : Real.log 3 / Real.log 2 < 2 := by linarith [erg_log2_3_bounds.2]
      have hsp : (Real.log 3 / Real.log 2) * ((s : ℝ) + 1) =
          (Real.log 3 / Real.log 2) * (s : ℝ) + Real.log 3 / Real.log 2 := by ring
      dsimp [gap]; linarith
    have hα_pos : 0 < 1 + α := by linarith [erg_gamma_bounds.1]
    have hs_ge_cut : 25 * (1 + α) / (ε * gap) ≤ (s : ℝ) := by
      have hm_ceil : Nat.ceil (200 * (1 + α) / (ε * gap)) + 8 ≤ m := by
        have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hm); omega
      have h1 : (Nat.ceil (200 * (1 + α) / (ε * gap)) : ℝ) + 8 ≤ (m : ℝ) := by exact_mod_cast hm_ceil
      have hms : (m : ℝ) ≤ 8 * (s : ℝ) + 7 := by exact_mod_cast (by omega : m ≤ 8 * s + 7)
      have h8 : 8 * (25 * (1 + α) / (ε * gap)) = 200 * (1 + α) / (ε * gap) := by ring
      linarith [Nat.le_ceil (200 * (1 + α) / (ε * gap))]
    have hM_ge : 20 * (1 + α) / (ε * gap) ≤ (M_req : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [M_req]; omega))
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
        nlinarith [mul_le_mul_of_nonneg_left h1 hα_pos.le]
      have h_lin : 3 * ((1 + α) * ((s : ℝ) * (ε * gap / (20 * (1 + α))))) =
          (3 / 20 : ℝ) * (ε * gap * (s : ℝ)) := by field_simp
      have h_25 : 25 * (1 + α) ≤ ε * gap * (s : ℝ) := by
        linarith [(div_le_iff₀ (mul_pos hε hgap_pos)).mp hs_ge_cut]
      linarith
    have hgam_gap : ergodicGamma * gap = 2 := by
      unfold ergodicGamma; change (2 / gap) * gap = 2; exact div_mul_cancel₀ _ hgap_pos.ne'
    have hmul := mul_le_mul_of_nonneg_left hk_R hα_nn
    have hS_ub : (S : ℝ) ≤ 2 * (s : ℝ) + (taubBmax m : ℝ) := by exact_mod_cast hS_hi
    have hrew : α * ((m : ℝ) - gap * (s : ℝ) + (taubBmax m : ℝ) + 2) =
        α * (m : ℝ) - 2 * (s : ℝ) - ε * gap * (s : ℝ) + α * (taubBmax m : ℝ) + 2 * α := by
      have hα_eq : α = ergodicGamma + ε := by dsimp [ε]; ring
      calc α * ((m : ℝ) - gap * (s : ℝ) + (taubBmax m : ℝ) + 2)
          = α * (m : ℝ) - ((ergodicGamma + ε) * gap) * (s : ℝ) + α * (taubBmax m : ℝ) + 2 * α := by
            rw [← hα_eq]; ring
        _ = α * (m : ℝ) - (ergodicGamma * gap) * (s : ℝ) - ε * gap * (s : ℝ) +
            α * (taubBmax m : ℝ) + 2 * α := by ring
        _ = α * (m : ℝ) - 2 * (s : ℝ) - ε * gap * (s : ℝ) + α * (taubBmax m : ℝ) + 2 * α := by
            rw [hgam_gap]
    refine Nat.le_floor ?_
    rw [Nat.cast_add S]; linarith [Nat.floor_le (mul_nonneg hα_nn (Nat.cast_nonneg k))]
  have hy_E : y ∈ collatzTimeBoundedExceptionalSetC c f (fun n => Nat.floor (α * (Nat.log 2 n : ℝ))) := by
    refine ⟨hy_pos, fun t_y ht_y => ?_⟩
    have hm_log : Nat.log 2 u = m := Nat.log_eq_of_pow_le_of_lt_pow hu_sh_mem.1.1 hu_sh_mem.1.2
    have ht_y' : t_y ≤ Nat.floor (α * (k : ℝ)) := ht_y
    have hstep := hu_E.2 (t_y + S) (by dsimp only; rw [hm_log]; omega)
    have hiter : Nat.iterate (collatzShortcutC c) (t_y + S) u =
        Nat.iterate (collatzShortcutC c) t_y y := by
      rw [Function.iterate_add_apply, show S = (syrHalvingTupleC c s u).sum from rfl,
        iterate_collatzShortcutC_halvingTupleC_sum hc_odd s u hu_pos hu_sh_mem.2]
    rw [hiter] at hstep; linarith [hf (lt_of_lt_of_le hy_lt_m hu_sh_mem.1.1).le]
  exact ⟨hk_lo, hkm, hy_E⟩

end PostTaoBridge.OddCTimeBoundedTauberianBase

/- APAF Bioinformatics | OddCTimeBoundedTauberianBase.lean | Approved | 2026-12-26 -/
