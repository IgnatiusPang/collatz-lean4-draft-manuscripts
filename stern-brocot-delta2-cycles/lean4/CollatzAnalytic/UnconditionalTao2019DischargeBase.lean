/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.NumberTheory.Harmonic.Bounds
import CollatzLean.SyracuseCore
import CollatzSynthesis.DensityAndOrbitMin
import CollatzSynthesis.TaoTheorem13Harmonic
import CollatzSynthesis.UnconditionalNaturalDensityOne
import CollatzAnalytic.Tier3CNoSkippingValleyLadder
import CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
import CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
import CollatzAnalytic.AdaptiveModThreePowKirchhoffTaoCascadeCore

/-!
# Unconditional Tao (2019) & Remark 1.16 Floor Discharge (Base)

Extracted Sections 1 to 3 for `UnconditionalTao2019DischargeAndTier3CCascadeCore` (same namespace
for exact API parity): standard Collatz vs shortcut minimum equivalence, harmonic/natural count
bridges, and unconditional Tao (2019) & Remark 1.16 floor discharge.
-/

namespace CollatzAnalytic.UnconditionalTao2019DischargeAndTier3CCascadeCore

open Filter
open scoped BigOperators Classical Topology
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.HighFloorUnboundedPigeonholePackingCore
open CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.ConstantBandSliceExtinctionCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.AdaptiveModThreePowKirchhoffTaoCascadeCore

/-! ## 1. Standard Collatz vs Shortcut Orbit Minimum Equivalence -/

private lemma shortcutStep_eq_collatz_one_or_two (n : ℕ) :
    shortcutStep n = CollatzLean.collatzStep n ∨
      shortcutStep n = CollatzLean.collatzStep (CollatzLean.collatzStep n) := by
  unfold shortcutStep CollatzLean.collatzStep
  by_cases he : n % 2 = 0
  · left; simp [he]
  · right
    have hev : (3 * n + 1) % 2 = 0 := by omega
    simp [he, hev]

private lemma exists_collatz_eq_iterShortcut :
    ∀ k n : ℕ, ∃ j : ℕ, CollatzLean.iterCollatz j n = iterShortcut k n
  | 0, n => ⟨0, rfl⟩
  | k + 1, n => by
      obtain ⟨j, hj⟩ := exists_collatz_eq_iterShortcut k (shortcutStep n)
      rcases shortcutStep_eq_collatz_one_or_two n with h1 | h2
      · refine ⟨1 + j, ?_⟩
        rw [CollatzLean.iterCollatz_add]
        simp [CollatzLean.iterCollatz, ← h1, iterShortcut, hj]
      · refine ⟨2 + j, ?_⟩
        rw [CollatzLean.iterCollatz_add]
        simp [CollatzLean.iterCollatz, ← h2, iterShortcut, hj]

private lemma exists_iterShortcut_le_collatz :
    ∀ j : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, iterShortcut k n ≤ CollatzLean.iterCollatz j n
  | 0, n, _ => ⟨0, le_rfl⟩
  | 1, n, _ => by
      by_cases he : n % 2 = 0
      · refine ⟨1, ?_⟩
        have hsc : shortcutStep n = n / 2 := by unfold shortcutStep; simp [he]
        have hcol : CollatzLean.collatzStep n = n / 2 := by unfold CollatzLean.collatzStep; simp [he]
        simp [iterShortcut, CollatzLean.iterCollatz, hsc, hcol]
      · refine ⟨0, ?_⟩
        have hcol : CollatzLean.collatzStep n = 3 * n + 1 := by unfold CollatzLean.collatzStep; simp [he]
        simp [iterShortcut, CollatzLean.iterCollatz, hcol]
        omega
  | j + 2, n, hn => by
      by_cases he : n % 2 = 0
      · have hsc : shortcutStep n = n / 2 := by unfold shortcutStep; simp [he]
        have hcol : CollatzLean.collatzStep n = n / 2 := by unfold CollatzLean.collatzStep; simp [he]
        have hpos : 1 ≤ shortcutStep n := by rw [hsc]; omega
        obtain ⟨k, hk⟩ := exists_iterShortcut_le_collatz (j + 1) (shortcutStep n) hpos
        refine ⟨k + 1, ?_⟩
        have hstep : CollatzLean.iterCollatz (j + 2) n =
            CollatzLean.iterCollatz (j + 1) (shortcutStep n) := by
          simp [CollatzLean.iterCollatz, hsc, hcol]
        simpa [iterShortcut, hstep] using hk
      · have hsc : shortcutStep n = (3 * n + 1) / 2 := by unfold shortcutStep; simp [he]
        have hcol1 : CollatzLean.collatzStep n = 3 * n + 1 := by unfold CollatzLean.collatzStep; simp [he]
        have hev : (3 * n + 1) % 2 = 0 := by omega
        have hcol2 : CollatzLean.collatzStep (CollatzLean.collatzStep n) = shortcutStep n := by
          rw [hcol1]; unfold CollatzLean.collatzStep; simp [hev, hsc]
        have hpos : 1 ≤ shortcutStep n := by rw [hsc]; omega
        obtain ⟨k, hk⟩ := exists_iterShortcut_le_collatz j (shortcutStep n) hpos
        refine ⟨k + 1, ?_⟩
        have hstep : CollatzLean.iterCollatz (j + 2) n = CollatzLean.iterCollatz j (shortcutStep n) := by
          simpa [CollatzLean.iterCollatz] using congrArg (CollatzLean.iterCollatz j) hcol2
        simpa [iterShortcut, hstep] using hk

/-- Exact equivalence between `CollatzMinBound M n` (`∀ k, M < iterShortcut k n`) and
`M < CollatzSynthesis.collatzMin n` for every positive integer `n ≥ 1`. -/
theorem collatzMinBound_iff_lt_collatzMin {M n : ℕ} (hn : 1 ≤ n) :
    CollatzMinBound M n ↔ M < CollatzSynthesis.collatzMin n := by
  constructor
  · intro hbound
    obtain ⟨j, hj⟩ := CollatzSynthesis.collatzMin_attained n
    obtain ⟨k, hk⟩ := exists_iterShortcut_le_collatz j n hn
    rw [← hj]
    exact lt_of_lt_of_le (hbound k) hk
  · intro hlt k
    obtain ⟨j, hj⟩ := exists_collatz_eq_iterShortcut k n
    have hmin_le := CollatzSynthesis.collatzMin_le_iter j n
    rw [hj] at hmin_le
    exact lt_of_lt_of_le hlt hmin_le

/-! ## 2. Harmonic Weight, Natural Counting, & Logarithmic Bound Bridges -/

/-- Exact equality between `logHarmonicSum P X` and the `ℝ`-cast of
`CollatzSynthesis.logWeight P X`. -/
theorem logHarmonicSum_eq_logWeight_cast (P : ℕ → Prop) [DecidablePred P] (X : ℕ) :
    logHarmonicSum P X = (CollatzSynthesis.logWeight P X : ℝ) := by
  unfold logHarmonicSum CollatzSynthesis.logWeight
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnX⟩
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb heq
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hb1 := (Finset.mem_Icc.mp hb).1
    omega
  · intro i hi
    have hi_lt := Finset.mem_range.mp hi
    exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub]
    by_cases hP : P n
    · simp only [hP, ↓reduceIte, Rat.cast_inv, one_div]
      congr 1
      rw [show ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) by exact_mod_cast hsub, Rat.cast_natCast]
    · simp [hP]

/-- Exact equality between `seedReachCount P X` and `CollatzSynthesis.natCount P X`. -/
theorem seedReachCount_eq_natCount (P : ℕ → Prop) [DecidablePred P] (X : ℕ) :
    seedReachCount P X = CollatzSynthesis.natCount P X := by
  unfold seedReachCount CollatzSynthesis.natCount
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
  · intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnX⟩
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb heq
    have ha1 := (Finset.mem_Icc.mp ha).1
    have hb1 := (Finset.mem_Icc.mp hb).1
    omega
  · intro i hi
    have hi_lt := Finset.mem_range.mp hi
    exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub]
    by_cases hP : P n <;> simp [hP]

/-- Clean real upper bound `(harmonic X : ℝ) ≤ 2 * Real.log (X : ℝ)` for every `X ≥ 3`. -/
theorem harmonic_le_two_mul_log {X : ℕ} (hX : 3 ≤ X) :
    (harmonic X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
  have h1 : (harmonic X : ℝ) ≤ 1 + Real.log (X : ℝ) := harmonic_le_one_add_log X
  have hlog3 : 1 < Real.log (3 : ℝ) := by linarith [Real.log_three_gt_d9]
  have hlog_mono : Real.log (3 : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  linarith

private lemma harmonic_pos_of_pos : ∀ {X : ℕ}, 1 ≤ X → (0 : ℝ) < (harmonic X : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      have h1 : (0 : ℝ) < (harmonic (k + 1) : ℝ) := harmonic_pos_of_pos (Nat.succ_pos k)
      rw [harmonic_succ]
      push_cast
      have h2 : (0 : ℝ) < ((k : ℝ) + 1 + 1)⁻¹ := by positivity
      linarith

/-! ## 3. Unconditional Tao (2019) & Remark 1.16 Floor Discharge (`0` Premises) -/

/-- **Unconditional Tao (2019) Theorem 1.1 Discharge (`0` premises):**
`TaoAlmostAllArbitrarilySmall` holds unconditionally by directly invoking
`CollatzSynthesis.tao_theorem_1_3_harmonic`. -/
theorem unconditional_tao_2019_almost_all_arbitrarily_small :
    TaoAlmostAllArbitrarilySmall := by
  intro f hf ε hε
  let g : ℕ → ℝ := fun n => ((f n : ℕ) : ℝ) + 1
  have hg : Tendsto g atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    obtain ⟨N₀, hN0⟩ := hf (Nat.ceil B)
    refine ⟨N₀, fun n hn => ?_⟩
    have hMn : (Nat.ceil B : ℝ) ≤ (f n : ℝ) := by exact_mod_cast hN0 n hn
    have hB : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    dsimp [g]; linarith
  have ht := CollatzSynthesis.tao_theorem_1_3_harmonic g hg
  obtain ⟨X₁, hX1⟩ := (Metric.tendsto_atTop.mp ht) (ε / 2) (by positivity)
  refine ⟨max X₁ 3, fun X hX => ?_⟩
  have hX1_le : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hdist := hX1 X hX1_le
  rw [Real.dist_eq, sub_zero, abs_div] at hdist
  have hH_pos : 0 < (harmonic X : ℝ) := harmonic_pos_of_pos (by omega)
  have hW_nn : 0 ≤ (CollatzSynthesis.logWeight (fun n => ¬ ((CollatzSynthesis.collatzMin n : ℝ) < g n)) X : ℝ) := by
    unfold CollatzSynthesis.logWeight
    push_cast
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  rw [abs_of_nonneg hW_nn, abs_of_pos hH_pos, div_lt_iff₀ hH_pos] at hdist
  have hsub : logHarmonicSum (fun n => CollatzMinBound (f n) n) X ≤
      (CollatzSynthesis.logWeight (fun n => ¬ ((CollatzSynthesis.collatzMin n : ℝ) < g n)) X : ℝ) := by
    rw [logHarmonicSum_eq_logWeight_cast]
    unfold CollatzSynthesis.logWeight
    push_cast
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hC : CollatzMinBound (f (i + 1)) (i + 1)
    · have hm : f (i + 1) < CollatzSynthesis.collatzMin (i + 1) :=
        (collatzMinBound_iff_lt_collatzMin (by omega)).mp hC
      have hnot : ¬ ((CollatzSynthesis.collatzMin (i + 1) : ℝ) < g (i + 1)) := by
        have hle : (f (i + 1) : ℝ) + 1 ≤ (CollatzSynthesis.collatzMin (i + 1) : ℝ) := by exact_mod_cast hm
        dsimp [g]; linarith
      simp [hC, hnot]
    · simp [hC]; split_ifs <;> positivity
  have hlog : (harmonic X : ℝ) ≤ 2 * Real.log (X : ℝ) := harmonic_le_two_mul_log hX3
  calc logHarmonicSum (fun n => CollatzMinBound (f n) n) X
      ≤ (CollatzSynthesis.logWeight (fun n => ¬ ((CollatzSynthesis.collatzMin n : ℝ) < g n)) X : ℝ) := hsub
    _ ≤ (ε / 2) * (harmonic X : ℝ) := hdist.le
    _ ≤ (ε / 2) * (2 * Real.log (X : ℝ)) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = ε * Real.log (X : ℝ) := by ring

/-- **Unconditional Tao (2019) Fixed-Floor Vanishing Log Density (`0` premises).** -/
theorem unconditional_tao_log_density_zero_above_floor :
    TaoLogDensityZeroAboveFloor :=
  tao_almost_all_iff_floor_log_density_vanishes.mp unconditional_tao_2019_almost_all_arbitrarily_small

/-- Natural-density counterpart of `TaoLogDensityZeroAboveFloor`: for every `ε > 0`, there is
a Collatz floor `M` above which `{1 ≤ n ≤ X : ∀ k, M < iterShortcut k n}` has density `≤ ε`. -/
def TaoNatDensityZeroAboveFloor : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (seedReachCount (CollatzMinBound M) X : ℝ) ≤ ε * (X : ℝ)

private noncomputable def natFloorStep (ε : ℝ)
    (hbad : ∀ M X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧ ε * (X : ℝ) < (seedReachCount (CollatzMinBound M) X : ℝ))
    (m prev : ℕ) : ℕ :=
  (hbad m (prev + 1)).choose

private noncomputable def natFloorSeqX (ε : ℝ)
    (hbad : ∀ M X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧ ε * (X : ℝ) < (seedReachCount (CollatzMinBound M) X : ℝ)) :
    ℕ → ℕ
  | 0 => 0
  | m + 1 => natFloorStep ε hbad m (natFloorSeqX ε hbad m)

private lemma natFloorSeqX_spec (ε : ℝ)
    (hbad : ∀ M X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧ ε * (X : ℝ) < (seedReachCount (CollatzMinBound M) X : ℝ))
    (m : ℕ) :
    natFloorSeqX ε hbad m + 1 ≤ natFloorSeqX ε hbad (m + 1) ∧
      ε * (natFloorSeqX ε hbad (m + 1) : ℝ) <
        (seedReachCount (CollatzMinBound m) (natFloorSeqX ε hbad (m + 1)) : ℝ) := by
  change natFloorSeqX ε hbad m + 1 ≤ natFloorStep ε hbad m (natFloorSeqX ε hbad m) ∧
    ε * (natFloorStep ε hbad m (natFloorSeqX ε hbad m) : ℝ) <
      (seedReachCount (CollatzMinBound m) (natFloorStep ε hbad m (natFloorSeqX ε hbad m)) : ℝ)
  unfold natFloorStep
  exact (hbad m (natFloorSeqX ε hbad m + 1)).choose_spec

/-- **Unconditional Tao (2022) Remark 1.16 Fixed-Floor Vanishing Natural Density (`0` premises):**
Derived unconditionally via diagonal staircase from
`CollatzSynthesis.unconditional_collatz_exceptional_nat_density_zero`. -/
theorem unconditional_tao_remark116_nat_density_zero_above_floor :
    TaoNatDensityZeroAboveFloor := by
  by_contra hnot
  have hnot' : ∃ ε : ℝ, 0 < ε ∧ ∀ M X₀ : ℕ, ∃ X : ℕ,
      X₀ ≤ X ∧ ε * (X : ℝ) < (seedReachCount (CollatzMinBound M) X : ℝ) := by
    by_contra hok
    apply hnot
    intro ε hε
    by_contra hm
    apply hok
    refine ⟨ε, hε, fun M X₀ => ?_⟩
    by_contra hx
    apply hm
    refine ⟨M, X₀, fun X hX => ?_⟩
    by_contra hgt
    exact hx ⟨X, hX, lt_of_not_ge hgt⟩
  rcases hnot' with ⟨ε, hε, hbad⟩
  let seqX := natFloorSeqX ε hbad
  have hseq_lt : ∀ m : ℕ, seqX m < seqX (m + 1) := fun m =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (natFloorSeqX_spec ε hbad m).1
  have hseq_mono : Monotone seqX := monotone_nat_of_le_succ fun m => (hseq_lt m).le
  have hseq_ge : ∀ n : ℕ, n ≤ seqX n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hseq_lt k))
  let fNat : ℕ → ℕ := fun n => Nat.find (p := fun m => n ≤ seqX m) ⟨n, hseq_ge n⟩
  let f : ℕ → ℝ := fun n => (fNat n : ℝ)
  have hf_lim : Tendsto f atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    refine ⟨seqX (Nat.ceil B) + 1, fun n hn => ?_⟩
    have hgt : Nat.ceil B < fNat n := by
      by_contra hle
      have hfm : fNat n ≤ Nat.ceil B := by omega
      have hn_le : n ≤ seqX (fNat n) := Nat.find_spec (p := fun m => n ≤ seqX m) ⟨n, hseq_ge n⟩
      have hxm : seqX (fNat n) ≤ seqX (Nat.ceil B) := hseq_mono hfm
      omega
    have hB : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have hfn : (Nat.ceil B : ℝ) ≤ f n := by dsimp [f]; exact_mod_cast hgt.le
    linarith
  have hd0 := CollatzSynthesis.unconditional_collatz_exceptional_nat_density_zero f hf_lim
  unfold CollatzSynthesis.HasNatDensityZero at hd0
  obtain ⟨X₀, hX0⟩ := (Metric.tendsto_atTop.mp hd0) ε hε
  let m := X₀
  let X := seqX (m + 1)
  have hX_ge : X₀ ≤ X := (hseq_ge X₀).trans (hseq_lt X₀).le
  have hdist := hX0 X hX_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    have h1 : 1 ≤ X := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hseq_lt m))
    exact_mod_cast h1
  rw [div_lt_iff₀ hX_pos] at hdist
  have hle_cnt : seedReachCount (CollatzMinBound m) X ≤
      CollatzSynthesis.natCount (fun n => ¬ ((CollatzSynthesis.collatzMin n : ℝ) < f n)) X := by
    rw [seedReachCount_eq_natCount]
    unfold CollatzSynthesis.natCount
    refine Finset.sum_le_sum fun i hi => ?_
    have hi_lt := Finset.mem_range.mp hi
    by_cases hC : CollatzMinBound m (i + 1)
    · have hmin : m + 1 ≤ CollatzSynthesis.collatzMin (i + 1) :=
        (collatzMinBound_iff_lt_collatzMin (by omega)).mp hC
      have hf_le : fNat (i + 1) ≤ m + 1 :=
        Nat.find_min' (p := fun k => i + 1 ≤ seqX k) ⟨i + 1, hseq_ge (i + 1)⟩ (by dsimp [X] at hi_lt; omega)
      have hnot_lt : ¬ ((CollatzSynthesis.collatzMin (i + 1) : ℝ) < f (i + 1)) := by
        have h1 : f (i + 1) ≤ (m + 1 : ℝ) := by dsimp [f]; exact_mod_cast hf_le
        have h2 : (m + 1 : ℝ) ≤ (CollatzSynthesis.collatzMin (i + 1) : ℝ) := by exact_mod_cast hmin
        linarith
      simp [hC, hnot_lt]
    · simp [hC]
  have hgt_X := (natFloorSeqX_spec ε hbad m).2
  have hle_cnt_r : (seedReachCount (CollatzMinBound m) X : ℝ) ≤
      (CollatzSynthesis.natCount (fun n => ¬ ((CollatzSynthesis.collatzMin n : ℝ) < f n)) X : ℝ) := by
    exact_mod_cast hle_cnt
  linarith

end CollatzAnalytic.UnconditionalTao2019DischargeAndTier3CCascadeCore

-- APAF Bioinformatics | UnconditionalTao2019DischargeBase.lean | Approved | 2026-12-26
