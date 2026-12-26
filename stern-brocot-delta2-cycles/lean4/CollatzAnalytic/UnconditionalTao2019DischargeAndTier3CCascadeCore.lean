/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.UnconditionalTao2019DischargeBase

/-!
# Unconditional Tao (2019) Discharge, Valley-Tree Equivalences, & Tier 3C Cascade

Re-exports Sections 1 to 3 from `UnconditionalTao2019DischargeBase` under the same namespace and
proves strict-valley sparsity, valley-tree equivalences, strengthened natural-density packing
gate, and Campaign 57 cascade closure.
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

/-! ## 4. Unconditional Strict-Valley Sparsity & Valley-Tree Equivalences -/

private lemma isUnboundedStrictValley_above_or_le {M y : ℕ} (hy : IsUnboundedStrictValley y) :
    y ≤ M ∨ CollatzMinBound M y := by
  by_cases hle : y ≤ M
  · exact Or.inl hle
  · right
    intro k
    cases k with
    | zero => simp [iterShortcut]; omega
    | succ k' =>
        have hk := hy.2.2.1 (k' + 1) (Nat.succ_pos k')
        omega

/-- **Unconditional Natural & Logarithmic Density Zero on `IsUnboundedStrictValley` (`0` premises).** -/
theorem unconditional_strict_valley_nat_and_log_density_zero :
    CollatzSynthesis.HasNatDensityZero IsUnboundedStrictValley ∧
      (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        logHarmonicSum IsUnboundedStrictValley X ≤ ε * Real.log (X : ℝ)) := by
  constructor
  · unfold CollatzSynthesis.HasNatDensityZero
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨M, X₁, hX1⟩ := unconditional_tao_remark116_nat_density_zero_above_floor (ε / 2) (by positivity)
    let K := Nat.ceil ((2 * (M : ℝ) + 1) / ε) + 1
    refine ⟨max X₁ K, fun X hX => ?_⟩
    have hX1_le : X₁ ≤ X := (le_max_left _ _).trans hX
    have hXK : K ≤ X := (le_max_right _ _).trans hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hcount_split : seedReachCount IsUnboundedStrictValley X ≤ M + seedReachCount (CollatzMinBound M) X := by
      unfold seedReachCount
      have hsub : (Finset.Icc 1 X).filter IsUnboundedStrictValley ⊆
          Finset.Icc 1 M ∪ (Finset.Icc 1 X).filter (CollatzMinBound M) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hval⟩
        rcases isUnboundedStrictValley_above_or_le (M := M) hval with hle | hcb
        · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnIcc).1, hle⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnIcc, hcb⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      simpa [Nat.card_Icc] using hc
    have hdiv_lt : (CollatzSynthesis.natCount IsUnboundedStrictValley X : ℝ) / (X : ℝ) < ε := by
      rw [← seedReachCount_eq_natCount]
      have hc_r : (seedReachCount IsUnboundedStrictValley X : ℝ) ≤
          (M : ℝ) + (seedReachCount (CollatzMinBound M) X : ℝ) := by exact_mod_cast hcount_split
      have hstrict : (seedReachCount IsUnboundedStrictValley X : ℝ) < ε * (X : ℝ) := by
        have hceil : (2 * (M : ℝ) + 1) / ε ≤ (K : ℝ) :=
          (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
        have hKX : (K : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXK
        have h2 : 2 * (M : ℝ) + 1 ≤ (X : ℝ) * ε := (div_le_iff₀ hε).mp (hceil.trans hKX)
        linarith [hX1 X hX1_le]
      exact (div_lt_iff₀ hX_pos).mpr hstrict
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact hdiv_lt
  · intro ε hε
    obtain ⟨M, X₁, hX1⟩ := unconditional_tao_log_density_zero_above_floor (ε / 2) (by positivity)
    let K := Nat.ceil (Real.exp (2 * (M : ℝ) / ε)) + 3
    refine ⟨max X₁ K, fun X hX => ?_⟩
    have hX1_le : X₁ ≤ X := (le_max_left _ _).trans hX
    have hXK : K ≤ X := (le_max_right _ _).trans hX
    have hsplit : logHarmonicSum IsUnboundedStrictValley X ≤
        (M : ℝ) + logHarmonicSum (CollatzMinBound M) X := by
      unfold logHarmonicSum
      have hsub : (Finset.Icc 1 X).filter IsUnboundedStrictValley ⊆
          Finset.Icc 1 M ∪ (Finset.Icc 1 X).filter (CollatzMinBound M) := by
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hval⟩
        rcases isUnboundedStrictValley_above_or_le (M := M) hval with hle | hcb
        · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnIcc).1, hle⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnIcc, hcb⟩)
      have h1 : ∑ n ∈ (Finset.Icc 1 X).filter IsUnboundedStrictValley, (1 : ℝ) / (n : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 M ∪ (Finset.Icc 1 X).filter (CollatzMinBound M), (1 : ℝ) / (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have hui := Finset.sum_union_inter (s₁ := Finset.Icc 1 M)
        (s₂ := (Finset.Icc 1 X).filter (CollatzMinBound M)) (f := fun n => (1 : ℝ) / (n : ℝ))
      have hinter_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 M ∩ (Finset.Icc 1 X).filter (CollatzMinBound M),
          (1 : ℝ) / (n : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have hM_le : ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ) ≤ (M : ℝ) := by
        calc ∑ n ∈ Finset.Icc 1 M, (1 : ℝ) / (n : ℝ)
            ≤ ∑ _n ∈ Finset.Icc 1 M, (1 : ℝ) := Finset.sum_le_sum fun n hn => by
                have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
                exact (div_le_one (by positivity)).mpr hn1
          _ = (M : ℝ) := by simp [Nat.card_Icc]
      linarith only [h1, hui, hinter_nn, hM_le]
    have hM_log : (M : ℝ) ≤ (ε / 2) * Real.log (X : ℝ) := by
      have hexp : Real.exp (2 * (M : ℝ) / ε) < (X : ℝ) := by
        have hc : Real.exp (2 * (M : ℝ) / ε) ≤ (Nat.ceil (Real.exp (2 * (M : ℝ) / ε)) : ℝ) := Nat.le_ceil _
        have hlt : (Nat.ceil (Real.exp (2 * (M : ℝ) / ε)) : ℝ) < (K : ℝ) := by
          dsimp [K]; push_cast; linarith
        have hKX : (K : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXK
        linarith
      have hlog : 2 * (M : ℝ) / ε ≤ Real.log (X : ℝ) := by
        rw [← Real.log_exp (2 * (M : ℝ) / ε)]
        exact Real.log_le_log (Real.exp_pos _) hexp.le
      have h2 : 2 * (M : ℝ) ≤ Real.log (X : ℝ) * ε := (div_le_iff₀ hε).mp hlog
      linarith
    linarith [hX1 X hX1_le]

private lemma unbounded_reaches_valley_below_floor {M n : ℕ} (hn : 1 ≤ n)
    (hunb : UnboundedOrbit n) (hnot : ¬ CollatzMinBound M n) :
    ∃ y : ℕ, 1 ≤ y ∧ y ≤ M ∧ IsUnboundedStrictValley y ∧ ReachesSeed y n := by
  have hhit : ∃ k : ℕ, iterShortcut k n ≤ M := by
    by_contra hno
    apply hnot
    intro k
    by_contra hle
    exact hno ⟨k, Nat.le_of_not_lt hle⟩
  rcases hhit with ⟨k, hkM⟩
  let z := iterShortcut k n
  have hz1 : 1 ≤ z := iterShortcut_pos hn k
  have hunb_z : UnboundedOrbit z := by
    intro B
    obtain ⟨t, ht⟩ := hunb (B + ∑ s ∈ Finset.range k, iterShortcut s n)
    by_cases htk : k ≤ t
    · refine ⟨t - k, ?_⟩
      rw [← iterShortcut_add, Nat.add_sub_of_le htk]
      omega
    · have hle_sum : iterShortcut t n ≤ ∑ s ∈ Finset.range k, iterShortcut s n :=
        Finset.single_le_sum (f := fun s => iterShortcut s n) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      omega
  obtain ⟨⟨L, hL0, hL_step⟩, _⟩ := unbounded_orbit_no_skipping_dyadic_valley_ladder hz1 hunb_z
  obtain ⟨hLval, ⟨u, hu_eq⟩, _⟩ := hL_step 0
  refine ⟨L 0, hLval.1, hL0.trans hkM, hLval, ⟨k + u, ?_⟩⟩
  rw [iterShortcut_add, hu_eq]

private lemma filter_unbounded_subset_floor_or_valleys {M X : ℕ} (V : Finset ℕ)
    (hV : V = (Finset.Icc 1 M).filter IsUnboundedStrictValley) :
    (Finset.Icc 1 X).filter UnboundedOrbit ⊆
      (Finset.Icc 1 X).filter (CollatzMinBound M) ∪
        V.biUnion (fun y => (Finset.Icc 1 X).filter (ReachesSeed y)) := by
  intro n hn
  rcases Finset.mem_filter.mp hn with ⟨hnIcc, hunb⟩
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hnIcc).1
  by_cases hcb : CollatzMinBound M n
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnIcc, hcb⟩)
  · obtain ⟨y, hy1, hyM, hval, hreach⟩ := unbounded_reaches_valley_below_floor hn1 hunb hcb
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y, ?_, Finset.mem_filter.mpr ⟨hnIcc, hreach⟩⟩)
    rw [hV]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, hyM⟩, hval⟩

private lemma seedReachCount_le_sum_valleys {M X : ℕ} (V : Finset ℕ)
    (hV : V = (Finset.Icc 1 M).filter IsUnboundedStrictValley) :
    seedReachCount UnboundedOrbit X ≤
      seedReachCount (CollatzMinBound M) X + ∑ y ∈ V, seedReachCount (ReachesSeed y) X := by
  unfold seedReachCount
  exact (Finset.card_le_card (filter_unbounded_subset_floor_or_valleys V hV)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))

private lemma logHarmonicSum_le_sum_valleys {M X : ℕ} (V : Finset ℕ)
    (hV : V = (Finset.Icc 1 M).filter IsUnboundedStrictValley) :
    logHarmonicSum UnboundedOrbit X ≤
      logHarmonicSum (CollatzMinBound M) X + ∑ y ∈ V, logHarmonicSum (ReachesSeed y) X := by
  unfold logHarmonicSum
  have h1 : ∑ n ∈ (Finset.Icc 1 X).filter UnboundedOrbit, (1 : ℝ) / (n : ℝ) ≤
      ∑ n ∈ (Finset.Icc 1 X).filter (CollatzMinBound M) ∪
        V.biUnion (fun y => (Finset.Icc 1 X).filter (ReachesSeed y)), (1 : ℝ) / (n : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_unbounded_subset_floor_or_valleys V hV)
      (fun _ _ _ => by positivity)
  have hui := Finset.sum_union_inter
    (s₁ := (Finset.Icc 1 X).filter (CollatzMinBound M))
    (s₂ := V.biUnion (fun y => (Finset.Icc 1 X).filter (ReachesSeed y)))
    (f := fun n => (1 : ℝ) / (n : ℝ))
  have hinter_nn : 0 ≤ ∑ n ∈ (Finset.Icc 1 X).filter (CollatzMinBound M) ∩
      V.biUnion (fun y => (Finset.Icc 1 X).filter (ReachesSeed y)), (1 : ℝ) / (n : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hbi : ∑ n ∈ V.biUnion (fun y => (Finset.Icc 1 X).filter (ReachesSeed y)), (1 : ℝ) / (n : ℝ) ≤
      ∑ y ∈ V, ∑ n ∈ (Finset.Icc 1 X).filter (ReachesSeed y), (1 : ℝ) / (n : ℝ) := by
    clear h1 hui hinter_nn hV
    induction V using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter
          (s₁ := (Finset.Icc 1 X).filter (ReachesSeed a))
          (s₂ := s.biUnion (fun y => (Finset.Icc 1 X).filter (ReachesSeed y)))
          (f := fun n => (1 : ℝ) / (n : ℝ))
        have hnn : 0 ≤ ∑ n ∈ (Finset.Icc 1 X).filter (ReachesSeed a) ∩
            s.biUnion (fun y => (Finset.Icc 1 X).filter (ReachesSeed y)), (1 : ℝ) / (n : ℝ) :=
          Finset.sum_nonneg fun _ _ => by positivity
        calc ∑ n ∈ (Finset.Icc 1 X).filter (ReachesSeed a) ∪
                s.biUnion (fun y => (Finset.Icc 1 X).filter (ReachesSeed y)), (1 : ℝ) / (n : ℝ)
            ≤ ∑ n ∈ (Finset.Icc 1 X).filter (ReachesSeed a) ∪
                  s.biUnion (fun y => (Finset.Icc 1 X).filter (ReachesSeed y)), (1 : ℝ) / (n : ℝ) +
                ∑ n ∈ (Finset.Icc 1 X).filter (ReachesSeed a) ∩
                  s.biUnion (fun y => (Finset.Icc 1 X).filter (ReachesSeed y)), (1 : ℝ) / (n : ℝ) :=
              le_add_of_nonneg_right hnn
          _ = ∑ n ∈ (Finset.Icc 1 X).filter (ReachesSeed a), (1 : ℝ) / (n : ℝ) +
                ∑ n ∈ s.biUnion (fun y => (Finset.Icc 1 X).filter (ReachesSeed y)), (1 : ℝ) / (n : ℝ) := hu
          _ ≤ ∑ n ∈ (Finset.Icc 1 X).filter (ReachesSeed a), (1 : ℝ) / (n : ℝ) +
                ∑ y ∈ s, ∑ n ∈ (Finset.Icc 1 X).filter (ReachesSeed y), (1 : ℝ) / (n : ℝ) :=
              add_le_add le_rfl ih
  linarith only [h1, hui, hinter_nn, hbi]

/-- **Unconditional Valley-Tree Natural-Density Equivalence:**
`AlmostAllBoundedOrbits` holds if and only if every strict-valley backward tree `ReachesSeed y`
has natural density `0`. -/
theorem almostAllBoundedOrbits_iff_valley_trees_nat_density_zero :
    AlmostAllBoundedOrbits ↔
      (∀ y : ℕ, IsUnboundedStrictValley y → CollatzSynthesis.HasNatDensityZero (ReachesSeed y)) := by
  constructor
  · intro haa y hval
    unfold CollatzSynthesis.HasNatDensityZero
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    obtain ⟨X₀, hX0⟩ := haa (ε / 2) (by positivity)
    refine ⟨max X₀ 1, fun X hX => ?_⟩
    have hX0_le : X₀ ≤ X := (le_max_left _ _).trans hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (le_max_right X₀ 1 |>.trans hX)
    have hsub : seedReachCount (ReachesSeed y) X ≤ seedReachCount UnboundedOrbit X := by
      unfold seedReachCount
      exact Finset.card_le_card fun n hn => by
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hreach⟩
        exact Finset.mem_filter.mpr ⟨hnIcc, unboundedOrbit_of_reachesSeed hreach hval.2.2.2⟩
    have hle : (CollatzSynthesis.natCount (ReachesSeed y) X : ℝ) ≤ (ε / 2) * (X : ℝ) := by
      rw [← seedReachCount_eq_natCount]
      exact (by exact_mod_cast hsub : (seedReachCount (ReachesSeed y) X : ℝ) ≤
        (seedReachCount UnboundedOrbit X : ℝ)).trans (hX0 X hX0_le)
    have hdiv : (CollatzSynthesis.natCount (ReachesSeed y) X : ℝ) / (X : ℝ) < ε := by
      have hlt : (CollatzSynthesis.natCount (ReachesSeed y) X : ℝ) < ε * (X : ℝ) := by nlinarith
      exact (div_lt_iff₀ hX_pos).mpr hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact hdiv
  · intro htrees ε hε
    obtain ⟨M, X₁, hX1⟩ := unconditional_tao_remark116_nat_density_zero_above_floor (ε / 2) (by positivity)
    let V : Finset ℕ := (Finset.Icc 1 M).filter IsUnboundedStrictValley
    let K : ℕ := V.card + 1
    have hper : ∀ y : ℕ, y ∈ V → ∃ Xy : ℕ, ∀ X : ℕ, Xy ≤ X →
        (seedReachCount (ReachesSeed y) X : ℝ) ≤ (ε / (2 * (K : ℝ))) * (X : ℝ) := fun y hy => by
      obtain ⟨Xy, hXy⟩ := (Metric.tendsto_atTop.mp (htrees y (Finset.mem_filter.mp hy).2))
        (ε / (2 * (K : ℝ))) (by positivity)
      refine ⟨max Xy 1, fun X hX => ?_⟩
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (le_max_right Xy 1 |>.trans hX)
      have hdist := hXy X ((le_max_left _ _).trans hX)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hX_pos] at hdist
      rw [seedReachCount_eq_natCount]
      exact hdist.le
    choose Xfn hXfn using hper
    let X₂ : ℕ := V.attach.sup (fun p => Xfn p.1 p.2)
    refine ⟨max X₁ X₂, fun X hX => ?_⟩
    have hsplit : (seedReachCount UnboundedOrbit X : ℝ) ≤
        (seedReachCount (CollatzMinBound M) X : ℝ) + ∑ y ∈ V, (seedReachCount (ReachesSeed y) X : ℝ) := by
      exact_mod_cast seedReachCount_le_sum_valleys V rfl
    have hsum_V : ∑ y ∈ V, (seedReachCount (ReachesSeed y) X : ℝ) ≤ (ε / 2) * (X : ℝ) := by
      calc ∑ y ∈ V, (seedReachCount (ReachesSeed y) X : ℝ)
          ≤ ∑ _y ∈ V, (ε / (2 * (K : ℝ))) * (X : ℝ) :=
              Finset.sum_le_sum fun y hy => hXfn y hy X
                ((Finset.le_sup (f := fun p : {y // y ∈ V} => Xfn p.1 p.2)
                  (Finset.mem_attach V ⟨y, hy⟩)).trans ((le_max_right _ _).trans hX))
        _ ≤ (K : ℝ) * ((ε / (2 * (K : ℝ))) * (X : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              dsimp [K]; push_cast; linarith
        _ = (ε / 2) * (X : ℝ) := by
              have hK_ne : (K : ℝ) ≠ 0 := by dsimp [K]; positivity
              field_simp [hK_ne]
    linarith [hX1 X ((le_max_left _ _).trans hX)]

/-- **Unconditional Valley-Tree Log-Density Equivalence:**
`LogDensityZeroUnbounded` holds if and only if every strict-valley backward tree `ReachesSeed y`
has logarithmic density `0`. -/
theorem logDensityZeroUnbounded_iff_valley_trees_log_density_zero :
    LogDensityZeroUnbounded ↔
      (∀ y : ℕ, IsUnboundedStrictValley y → ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        logHarmonicSum (ReachesSeed y) X ≤ ε * Real.log (X : ℝ)) := by
  constructor
  · intro hlog y hval ε hε
    obtain ⟨X₀, hX0⟩ := hlog ε hε
    refine ⟨X₀, fun X hX => ?_⟩
    have hsub : logHarmonicSum (ReachesSeed y) X ≤ logHarmonicSum UnboundedOrbit X := by
      unfold logHarmonicSum
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => by
        rcases Finset.mem_filter.mp hn with ⟨hnIcc, hreach⟩
        exact Finset.mem_filter.mpr ⟨hnIcc, unboundedOrbit_of_reachesSeed hreach hval.2.2.2⟩)
        (fun _ _ _ => by positivity)
    exact hsub.trans (hX0 X hX)
  · intro htrees ε hε
    obtain ⟨M, X₁, hX1⟩ := unconditional_tao_log_density_zero_above_floor (ε / 2) (by positivity)
    let V : Finset ℕ := (Finset.Icc 1 M).filter IsUnboundedStrictValley
    let K : ℕ := V.card + 1
    have hper : ∀ y : ℕ, y ∈ V → ∃ Xy : ℕ, ∀ X : ℕ, Xy ≤ X →
        logHarmonicSum (ReachesSeed y) X ≤ (ε / (2 * (K : ℝ))) * Real.log (X : ℝ) := fun y hy =>
      htrees y (Finset.mem_filter.mp hy).2 (ε / (2 * (K : ℝ))) (by positivity)
    choose Xfn hXfn using hper
    let X₂ : ℕ := V.attach.sup (fun p => Xfn p.1 p.2)
    refine ⟨max (max X₁ X₂) 2, fun X hX => ?_⟩
    have hX2_ge : 2 ≤ X := (le_max_right _ _).trans hX
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
    have hsplit : logHarmonicSum UnboundedOrbit X ≤
        logHarmonicSum (CollatzMinBound M) X + ∑ y ∈ V, logHarmonicSum (ReachesSeed y) X :=
      logHarmonicSum_le_sum_valleys V rfl
    have hsum_V : ∑ y ∈ V, logHarmonicSum (ReachesSeed y) X ≤ (ε / 2) * Real.log (X : ℝ) := by
      calc ∑ y ∈ V, logHarmonicSum (ReachesSeed y) X
          ≤ ∑ _y ∈ V, (ε / (2 * (K : ℝ))) * Real.log (X : ℝ) :=
              Finset.sum_le_sum fun y hy => hXfn y hy X
                ((Finset.le_sup (f := fun p : {y // y ∈ V} => Xfn p.1 p.2)
                  (Finset.mem_attach V ⟨y, hy⟩)).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hX)))
        _ ≤ (K : ℝ) * ((ε / (2 * (K : ℝ))) * Real.log (X : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (by positivity) hlogX_nn)
              dsimp [K]; push_cast; linarith
        _ = (ε / 2) * Real.log (X : ℝ) := by
              have hK_ne : (K : ℝ) ≠ 0 := by dsimp [K]; positivity
              field_simp [hK_ne]
    linarith [hX1 X ((le_max_left _ _).trans ((le_max_left _ _).trans hX))]

/-! ## 5. Strengthened Natural-Density Packing Gate & Campaign 57 Cascade (`#420`) -/

/-- **Strengthened Cofinite Side-Branch Natural-Density Packing Gate:**
Uniform positive upper natural density `c₀ > 0` along all sufficiently large coprime-to-`3` odd
nodes whose shortcut trajectory is unbounded (`UnboundedOrbit w`). -/
def PositiveUpperNatDensityCofiniteSideBranches : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ K₀ : ℕ, ∀ w : ℕ, K₀ ≤ w → w % 2 = 1 → w % 3 ≠ 0 →
    UnboundedOrbit w → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      c₀ * (X : ℝ) ≤ (seedReachCount (ReachesSeed w) X : ℝ)

/-- **Unconditional Tao Remark 1.16 + Cofinite Upper Natural-Density Packing Excludes Unbounded
Orbits (`Tier 3C`):** Strictly weakens `tao_2019_plus_uniform_live_tree_log_density_closes_tier3c`
by replacing lower logarithmic density with cofinite upper natural density, with `Tao` discharged
unconditionally. -/
theorem cofinite_upper_nat_density_excludes_unbounded_orbits
    (hcof : PositiveUpperNatDensityCofiniteSideBranches)
    {x₀ : ℕ} (hx0 : 1 ≤ x₀) : ¬ UnboundedOrbit x₀ := by
  intro hunb
  obtain ⟨c₀, hc0_pos, K₀, hcof_w⟩ := hcof
  obtain ⟨M, X₁, hX1⟩ := unconditional_tao_remark116_nat_density_zero_above_floor (c₀ / 2) (by positivity)
  let M' := max M K₀
  rcases unbounded_orbit_pure_divergence_sideBranch_packing hx0 hunb (2 * M' + 2) with
    ⟨u, _, _hgt_u, htrees, hdisj⟩
  let F_M : Finset ℕ := (Finset.Icc 1 M').biUnion fun y =>
    if h : ∃ t : ℕ, 1 ≤ t ∧ ReachesSeed (orbitLiveSideRoot u t) y then {h.choose} else ∅
  have hcard : F_M.card ≤ M' := by
    calc F_M.card ≤ ∑ _y ∈ Finset.Icc 1 M', 1 := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => by
            split_ifs <;> simp)
      _ = M' := by simp [Nat.card_Icc]
  have hnon : (Finset.Icc 1 (M' + 1) \ F_M).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    have hc := (Finset.card_le_card hemp).trans hcard
    rw [Nat.card_Icc] at hc
    omega
  rcases hnon with ⟨t, ht⟩
  rw [Finset.mem_sdiff, Finset.mem_Icc] at ht
  have ht1 : 1 ≤ t := ht.1.1
  have htnot : t ∉ F_M := ht.2
  rcases htrees t ht1 with ⟨hw1, hw2, hw3, _, _, hw_unb, hw_gt, _⟩
  let w := orbitLiveSideRoot u t
  have hw_floor : ∀ d : ℕ, M' < iterShortcut d w := fun d => by
    cases d with
    | zero =>
        have h1 := hw_gt 1 le_rfl
        have hsc : iterShortcut 1 w = shortcutStep w := rfl
        rw [hsc] at h1
        have hodd : w % 2 ≠ 0 := by omega
        unfold shortcutStep at h1
        simp only [hodd, ↓reduceIte] at h1
        change M' < w
        omega
    | succ d' => exact lt_trans (by omega : M' < 2 * M' + 2) (hw_gt (d' + 1) (Nat.succ_pos d'))
  have hw_K0 : K₀ ≤ w := le_trans (le_max_right M K₀) (hw_floor 0).le
  have hreach_floor : ∀ n : ℕ, ReachesSeed w n → CollatzMinBound M n := fun n ⟨k₀, hk0⟩ k => by
    by_cases hk : k₀ ≤ k
    · have heq : iterShortcut k n = iterShortcut (k - k₀) w := by
        rw [← hk0, ← iterShortcut_add, Nat.add_sub_cancel' hk]
      rw [heq]
      exact lt_of_le_of_lt (le_max_left M K₀) (hw_floor (k - k₀))
    · by_contra hle
      let y := iterShortcut k n
      have hyM' : y ≤ M' := by
        have hM_le : M ≤ M' := le_max_left M K₀
        dsimp [y]; omega
      have hy_reach : ReachesSeed w y :=
        ⟨k₀ - k, by dsimp [y]; rw [← hk0, ← iterShortcut_add, Nat.add_sub_cancel' (by omega)]⟩
      have hy1 : 1 ≤ y := by
        rcases eq_or_lt_of_le (Nat.zero_le y) with hy0 | hpos
        · exfalso
          rcases hy_reach with ⟨s, hs⟩
          have hzs : ∀ d : ℕ, iterShortcut d 0 = 0 := fun d => by
            induction d with
            | zero => rfl
            | succ d' ih => simp [iterShortcut, shortcutStep, ih]
          rw [← hy0, hzs s] at hs
          omega
        · exact hpos
      have hex : ∃ t' : ℕ, 1 ≤ t' ∧ ReachesSeed (orbitLiveSideRoot u t') y := ⟨t, ht1, hy_reach⟩
      have hch := hex.choose_spec
      have heq_t : hex.choose = t := by
        by_contra hne
        exact hdisj hex.choose t hch.1 ht1 hne y ⟨hch.2, hy_reach⟩
      apply htnot
      refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_Icc.mpr ⟨hy1, hyM'⟩, ?_⟩
      simp only [hex, ↓reduceDIte, Finset.mem_singleton, heq_t]
  obtain ⟨X, hX_ge, hX_lo⟩ := hcof_w w hw_K0 hw2 hw3 hw_unb (max X₁ 1)
  have hle : seedReachCount (ReachesSeed w) X ≤ seedReachCount (CollatzMinBound M) X := by
    unfold seedReachCount
    exact Finset.card_le_card fun n hn => by
      rcases Finset.mem_filter.mp hn with ⟨hnIcc, hreach⟩
      exact Finset.mem_filter.mpr ⟨hnIcc, hreach_floor n hreach⟩
  have hle_r : (seedReachCount (ReachesSeed w) X : ℝ) ≤ (seedReachCount (CollatzMinBound M) X : ℝ) := by
    exact_mod_cast hle
  have hX_pos : (0 : ℝ) < (X : ℝ) := by
    exact_mod_cast ((le_max_right X₁ 1).trans hX_ge)
  nlinarith [hX1 X ((le_max_left X₁ 1).trans hX_ge)]

/-- **Premise-Eliminated Campaign 57 Supercritical Wu / Family 382 Divergence Exclusion (`0` Tao
Premises):** Unconditionally discharges `TaoAlmostAllArbitrarilySmall` inside Campaign 57's `#391`. -/
theorem unconditional_mod3pow_adaptive_cascade_excludes_supercritical_divergence :
    PostRecordAnyLevelMod3PowKirchhoffBudget →
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C C₉ : ℝ), 0 < C ∧ 0 < C₉ ∧
        HasTwoLogMeasure 9 C₉ ∧
        (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
        Tendsto (fun N : ℕ => syrArchimedeanRemainder u hu N / (u N : ℝ)) atTop (nhds 0) ∧
        Tendsto u atTop atTop ∧ Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) ∧
        ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧
          0 < syrValleyHarmonicTail u hu N ∧
          (∀ k : ℕ, 1 ≤ k →
            let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
            ((ΔS : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
            (3 ^ k < 2 ^ ΔS → 1 < C₉ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ 9)) ∧
          (∀ t : ℕ, N ≤ t →
            let w_t := orbitLiveSideRoot u (t + 1)
            syrStepNat w_t = u (t + 1) ∧ u N + 2 ≤ syrStepNat w_t ∧
            (∀ k : ℕ, 1 ≤ k → w_t ≠ fourPowLiveRoot k) ∧
            (∀ F : Set ℕ, (∀ x ∈ F, syrStepNat x ∈ F) → (∀ x ∈ F, x ≤ u N + 1) → w_t ∉ F)) ∧
          (∀ t₁ t₂ : ℕ, N ≤ t₁ → N ≤ t₂ → t₁ ≠ t₂ → ∀ n : ℕ,
            ¬ (ReachesSeed (orbitLiveSideRoot u (t₁ + 1)) n ∧
               ReachesSeed (orbitLiveSideRoot u (t₂ + 1)) n)) ∧
          (TwoThreeLogIrrationalityExponentTwo → ∀ ε : ℝ, 0 < ε →
            ∃ C_ε : ℝ, 0 < C_ε ∧ HasTwoLogMeasure (1 + ε) C_ε ∧
              ∀ N₀' : ℕ, ∃ N' : ℕ, N₀' ≤ N' ∧ (∀ M : ℕ, N' < M → u N' + 2 ≤ u M) ∧
                0 < syrValleyHarmonicTail u hu N' ∧
                ∀ k : ℕ, 1 ≤ k →
                  let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N' + j)
                  ((ΔS : ℝ) ^ (1 + ε) * (C_ε * syrValleyHarmonicTail u hu N') ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
                  (3 ^ k < 2 ^ ΔS → 1 < C_ε * syrValleyHarmonicTail u hu N' * (ΔS : ℝ) ^ (1 + ε))) :=
  (adaptive_mod3pow_tower_kirchhoff_budget_drives_tao_wu_baker_cascade).2.2.2.2
    unconditional_tao_2019_almost_all_arbitrarily_small

/-- **Track 58E Principal Export (`#420`):** Unconditional Tao (2019) Theorem 1.3 + Remark 1.16
discharge across `CollatzMinBound`, `IsUnboundedStrictValley`, valley-tree equivalences,
cofinite upper natural-density packing, and Campaign 57's `#391` supercritical cascade. -/
theorem unconditional_tao_2019_and_remark116_discharge_closes_tier3c_bridges :
    (∀ {M n : ℕ}, 1 ≤ n → (CollatzMinBound M n ↔ M < CollatzSynthesis.collatzMin n)) ∧
    TaoAlmostAllArbitrarilySmall ∧
    TaoLogDensityZeroAboveFloor ∧
    TaoNatDensityZeroAboveFloor ∧
    (CollatzSynthesis.HasNatDensityZero IsUnboundedStrictValley ∧
      (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        logHarmonicSum IsUnboundedStrictValley X ≤ ε * Real.log (X : ℝ))) ∧
    (AlmostAllBoundedOrbits ↔
      (∀ y : ℕ, IsUnboundedStrictValley y → CollatzSynthesis.HasNatDensityZero (ReachesSeed y))) ∧
    (LogDensityZeroUnbounded ↔
      (∀ y : ℕ, IsUnboundedStrictValley y → ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        logHarmonicSum (ReachesSeed y) X ≤ ε * Real.log (X : ℝ))) ∧
    (PositiveUpperNatDensityCofiniteSideBranches → ∀ {x₀ : ℕ}, 1 ≤ x₀ → ¬ UnboundedOrbit x₀) ∧
    (PostRecordAnyLevelMod3PowKirchhoffBudget →
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C C₉ : ℝ), 0 < C ∧ 0 < C₉ ∧
        HasTwoLogMeasure 9 C₉ ∧
        (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
        Tendsto (fun N : ℕ => syrArchimedeanRemainder u hu N / (u N : ℝ)) atTop (nhds 0) ∧
        Tendsto u atTop atTop ∧ Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) ∧
        ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧
          0 < syrValleyHarmonicTail u hu N ∧
          (∀ k : ℕ, 1 ≤ k →
            let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
            ((ΔS : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
            (3 ^ k < 2 ^ ΔS → 1 < C₉ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ 9)) ∧
          (∀ t : ℕ, N ≤ t →
            let w_t := orbitLiveSideRoot u (t + 1)
            syrStepNat w_t = u (t + 1) ∧ u N + 2 ≤ syrStepNat w_t ∧
            (∀ k : ℕ, 1 ≤ k → w_t ≠ fourPowLiveRoot k) ∧
            (∀ F : Set ℕ, (∀ x ∈ F, syrStepNat x ∈ F) → (∀ x ∈ F, x ≤ u N + 1) → w_t ∉ F)) ∧
          (∀ t₁ t₂ : ℕ, N ≤ t₁ → N ≤ t₂ → t₁ ≠ t₂ → ∀ n : ℕ,
            ¬ (ReachesSeed (orbitLiveSideRoot u (t₁ + 1)) n ∧
               ReachesSeed (orbitLiveSideRoot u (t₂ + 1)) n)) ∧
          (TwoThreeLogIrrationalityExponentTwo → ∀ ε : ℝ, 0 < ε →
            ∃ C_ε : ℝ, 0 < C_ε ∧ HasTwoLogMeasure (1 + ε) C_ε ∧
              ∀ N₀' : ℕ, ∃ N' : ℕ, N₀' ≤ N' ∧ (∀ M : ℕ, N' < M → u N' + 2 ≤ u M) ∧
                0 < syrValleyHarmonicTail u hu N' ∧
                ∀ k : ℕ, 1 ≤ k →
                  let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N' + j)
                  ((ΔS : ℝ) ^ (1 + ε) * (C_ε * syrValleyHarmonicTail u hu N') ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
                  (3 ^ k < 2 ^ ΔS → 1 < C_ε * syrValleyHarmonicTail u hu N' * (ΔS : ℝ) ^ (1 + ε)))) :=
  ⟨fun hn => collatzMinBound_iff_lt_collatzMin hn,
   unconditional_tao_2019_almost_all_arbitrarily_small,
   unconditional_tao_log_density_zero_above_floor,
   unconditional_tao_remark116_nat_density_zero_above_floor,
   unconditional_strict_valley_nat_and_log_density_zero,
   almostAllBoundedOrbits_iff_valley_trees_nat_density_zero,
   logDensityZeroUnbounded_iff_valley_trees_log_density_zero,
   fun hcof _ hx0 => cofinite_upper_nat_density_excludes_unbounded_orbits hcof hx0,
   unconditional_mod3pow_adaptive_cascade_excludes_supercritical_divergence⟩

end CollatzAnalytic.UnconditionalTao2019DischargeAndTier3CCascadeCore

-- APAF Bioinformatics | UnconditionalTao2019DischargeAndTier3CCascadeCore.lean | Approved | 2026-12-26
