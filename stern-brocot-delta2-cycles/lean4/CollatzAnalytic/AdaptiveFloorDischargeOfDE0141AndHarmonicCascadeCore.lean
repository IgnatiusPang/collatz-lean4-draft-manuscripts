/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ModNineResolventScalingAndLowerTailNonDegeneracyCore
import CollatzAnalytic.TauberianWinWinCollapseAndJointSideBranchCore
import CollatzAnalytic.PostRecordTopTritEquidistributionTaoClosureCore
import CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore
import CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore

/-!
# Unconditional `DE-0141` Discharge & Adaptive Harmonic Cascade (`Track 60B`, `#428`)

Completely eliminates `JointPostRecordVanishingNatDensity` (`DE-0141`) and
`TopShellMaxEnvBoundedMeanHypothesis` from `Tier 3C` (`#424`) by fixing the `Joint` error
budget `ε₀ > 0` **before** selecting the unconditional `#420` Tao floor `M = max M₁ M₂`:

1. **`post_record_cofinite_trees_inside_collatzMinBound`:**
   Constructs `F_M : Finset ℕ` with `F_M.card ≤ M` for any `IsNonperiodicSyracuseOrbit u` and
   strict tail record `2 * M + 2 < u N_rec` such that every `ReachesSeed (orbitLiveSideRoot u t) n`
   (`N_rec + 1 ≤ t`, `t ∉ F_M`) satisfies `CollatzMinBound M n`.
2. **`large_ensemble_cesaro_floor_alone_forces_harmonic_convergence`:**
   Proves `LargeEnsemblePostRecordCesaroTowerFloor → ∀ u hu, ∃ C > 0, ∀ N, ∑_{t=1}^N 1/u(t) ≤ C`
   with **zero** `JointPostRecordVanishingNatDensity` premise.
3. **`logarithmic_pointwise_floor_alone_forces_log_valley_summability` (`#428`):**
   Proves `LogarithmicPointwiseSeedCesaroTowerFloor → ∀ u hu, ∃ C_log > 0, ∑_{t valley} 1 / (u t * (log(22 * u t) + 2)) ≤ C_log`
   without uniform floors, `JointPostRecordVanishingNatDensity`, or top-shell premises.
-/

namespace CollatzAnalytic.AdaptiveFloorDischargeOfDE0141AndHarmonicCascadeCore

open scoped BigOperators Classical
open Real Filter CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore
open CollatzAnalytic.TailRecordSideRootAntiStarvationCore
open CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore
open CollatzAnalytic.UnconditionalTao2019DischargeAndTier3CCascadeCore
open CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore
open CollatzAnalytic.TauberianWinWinCollapseAndJointSideBranchCore
open CollatzAnalytic.ModNineResolventScalingAndLowerTailNonDegeneracyCore
open CollatzAnalytic.PostRecordTopTritEquidistributionTaoClosureCore
open CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore

/-! ## 1. General Post-Record Cofinite Tree Trapping Inside `CollatzMinBound M` -/

private lemma afd_iter_pow2_mul (y k : ℕ) :
    ∀ j : ℕ, j ≤ k → iterShortcut j (2 ^ k * y) = 2 ^ (k - j) * y
  | 0, _ => by simp [iterShortcut]
  | j + 1, hj => by
      rw [iterShortcut_succ_right, afd_iter_pow2_mul y k j (by omega)]
      have hpos : 0 < k - j := by omega
      have hev : (2 ^ (k - j) * y) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) y)
      unfold shortcutStep; simp only [hev, ↓reduceIte]
      rw [show 2 ^ (k - j) = 2 ^ (k - (j + 1)) * 2 by
        rw [← pow_succ, show k - (j + 1) + 1 = k - j by omega], mul_right_comm,
        Nat.mul_div_cancel _ (by decide)]

private lemma afd_orbit_step_iter {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (t : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ shortcutStep (u t) = 2 ^ (a - 1) * u (t + 1) ∧ iterShortcut a (u t) = u (t + 1) := by
  rcases hu.2.2 t with ⟨a, ha1, ha_eq⟩
  have hodd := (hu.1 t).2
  have hsc : shortcutStep (u t) = 2 ^ (a - 1) * u (t + 1) := by
    unfold shortcutStep; simp only [show u t % 2 ≠ 0 by omega, ↓reduceIte]
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha1]
    rw [← ha_eq, hpow, mul_assoc, Nat.mul_div_right _ (by decide)]
  have hiter : iterShortcut a (u t) = u (t + 1) := by
    rw [show a = 1 + (a - 1) by omega, iterShortcut_add]
    change iterShortcut (a - 1) (shortcutStep (u t)) = u (t + 1)
    rw [hsc]
    simpa [Nat.sub_self, pow_zero, one_mul] using afd_iter_pow2_mul (u (t + 1)) (a - 1) (a - 1) le_rfl
  exact ⟨a, ha1, hsc, hiter⟩

private lemma afd_orbit_forward_form {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∀ s t : ℕ, ∃ e k : ℕ, iterShortcut s (u t) = 2 ^ e * u (t + k)
  | 0, t => ⟨0, 0, by simp [iterShortcut]⟩
  | s + 1, t => by
      rcases afd_orbit_forward_form hu s t with ⟨e, k, hform⟩
      rw [iterShortcut_succ_right, hform]
      rcases e with _ | e
      · rw [pow_zero, one_mul]
        rcases afd_orbit_step_iter hu (t + k) with ⟨a, _, hsc, _⟩
        exact ⟨a - 1, k + 1, by rw [hsc, show t + (k + 1) = (t + k) + 1 by omega]⟩
      · refine ⟨e, k, ?_⟩
        unfold shortcutStep
        have hev : (2 ^ (e + 1) * u (t + k)) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
        simp only [hev, ↓reduceIte]; rw [pow_succ', mul_assoc]; omega

private lemma afd_post_record_sideRoot_minBound {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {M N_rec t : ℕ} (hM_lo : 2 * M + 2 < u N_rec)
    (hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) (ht : N_rec + 1 ≤ t) :
    ∀ d : ℕ, M < iterShortcut d (orbitLiveSideRoot u t) := by
  have hdisj := (nonperiodic_orbit_live_sideBranch_disjoint_trees hu).1 t (by omega)
  have hw_odd : orbitLiveSideRoot u t % 2 = 1 := hdisj.2.2.2.1
  have hw1 : 1 ≤ orbitLiveSideRoot u t := hdisj.2.2.1
  have hsyr : syrStepNat (orbitLiveSideRoot u t) = u t := by
    have ht1 : t = (t - 1) + 1 := by omega
    rw [ht1]
    exact orbitLiveSideRoot_syrStepNat_eq hu (t - 1)
  have hspec := ForwardInvariantBoundaryAntichainCore.fiba_syrStepNat_spec hw1
  rw [hsyr] at hspec
  rcases hspec with ⟨h3w, _, hu_odd⟩
  have hut_ge : u N_rec + 2 ≤ u t := hrec t (by omega)
  set b := padicValNat 2 (3 * orbitLiveSideRoot u t + 1)
  have h3w_b : 2 ^ b * u t = 3 * orbitLiveSideRoot u t + 1 := h3w
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have hbz : b = 0 := by omega
    rw [hbz, pow_zero, one_mul] at h3w_b
    omega
  have h2b_ge : 2 ≤ 2 ^ b :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hb1)
  have hw_gt_M : M < orbitLiveSideRoot u t := by
    have hmul : 2 * u t ≤ 2 ^ b * u t :=
      Nat.mul_le_mul_right (u t) h2b_ge
    omega
  have hsc_w : shortcutStep (orbitLiveSideRoot u t) = 2 ^ (b - 1) * u t := by
    unfold shortcutStep
    simp only [show orbitLiveSideRoot u t % 2 ≠ 0 by omega, ↓reduceIte]
    have hpow : 2 ^ b = 2 * 2 ^ (b - 1) := by rw [← pow_succ', Nat.sub_add_cancel hb1]
    rw [hpow, mul_assoc] at h3w_b
    omega
  intro d
  cases d with
  | zero => simp [iterShortcut]; exact hw_gt_M
  | succ d' =>
      have hd1 : iterShortcut (d' + 1) (orbitLiveSideRoot u t) =
          iterShortcut d' (2 ^ (b - 1) * u t) := by
        rw [show d' + 1 = 1 + d' by omega, iterShortcut_add]
        change iterShortcut d' (shortcutStep (orbitLiveSideRoot u t)) = _
        rw [hsc_w]
      rw [hd1]
      by_cases hle : d' ≤ b - 1
      · rw [afd_iter_pow2_mul (u t) (b - 1) d' hle]
        have hp1 : 1 ≤ 2 ^ (b - 1 - d') := Nat.one_le_pow _ 2 (by decide)
        have hmul : u t ≤ 2 ^ (b - 1 - d') * u t := Nat.le_mul_of_pos_left (u t) hp1
        omega
      · have hadd : iterShortcut d' (2 ^ (b - 1) * u t) = iterShortcut (d' - (b - 1)) (u t) := calc
          iterShortcut d' (2 ^ (b - 1) * u t)
              = iterShortcut ((b - 1) + (d' - (b - 1))) (2 ^ (b - 1) * u t) := by
                  rw [Nat.add_sub_cancel' (Nat.lt_of_not_ge hle).le]
          _ = iterShortcut (d' - (b - 1)) (iterShortcut (b - 1) (2 ^ (b - 1) * u t)) := by
                rw [iterShortcut_add]
          _ = iterShortcut (d' - (b - 1)) (u t) := by
                rw [afd_iter_pow2_mul (u t) (b - 1) (b - 1) le_rfl, Nat.sub_self, pow_zero, one_mul]
        rw [hadd]
        rcases afd_orbit_forward_form hu (d' - (b - 1)) t with ⟨e, k, hform⟩
        rw [hform]
        have hp1 : 1 ≤ 2 ^ e := Nat.one_le_pow e 2 (by decide)
        have huk_ge : u N_rec + 2 ≤ u (t + k) := hrec (t + k) (by omega)
        have hmul : u (t + k) ≤ 2 ^ e * u (t + k) := Nat.le_mul_of_pos_left (u (t + k)) hp1
        omega

/-- **Unconditional Cofinite Post-Record `CollatzMinBound M` Trapping (`Track 60B`, `#428`):** -/
theorem post_record_cofinite_trees_inside_collatzMinBound
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (M N_rec : ℕ)
    (hM_lo : 2 * M + 2 < u N_rec) (hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) :
    ∃ F_M : Finset ℕ, F_M.card ≤ M ∧
      ∀ t : ℕ, N_rec + 1 ≤ t → t ∉ F_M → ∀ n : ℕ,
        ReachesSeed (orbitLiveSideRoot u t) n → CollatzMinBound M n := by
  have hdisj := nonperiodic_orbit_live_sideBranch_disjoint_trees hu
  let F_M : Finset ℕ := (Finset.Icc 1 M).biUnion fun y =>
    if h : ∃ t : ℕ, N_rec + 1 ≤ t ∧ ReachesSeed (orbitLiveSideRoot u t) y then {h.choose} else ∅
  have hcard : F_M.card ≤ M := by
    calc F_M.card ≤ ∑ _y ∈ Finset.Icc 1 M, 1 :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => by split_ifs <;> simp)
      _ = M := by simp [Nat.card_Icc]
  refine ⟨F_M, hcard, fun t ht htnot n ⟨k₀, hk0⟩ k => ?_⟩
  by_cases hk : k₀ ≤ k
  · have heq : iterShortcut k n = iterShortcut (k - k₀) (orbitLiveSideRoot u t) := by
      rw [← hk0, ← iterShortcut_add, Nat.add_sub_cancel' hk]
    rw [heq]
    exact afd_post_record_sideRoot_minBound hu hM_lo hrec ht (k - k₀)
  · by_contra hle
    let y := iterShortcut k n
    have hyM : y ≤ M := by dsimp [y]; omega
    have hy_reach : ReachesSeed (orbitLiveSideRoot u t) y :=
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
        have hw1 := (hdisj.1 t (by omega)).2.2.1
        omega
      · exact hpos
    have hex : ∃ t' : ℕ, N_rec + 1 ≤ t' ∧ ReachesSeed (orbitLiveSideRoot u t') y := ⟨t, ht, hy_reach⟩
    have hch := hex.choose_spec
    have heq_t : hex.choose = t := by
      by_contra hne
      exact hdisj.2.1 hex.choose t (by omega) (by omega) hne y ⟨hch.2, hy_reach⟩
    apply htnot
    refine Finset.mem_biUnion.mpr ⟨y, Finset.mem_Icc.mpr ⟨hy1, hyM⟩, ?_⟩
    simp only [hex, ↓reduceDIte, Finset.mem_singleton, heq_t]

/-! ## 2. Shared Ensemble Optional-Stopping Contradiction Helper (`DE-0141` Discharge) -/

private lemma disjoint_logHarmonic_sum_le_collatzMinBound {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) (T : Finset ℕ) (hT : ∀ t ∈ T, 1 ≤ t)
    {M X : ℕ} (hcov : ∀ t ∈ T, ∀ n : ℕ, ReachesSeed (orbitLiveSideRoot u t) n → CollatzMinBound M n) :
    ∑ t ∈ T, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X ≤
      logHarmonicSum (CollatzMinBound M) X := by
  have hdisj := (nonperiodic_orbit_live_sideBranch_disjoint_trees hu).2.1
  have hdisj_T : (T : Set ℕ).PairwiseDisjoint
      (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))) := fun t₁ ht1 t₂ ht2 hne => by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]; intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    exact hdisj t₁ t₂ (hT t₁ ht1) (hT t₂ ht2) hne n ⟨hn1.2, hn2.2⟩
  have hbi : ∑ t ∈ T, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X =
      ∑ n ∈ T.biUnion (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))),
        (1 : ℝ) / (n : ℝ) := (Finset.sum_biUnion hdisj_T).symm
  have hsub : T.biUnion (fun t => (Finset.Icc 1 X).filter (ReachesSeed (orbitLiveSideRoot u t))) ⊆
      (Finset.Icc 1 X).filter (CollatzMinBound M) := by
    intro n hn
    rcases Finset.mem_biUnion.mp hn with ⟨t, ht, hnt⟩
    rw [Finset.mem_filter] at hnt ⊢
    exact ⟨hnt.1, hcov t ht n hnt.2⟩
  rw [hbi]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

private lemma disjoint_oddAllSet_sum_le_collatzMinBound {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) (T : Finset ℕ) (hT : ∀ t ∈ T, 1 ≤ t)
    {M X : ℕ} (hcov : ∀ t ∈ T, ∀ n : ℕ, ReachesSeed (orbitLiveSideRoot u t) n → CollatzMinBound M n) :
    ∑ t ∈ T, ((oddAllSet (orbitLiveSideRoot u t) X).card : ℝ) ≤
      (seedReachCount (CollatzMinBound M) X : ℝ) := by
  have hdisj := (nonperiodic_orbit_live_sideBranch_disjoint_trees hu).2.1
  have hdisj_T : (T : Set ℕ).PairwiseDisjoint (fun t => oddAllSet (orbitLiveSideRoot u t) X) :=
    fun t₁ ht1 t₂ ht2 hne => by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro n hn1 hn2
      have hr1 : ReachesSeed (orbitLiveSideRoot u t₁) n :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).2.2
      have hr2 : ReachesSeed (orbitLiveSideRoot u t₂) n :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hn2).1).2.2
      exact hdisj t₁ t₂ (hT t₁ ht1) (hT t₂ ht2) hne n ⟨hr1, hr2⟩
  have hsub : T.biUnion (fun t => oddAllSet (orbitLiveSideRoot u t) X) ⊆
      (Finset.Icc 1 X).filter (CollatzMinBound M) := by
    intro n hn
    rcases Finset.mem_biUnion.mp hn with ⟨t, ht, hnt⟩
    have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp hnt).1
    exact Finset.mem_filter.mpr ⟨h1.1, hcov t ht n h1.2.2⟩
  have hcard : ∑ t ∈ T, (oddAllSet (orbitLiveSideRoot u t) X).card ≤
      seedReachCount (CollatzMinBound M) X := by
    rw [← Finset.card_biUnion hdisj_T]
    exact Finset.card_le_card hsub
  exact_mod_cast hcard

private lemma afd_ensemble_floor_contradiction
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {N_rec M₁ M₂ X₁ X₂ D₀ : ℕ} {c_fl B₀ C_joint S_val : ℝ}
    (hcfl_pos : 0 < c_fl) (hB0_pos : 0 < B₀) (hCj_pos : 0 < C_joint)
    (hB0_le : B₀ ≤ S_val)
    (T : Finset ℕ) (hT_mem : ∀ t ∈ T, N_rec + 1 ≤ t)
    (hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m)
    (hcov1 : ∀ t ∈ T, ∀ n : ℕ, ReachesSeed (orbitLiveSideRoot u t) n → CollatzMinBound M₁ n)
    (hcov2 : ∀ t ∈ T, ∀ n : ℕ, ReachesSeed (orbitLiveSideRoot u t) n → CollatzMinBound M₂ n)
    (hX1 : ∀ X : ℕ, X₁ ≤ X →
      (seedReachCount (CollatzMinBound M₁) X : ℝ) ≤ (((c_fl * B₀ / 2) ^ 3) / (2 * C_joint)) * (X : ℝ))
    (hX2 : ∀ X : ℕ, X₂ ≤ X →
      logHarmonicSum (CollatzMinBound M₂) X ≤ ((c_fl * B₀) / (112 * Real.log 3)) * Real.log (X : ℝ))
    (hjoint : ∀ (W_set : Finset ℕ) (X d : ℕ), 9 ≤ X → 1 ≤ d → d ≤ Nat.log 3 X →
      (∀ w ∈ W_set, 5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧ (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) ∧ w ≤ X) →
      (∀ w₁ ∈ W_set, ∀ w₂ ∈ W_set, w₁ ≠ w₂ → ∀ m : ℕ, ReachesSeed w₁ m → ¬ ReachesSeed w₂ m) →
      (∑ w ∈ W_set, (1 / (w : ℝ)) * optStopTerm2 w X d) ^ 3 ≤
        C_joint * ((∑ w ∈ W_set, ((oddAllSet w X).card : ℝ)) / (X : ℝ)) ∧
      ∑ w ∈ W_set, (oddAllSet w X).card ≤ X)
    (hfl_D0 : ∀ D : ℕ, D₀ ≤ D →
      (D : ℝ) * c_fl * S_val ≤ ∑ t ∈ T, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) *
        ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (orbitLiveSideRoot u t)) :
    False := by
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hS_pos : 0 < S_val := lt_of_lt_of_le hB0_pos hB0_le
  have hdisj := nonperiodic_orbit_live_sideBranch_disjoint_trees hu
  have hT_elig : ∀ t ∈ T, 5 ≤ orbitLiveSideRoot u t ∧ (orbitLiveSideRoot u t) % 2 = 1 ∧
      (orbitLiveSideRoot u t) % 3 ≠ 0 ∧ (∀ j : ℕ, 1 ≤ j → iterShortcut j (orbitLiveSideRoot u t) ≠ orbitLiveSideRoot u t) := by
    intro t ht
    have he := post_record_sideRoot_kirchhoff_eligible hu N_rec hrec (hT_mem t ht)
    dsimp only at he
    exact ⟨by omega, he.2.1, he.2.2.1, he.2.2.2⟩
  let W_max : ℕ := T.sup (fun t => orbitLiveSideRoot u t)
  let X : ℕ := max (max W_max 9) (max (3 ^ D₀) (max X₁ X₂))
  have hX9 : 9 ≤ X := (le_max_right _ _).trans (le_max_left _ _)
  have hX_X1 : X₁ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hX_X2 : X₂ ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hX_3D : 3 ^ D₀ ≤ X := (le_max_left _ _).trans (le_max_right _ _)
  let D : ℕ := Nat.log 3 X
  have hD2 : 2 ≤ D := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hX9)
  have hD_ge : D₀ ≤ D := Nat.le_log_of_pow_le (by decide) hX_3D
  have hwX : ∀ t ∈ T, orbitLiveSideRoot u t ≤ X := fun t ht =>
    (Finset.le_sup (f := fun s => orbitLiveSideRoot u s) ht).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hfl_sum := hfl_D0 D hD_ge
  have hopt_id : ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) *
        ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (orbitLiveSideRoot u t) =
      ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * ∑ d ∈ Finset.Icc 1 D, optStopTerm1 (orbitLiveSideRoot u t) X d +
      ∑ d ∈ Finset.Icc 1 D, ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d := by
    have hsplit : ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) *
          ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (orbitLiveSideRoot u t) =
        ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * ∑ d ∈ Finset.Icc 1 D, optStopTerm1 (orbitLiveSideRoot u t) X d +
        ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * ∑ d ∈ Finset.Icc 1 D, optStopTerm2 (orbitLiveSideRoot u t) X d := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun d _ => (syracuse_bounded_horizon_optional_stopping (hwX t ht)).2.2.1
    rw [hsplit]; congr 1
    calc ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * ∑ d ∈ Finset.Icc 1 D, optStopTerm2 (orbitLiveSideRoot u t) X d
        = ∑ t ∈ T, ∑ d ∈ Finset.Icc 1 D, (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d :=
          Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ d ∈ Finset.Icc 1 D, ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d :=
          Finset.sum_comm
  have ht1_sum : ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) *
        ∑ d ∈ Finset.Icc 1 D, optStopTerm1 (orbitLiveSideRoot u t) X d ≤
      14 * ∑ t ∈ T, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X := by
    calc ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) *
          ∑ d ∈ Finset.Icc 1 D, optStopTerm1 (orbitLiveSideRoot u t) X d
        ≤ ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) *
            (14 * (orbitLiveSideRoot u t : ℝ) * logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X) := by
          refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (by positivity)
          obtain ⟨h5, hwo, hw3, hnp⟩ := hT_elig t ht
          exact optStopTerm1_sum_le_fourteen_mul_tree_harmonic h5 hwo hw3 hnp
      _ = ∑ t ∈ T, 14 * logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X := by
          refine Finset.sum_congr rfl fun t ht => ?_
          have h5 := (hT_elig t ht).1
          have hne : (orbitLiveSideRoot u t : ℝ) ≠ 0 := by exact_mod_cast (by omega : orbitLiveSideRoot u t ≠ 0)
          field_simp [hne]
      _ = 14 * ∑ t ∈ T, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X := by rw [← Finset.mul_sum]
  let W_set : Finset ℕ := T.image (orbitLiveSideRoot u)
  have hroot_inj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, orbitLiveSideRoot u t₁ = orbitLiveSideRoot u t₂ → t₁ = t₂ := by
    intro t₁ ht1 t₂ ht2 heq
    by_contra hne
    have hdj := hdisj.2.1 t₁ t₂ (by have := hT_mem t₁ ht1; omega) (by have := hT_mem t₂ ht2; omega) hne
    exact absurd ⟨⟨0, rfl⟩, ⟨0, heq⟩⟩ (hdj _)
  have ht2_each : ∀ d ∈ Finset.Icc 1 D,
      ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d ≤
        c_fl * S_val / 2 := fun d hd => by
    have hd_m := Finset.mem_Icc.mp hd
    have hW_elig : ∀ w ∈ W_set, 5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧
        (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) ∧ w ≤ X := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨t, ht, rfl⟩
      have hel := hT_elig t ht
      exact ⟨hel.1, hel.2.1, hel.2.2.1, hel.2.2.2, hwX t ht⟩
    have hW_disj : ∀ w₁ ∈ W_set, ∀ w₂ ∈ W_set, w₁ ≠ w₂ → ∀ m : ℕ, ReachesSeed w₁ m → ¬ ReachesSeed w₂ m := by
      intro w₁ hw1 w₂ hw2 hne m hr1 hr2
      rcases Finset.mem_image.mp hw1 with ⟨t₁, ht1, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨t₂, ht2, rfl⟩
      exact hdisj.2.1 t₁ t₂ (by have := hT_mem t₁ ht1; omega) (by have := hT_mem t₂ ht2; omega)
        (fun heq => hne (by rw [heq])) m ⟨hr1, hr2⟩
    have hj := (hjoint W_set X d hX9 hd_m.1 hd_m.2 hW_elig hW_disj).1
    rw [Finset.sum_image hroot_inj, Finset.sum_image hroot_inj] at hj
    have hsum_odd := disjoint_oddAllSet_sum_le_collatzMinBound hu T
      (fun t ht => by have := hT_mem t ht; omega) (M := M₁) (X := X) hcov1
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hreach_le := hX1 X hX_X1
    have hj2 : (∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d) ^ 3 ≤
        (c_fl * B₀ / 2) ^ 3 := by
      calc (∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d) ^ 3
          ≤ C_joint * ((∑ t ∈ T, ((oddAllSet (orbitLiveSideRoot u t) X).card : ℝ)) / (X : ℝ)) := hj
        _ ≤ C_joint * ((seedReachCount (CollatzMinBound M₁) X : ℝ) / (X : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_odd hX_pos.le) hCj_pos.le
        _ ≤ C_joint * (((c_fl * B₀ / 2) ^ 3) / (2 * C_joint)) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hX_pos).mpr hreach_le) hCj_pos.le
        _ ≤ (c_fl * B₀ / 2) ^ 3 := by
            have hcub_nn : 0 ≤ (c_fl * B₀ / 2) ^ 3 := by positivity
            have hsimp : C_joint * (((c_fl * B₀ / 2) ^ 3) / (2 * C_joint)) = (c_fl * B₀ / 2) ^ 3 / 2 := by
              field_simp [hCj_pos.ne']
            linarith only [hcub_nn, hsimp]
    have hc_le : c_fl * B₀ / 2 ≤ c_fl * S_val / 2 := by nlinarith
    by_contra hlt
    have hgt : c_fl * B₀ / 2 <
        ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d :=
      lt_of_le_of_lt hc_le (lt_of_not_ge hlt)
    have hpow := pow_lt_pow_left₀ hgt (by positivity : 0 ≤ c_fl * B₀ / 2) (by decide : 3 ≠ 0)
    linarith only [hpow, hj2]
  have ht2_sum : ∑ d ∈ Finset.Icc 1 D, ∑ t ∈ T,
        (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d ≤
      (D : ℝ) * c_fl * S_val / 2 := by
    calc ∑ d ∈ Finset.Icc 1 D, ∑ t ∈ T,
          (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d
        ≤ ∑ _d ∈ Finset.Icc 1 D, (c_fl * S_val / 2) := Finset.sum_le_sum ht2_each
      _ = (D : ℝ) * c_fl * S_val / 2 := by
          rw [Finset.sum_const, Nat.card_Icc, show D + 1 - 1 = D by omega, nsmul_eq_mul]; ring
  have hlog_D : Real.log (X : ℝ) / (2 * Real.log 3) ≤ (D : ℝ) := by
    have hlt_R : (X : ℝ) < (3 : ℝ) ^ (D + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 3) X
    have hln := Real.log_lt_log (by exact_mod_cast (by omega : 0 < X)) hlt_R
    rw [Real.log_pow] at hln; push_cast at hln
    have hD_ge_half : (D : ℝ) + 1 ≤ 2 * (D : ℝ) := by
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
      linarith only [this]
    have hln_le : Real.log (X : ℝ) ≤ 2 * (D : ℝ) * Real.log 3 := by nlinarith only [hln, hD_ge_half, hl3_pos]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hln_le])
  have ht1_log : ∑ t ∈ T, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X ≤
      ((c_fl * B₀) / (112 * Real.log 3)) * Real.log (X : ℝ) :=
    (disjoint_logHarmonic_sum_le_collatzMinBound hu T (fun t ht => by have := hT_mem t ht; omega) hcov2).trans
      (hX2 X hX_X2)
  have hmain : (D : ℝ) * c_fl * S_val / 2 ≤ 14 * (((c_fl * B₀) / (112 * Real.log 3)) * Real.log (X : ℝ)) := by
    linarith only [hfl_sum, hopt_id, ht1_sum, ht2_sum, ht1_log]
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 9) hX9)
  have hle_clean : (c_fl / (56 * Real.log 3)) * S_val * Real.log (X : ℝ) ≤
      ((c_fl * B₀) / (112 * Real.log 3)) * Real.log (X : ℝ) := by
    calc (c_fl / (56 * Real.log 3)) * S_val * Real.log (X : ℝ)
        = (c_fl * S_val / 2) * (Real.log (X : ℝ) / (2 * Real.log 3)) / 14 := by ring
      _ ≤ (c_fl * S_val / 2) * (D : ℝ) / 14 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_D (by positivity)) (by norm_num)
      _ = ((D : ℝ) * c_fl * S_val / 2) / 14 := by ring
      _ ≤ (14 * (((c_fl * B₀) / (112 * Real.log 3)) * Real.log (X : ℝ))) / 14 :=
          div_le_div_of_nonneg_right hmain (by norm_num)
      _ = ((c_fl * B₀) / (112 * Real.log 3)) * Real.log (X : ℝ) := by ring
  have hfac_cancel := le_of_mul_le_mul_right hle_clean hlogX_pos
  have heq_rhs : (c_fl * B₀) / (112 * Real.log 3) = (c_fl / (56 * Real.log 3)) * (B₀ / 2) := by ring
  rw [heq_rhs] at hfac_cancel
  have hS_le_half := le_of_mul_le_mul_left hfac_cancel (by positivity : 0 < c_fl / (56 * Real.log 3))
  linarith only [hB0_le, hS_le_half, hB0_pos]

/-! ## 3. Unconditional Ensemble Harmonic Convergence & Logarithmic Valley Summability (`#428`) -/

/-- **Complete Elimination of `JointPostRecordVanishingNatDensity` (`DE-0141`, `Track 60B`, `#428`):** -/
theorem large_ensemble_cesaro_floor_alone_forces_harmonic_convergence
    (hens : LargeEnsemblePostRecordCesaroTowerFloor) :
    ∀ (u : ℕ → ℕ) (_hu : IsNonperiodicSyracuseOrbit u),
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C := by
  obtain ⟨c_fl, B₀, hcfl_pos, hB0_pos, hens_u⟩ := hens
  obtain ⟨C_joint, hCj_pos, hjoint⟩ := joint_roots_wt_cancelled_optStopTerm2_bound
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨M₁, X₁, hX1⟩ := unconditional_tao_remark116_nat_density_zero_above_floor
    (((c_fl * B₀ / 2) ^ 3) / (2 * C_joint)) (by positivity)
  obtain ⟨M₂, X₂, hX2⟩ := unconditional_tao_log_density_zero_above_floor
    ((c_fl * B₀) / (112 * Real.log 3)) (by positivity)
  let M : ℕ := max M₁ M₂
  intro u hu
  obtain ⟨N_rec, _, hM_lo, hrec⟩ := unconditional_arbitrarily_high_strict_tail_record hu 0 (2 * M + 2)
  obtain ⟨F_M, _hF_card, hF_cov⟩ := post_record_cofinite_trees_inside_collatzMinBound hu M N_rec hM_lo hrec
  have hdisj := nonperiodic_orbit_live_sideBranch_disjoint_trees hu
  let C_F : ℝ := ∑ t ∈ F_M, (1 : ℝ) / ((max (u t) 1 : ℕ) : ℝ)
  let C_rec : ℝ := ∑ t ∈ Finset.Icc 1 N_rec, (1 : ℝ) / (u t : ℝ)
  have hCV_bd : ∀ N : ℕ,
      ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ) ≤
        22 * B₀ + C_F + C_rec := by
    intro N
    let V_all := (Finset.Icc 1 N).filter (isSyrValleyEntry u hu)
    let V_hi := (Finset.Icc (N_rec + 1) N).filter (isSyrValleyEntry u hu)
    let V_lo := V_all.filter (· ≤ N_rec)
    have hV_split : V_all ⊆ V_lo ∪ V_hi := fun t ht => by
      simp only [V_all, V_lo, V_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
      by_cases htle : t ≤ N_rec
      · exact Or.inl ⟨ht, htle⟩
      · exact Or.inr ⟨⟨by omega, ht.1.2⟩, ht.2⟩
    have hVlo_le : ∑ t ∈ V_lo, (1 : ℝ) / (u t : ℝ) ≤ C_rec := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun _ _ _ => by positivity)
      have h1 := Finset.mem_filter.mp ht
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1
      exact Finset.mem_Icc.mpr ⟨h2.1, h1.2⟩
    let T_in := V_hi.filter (· ∉ F_M)
    let T_F := V_hi.filter (· ∈ F_M)
    have hhi_split : ∑ t ∈ V_hi, (1 : ℝ) / (u t : ℝ) =
        ∑ t ∈ T_in, (1 : ℝ) / (u t : ℝ) + ∑ t ∈ T_F, (1 : ℝ) / (u t : ℝ) := by
      simpa [T_in, T_F, add_comm] using
        (Finset.sum_filter_add_sum_filter_not V_hi (· ∈ F_M) (fun t => (1 : ℝ) / (u t : ℝ))).symm
    have hTF_le : ∑ t ∈ T_F, (1 : ℝ) / (u t : ℝ) ≤ C_F := by
      have heq : ∑ t ∈ T_F, (1 : ℝ) / (u t : ℝ) = ∑ t ∈ T_F, (1 : ℝ) / ((max (u t) 1 : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun t _ => by rw [max_eq_left (hu.1 t).1]
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun _ _ _ => by positivity)
    have hSinv_lt_B0 : ∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) ≤ B₀ := by
      by_contra hgt_B0
      have hB0_le : B₀ ≤ ∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) := (lt_of_not_ge hgt_B0).le
      have hT_mem : ∀ t ∈ T_in, N_rec + 1 ≤ t := fun t ht =>
        (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
      obtain ⟨D₀, hD0⟩ := hens_u u hu N_rec hrec T_in hT_mem hB0_le
      exact afd_ensemble_floor_contradiction hu hcfl_pos hB0_pos hCj_pos hB0_le T_in hT_mem hrec
        (fun t ht n hn k => lt_of_le_of_lt (le_max_left M₁ M₂)
          (hF_cov t (hT_mem t ht) (Finset.mem_filter.mp ht).2 n hn k))
        (fun t ht n hn k => lt_of_le_of_lt (le_max_right M₁ M₂)
          (hF_cov t (hT_mem t ht) (Finset.mem_filter.mp ht).2 n hn k))
        hX1 hX2 hjoint hD0
    have hTin_le : ∑ t ∈ T_in, (1 : ℝ) / (u t : ℝ) ≤ 22 * B₀ := calc
      ∑ t ∈ T_in, (1 : ℝ) / (u t : ℝ)
          ≤ ∑ t ∈ T_in, 22 * ((1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) := by
              refine Finset.sum_le_sum fun t ht => ?_
              have ht1 : 1 ≤ t := by
                have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1; omega
              rcases hdisj.1 t ht1 with ⟨_, _, hw1, _, _, _, hw22⟩
              have hw_pos : (0 : ℝ) < (orbitLiveSideRoot u t : ℝ) := by exact_mod_cast hw1
              have hu_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hu.1 t).1
              have h22r : (orbitLiveSideRoot u t : ℝ) ≤ 22 * (u t : ℝ) := by exact_mod_cast hw22.le
              rw [div_le_iff₀ hu_pos]
              have hmul_eq : 22 * ((1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) * (u t : ℝ) =
                  (22 * (u t : ℝ)) / (orbitLiveSideRoot u t : ℝ) := by ring
              rw [hmul_eq, le_div_iff₀ hw_pos]; linarith only [h22r]
      _ = 22 * ∑ t ∈ T_in, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 22 * B₀ := mul_le_mul_of_nonneg_left hSinv_lt_B0 (by norm_num)
    have hVall_le : ∑ t ∈ V_all, (1 : ℝ) / (u t : ℝ) ≤
        ∑ t ∈ V_lo, (1 : ℝ) / (u t : ℝ) + ∑ t ∈ V_hi, (1 : ℝ) / (u t : ℝ) := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg hV_split
        (fun _ _ _ => by positivity : ∀ t ∈ V_lo ∪ V_hi, t ∉ V_all → (0 : ℝ) ≤ 1 / (u t : ℝ))
      have hui := Finset.sum_union_inter (s₁ := V_lo) (s₂ := V_hi) (f := fun t => (1 : ℝ) / (u t : ℝ))
      have hinter : (0 : ℝ) ≤ ∑ t ∈ V_lo ∩ V_hi, (1 : ℝ) / (u t : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      linarith only [hsub, hui, hinter]
    linarith only [hVall_le, hVlo_le, hhi_split, hTin_le, hTF_le]
  exact (syr_archimedean_bounded_four_way_equivalence hu).2.1.mpr
    ⟨22 * B₀ + C_F + C_rec + 1, by positivity, fun N => (hCV_bd N).trans (by linarith)⟩

private noncomputable def afdTermU (u : ℕ → ℕ) (t : ℕ) : ℝ :=
  (1 : ℝ) / ((u t : ℝ) * (Real.log (22 * (u t : ℝ)) + 2))

private lemma afdTermU_nonneg (u : ℕ → ℕ) (t : ℕ) : 0 ≤ afdTermU u t := by
  unfold afdTermU
  rcases eq_or_lt_of_le (Nat.zero_le (u t)) with h0 | hpos
  · simp [← h0]
  · have hu1 : (1 : ℝ) ≤ (u t : ℝ) := by exact_mod_cast hpos
    have hl : 0 ≤ Real.log (22 * (u t : ℝ)) := Real.log_nonneg (by linarith)
    positivity

/-- **Zero-Ensemble Logarithmic Floor Valley Summability (`Track 60B`, `#428`):** -/
theorem logarithmic_pointwise_floor_alone_forces_log_valley_summability
    (hlog : LogarithmicPointwiseSeedCesaroTowerFloor) :
    ∀ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u),
      ∃ C_log : ℝ, 0 < C_log ∧ ∀ N : ℕ,
        ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu),
          (1 : ℝ) / ((u t : ℝ) * (Real.log (22 * (u t : ℝ)) + 2)) ≤ C_log := by
  rcases hlog with ⟨c₀, hc0_pos, hbd⟩
  obtain ⟨C_joint, hCj_pos, hjoint⟩ := joint_roots_wt_cancelled_optStopTerm2_bound
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨M₁, X₁, hX1⟩ := unconditional_tao_remark116_nat_density_zero_above_floor
    (((c₀ * 1 / 2) ^ 3) / (2 * C_joint)) (by positivity)
  obtain ⟨M₂, X₂, hX2⟩ := unconditional_tao_log_density_zero_above_floor
    ((c₀ * 1) / (112 * Real.log 3)) (by positivity)
  let M : ℕ := max M₁ M₂
  intro u hu
  obtain ⟨N_rec, _, hM_lo, hrec⟩ := unconditional_arbitrarily_high_strict_tail_record hu 0 (2 * M + 2)
  obtain ⟨F_M, _hF_card, hF_cov⟩ := post_record_cofinite_trees_inside_collatzMinBound hu M N_rec hM_lo hrec
  have hdisj := nonperiodic_orbit_live_sideBranch_disjoint_trees hu
  let C_F : ℝ := ∑ _t ∈ F_M, (1 : ℝ)
  let C_rec : ℝ := ∑ t ∈ Finset.Icc 1 N_rec, afdTermU u t
  have hCF_nn : 0 ≤ C_F := Finset.sum_nonneg fun _ _ => by norm_num
  have hCrec_nn : 0 ≤ C_rec := Finset.sum_nonneg fun t _ => afdTermU_nonneg u t
  refine ⟨22 + C_F + C_rec + 1, by linarith only [hCF_nn, hCrec_nn], fun N => ?_⟩
  change ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), afdTermU u t ≤ _
  let V_all := (Finset.Icc 1 N).filter (isSyrValleyEntry u hu)
  let V_hi := (Finset.Icc (N_rec + 1) N).filter (isSyrValleyEntry u hu)
  let V_lo := V_all.filter (· ≤ N_rec)
  have hV_split : V_all ⊆ V_lo ∪ V_hi := fun t ht => by
    simp only [V_all, V_lo, V_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc] at ht ⊢
    by_cases htle : t ≤ N_rec
    · exact Or.inl ⟨ht, htle⟩
    · exact Or.inr ⟨⟨by omega, ht.1.2⟩, ht.2⟩
  have hVlo_le : ∑ t ∈ V_lo, afdTermU u t ≤ C_rec := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) (fun t _ _ => afdTermU_nonneg u t)
    have h1 := Finset.mem_filter.mp ht
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp h1.1).1
    exact Finset.mem_Icc.mpr ⟨h2.1, h1.2⟩
  let T_in := V_hi.filter (· ∉ F_M)
  let T_F := V_hi.filter (· ∈ F_M)
  have hhi_split : ∑ t ∈ V_hi, afdTermU u t = ∑ t ∈ T_in, afdTermU u t + ∑ t ∈ T_F, afdTermU u t := by
    simpa [T_in, T_F, add_comm] using (Finset.sum_filter_add_sum_filter_not V_hi (· ∈ F_M) (afdTermU u)).symm
  have hTF_le : ∑ t ∈ T_F, afdTermU u t ≤ C_F := by
    have hpt : ∀ t ∈ T_F, afdTermU u t ≤ (1 : ℝ) := fun t _ => by
      unfold afdTermU
      have hu1 : (1 : ℝ) ≤ (u t : ℝ) := by exact_mod_cast (hu.1 t).1
      have hlog_nn : 0 ≤ Real.log (22 * (u t : ℝ)) := Real.log_nonneg (by linarith)
      have hden : (1 : ℝ) ≤ (u t : ℝ) * (Real.log (22 * (u t : ℝ)) + 2) := by nlinarith
      exact div_le_one_of_le₀ hden (by positivity)
    exact (Finset.sum_le_sum hpt).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht => (Finset.mem_filter.mp ht).2) (fun _ _ _ => by norm_num))
  have hSlog_le_one : ∑ t ∈ T_in, (1 : ℝ) / ((orbitLiveSideRoot u t : ℝ) *
      (Real.log (orbitLiveSideRoot u t : ℝ) + 2)) ≤ 1 := by
    by_contra hgt_one
    have h1_le : 1 ≤ ∑ t ∈ T_in, (1 : ℝ) / ((orbitLiveSideRoot u t : ℝ) *
        (Real.log (orbitLiveSideRoot u t : ℝ) + 2)) := (lt_of_not_ge hgt_one).le
    have hT_mem : ∀ t ∈ T_in, N_rec + 1 ≤ t := fun t ht =>
      (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
    have hper_D0 : ∀ t ∈ T_in, ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
        (D : ℝ) * (c₀ / (Real.log (orbitLiveSideRoot u t : ℝ) + 2)) ≤
          ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (orbitLiveSideRoot u t) := fun t ht => by
      have he := post_record_sideRoot_kirchhoff_eligible hu N_rec hrec (hT_mem t ht)
      dsimp only at he
      exact hbd (orbitLiveSideRoot u t) (by omega) he.2.1 he.2.2.1 he.2.2.2
    choose Dfn hDfn using hper_D0
    let D_max : ℕ := T_in.attach.sup (fun p => Dfn p.1 p.2)
    set S_log := ∑ t ∈ T_in, (1 : ℝ) / ((orbitLiveSideRoot u t : ℝ) *
        (Real.log (orbitLiveSideRoot u t : ℝ) + 2))
    have hfl_D0 : ∀ D : ℕ, D_max ≤ D → (D : ℝ) * c₀ * S_log ≤
        ∑ t ∈ T_in, (1 / (orbitLiveSideRoot u t : ℝ)) *
          ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (orbitLiveSideRoot u t) := fun D hD => by
      calc (D : ℝ) * c₀ * S_log
          = ∑ t ∈ T_in, (1 / (orbitLiveSideRoot u t : ℝ)) *
              ((D : ℝ) * (c₀ / (Real.log (orbitLiveSideRoot u t : ℝ) + 2))) := by
            dsimp [S_log]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by rw [one_div, one_div, mul_inv]; ring
        _ ≤ ∑ t ∈ T_in, (1 / (orbitLiveSideRoot u t : ℝ)) *
              ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (orbitLiveSideRoot u t) := by
            refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hDt : Dfn t ht ≤ D :=
              (Finset.le_sup (f := fun p : {s // s ∈ T_in} => Dfn p.1 p.2)
                (Finset.mem_attach T_in ⟨t, ht⟩)).trans hD
            exact hDfn t ht D hDt
    exact afd_ensemble_floor_contradiction hu hc0_pos zero_lt_one hCj_pos h1_le T_in hT_mem hrec
      (fun t ht n hn k => lt_of_le_of_lt (le_max_left M₁ M₂)
        (hF_cov t (hT_mem t ht) (Finset.mem_filter.mp ht).2 n hn k))
      (fun t ht n hn k => lt_of_le_of_lt (le_max_right M₁ M₂)
        (hF_cov t (hT_mem t ht) (Finset.mem_filter.mp ht).2 n hn k))
      hX1 hX2 hjoint hfl_D0
  have hTin_le : ∑ t ∈ T_in, afdTermU u t ≤ 22 := calc
    ∑ t ∈ T_in, afdTermU u t
        ≤ ∑ t ∈ T_in, 22 * ((1 : ℝ) / ((orbitLiveSideRoot u t : ℝ) *
            (Real.log (orbitLiveSideRoot u t : ℝ) + 2))) := by
            refine Finset.sum_le_sum fun t ht => ?_
            have ht1 : 1 ≤ t := by
              have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1; omega
            rcases hdisj.1 t ht1 with ⟨_, _, hw1, _, _, _, hw22⟩
            have hw_pos : (0 : ℝ) < (orbitLiveSideRoot u t : ℝ) := by exact_mod_cast hw1
            have hu1 : (1 : ℝ) ≤ (u t : ℝ) := by exact_mod_cast (hu.1 t).1
            have hu_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hu.1 t).1
            have h22r : (orbitLiveSideRoot u t : ℝ) ≤ 22 * (u t : ℝ) := by exact_mod_cast hw22.le
            have hlog_le : Real.log (orbitLiveSideRoot u t : ℝ) + 2 ≤ Real.log (22 * (u t : ℝ)) + 2 := by
              linarith only [Real.log_le_log hw_pos h22r]
            have hden_pos : 0 < (orbitLiveSideRoot u t : ℝ) * (Real.log (orbitLiveSideRoot u t : ℝ) + 2) :=
              mul_pos hw_pos (add_pos_of_nonneg_of_pos (Real.log_nonneg (by exact_mod_cast hw1)) (by norm_num))
            have hden_le : (orbitLiveSideRoot u t : ℝ) * (Real.log (orbitLiveSideRoot u t : ℝ) + 2) ≤
                22 * ((u t : ℝ) * (Real.log (22 * (u t : ℝ)) + 2)) := calc
              (orbitLiveSideRoot u t : ℝ) * (Real.log (orbitLiveSideRoot u t : ℝ) + 2)
                  ≤ (22 * (u t : ℝ)) * (Real.log (22 * (u t : ℝ)) + 2) :=
                    mul_le_mul h22r hlog_le (add_nonneg (Real.log_nonneg (by exact_mod_cast hw1)) (by norm_num)) (by positivity)
              _ = 22 * ((u t : ℝ) * (Real.log (22 * (u t : ℝ)) + 2)) := by ring
            have huden_pos : 0 < (u t : ℝ) * (Real.log (22 * (u t : ℝ)) + 2) :=
              mul_pos hu_pos (add_pos_of_nonneg_of_pos (Real.log_nonneg (by linarith only [hu1])) (by norm_num))
            unfold afdTermU
            rw [div_le_iff₀ huden_pos]
            have hmul_eq : 22 * ((1 : ℝ) / ((orbitLiveSideRoot u t : ℝ) *
                (Real.log (orbitLiveSideRoot u t : ℝ) + 2))) * ((u t : ℝ) * (Real.log (22 * (u t : ℝ)) + 2)) =
                (22 * ((u t : ℝ) * (Real.log (22 * (u t : ℝ)) + 2))) /
                  ((orbitLiveSideRoot u t : ℝ) * (Real.log (orbitLiveSideRoot u t : ℝ) + 2)) := by ring
            rw [hmul_eq, le_div_iff₀ hden_pos]
            linarith only [hden_le]
    _ = 22 * ∑ t ∈ T_in, (1 : ℝ) / ((orbitLiveSideRoot u t : ℝ) *
          (Real.log (orbitLiveSideRoot u t : ℝ) + 2)) := (Finset.mul_sum _ _ _).symm
    _ ≤ 22 * 1 := mul_le_mul_of_nonneg_left hSlog_le_one (by norm_num)
    _ = 22 := by ring
  have hVall_le : ∑ t ∈ V_all, afdTermU u t ≤ ∑ t ∈ V_lo, afdTermU u t + ∑ t ∈ V_hi, afdTermU u t := by
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hV_split (fun t _ _ => afdTermU_nonneg u t)
    have hui := Finset.sum_union_inter (s₁ := V_lo) (s₂ := V_hi) (f := afdTermU u)
    have hinter : 0 ≤ ∑ t ∈ V_lo ∩ V_hi, afdTermU u t := Finset.sum_nonneg fun t _ => afdTermU_nonneg u t
    linarith only [hsub, hui, hinter]
  linarith only [hVall_le, hVlo_le, hhi_split, hTin_le, hTF_le]

/-- **Principal Declaration `#428` (`Track 60B`: Unconditional `DE-0141` Discharge & Zero-Top-Shell Harmonic Cascade):** -/
theorem unconditional_de0141_discharge_and_adaptive_harmonic_cascade :
    (∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u → ∀ M N_rec : ℕ,
      2 * M + 2 < u N_rec → (∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) →
      ∃ F_M : Finset ℕ, F_M.card ≤ M ∧
        ∀ t : ℕ, N_rec + 1 ≤ t → t ∉ F_M → ∀ n : ℕ,
          ReachesSeed (orbitLiveSideRoot u t) n → CollatzMinBound M n) ∧
    (LargeEnsemblePostRecordCesaroTowerFloor →
      ∀ (u : ℕ → ℕ) (_hu : IsNonperiodicSyracuseOrbit u),
        ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
    (LogarithmicPointwiseSeedCesaroTowerFloor →
      ∀ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u),
        ∃ C_log : ℝ, 0 < C_log ∧ ∀ N : ℕ,
          ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu),
            (1 : ℝ) / ((u t : ℝ) * (Real.log (22 * (u t : ℝ)) + 2)) ≤ C_log) :=
  ⟨fun hu M N_rec hM hrec => post_record_cofinite_trees_inside_collatzMinBound hu M N_rec hM hrec,
   large_ensemble_cesaro_floor_alone_forces_harmonic_convergence,
   logarithmic_pointwise_floor_alone_forces_log_valley_summability⟩

end CollatzAnalytic.AdaptiveFloorDischargeOfDE0141AndHarmonicCascadeCore

-- APAF Bioinformatics | AdaptiveFloorDischargeOfDE0141AndHarmonicCascadeCore.lean | Approved | 2026-12-16
