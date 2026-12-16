/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore
import CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
import CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore

/-!
# Full-Fan Side-Branch Cesàro Flux Vanishing & Spine Potential Cauchy Ceiling (`Track 61A`, `#434`)

Couples `#433` (`SpineSideBranchRayConservationAndParallelogramTelescopingCore`), `#424`
(`joint_roots_wt_cancelled_optStopTerm2_bound` and `optStopTerm1_sum_le_fourteen_mul_tree_harmonic`),
and `#420` (unconditional Tao 2019/2022 density-zero above floor) to establish:

1. **`unconditional_full_fan_cesaro_flux_asymptotic_vanishing` (`0` premises):**
   For every non-periodic Syracuse orbit `u` and `0 < ε`, there exists an explicit tail horizon
   `N_ε` past which any finite side-ray fan `S_pairs` supported on `t ≥ N_ε` has time-averaged
   tower flux `≤ ε` for all sufficiently large depths `D ≥ D₀`.
2. **`unconditional_spine_cesaro_potential_uniform_ceiling` (`0` premises):**
   Every non-periodic Syracuse spine node `u t ≥ 5` satisfies a universal depth-normalised ceiling
   `(1 / (u t * D)) * ∑ d ∈ Icc 1 D, v^(d+1)(u t) ≤ C_univ` across all `2 ≤ D` with `u t ≤ 3^D`,
   together with monotone decay of truncated parallelogram Cesàro flux (`unconditional_side_ray_flux_cesaro_cauchy`).
3. **`de0144_and_de0145_barrier_certificates` (`0` premises):**
   Certifies both Phase-0 dead ends:
   - `DE-0144`: `3 * (13 * syrPreimageChild r 4 - 1) = 16 * (13 * r - 1)` for `a = 4` branching,
     showing how `k = 11, 12` minimisers (`r = 87316, 441610`) escape the `1/13` neighbourhood.
   - `DE-0145`: Strict negative-moment convexity across top-trit lifts `mod 9` over `mod 3`.
-/

namespace CollatzAnalytic.FullFanCesaroFluxVanishingAndSpinePotentialCauchyCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore
open CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore
open CollatzAnalytic.TauberianWinWinCollapseAndJointSideBranchCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.UnconditionalTao2019DischargeAndTier3CCascadeCore
open CollatzAnalytic.AdaptiveFloorDischargeOfDE0141AndHarmonicCascadeCore
open CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
open CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore

/-! ## 1. Full-Fan Disjoint Tree Packing Helpers -/

private lemma full_fan_disjoint_logHarmonic_sum_le {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) (S_pairs : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S_pairs, 1 ≤ p.1 ∧ isValidSideRay u hu p.1 p.2)
    {M X : ℕ}
    (hcov : ∀ p ∈ S_pairs, ∀ n : ℕ,
      ReachesSeed (syrPreimageChild (u p.1) p.2) n → CollatzMinBound M n) :
    ∑ p ∈ S_pairs, logHarmonicSum (ReachesSeed (syrPreimageChild (u p.1) p.2)) X ≤
      logHarmonicSum (CollatzMinBound M) X := by
  have hdisj := (full_fan_side_ray_disjoint_trees hu).2
  have hdisj_S : (S_pairs : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p => (Finset.Icc 1 X).filter (ReachesSeed (syrPreimageChild (u p.1) p.2))) := by
    intro p₁ hp1 p₂ hp2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    rw [Finset.mem_filter] at hn1 hn2
    have h1 := hS p₁ hp1
    have h2 := hS p₂ hp2
    exact hdisj p₁.1 p₁.2 p₂.1 p₂.2 h1.1 h2.1 h1.2 h2.2 hne n hn1.2 hn2.2
  have hbi : ∑ p ∈ S_pairs, logHarmonicSum (ReachesSeed (syrPreimageChild (u p.1) p.2)) X =
      ∑ n ∈ S_pairs.biUnion (fun p =>
        (Finset.Icc 1 X).filter (ReachesSeed (syrPreimageChild (u p.1) p.2))),
        (1 : ℝ) / (n : ℝ) :=
    (Finset.sum_biUnion hdisj_S).symm
  have hsub : S_pairs.biUnion
      (fun p => (Finset.Icc 1 X).filter (ReachesSeed (syrPreimageChild (u p.1) p.2))) ⊆
      (Finset.Icc 1 X).filter (CollatzMinBound M) := by
    intro n hn
    rcases Finset.mem_biUnion.mp hn with ⟨p, hp, hnp⟩
    rw [Finset.mem_filter] at hnp ⊢
    exact ⟨hnp.1, hcov p hp n hnp.2⟩
  rw [hbi]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

private lemma full_fan_disjoint_oddAllSet_sum_le {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) (S_pairs : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S_pairs, 1 ≤ p.1 ∧ isValidSideRay u hu p.1 p.2)
    {M X : ℕ}
    (hcov : ∀ p ∈ S_pairs, ∀ n : ℕ,
      ReachesSeed (syrPreimageChild (u p.1) p.2) n → CollatzMinBound M n) :
    ∑ p ∈ S_pairs, ((oddAllSet (syrPreimageChild (u p.1) p.2) X).card : ℝ) ≤
      (seedReachCount (CollatzMinBound M) X : ℝ) := by
  have hdisj := (full_fan_side_ray_disjoint_trees hu).2
  have hdisj_S : (S_pairs : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p => oddAllSet (syrPreimageChild (u p.1) p.2) X) := by
    intro p₁ hp1 p₂ hp2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := hS p₁ hp1
    have h2 := hS p₂ hp2
    have hr1 : ReachesSeed (syrPreimageChild (u p₁.1) p₁.2) n :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hn1).1).2.2
    have hr2 : ReachesSeed (syrPreimageChild (u p₂.1) p₂.2) n :=
      (Finset.mem_filter.mp (Finset.mem_filter.mp hn2).1).2.2
    exact hdisj p₁.1 p₁.2 p₂.1 p₂.2 h1.1 h2.1 h1.2 h2.2 hne n hr1 hr2
  have hsub : S_pairs.biUnion (fun p => oddAllSet (syrPreimageChild (u p.1) p.2) X) ⊆
      (Finset.Icc 1 X).filter (CollatzMinBound M) := by
    intro n hn
    rcases Finset.mem_biUnion.mp hn with ⟨p, hp, hnp⟩
    have hf := Finset.mem_filter.mp (Finset.mem_filter.mp hnp).1
    exact Finset.mem_filter.mpr ⟨hf.1, hcov p hp n hf.2.2⟩
  have hcard : ∑ p ∈ S_pairs, (oddAllSet (syrPreimageChild (u p.1) p.2) X).card ≤
      seedReachCount (CollatzMinBound M) X := by
    rw [← Finset.card_biUnion hdisj_S]
    exact Finset.card_le_card hsub
  exact_mod_cast hcard

/-! ## 2. Unconditional Full-Fan Cesàro Flux Asymptotic Vanishing (`0` Premises) -/

/-- **Unconditional Full-Fan Cesàro Flux Vanishing (`0` Premises, `Track 61A`, `#434`):**
For every non-periodic Syracuse orbit `u` and tolerance `0 < ε`, there exists a horizon `N_ε` past
which every finite collection `S_pairs` of valid side-rays (`t ≥ N_ε`) has time-averaged tower flux
`≤ ε` for all sufficiently large depths `D ≥ D₀`. -/
theorem unconditional_full_fan_cesaro_flux_asymptotic_vanishing
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {ε : ℝ} (hε : 0 < ε) :
    ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ (S_pairs : Finset (ℕ × ℕ)),
      (∀ p ∈ S_pairs, N_ε ≤ p.1 ∧ isValidSideRay u hu p.1 p.2) →
      ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
        (1 / (D : ℝ)) * ∑ p ∈ S_pairs,
          (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
            ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) ≤ ε := by
  obtain ⟨C_joint, hCj_pos, hjoint⟩ := joint_roots_wt_cancelled_optStopTerm2_bound
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨M₁, X₁, hX1⟩ := unconditional_tao_remark116_nat_density_zero_above_floor
    (((ε / 2) ^ 3) / (2 * C_joint)) (by positivity)
  obtain ⟨M₂, X₂, hX2⟩ := unconditional_tao_log_density_zero_above_floor
    (ε / (56 * Real.log 3)) (by positivity)
  let M : ℕ := max M₁ M₂
  obtain ⟨N_rec, _, hM_lo, hrec⟩ :=
    unconditional_arbitrarily_high_strict_tail_record hu 0 (max (2 * M + 2) 5)
  obtain ⟨N_star, hNrec_le, hcov⟩ :=
    full_fan_exception_free_collatzMinBound_horizon hu M N_rec
      (lt_of_le_of_lt (le_max_left _ _) hM_lo) hrec
  refine ⟨N_star + 1, by omega, fun S_pairs hS => ?_⟩
  let W_set : Finset ℕ := S_pairs.image (fun p => syrPreimageChild (u p.1) p.2)
  let W_max : ℕ := W_set.sup id
  let X_base : ℕ := max (max W_max 9) (max X₁ X₂)
  let D₀ : ℕ := Nat.log 3 X_base + 2
  refine ⟨D₀, by omega, fun D hD => ?_⟩
  let X : ℕ := 3 ^ D
  have hX_gt_base : X_base < X := by
    have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 3) X_base
    exact lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega))
  have hX9 : 9 ≤ X := by
    have : 9 ≤ X_base := (le_max_right _ _).trans (le_max_left _ _)
    omega
  have hX1_le : X₁ ≤ X := by
    have : X₁ ≤ X_base := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hX2_le : X₂ ≤ X := by
    have : X₂ ≤ X_base := (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hwX_pair : ∀ p ∈ S_pairs, syrPreimageChild (u p.1) p.2 ≤ X := fun p hp => by
    have hle_max : syrPreimageChild (u p.1) p.2 ≤ W_max :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hp)
    have hle_base : W_max ≤ X_base := (le_max_left _ _).trans (le_max_left _ _)
    omega
  have hS_valid : ∀ p ∈ S_pairs, 1 ≤ p.1 ∧ isValidSideRay u hu p.1 p.2 := fun p hp => by
    have := hS p hp; exact ⟨by omega, this.2⟩
  have hdisj := (full_fan_side_ray_disjoint_trees hu).2
  have hroot_inj : ∀ p₁ ∈ S_pairs, ∀ p₂ ∈ S_pairs,
      syrPreimageChild (u p₁.1) p₁.2 = syrPreimageChild (u p₂.1) p₂.2 → p₁ = p₂ := by
    intro p₁ hp1 p₂ hp2 heq
    by_contra hne
    have h1 := hS_valid p₁ hp1
    have h2 := hS_valid p₂ hp2
    exact hdisj p₁.1 p₁.2 p₂.1 p₂.2 h1.1 h2.1 h1.2 h2.2 hne
      (syrPreimageChild (u p₁.1) p₁.2) ⟨0, rfl⟩ ⟨0, heq⟩
  have hS_elig : ∀ p ∈ S_pairs,
      let w := syrPreimageChild (u p.1) p.2
      5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧ (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) := by
    intro p hp
    have hmem := hS p hp
    have hprops := (full_fan_side_ray_disjoint_trees hu).1 p.1 p.2 (by omega) hmem.2
    have hut5 : 5 ≤ u p.1 := by
      have huN : u N_rec + 2 ≤ u p.1 := hrec p.1 (by omega)
      have h5N : 5 < u N_rec := lt_of_le_of_lt (le_max_right _ _) hM_lo
      omega
    exact ⟨hprops.2.2.2.2.2.2.2 hut5, hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2.2.2.1⟩
  have hcov1 : ∀ p ∈ S_pairs, ∀ n : ℕ,
      ReachesSeed (syrPreimageChild (u p.1) p.2) n → CollatzMinBound M₁ n := fun p hp n hn k =>
    lt_of_le_of_lt (le_max_left M₁ M₂)
      (hcov p.1 p.2 (hS p hp).1 (hS p hp).2 n hn k)
  have hcov2 : ∀ p ∈ S_pairs, ∀ n : ℕ,
      ReachesSeed (syrPreimageChild (u p.1) p.2) n → CollatzMinBound M₂ n := fun p hp n hn k =>
    lt_of_le_of_lt (le_max_right M₁ M₂)
      (hcov p.1 p.2 (hS p hp).1 (hS p hp).2 n hn k)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hlog3X : Nat.log 3 X = D := Nat.log_pow (by decide : 1 < 3) D
  have hstep_weight :
      ∑ p ∈ S_pairs, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
          ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) ≤
        ∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
          ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hw5 := (hS_elig p hp).1
    have hw_pos : (0 : ℝ) < (syrPreimageChild (u p.1) p.2 : ℝ) := by exact_mod_cast (by omega : 0 < syrPreimageChild (u p.1) p.2)
    have hcoeff : 3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1) ≤
        1 / (syrPreimageChild (u p.1) p.2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hw_pos]; linarith
    have hsum_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) :=
      Finset.sum_nonneg fun d _ => towerEigVec_nonneg (by omega) _
    exact mul_le_mul_of_nonneg_right hcoeff hsum_nn
  have hopt_id :
      ∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
          ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) =
        ∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
          ∑ d ∈ Finset.Icc 1 D, optStopTerm1 (syrPreimageChild (u p.1) p.2) X d +
        ∑ d ∈ Finset.Icc 1 D, ∑ p ∈ S_pairs,
          (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) * optStopTerm2 (syrPreimageChild (u p.1) p.2) X d := by
    have hsplit :
        ∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
            ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) =
          ∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
            ∑ d ∈ Finset.Icc 1 D, optStopTerm1 (syrPreimageChild (u p.1) p.2) X d +
          ∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
            ∑ d ∈ Finset.Icc 1 D, optStopTerm2 (syrPreimageChild (u p.1) p.2) X d := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun d _ =>
        (syracuse_bounded_horizon_optional_stopping (hwX_pair p hp)).2.2.1
    rw [hsplit]; congr 1
    calc ∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
            ∑ d ∈ Finset.Icc 1 D, optStopTerm2 (syrPreimageChild (u p.1) p.2) X d
        = ∑ p ∈ S_pairs, ∑ d ∈ Finset.Icc 1 D,
            (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) * optStopTerm2 (syrPreimageChild (u p.1) p.2) X d :=
          Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ = ∑ d ∈ Finset.Icc 1 D, ∑ p ∈ S_pairs,
            (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) * optStopTerm2 (syrPreimageChild (u p.1) p.2) X d :=
          Finset.sum_comm
  have ht1_sum :
      ∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
          ∑ d ∈ Finset.Icc 1 D, optStopTerm1 (syrPreimageChild (u p.1) p.2) X d ≤
        14 * ((ε / (56 * Real.log 3)) * Real.log (X : ℝ)) := by
    have h1 :
        ∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
            ∑ d ∈ Finset.Icc 1 D, optStopTerm1 (syrPreimageChild (u p.1) p.2) X d ≤
          14 * logHarmonicSum (CollatzMinBound M₂) X := by
      calc
        ∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
            ∑ d ∈ Finset.Icc 1 D, optStopTerm1 (syrPreimageChild (u p.1) p.2) X d
            ≤ ∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
                (14 * (syrPreimageChild (u p.1) p.2 : ℝ) *
                  logHarmonicSum (ReachesSeed (syrPreimageChild (u p.1) p.2)) X) := by
              refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (by positivity)
              obtain ⟨h5, hwo, hw3, hnp⟩ := hS_elig p hp
              exact optStopTerm1_sum_le_fourteen_mul_tree_harmonic h5 hwo hw3 hnp
          _ = ∑ p ∈ S_pairs, 14 * logHarmonicSum (ReachesSeed (syrPreimageChild (u p.1) p.2)) X := by
              refine Finset.sum_congr rfl fun p hp => ?_
              have h5 := (hS_elig p hp).1
              have hne : (syrPreimageChild (u p.1) p.2 : ℝ) ≠ 0 := by exact_mod_cast (by omega : syrPreimageChild (u p.1) p.2 ≠ 0)
              field_simp [hne]
          _ = 14 * ∑ p ∈ S_pairs, logHarmonicSum (ReachesSeed (syrPreimageChild (u p.1) p.2)) X := by
              rw [← Finset.mul_sum]
          _ ≤ 14 * logHarmonicSum (CollatzMinBound M₂) X :=
              mul_le_mul_of_nonneg_left (full_fan_disjoint_logHarmonic_sum_le hu S_pairs hS_valid hcov2) (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left (hX2 X hX2_le) (by norm_num))
  have ht1_clean : 14 * ((ε / (56 * Real.log 3)) * Real.log (X : ℝ)) = (ε / 4) * (D : ℝ) := by
    have hlogX : Real.log (X : ℝ) = (D : ℝ) * Real.log 3 := by
      dsimp [X]; rw [Nat.cast_pow, Real.log_pow]; norm_num
    rw [hlogX]; field_simp [hl3_pos.ne']; ring
  have ht2_each : ∀ d ∈ Finset.Icc 1 D,
      ∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
          optStopTerm2 (syrPreimageChild (u p.1) p.2) X d ≤ ε / 2 := fun d hd => by
    have hd_m := Finset.mem_Icc.mp hd
    have hW_elig : ∀ w ∈ W_set, 5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧
        (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) ∧ w ≤ X := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
      have hel := hS_elig p hp
      exact ⟨hel.1, hel.2.1, hel.2.2.1, hel.2.2.2, hwX_pair p hp⟩
    have hW_disj : ∀ w₁ ∈ W_set, ∀ w₂ ∈ W_set, w₁ ≠ w₂ → ∀ m : ℕ, ReachesSeed w₁ m → ¬ ReachesSeed w₂ m := by
      intro w₁ hw1 w₂ hw2 hne m hr1 hr2
      rcases Finset.mem_image.mp hw1 with ⟨p₁, hp1, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨p₂, hp2, rfl⟩
      have h1 := hS_valid p₁ hp1
      have h2 := hS_valid p₂ hp2
      exact hdisj p₁.1 p₁.2 p₂.1 p₂.2 h1.1 h2.1 h1.2 h2.2
        (fun heq => hne (by rw [congrArg Prod.fst heq, congrArg Prod.snd heq])) m hr1 hr2
    have hj := (hjoint W_set X d hX9 hd_m.1 (by rw [hlog3X]; exact hd_m.2) hW_elig hW_disj).1
    rw [Finset.sum_image hroot_inj, Finset.sum_image hroot_inj] at hj
    have hsum_odd := full_fan_disjoint_oddAllSet_sum_le (X := X) hu S_pairs hS_valid hcov1
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hreach_le := hX1 X hX1_le
    have hj2 : (∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
          optStopTerm2 (syrPreimageChild (u p.1) p.2) X d) ^ 3 ≤ (ε / 2) ^ 3 := by
      calc (∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
            optStopTerm2 (syrPreimageChild (u p.1) p.2) X d) ^ 3
          ≤ C_joint * ((∑ p ∈ S_pairs, ((oddAllSet (syrPreimageChild (u p.1) p.2) X).card : ℝ)) / (X : ℝ)) := hj
        _ ≤ C_joint * ((seedReachCount (CollatzMinBound M₁) X : ℝ) / (X : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_odd hX_pos.le) hCj_pos.le
        _ ≤ C_joint * (((ε / 2) ^ 3) / (2 * C_joint)) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hX_pos).mpr hreach_le) hCj_pos.le
        _ ≤ (ε / 2) ^ 3 := by
            have hcub_nn : 0 ≤ (ε / 2) ^ 3 := by positivity
            have hsimp : C_joint * (((ε / 2) ^ 3) / (2 * C_joint)) = (ε / 2) ^ 3 / 2 := by
              field_simp [hCj_pos.ne']
            linarith only [hcub_nn, hsimp]
    by_contra hlt
    have hgt : ε / 2 < ∑ p ∈ S_pairs, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
        optStopTerm2 (syrPreimageChild (u p.1) p.2) X d := lt_of_not_ge hlt
    have hpow := pow_lt_pow_left₀ hgt (by positivity : 0 ≤ ε / 2) (by decide : 3 ≠ 0)
    linarith only [hpow, hj2]
  have ht2_sum :
      ∑ d ∈ Finset.Icc 1 D, ∑ p ∈ S_pairs,
          (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) * optStopTerm2 (syrPreimageChild (u p.1) p.2) X d ≤
        (ε / 2) * (D : ℝ) := by
    calc ∑ d ∈ Finset.Icc 1 D, ∑ p ∈ S_pairs,
          (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) * optStopTerm2 (syrPreimageChild (u p.1) p.2) X d
        ≤ ∑ _d ∈ Finset.Icc 1 D, (ε / 2) := Finset.sum_le_sum ht2_each
      _ = (ε / 2) * (D : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, show D + 1 - 1 = D by omega, nsmul_eq_mul]; ring
  have htot :
      ∑ p ∈ S_pairs, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
          ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) ≤
        ((ε / 4) + (ε / 2)) * (D : ℝ) := by
    have h1 := hstep_weight
    rw [hopt_id] at h1
    linarith only [h1, ht1_sum, ht1_clean, ht2_sum]
  calc (1 / (D : ℝ)) * ∑ p ∈ S_pairs,
          (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
            ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2)
      ≤ (1 / (D : ℝ)) * (((ε / 4) + (ε / 2)) * (D : ℝ)) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
    _ = (3 / 4 : ℝ) * ε := by field_simp [hD_pos.ne']; ring
    _ ≤ ε := by linarith

/-- **Parallelogram Truncated Cesàro Side-Ray Flux Cauchy Decay (`0` Premises, `Track 61A`, `#434`):**
On `[N_ε + 1, ∞)`, every truncated box `(t, k, a) ∈ [N₁ + 1, N₂] × [1, D] × [0, A)` of
`sideRayFluxTerm u hu k t a` obeys `(1 / D) * ∑ ≤ ε` for all `D ≥ D₀`. -/
theorem unconditional_side_ray_flux_cesaro_cauchy
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {ε : ℝ} (hε : 0 < ε) :
    ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ N₁ N₂ A : ℕ, N_ε ≤ N₁ → N₁ < N₂ →
      ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
        (1 / (D : ℝ)) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
          ∑ a ∈ Finset.range A, sideRayFluxTerm u hu k t a ≤ ε := by
  obtain ⟨N_ε, hN1, hvan⟩ := unconditional_full_fan_cesaro_flux_asymptotic_vanishing hu (by positivity : 0 < ε / 2)
  refine ⟨N_ε, hN1, fun N₁ N₂ A hN1_le hN12 => ?_⟩
  let S_pairs : Finset (ℕ × ℕ) :=
    ((Finset.Icc (N₁ + 1) N₂) ×ˢ Finset.range A).filter (fun p => isValidSideRay u hu p.1 p.2)
  have hS : ∀ p ∈ S_pairs, N_ε ≤ p.1 ∧ isValidSideRay u hu p.1 p.2 := fun p hp => by
    have hm := Finset.mem_filter.mp hp
    have hp1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hm.1).1).1
    exact ⟨by omega, hm.2⟩
  obtain ⟨D₀_raw, hD0_2, hD0_bd⟩ := hvan S_pairs hS
  let C_head : ℝ := ∑ p ∈ S_pairs,
    (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) * 14
  have hCh_nn : 0 ≤ C_head := Finset.sum_nonneg fun _ _ => by positivity
  let D₀ : ℕ := max (D₀_raw + 1) (Nat.ceil (2 * C_head / ε) + 2)
  refine ⟨D₀, by omega, fun D hD => ?_⟩
  have hDm1_ge : D₀_raw ≤ D - 1 := by omega
  have hbd_tail := hD0_bd (D - 1) hDm1_ge
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hDm1_pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D - 1)
  have htail_mul :
      ∑ p ∈ S_pairs, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
          ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) ≤
        (ε / 2) * (D : ℝ) := by
    have h2 : ∑ p ∈ S_pairs, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
          ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) ≤
        (ε / 2) * ((D - 1 : ℕ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hbd_tail hDm1_pos.le
      have hsimpl : ((D - 1 : ℕ) : ℝ) * ((1 / ((D - 1 : ℕ) : ℝ)) *
          ∑ p ∈ S_pairs, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
            ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2)) =
          ∑ p ∈ S_pairs, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
            ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) := by
        field_simp [hDm1_pos.ne']
      linarith only [hm, hsimpl]
    have hDm1_le_D : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.sub_le D 1
    nlinarith only [h2, hDm1_le_D, hε]
  have hshift : ∀ p ∈ S_pairs,
      ∑ k ∈ Finset.Icc 1 D, towerEigVec k (syrPreimageChild (u p.1) p.2) =
        towerEigVec 1 (syrPreimageChild (u p.1) p.2) +
          ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) := fun p _ => by
    have hsplit : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    congr 1
    refine Finset.sum_bij (fun k _ => k - 1)
      (fun k hk => by rw [Finset.mem_Icc] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun k₁ hk1 k₂ hk2 h => by rw [Finset.mem_Icc] at hk1 hk2; omega)
      (fun d hd => by rw [Finset.mem_Icc] at hd; exact ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk => by rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])
  have hhead_le : ∑ p ∈ S_pairs, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
        towerEigVec 1 (syrPreimageChild (u p.1) p.2) ≤ C_head := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hm := hS p hp
    have hw3 := (full_fan_side_ray_disjoint_trees hu).1 p.1 p.2 (by omega) hm.2 |>.2.2.2.1
    have hv1 : towerEigVec 1 (syrPreimageChild (u p.1) p.2) ≤ 14 := by
      have h := (towerEigVec_pos (k := 1) le_rfl hw3).2.1
      simpa using h
    exact mul_le_mul_of_nonneg_left hv1 (by positivity)
  have hbox_eq : ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D, ∑ a ∈ Finset.range A,
        sideRayFluxTerm u hu k t a =
      ∑ p ∈ S_pairs, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc 1 D, towerEigVec k (syrPreimageChild (u p.1) p.2) := by
    rw [Finset.sum_comm]
    have hinner : ∑ k ∈ Finset.Icc 1 D, ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ a ∈ Finset.range A,
          sideRayFluxTerm u hu k t a =
        ∑ k ∈ Finset.Icc 1 D, ∑ p ∈ S_pairs,
          (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
            towerEigVec k (syrPreimageChild (u p.1) p.2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_product']
      unfold S_pairs
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [sideRayFluxTerm]
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
  have hC_D : C_head ≤ (ε / 2) * (D : ℝ) := by
    have hceil : 2 * C_head / ε ≤ (D : ℝ) := by
      have hc : 2 * C_head / ε ≤ (Nat.ceil (2 * C_head / ε) : ℝ) := Nat.le_ceil _
      have hd : (Nat.ceil (2 * C_head / ε) : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 * C_head / ε) ≤ D)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ ε / 2)
    have hsimp : (ε / 2) * (2 * C_head / ε) = C_head := by field_simp [hε.ne']
    linarith only [hmul, hsimp]
  have hsum_bd : ∑ p ∈ S_pairs, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
        ∑ k ∈ Finset.Icc 1 D, towerEigVec k (syrPreimageChild (u p.1) p.2) ≤ ε * (D : ℝ) := by
    have hdecomp : ∑ p ∈ S_pairs, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc 1 D, towerEigVec k (syrPreimageChild (u p.1) p.2) =
        ∑ p ∈ S_pairs, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
          towerEigVec 1 (syrPreimageChild (u p.1) p.2) +
        ∑ p ∈ S_pairs, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
          ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hshift p hp, mul_add]
    linarith only [hdecomp, hhead_le, hC_D, htail_mul]
  calc (1 / (D : ℝ)) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
          ∑ a ∈ Finset.range A, sideRayFluxTerm u hu k t a
      = (1 / (D : ℝ)) * ∑ p ∈ S_pairs, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
          ∑ k ∈ Finset.Icc 1 D, towerEigVec k (syrPreimageChild (u p.1) p.2) := by rw [hbox_eq]
    _ ≤ (1 / (D : ℝ)) * (ε * (D : ℝ)) := mul_le_mul_of_nonneg_left hsum_bd (by positivity)
    _ = ε := by field_simp [hD_pos.ne']

/-! ## 3. Unconditional Spine Cesàro Potential Uniform Ceiling (`0` Premises) -/

/-- **Unconditional Spine Cesàro Potential Uniform Ceiling (`0` Premises, `Track 61A`, `#434`):**
For every non-periodic Syracuse node `u t ≥ 5` (`t ≥ 1`) and stopping depth `D ≥ 2` with
`u t ≤ 3 ^ D`, `(1 / (u t * D)) * ∑ d ∈ Icc 1 D, v^(d+1)(u t) ≤ C_univ`. -/
theorem unconditional_spine_cesaro_potential_uniform_ceiling :
    ∃ C_univ : ℝ, 0 < C_univ ∧
      ∀ {u : ℕ → ℕ} (_hu : IsNonperiodicSyracuseOrbit u) (t D : ℕ),
        1 ≤ t → 5 ≤ u t → 2 ≤ D → u t ≤ 3 ^ D →
        (1 / ((u t : ℝ) * (D : ℝ))) *
          ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (u t) ≤ C_univ := by
  obtain ⟨C_joint, hCj_pos, hjoint⟩ := joint_roots_wt_cancelled_optStopTerm2_bound
  refine ⟨35 + max C_joint 1, by positivity, fun {u} hu t D ht1 hu5 hD2 hut_le => ?_⟩
  let w := u t
  let X := 3 ^ D
  have hw_odd : w % 2 = 1 := (hu.1 t).2
  have hw3 : w % 3 ≠ 0 := ssb_orbit_coprime_three hu ht1
  have hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w := by
    intro j hj heq
    rcases ssb_orbit_forward_pos hu j t hj with ⟨e, k, hk1, hform⟩
    have heq' : 2 ^ e * u (t + k) = w := hform.symm.trans heq
    have he0 : e = 0 := by
      by_contra hne
      have hev : (2 ^ e * u (t + k)) % 2 = 0 :=
        Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 hne) _)
      omega
    subst he0; rw [pow_zero, one_mul] at heq'
    have ht_eq := hu.2.1 heq'
    omega
  have hX9 : 9 ≤ X :=
    le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hD2)
  have hlog3X : Nat.log 3 X = D := Nat.log_pow (by decide : 1 < 3) D
  have hopt_id : (1 / (w : ℝ)) * ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) w =
      (1 / (w : ℝ)) * ∑ d ∈ Finset.Icc 1 D, optStopTerm1 w X d +
      ∑ d ∈ Finset.Icc 1 D, (1 / (w : ℝ)) * optStopTerm2 w X d := by
    have hsum : ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) w =
        ∑ d ∈ Finset.Icc 1 D, optStopTerm1 w X d + ∑ d ∈ Finset.Icc 1 D, optStopTerm2 w X d := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun d _ => (syracuse_bounded_horizon_optional_stopping hut_le).2.2.1
    rw [hsum, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have ht1_bd : (1 / (w : ℝ)) * ∑ d ∈ Finset.Icc 1 D, optStopTerm1 w X d ≤ 35 * (D : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left
      (optStopTerm1_sum_le_fourteen_mul_tree_harmonic (X := X) (D := D) hu5 hw_odd hw3 hnp)
      (by positivity : 0 ≤ (1 : ℝ) / (w : ℝ))
    have h2 : (1 / (w : ℝ)) * (14 * (w : ℝ) * logHarmonicSum (ReachesSeed w) X) =
        14 * logHarmonicSum (ReachesSeed w) X := by field_simp [hw_pos.ne']
    have hharm : logHarmonicSum (ReachesSeed w) X ≤ 1 + Real.log (X : ℝ) := by
      unfold logHarmonicSum
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
      exact fiba_harmonic_le_one_add_log X (by omega)
    have hl3_lt2 : Real.log 3 < 2 := by
      have hexp : Real.exp 2 > (7 : ℝ) := by
        have h1e : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        rw [show (2 : ℝ) = 1 + 1 by ring, Real.exp_add]
        nlinarith
      rw [← Real.log_exp 2]
      exact Real.log_lt_log (by norm_num) (by linarith)
    have hlogX : Real.log (X : ℝ) = (D : ℝ) * Real.log 3 := by
      dsimp [X]; rw [Nat.cast_pow, Real.log_pow]; norm_num
    have hD2R : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
    have hlog_bd : Real.log (X : ℝ) ≤ 2 * (D : ℝ) := by
      rw [hlogX]; nlinarith only [hl3_lt2, hD2R]
    linarith only [h1, h2, hharm, hlog_bd, hD2R]
  have ht2_each : ∀ d ∈ Finset.Icc 1 D, (1 / (w : ℝ)) * optStopTerm2 w X d ≤ max C_joint 1 := fun d hd => by
    have hd_m := Finset.mem_Icc.mp hd
    have hsing := (hjoint ({w} : Finset ℕ) X d hX9 hd_m.1 (by rw [hlog3X]; exact hd_m.2)
      (fun y hy => by rw [Finset.mem_singleton.mp hy]; exact ⟨hu5, hw_odd, hw3, hnp, hut_le⟩)
      (fun y₁ hy1 y₂ hy2 hne => by
        rw [Finset.mem_singleton.mp hy1, Finset.mem_singleton.mp hy2] at hne
        exact absurd rfl hne))
    have hcard_le : (((oddAllSet w X).card : ℝ) / (X : ℝ)) ≤ 1 := by
      have hc : (oddAllSet w X).card ≤ X := by simpa using hsing.2
      have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      exact (div_le_one hX_pos).mpr (by exact_mod_cast hc)
    have hcube : ((1 / (w : ℝ)) * optStopTerm2 w X d) ^ 3 ≤ (max C_joint 1) ^ 3 := by
      have h1 : ((1 / (w : ℝ)) * optStopTerm2 w X d) ^ 3 ≤ C_joint := by
        have hs1 : (∑ y ∈ ({w} : Finset ℕ), (1 / (y : ℝ)) * optStopTerm2 y X d) =
            (1 / (w : ℝ)) * optStopTerm2 w X d := by simp
        have hs2 : (∑ y ∈ ({w} : Finset ℕ), ((oddAllSet y X).card : ℝ)) =
            ((oddAllSet w X).card : ℝ) := by simp
        rw [hs1, hs2] at hsing
        exact hsing.1.trans (mul_le_of_le_one_right hCj_pos.le hcard_le)
      have hm1 : 1 ≤ max C_joint 1 := le_max_right _ _
      have hmC : C_joint ≤ max C_joint 1 := le_max_left _ _
      nlinarith [sq_nonneg (max C_joint 1 - 1)]
    by_contra hlt
    have hpow := pow_lt_pow_left₀ (lt_of_not_ge hlt) (by positivity : 0 ≤ max C_joint 1) (by decide : 3 ≠ 0)
    linarith only [hpow, hcube]
  have ht2_sum : ∑ d ∈ Finset.Icc 1 D, (1 / (w : ℝ)) * optStopTerm2 w X d ≤
      max C_joint 1 * (D : ℝ) := by
    calc ∑ d ∈ Finset.Icc 1 D, (1 / (w : ℝ)) * optStopTerm2 w X d
        ≤ ∑ _d ∈ Finset.Icc 1 D, max C_joint 1 := Finset.sum_le_sum ht2_each
      _ = max C_joint 1 * (D : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, show D + 1 - 1 = D by omega, nsmul_eq_mul]; ring
  calc (1 / ((u t : ℝ) * (D : ℝ))) * ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (u t)
      = (1 / (D : ℝ)) * ((1 / (w : ℝ)) * ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) w) := by
          dsimp [w]; field_simp [hw_pos.ne', hD_pos.ne']
    _ ≤ (1 / (D : ℝ)) * ((35 + max C_joint 1) * (D : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith only [hopt_id, ht1_bd, ht2_sum]
    _ = 35 + max C_joint 1 := by field_simp [hD_pos.ne']

/-! ## 4. Phase-0 Dead-End Certificates (`DE-0144` & `DE-0145`) & Principal `#434` -/

/-- **`DE-0144` & `DE-0145` Structural Barrier Certificates (`0` Premises, `Track 61A`, `#434`):**
1. (`DE-0144`) Exact `a = 4` valuation law `3 * (13 * syrPreimageChild r 4 - 1) = 16 * (13 * r - 1)`
   for `1 ≤ r`, with `k = 11, 12` minimisers `87316, 441610` having `27 ∣ (13 * r - 1)` and `¬ 81 ∣ (13 * r - 1)`.
2. (`DE-0145`) Strict top-trit negative-moment convexity across mod-`9` fibres over `mod 3`. -/
theorem de0144_and_de0145_barrier_certificates :
    (∀ r : ℕ, 1 ≤ r → isValidSyrPreimageExp r 4 →
      3 * (13 * syrPreimageChild r 4 - 1) = 16 * (13 * r - 1)) ∧
    ((27 ∣ (13 * 87316 - 1) ∧ ¬ (81 ∣ (13 * 87316 - 1))) ∧
     (27 ∣ (13 * 441610 - 1) ∧ ¬ (81 ∣ (13 * 441610 - 1)))) ∧
    ((towerEigVec 1 1)⁻¹ <
        (1 / 3 : ℝ) * ((towerEigVec 2 1)⁻¹ + (towerEigVec 2 4)⁻¹ + (towerEigVec 2 7)⁻¹) ∧
     (towerEigVec 1 2)⁻¹ <
        (1 / 3 : ℝ) * ((towerEigVec 2 2)⁻¹ + (towerEigVec 2 5)⁻¹ + (towerEigVec 2 8)⁻¹)) := by
  refine ⟨fun r hr hval => ?_, by decide, ?_⟩
  · unfold syrPreimageChild
    rcases hval with ⟨_, hmod3, _⟩
    have hdiv3 : 3 ∣ 2 ^ 4 * r - 1 := Nat.dvd_of_mod_eq_zero (by omega)
    have hmul3 : 3 * ((2 ^ 4 * r - 1) / 3) = 2 ^ 4 * r - 1 := Nat.mul_div_cancel' hdiv3
    have h16 : 2 ^ 4 * r = 16 * r := by ring
    rw [h16] at hmul3
    omega
  · rw [towerEigVec_k2_eq_modNineEigVec 1, towerEigVec_k2_eq_modNineEigVec 4,
      towerEigVec_k2_eq_modNineEigVec 7, towerEigVec_k2_eq_modNineEigVec 2,
      towerEigVec_k2_eq_modNineEigVec 5, towerEigVec_k2_eq_modNineEigVec 8]
    simp only [towerEigVec, towerBaseV1, modThreeFibreAvg, modNineEigVec]
    constructor <;> norm_num

/-- **Principal Declaration `#434` (`Track 61A`: Unconditional Full-Fan Cesàro Flux Vanishing,
Truncated Parallelogram Cauchy Decay, Uniform Spine Potential Ceiling, & `DE-0144`/`DE-0145`):** -/
theorem unconditional_full_fan_cesaro_flux_vanishing_and_spine_potential_cauchy :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {ε : ℝ}, 0 < ε →
      ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ (S_pairs : Finset (ℕ × ℕ)),
        (∀ p ∈ S_pairs, N_ε ≤ p.1 ∧ isValidSideRay u hu p.1 p.2) →
        ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
          (1 / (D : ℝ)) * ∑ p ∈ S_pairs,
            (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
              ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) ≤ ε) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {ε : ℝ}, 0 < ε →
      ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ N₁ N₂ A : ℕ, N_ε ≤ N₁ → N₁ < N₂ →
        ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
          (1 / (D : ℝ)) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
            ∑ a ∈ Finset.range A, sideRayFluxTerm u hu k t a ≤ ε) ∧
    (∃ C_univ : ℝ, 0 < C_univ ∧
      ∀ {u : ℕ → ℕ} (_hu : IsNonperiodicSyracuseOrbit u) (t D : ℕ),
        1 ≤ t → 5 ≤ u t → 2 ≤ D → u t ≤ 3 ^ D →
        (1 / ((u t : ℝ) * (D : ℝ))) *
          ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (u t) ≤ C_univ) ∧
    ((∀ r : ℕ, 1 ≤ r → isValidSyrPreimageExp r 4 →
      3 * (13 * syrPreimageChild r 4 - 1) = 16 * (13 * r - 1)) ∧
     ((towerEigVec 1 1)⁻¹ <
        (1 / 3 : ℝ) * ((towerEigVec 2 1)⁻¹ + (towerEigVec 2 4)⁻¹ + (towerEigVec 2 7)⁻¹) ∧
      (towerEigVec 1 2)⁻¹ <
        (1 / 3 : ℝ) * ((towerEigVec 2 2)⁻¹ + (towerEigVec 2 5)⁻¹ + (towerEigVec 2 8)⁻¹))) :=
  ⟨fun {_} hu {_} hε => unconditional_full_fan_cesaro_flux_asymptotic_vanishing hu hε,
   fun {_} hu {_} hε => unconditional_side_ray_flux_cesaro_cauchy hu hε,
   unconditional_spine_cesaro_potential_uniform_ceiling,
   ⟨de0144_and_de0145_barrier_certificates.1, de0144_and_de0145_barrier_certificates.2.2⟩⟩

end CollatzAnalytic.FullFanCesaroFluxVanishingAndSpinePotentialCauchyCore

-- APAF Bioinformatics | FullFanCesaroFluxVanishingAndSpinePotentialCauchyCore.lean | Approved | 2026-12-16
