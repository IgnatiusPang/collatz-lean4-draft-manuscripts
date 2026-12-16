/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.FullFanCesaroFluxVanishingAndSpinePotentialCauchyCore

/-!
# Untruncated `tsum` Parallelogram Side-Ray Cesàro Vanishing & Dynamic Top-Shell Tail Folding (`Track 62A`, `#439`)

Eliminates `#434`'s finite-`A` ray truncation by splitting the infinite side-ray series
`∑' a, sideRayFluxTerm u hu k t a` dynamically at `a₀ = minExitExp (3^D) (u t)`:

1. **`towerEigVec_geom_forty_twenty_one_ub` & `towerEigVec_le_fourteen_mul_two_pow` (`0` premises):**
   Proves `towerEigVec k r ≤ 14 * (40 / 21)^(k - 1) ≤ 14 * 2^(k - 1)` for all `1 ≤ k` and `3 ∤ r`.
2. **`sideRayFlux_tsum_split_at_minExitExp` (`0` premises):**
   Uses `#417`'s `topShell_tail_fold_identity` to fold all off-spine side rays `a ≥ minExitExp X (u t)`
   into the single top-shell term `v^(k+1)(topShellTarget X (u t)) / topShellTarget X (u t)` whenever
   `u (t - 1) ≤ X`.
3. **`topShellTarget_flux_tail_exp_bound` (`0` premises):**
   At `X = 3 ^ D` (`u t ≤ 3 ^ D`, `1 ≤ k ≤ D`), bounds the folded tail uniformly by
   `(28 / 3) * (2 / 3) ^ D`.
4. **`unconditional_untruncated_tsum_side_ray_cesaro_vanishing` (`#439`, `0` premises):**
   Proves unconditional Cesàro vanishing of the full untruncated infinite `tsum` box over
   `(t, k) ∈ [N₁ + 1, N₂] × [1, D]` past a uniform horizon `N_ε`.
-/

namespace CollatzAnalytic.UntruncatedTsumSideRayCesaroAndTopShellTailFoldCore

open scoped BigOperators Classical
open Real Filter CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.CriticalOneColumnStochasticThreeAdicOperatorBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore
open CollatzAnalytic.DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore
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
open CollatzAnalytic.FullFanCesaroFluxVanishingAndSpinePotentialCauchyCore

/-! ## 1. Geometric Tower Ceiling & `minExitExp` Dynamic Tail Split -/

/-- Explicit geometric upper bound `towerEigVec k r ≤ 14 * (40 / 21)^(k - 1)` for `1 ≤ k`, `3 ∤ r`. -/
theorem towerEigVec_geom_forty_twenty_one_ub {k r : ℕ} (hk : 1 ≤ k) (hr3 : r % 3 ≠ 0) :
    towerEigVec k r ≤ 14 * (40 / 21 : ℝ) ^ (k - 1) :=
  (towerEigVec_pos hk hr3).2.1

/-- Exponential base-`2` relaxation `towerEigVec k r ≤ 14 * 2^(k - 1)` for `1 ≤ k`, `3 ∤ r`. -/
theorem towerEigVec_le_fourteen_mul_two_pow {k r : ℕ} (hk : 1 ≤ k) (hr3 : r % 3 ≠ 0) :
    towerEigVec k r ≤ 14 * (2 : ℝ) ^ (k - 1) := by
  have h1 := towerEigVec_geom_forty_twenty_one_ub hk hr3
  have hpow : (40 / 21 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ (k - 1) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (k - 1)
  linarith [mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 14)]

lemma sideRayFluxTerm_nonneg {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {k t a : ℕ} (hk : 1 ≤ k) :
    0 ≤ sideRayFluxTerm u hu k t a := by
  unfold sideRayFluxTerm
  split_ifs
  · exact mul_nonneg (by positivity) (towerEigVec_nonneg hk _)
  · exact le_rfl

/-- Exact spine-step threshold: if `u (t - 1) ≤ X` (`2 ≤ t`), then the spine exponent
`syrExp u hu (t - 1)` lies strictly below `minExitExp X (u t)`. -/
lemma syrExp_lt_minExitExp_of_le {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {t X : ℕ} (ht : 2 ≤ t) (hprev : u (t - 1) ≤ X) :
    syrExp u hu (t - 1) < minExitExp X (u t) := by
  have hut_pos : 0 < u t := (hu.1 t).1
  have hstep := (syrExp_spec hu (t - 1)).2
  rw [show t - 1 + 1 = t by omega] at hstep
  have hle_div : 2 ^ syrExp u hu (t - 1) ≤ (3 * X + 1) / u t :=
    (Nat.le_div_iff_mul_le hut_pos).mpr (by omega)
  have hpos_div : (3 * X + 1) / u t ≠ 0 := by
    have h1 : 1 ≤ 2 ^ syrExp u hu (t - 1) := Nat.one_le_pow _ 2 (by decide)
    omega
  have hlog_ge : syrExp u hu (t - 1) ≤ Nat.log 2 ((3 * X + 1) / u t) :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) hle_div
  unfold minExitExp
  omega

/-- **Dynamic Top-Shell Tail Folding (`0` Premises, `Track 62A`, `#439`):**
Whenever `u (t - 1) ≤ X`, splitting the convergent side-ray sum dynamically at
`a₀ = minExitExp X (u t)` folds the infinite tail into the single top-shell term
`towerEigVec (k + 1) (topShellTarget X (u t)) / (topShellTarget X (u t) : ℝ)`. -/
theorem sideRayFlux_tsum_split_at_minExitExp {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) {k t X : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t)
    (hprev : u (t - 1) ≤ X) :
    (∑' a : ℕ, sideRayFluxTerm u hu k t a) =
      (∑ a ∈ Finset.range (minExitExp X (u t)), sideRayFluxTerm u hu k t a) +
        towerEigVec (k + 1) (topShellTarget X (u t)) / (topShellTarget X (u t) : ℝ) := by
  have hcons := spine_side_branch_one_step_ray_conservation hu hk ht
  have hs_flux : Summable (sideRayFluxTerm u hu k t) := hcons.1
  have hsplit := (Summable.sum_add_tsum_compl (s := Finset.range (minExitExp X (u t))) hs_flux).symm
  have ha_t_lt : syrExp u hu (t - 1) < minExitExp X (u t) := syrExp_lt_minExitExp_of_le hu ht hprev
  have hut_pos : (0 : ℝ) < (u t : ℝ) := by exact_mod_cast (hu.1 t).1
  let e : ↑((Finset.range (minExitExp X (u t)) : Set ℕ)ᶜ) ≃
      {a : ℕ // minExitExp X (u t) ≤ a} :=
    { toFun := fun a => ⟨a.1, by
        have h := a.2
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at h
        exact h⟩
      invFun := fun a => ⟨a.1, by
        have h := a.2
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt]
        exact h⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have htail_fun : ∀ a : {a : ℕ // minExitExp X (u t) ≤ a},
      sideRayFluxTerm u hu k t a.1 = stepRayTerm k (u t) a.1 / (u t : ℝ) := fun a => by
    have ha_ne : a.1 ≠ syrExp u hu (t - 1) := by have := a.2; omega
    unfold sideRayFluxTerm isValidSideRay stepRayTerm
    by_cases hv : isValidSyrPreimageExp (u t) a.1
    · have hne' : a.1 ≠ syrExp u hu (t - 1) := ha_ne
      simp only [hv, hne', and_self, ne_eq, not_false_eq_true, ↓reduceIte]
      have hdiv3 : 3 ∣ 2 ^ a.1 * u t - 1 := by
        rcases hv with ⟨_, hm3, _⟩; omega
      have h1_le : 1 ≤ 2 ^ a.1 * u t :=
        Nat.mul_pos (pow_pos (by decide) _) (hu.1 t).1
      have hw_rel : 3 * syrPreimageChild (u t) a.1 + 1 = 2 ^ a.1 * u t := by
        unfold syrPreimageChild
        have hm := Nat.mul_div_cancel' hdiv3
        omega
      have hw_relR : (3 : ℝ) * (syrPreimageChild (u t) a.1 : ℝ) + 1 = (2 : ℝ) ^ a.1 * (u t : ℝ) := by
        exact_mod_cast hw_rel
      have h2a_ne : (2 : ℝ) ^ a.1 ≠ 0 := by positivity
      rw [hw_relR]
      field_simp [h2a_ne, hut_pos.ne']
    · simp only [hv, false_and, ↓reduceIte, zero_div]
  have hcomp_eq : (∑' a : ↑((Finset.range (minExitExp X (u t)) : Set ℕ)ᶜ),
        sideRayFluxTerm u hu k t a.1) =
      (∑' a : {a : ℕ // minExitExp X (u t) ≤ a}, stepRayTerm k (u t) a.1) / (u t : ℝ) := by
    have hts : (∑' a : ↑((Finset.range (minExitExp X (u t)) : Set ℕ)ᶜ),
          sideRayFluxTerm u hu k t a.1) =
        ∑' a : {a : ℕ // minExitExp X (u t) ≤ a}, sideRayFluxTerm u hu k t a.1 :=
      (e.symm.tsum_eq (fun a => sideRayFluxTerm u hu k t a.1)).symm
    have hfun_eq : (fun a : {a : ℕ // minExitExp X (u t) ≤ a} => sideRayFluxTerm u hu k t a.1) =
        fun a : {a : ℕ // minExitExp X (u t) ≤ a} => stepRayTerm k (u t) a.1 / (u t : ℝ) :=
      funext htail_fun
    rw [hts, hfun_eq, tsum_div_const]
  have hfold := topShell_tail_fold_identity hk X (u t)
  have hdiv_eq : ((1 / (2 : ℝ) ^ (minExitExp X (u t) - 1)) *
        towerEigVec (k + 1) (topShellTarget X (u t))) / (u t : ℝ) =
      towerEigVec (k + 1) (topShellTarget X (u t)) / (topShellTarget X (u t) : ℝ) := by
    unfold topShellTarget
    push_cast
    have h2ne : (2 : ℝ) ^ (minExitExp X (u t) - 1) ≠ 0 := by positivity
    field_simp [h2ne, hut_pos.ne']
  rw [hsplit, hcomp_eq, hfold, hdiv_eq]

/-- **Exponential Top-Shell Tail Decay (`0` Premises, `Track 62A`, `#439`):**
For `X = 3 ^ D`, `1 ≤ t`, `u t ≤ 3 ^ D`, and `1 ≤ k ≤ D`, the folded tail satisfies
`towerEigVec (k + 1) (topShellTarget (3 ^ D) (u t)) / topShellTarget (3 ^ D) (u t) ≤ (28 / 3) * (2 / 3) ^ D`. -/
theorem topShellTarget_flux_tail_exp_bound {u : ℕ → ℕ}
    (hu : IsNonperiodicSyracuseOrbit u) {t k D : ℕ} (ht : 1 ≤ t) (hk1 : 1 ≤ k) (hkD : k ≤ D)
    (hut_le : u t ≤ 3 ^ D) :
    towerEigVec (k + 1) (topShellTarget (3 ^ D) (u t)) /
        (topShellTarget (3 ^ D) (u t) : ℝ) ≤ (28 / 3 : ℝ) * (2 / 3 : ℝ) ^ D := by
  have hu3 : u t % 3 ≠ 0 := ssb_orbit_coprime_three hu ht
  have hpow2_3 : ∀ m : ℕ, 2 ^ m % 3 ≠ 0 := fun m hd => by
    have hcop : Nat.Coprime (2 ^ m) 3 := (by decide : Nat.Coprime 2 3).pow_left m
    exact absurd (Nat.dvd_of_mod_eq_zero hd) ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp hcop.symm)
  have hq_cop3 : topShellTarget (3 ^ D) (u t) % 3 ≠ 0 := by
    unfold topShellTarget
    intro hd
    have hmul : 3 ∣ 2 ^ (minExitExp (3 ^ D) (u t) - 1) * u t := Nat.dvd_of_mod_eq_zero hd
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hmul with h2 | hu_dvd
    · exact hpow2_3 _ (Nat.dvd_iff_mod_eq_zero.mp h2)
    · exact hu3 (Nat.dvd_iff_mod_eq_zero.mp hu_dvd)
  have hv_le : towerEigVec (k + 1) (topShellTarget (3 ^ D) (u t)) ≤ 14 * (2 : ℝ) ^ D := by
    have h1 := towerEigVec_le_fourteen_mul_two_pow (by omega : 1 ≤ k + 1) hq_cop3
    have hpow_le : (2 : ℝ) ^ (k + 1 - 1) ≤ (2 : ℝ) ^ D :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    linarith [mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 14)]
  have htb := topShellTarget_bounds (hu.1 t).1 hut_le
  have hq_loN : 3 * 3 ^ D < 2 * topShellTarget (3 ^ D) (u t) := by
    have := htb.2.2.1; omega
  have hq_lo : (3 / 2 : ℝ) * (3 : ℝ) ^ D ≤ (topShellTarget (3 ^ D) (u t) : ℝ) := by
    have hR : (3 : ℝ) * (3 : ℝ) ^ D < 2 * (topShellTarget (3 ^ D) (u t) : ℝ) := by exact_mod_cast hq_loN
    linarith
  have hq_pos : (0 : ℝ) < (topShellTarget (3 ^ D) (u t) : ℝ) := by
    have : (0 : ℝ) < (3 / 2 : ℝ) * (3 : ℝ) ^ D := by positivity
    linarith
  calc towerEigVec (k + 1) (topShellTarget (3 ^ D) (u t)) /
        (topShellTarget (3 ^ D) (u t) : ℝ)
      ≤ (14 * (2 : ℝ) ^ D) / ((3 / 2 : ℝ) * (3 : ℝ) ^ D) :=
          div_le_div₀ (by positivity) hv_le (by positivity) hq_lo
    _ = (28 / 3 : ℝ) * (2 / 3 : ℝ) ^ D := by
          rw [div_pow]; ring

/-! ## 2. Unconditional Untruncated `tsum` Cesàro Flux Vanishing (`#439`) -/

private lemma ut_disjoint_logHarmonic_sum_le {u : ℕ → ℕ}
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
    have h1 := hS p₁ hp1; have h2 := hS p₂ hp2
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

private lemma ut_disjoint_oddAllSet_sum_le {u : ℕ → ℕ}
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
    have h1 := hS p₁ hp1; have h2 := hS p₂ hp2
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

/-- **Principal Declaration `#439` (`Track 62A`: Unconditional Untruncated `tsum` Side-Ray
Cesàro Flux Vanishing, `0` Premises):**
Eliminates the finite-`A` truncation from `#434`: for every non-periodic Syracuse orbit `u` and
`0 < ε`, there exists `N_ε ≥ 1` past which every full untruncated `tsum` box `(N₁ + 1 .. N₂) × (1 .. D)`
satisfies `(1 / D) * ∑ t, ∑ k, (∑' a, sideRayFluxTerm u hu k t a) ≤ ε` for all sufficiently large `D ≥ D₀`. -/
theorem unconditional_untruncated_tsum_side_ray_cesaro_vanishing
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {ε : ℝ} (hε : 0 < ε) :
    ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ N₁ N₂ : ℕ, N_ε ≤ N₁ → N₁ < N₂ →
      ∃ D₀ : ℕ, 2 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
        (1 / (D : ℝ)) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
          (∑' a : ℕ, sideRayFluxTerm u hu k t a) ≤ ε := by
  obtain ⟨C_joint, hCj_pos, hjoint⟩ := joint_roots_wt_cancelled_optStopTerm2_bound
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨M₁, X₁, hX1⟩ := unconditional_tao_remark116_nat_density_zero_above_floor
    (((ε / 3) ^ 3) / (2 * C_joint)) (by positivity)
  obtain ⟨M₂, X₂, hX2⟩ := unconditional_tao_log_density_zero_above_floor
    (ε / (84 * Real.log 3)) (by positivity)
  let M : ℕ := max M₁ M₂
  obtain ⟨N_rec, _, hM_lo, hrec⟩ :=
    unconditional_arbitrarily_high_strict_tail_record hu 0 (max (2 * M + 2) 5)
  obtain ⟨N_star, _, hcov⟩ :=
    full_fan_exception_free_collatzMinBound_horizon hu M N_rec
      (lt_of_le_of_lt (le_max_left _ _) hM_lo) hrec
  refine ⟨max (N_star + 1) 2, by omega, fun N₁ N₂ hN1_le hN12 => ?_⟩
  let C_k1 : ℝ := ∑ t ∈ Finset.Icc (N₁ + 1) N₂, (∑' a : ℕ, sideRayFluxTerm u hu 1 t a)
  have hCk1_nn : 0 ≤ C_k1 := Finset.sum_nonneg fun t _ =>
    tsum_nonneg fun _ => sideRayFluxTerm_nonneg hu le_rfl
  let U_max : ℕ := (Finset.Icc N₁ N₂).sup u
  let X_base : ℕ := max (max U_max 9) (max X₁ X₂)
  have htail_lim : Tendsto (fun D : ℕ => ((N₂ - N₁ : ℕ) : ℝ) * (28 / 3 : ℝ) * (2 / 3 : ℝ) ^ D)
      atTop (nhds 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℝ) < 1)).const_mul
      (((N₂ - N₁ : ℕ) : ℝ) * (28 / 3 : ℝ))
    simpa [mul_assoc] using h0
  obtain ⟨D_tail, hD_tail⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 6) (by positivity)
  let D₀ : ℕ := max (max (Nat.log 3 X_base + 2) D_tail) (Nat.ceil (6 * C_k1 / ε) + 2)
  refine ⟨D₀, by omega, fun D hD => ?_⟩
  let X : ℕ := 3 ^ D
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hDm1_pos : (0 : ℝ) < ((D - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D - 1)
  have hX_gt_base : X_base < X := by
    have hpow := Nat.lt_pow_succ_log_self (by decide : 1 < 3) X_base
    have hlogD : Nat.log 3 X_base + 1 ≤ D := by
      have : Nat.log 3 X_base + 2 ≤ D := (le_max_left _ _).trans ((le_max_left _ _).trans hD)
      omega
    exact lt_of_lt_of_le hpow (Nat.pow_le_pow_right (by decide : 1 ≤ 3) hlogD)
  have hX9 : 9 ≤ X := by
    have : 9 ≤ X_base := (le_max_right _ _).trans (le_max_left _ _)
    omega
  have hX1_le : X₁ ≤ X := by
    have : X₁ ≤ X_base := (le_max_left _ _).trans (le_max_right _ _)
    omega
  have hX2_le : X₂ ≤ X := by
    have : X₂ ≤ X_base := (le_max_right _ _).trans (le_max_right _ _)
    omega
  have hu_le_X : ∀ s : ℕ, N₁ ≤ s → s ≤ N₂ → u s ≤ X := fun s hs1 hs2 => by
    have hsup : u s ≤ U_max := Finset.le_sup (f := u) (Finset.mem_Icc.mpr ⟨hs1, hs2⟩)
    have hbase : U_max ≤ X_base := (le_max_left _ _).trans (le_max_left _ _)
    omega
  have htail_eps : ((N₂ - N₁ : ℕ) : ℝ) * (28 / 3 : ℝ) * (2 / 3 : ℝ) ^ D ≤ ε / 6 := by
    have hd := hD_tail D ((le_max_right _ _).trans ((le_max_left _ _).trans hD))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd.le
  have hCk1_eps : C_k1 ≤ (ε / 6) * (D : ℝ) := by
    have hceil : 6 * C_k1 / ε ≤ (D : ℝ) := by
      have hc : 6 * C_k1 / ε ≤ (Nat.ceil (6 * C_k1 / ε) : ℝ) := Nat.le_ceil _
      have hD_ceil : Nat.ceil (6 * C_k1 / ε) ≤ D := by
        have : Nat.ceil (6 * C_k1 / ε) + 2 ≤ D := (le_max_right _ _).trans hD
        omega
      exact hc.trans (by exact_mod_cast hD_ceil)
    have hm := mul_le_mul_of_nonneg_left hceil (by positivity : 0 ≤ ε / 6)
    have hid : (ε / 6) * (6 * C_k1 / ε) = C_k1 := by field_simp [hε.ne']
    linarith only [hm, hid]
  have hsplit_box :
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
          (∑' a : ℕ, sideRayFluxTerm u hu k t a) ≤
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
          (∑ a ∈ Finset.range (minExitExp X (u t)), sideRayFluxTerm u hu k t a) +
        (ε / 6) * (D : ℝ) := by
    have hpt : ∀ t ∈ Finset.Icc (N₁ + 1) N₂, ∀ k ∈ Finset.Icc 1 D,
        (∑' a : ℕ, sideRayFluxTerm u hu k t a) ≤
          (∑ a ∈ Finset.range (minExitExp X (u t)), sideRayFluxTerm u hu k t a) +
            (28 / 3 : ℝ) * (2 / 3 : ℝ) ^ D := fun t ht k hk => by
      have htm := Finset.mem_Icc.mp ht
      have hkm := Finset.mem_Icc.mp hk
      have hsp := sideRayFlux_tsum_split_at_minExitExp (X := X) hu hkm.1 (by omega)
        (hu_le_X (t - 1) (by omega) (by omega))
      have htb := topShellTarget_flux_tail_exp_bound (D := D) hu (by omega) hkm.1 hkm.2
        (hu_le_X t (by omega) htm.2)
      dsimp [X]
      linarith only [hsp, htb]
    have hsum1 : ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
          (∑' a : ℕ, sideRayFluxTerm u hu k t a) ≤
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
          ((∑ a ∈ Finset.range (minExitExp X (u t)), sideRayFluxTerm u hu k t a) +
            (28 / 3 : ℝ) * (2 / 3 : ℝ) ^ D) :=
      Finset.sum_le_sum fun t ht => Finset.sum_le_sum fun k hk => hpt t ht k hk
    have hconst : ∑ _t ∈ Finset.Icc (N₁ + 1) N₂, ∑ _k ∈ Finset.Icc 1 D,
          (28 / 3 : ℝ) * (2 / 3 : ℝ) ^ D =
        (((N₂ - N₁ : ℕ) : ℝ) * (28 / 3 : ℝ) * (2 / 3 : ℝ) ^ D) * (D : ℝ) := by
      rw [Finset.sum_const, Nat.card_Icc, show N₂ + 1 - (N₁ + 1) = N₂ - N₁ by omega]
      simp only [Finset.sum_const, Nat.card_Icc, show D + 1 - 1 = D by omega, nsmul_eq_mul]
      ring
    have htail_D : (((N₂ - N₁ : ℕ) : ℝ) * (28 / 3 : ℝ) * (2 / 3 : ℝ) ^ D) * (D : ℝ) ≤ (ε / 6) * (D : ℝ) :=
      mul_le_mul_of_nonneg_right htail_eps hD_pos.le
    simp_rw [Finset.sum_add_distrib] at hsum1
    linarith only [hsum1, hconst, htail_D]
  have hk1_split :
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
          (∑ a ∈ Finset.range (minExitExp X (u t)), sideRayFluxTerm u hu k t a) =
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
          (∑ a ∈ Finset.range (minExitExp X (u t)), sideRayFluxTerm u hu 1 t a) +
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ d ∈ Finset.Icc 1 (D - 1),
          (∑ a ∈ Finset.range (minExitExp X (u t)), sideRayFluxTerm u hu (d + 1) t a) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hset : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hset, Finset.sum_insert (by simp)]
    congr 1
    refine Finset.sum_bij (fun k _ => k - 1)
      (fun k hk => by rw [Finset.mem_Icc] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun k₁ hk1 k₂ hk2 h => by rw [Finset.mem_Icc] at hk1 hk2; omega)
      (fun d hd => by rw [Finset.mem_Icc] at hd; exact ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk => by rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])
  have hk1_le_Ck1 :
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂,
          (∑ a ∈ Finset.range (minExitExp X (u t)), sideRayFluxTerm u hu 1 t a) ≤ C_k1 := by
    refine Finset.sum_le_sum fun t ht => ?_
    have htm := Finset.mem_Icc.mp ht
    exact (spine_side_branch_one_step_ray_conservation hu le_rfl (by omega)).1.sum_le_tsum
      (Finset.range (minExitExp X (u t))) (fun a _ => sideRayFluxTerm_nonneg hu le_rfl)
  let S_D : Finset (ℕ × ℕ) :=
    ((Finset.Icc (N₁ + 1) N₂).biUnion (fun t =>
      (Finset.range (minExitExp X (u t))).image (fun a => (t, a)))).filter
      (fun p => isValidSideRay u hu p.1 p.2)
  have hS_valid : ∀ p ∈ S_D, N_star + 1 ≤ p.1 ∧ isValidSideRay u hu p.1 p.2 := fun p hp => by
    have hm := Finset.mem_filter.mp hp
    rcases Finset.mem_biUnion.mp hm.1 with ⟨t, ht, himg⟩
    rcases Finset.mem_image.mp himg with ⟨a, _, rfl⟩
    have htm := Finset.mem_Icc.mp ht
    exact ⟨by omega, hm.2⟩
  have hS_elig : ∀ p ∈ S_D,
      let w := syrPreimageChild (u p.1) p.2
      5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧ (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) ∧ w ≤ X := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    rcases Finset.mem_biUnion.mp hm.1 with ⟨t, ht, himg⟩
    rcases Finset.mem_image.mp himg with ⟨a, ha, rfl⟩
    have htm := Finset.mem_Icc.mp ht
    have ha_lt := Finset.mem_range.mp ha
    have hv := hS_valid (t, a) hp
    have hprops := (full_fan_side_ray_disjoint_trees hu).1 t a (by omega) hv.2
    have hut5 : 5 ≤ u t := by
      have huN : u N_rec + 2 ≤ u t := hrec t (by omega)
      have h5N : 5 < u N_rec := lt_of_le_of_lt (le_max_right _ _) hM_lo
      omega
    have hut_le := hu_le_X t (by omega) htm.2
    have htb := topShellTarget_bounds (hu.1 t).1 hut_le
    have hw_le_X : syrPreimageChild (u t) a ≤ X :=
      htb.2.2.2.2.1 a hm.2.1.1 (by omega)
    exact ⟨hprops.2.2.2.2.2.2.2 hut5, hprops.2.2.1, hprops.2.2.2.1, hprops.2.2.2.2.2.2.1, hw_le_X⟩
  have hS_valid1 : ∀ p ∈ S_D, 1 ≤ p.1 ∧ isValidSideRay u hu p.1 p.2 := fun p hp =>
    ⟨by have := (hS_valid p hp).1; omega, (hS_valid p hp).2⟩
  have hcov1 : ∀ p ∈ S_D, ∀ n : ℕ,
      ReachesSeed (syrPreimageChild (u p.1) p.2) n → CollatzMinBound M₁ n := fun p hp n hn k =>
    lt_of_le_of_lt (le_max_left M₁ M₂)
      (hcov p.1 p.2 (hS_valid p hp).1 (hS_valid p hp).2 n hn k)
  have hcov2 : ∀ p ∈ S_D, ∀ n : ℕ,
      ReachesSeed (syrPreimageChild (u p.1) p.2) n → CollatzMinBound M₂ n := fun p hp n hn k =>
    lt_of_le_of_lt (le_max_right M₁ M₂)
      (hcov p.1 p.2 (hS_valid p hp).1 (hS_valid p hp).2 n hn k)
  have hdisj := (full_fan_side_ray_disjoint_trees hu).2
  let W_set : Finset ℕ := S_D.image (fun p => syrPreimageChild (u p.1) p.2)
  have hroot_inj : ∀ p₁ ∈ S_D, ∀ p₂ ∈ S_D,
      syrPreimageChild (u p₁.1) p₁.2 = syrPreimageChild (u p₂.1) p₂.2 → p₁ = p₂ := by
    intro p₁ hp1 p₂ hp2 heq
    by_contra hne
    have h1 := hS_valid1 p₁ hp1; have h2 := hS_valid1 p₂ hp2
    exact hdisj p₁.1 p₁.2 p₂.1 p₂.2 h1.1 h2.1 h1.2 h2.2 hne
      (syrPreimageChild (u p₁.1) p₁.2) ⟨0, rfl⟩ ⟨0, heq⟩
  have htail_box_eq :
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ d ∈ Finset.Icc 1 (D - 1),
          (∑ a ∈ Finset.range (minExitExp X (u t)), sideRayFluxTerm u hu (d + 1) t a) =
        ∑ p ∈ S_D, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
          ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) := by
    rw [Finset.sum_comm]
    have hinner : ∀ d ∈ Finset.Icc 1 (D - 1),
        ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ a ∈ Finset.range (minExitExp X (u t)),
          sideRayFluxTerm u hu (d + 1) t a =
        ∑ p ∈ S_D, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
          towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) := fun d _ => by
      have hbi :
          ∑ p ∈ (Finset.Icc (N₁ + 1) N₂).biUnion (fun t =>
              (Finset.range (minExitExp X (u t))).image (fun a => (t, a))),
              sideRayFluxTerm u hu (d + 1) p.1 p.2 =
            ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ a ∈ Finset.range (minExitExp X (u t)),
              sideRayFluxTerm u hu (d + 1) t a := by
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_image]
          intro a₁ _ a₂ _ heq; exact (Prod.ext_iff.mp heq).2
        · intro t₁ _ t₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨a₁, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨a₂, _, heq⟩
          exact hne (Prod.ext_iff.mp heq).1.symm
      rw [← hbi]
      unfold S_D
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp [sideRayFluxTerm]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
  have hstep_weight :
      ∑ p ∈ S_D, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
          ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) ≤
        ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
          ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 (syrPreimageChild (u p.1) p.2) X d +
        ∑ d ∈ Finset.Icc 1 (D - 1), ∑ p ∈ S_D,
          (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) * optStopTerm2 (syrPreimageChild (u p.1) p.2) X d := by
    have hcoeff_le :
        ∑ p ∈ S_D, (3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1)) *
            ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) ≤
          ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
            ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hw_pos : (0 : ℝ) < (syrPreimageChild (u p.1) p.2 : ℝ) := by
        exact_mod_cast (by have := (hS_elig p hp).1; omega : 0 < syrPreimageChild (u p.1) p.2)
      have hc : 3 / (3 * (syrPreimageChild (u p.1) p.2 : ℝ) + 1) ≤ 1 / (syrPreimageChild (u p.1) p.2 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hw_pos]; linarith
      exact mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun d _ => towerEigVec_nonneg (by omega) _)
    have hsplit :
        ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
            ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) =
          ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
            ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 (syrPreimageChild (u p.1) p.2) X d +
          ∑ d ∈ Finset.Icc 1 (D - 1), ∑ p ∈ S_D,
            (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) * optStopTerm2 (syrPreimageChild (u p.1) p.2) X d := by
      have hs1 :
          ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
              ∑ d ∈ Finset.Icc 1 (D - 1), towerEigVec (d + 1) (syrPreimageChild (u p.1) p.2) =
            ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
              ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 (syrPreimageChild (u p.1) p.2) X d +
            ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
              ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm2 (syrPreimageChild (u p.1) p.2) X d := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun d _ =>
          (syracuse_bounded_horizon_optional_stopping (hS_elig p hp).2.2.2.2).2.2.1
      rw [hs1]; congr 1
      calc ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
              ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm2 (syrPreimageChild (u p.1) p.2) X d
          = ∑ p ∈ S_D, ∑ d ∈ Finset.Icc 1 (D - 1),
              (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) * optStopTerm2 (syrPreimageChild (u p.1) p.2) X d :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
        _ = ∑ d ∈ Finset.Icc 1 (D - 1), ∑ p ∈ S_D,
              (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) * optStopTerm2 (syrPreimageChild (u p.1) p.2) X d :=
            Finset.sum_comm
    linarith only [hcoeff_le, hsplit]
  have ht1_sum :
      ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
          ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 (syrPreimageChild (u p.1) p.2) X d ≤
        (ε / 6) * (D : ℝ) := by
    have h1 :
        ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
            ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 (syrPreimageChild (u p.1) p.2) X d ≤
          14 * logHarmonicSum (CollatzMinBound M₂) X := by
      calc ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
              ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 (syrPreimageChild (u p.1) p.2) X d
          ≤ ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
              (14 * (syrPreimageChild (u p.1) p.2 : ℝ) *
                logHarmonicSum (ReachesSeed (syrPreimageChild (u p.1) p.2)) X) := by
            refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (by positivity)
            obtain ⟨h5, hwo, hw3, hnp, _⟩ := hS_elig p hp
            exact optStopTerm1_sum_le_fourteen_mul_tree_harmonic h5 hwo hw3 hnp
        _ = 14 * ∑ p ∈ S_D, logHarmonicSum (ReachesSeed (syrPreimageChild (u p.1) p.2)) X := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hne : (syrPreimageChild (u p.1) p.2 : ℝ) ≠ 0 := by
              exact_mod_cast (by have := (hS_elig p hp).1; omega : syrPreimageChild (u p.1) p.2 ≠ 0)
            field_simp [hne]
        _ ≤ 14 * logHarmonicSum (CollatzMinBound M₂) X :=
            mul_le_mul_of_nonneg_left (ut_disjoint_logHarmonic_sum_le hu S_D hS_valid1 hcov2) (by norm_num)
    have hlogX : Real.log (X : ℝ) = (D : ℝ) * Real.log 3 := by
      dsimp [X]; rw [Nat.cast_pow, Real.log_pow]; norm_num
    have h2 : 14 * ((ε / (84 * Real.log 3)) * Real.log (X : ℝ)) = (ε / 6) * (D : ℝ) := by
      rw [hlogX]; field_simp [hl3_pos.ne']; ring
    exact h1.trans ((mul_le_mul_of_nonneg_left (hX2 X hX2_le) (by norm_num)).trans_eq h2)
  have hlog3X : Nat.log 3 X = D := Nat.log_pow (by decide : 1 < 3) D
  have ht2_each : ∀ d ∈ Finset.Icc 1 (D - 1),
      ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
          optStopTerm2 (syrPreimageChild (u p.1) p.2) X d ≤ ε / 3 := fun d hd => by
    have hd_m := Finset.mem_Icc.mp hd
    have hW_elig : ∀ w ∈ W_set, 5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧
        (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) ∧ w ≤ X := fun w hw => by
      rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
      exact hS_elig p hp
    have hW_disj : ∀ w₁ ∈ W_set, ∀ w₂ ∈ W_set, w₁ ≠ w₂ → ∀ m : ℕ, ReachesSeed w₁ m → ¬ ReachesSeed w₂ m := by
      intro w₁ hw1 w₂ hw2 hne m hr1 hr2
      rcases Finset.mem_image.mp hw1 with ⟨p₁, hp1, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨p₂, hp2, rfl⟩
      have h1 := hS_valid1 p₁ hp1; have h2 := hS_valid1 p₂ hp2
      exact hdisj p₁.1 p₁.2 p₂.1 p₂.2 h1.1 h2.1 h1.2 h2.2
        (fun heq => hne (by rw [congrArg Prod.fst heq, congrArg Prod.snd heq])) m hr1 hr2
    have hj := (hjoint W_set X d hX9 hd_m.1 (by rw [hlog3X]; omega) hW_elig hW_disj).1
    rw [Finset.sum_image hroot_inj, Finset.sum_image hroot_inj] at hj
    have hsum_odd := ut_disjoint_oddAllSet_sum_le (X := X) hu S_D hS_valid1 hcov1
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hreach_le := hX1 X hX1_le
    have hj2 : (∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
          optStopTerm2 (syrPreimageChild (u p.1) p.2) X d) ^ 3 ≤ (ε / 3) ^ 3 := by
      calc (∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
            optStopTerm2 (syrPreimageChild (u p.1) p.2) X d) ^ 3
          ≤ C_joint * ((∑ p ∈ S_D, ((oddAllSet (syrPreimageChild (u p.1) p.2) X).card : ℝ)) / (X : ℝ)) := hj
        _ ≤ C_joint * ((seedReachCount (CollatzMinBound M₁) X : ℝ) / (X : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum_odd hX_pos.le) hCj_pos.le
        _ ≤ C_joint * (((ε / 3) ^ 3) / (2 * C_joint)) :=
            mul_le_mul_of_nonneg_left ((div_le_iff₀ hX_pos).mpr hreach_le) hCj_pos.le
        _ ≤ (ε / 3) ^ 3 := by
            have hcub_nn : 0 ≤ (ε / 3) ^ 3 := by positivity
            have hsimp : C_joint * (((ε / 3) ^ 3) / (2 * C_joint)) = (ε / 3) ^ 3 / 2 := by
              field_simp [hCj_pos.ne']
            linarith only [hcub_nn, hsimp]
    by_contra hlt
    have hgt : ε / 3 < ∑ p ∈ S_D, (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) *
        optStopTerm2 (syrPreimageChild (u p.1) p.2) X d := lt_of_not_ge hlt
    have hpow := pow_lt_pow_left₀ hgt (by positivity : 0 ≤ ε / 3) (by decide : 3 ≠ 0)
    linarith only [hpow, hj2]
  have ht2_sum :
      ∑ d ∈ Finset.Icc 1 (D - 1), ∑ p ∈ S_D,
          (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) * optStopTerm2 (syrPreimageChild (u p.1) p.2) X d ≤
        (ε / 3) * (D : ℝ) := by
    calc ∑ d ∈ Finset.Icc 1 (D - 1), ∑ p ∈ S_D,
          (1 / (syrPreimageChild (u p.1) p.2 : ℝ)) * optStopTerm2 (syrPreimageChild (u p.1) p.2) X d
        ≤ ∑ _d ∈ Finset.Icc 1 (D - 1), (ε / 3) := Finset.sum_le_sum ht2_each
      _ = (ε / 3) * ((D - 1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, show (D - 1) + 1 - 1 = D - 1 by omega, nsmul_eq_mul]; ring
      _ ≤ (ε / 3) * (D : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le D 1) (by positivity)
  have htot :
      ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
          (∑' a : ℕ, sideRayFluxTerm u hu k t a) ≤ (5 / 6 : ℝ) * ε * (D : ℝ) := by
    linarith only [hsplit_box, hk1_split, hk1_le_Ck1, hCk1_eps, htail_box_eq, hstep_weight, ht1_sum, ht2_sum]
  calc (1 / (D : ℝ)) * ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D,
          (∑' a : ℕ, sideRayFluxTerm u hu k t a)
      ≤ (1 / (D : ℝ)) * ((5 / 6 : ℝ) * ε * (D : ℝ)) :=
          mul_le_mul_of_nonneg_left htot (by positivity)
    _ = (5 / 6 : ℝ) * ε := by field_simp [hD_pos.ne']
    _ ≤ ε := by linarith

end CollatzAnalytic.UntruncatedTsumSideRayCesaroAndTopShellTailFoldCore

-- APAF Bioinformatics | UntruncatedTsumSideRayCesaroAndTopShellTailFoldCore.lean | Approved | 2026-12-16
