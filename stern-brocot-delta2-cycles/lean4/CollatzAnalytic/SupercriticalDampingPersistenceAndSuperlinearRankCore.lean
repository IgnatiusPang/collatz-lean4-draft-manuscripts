/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import Mathlib.Analysis.PSeries
import CollatzAnalytic.OrbitTailCatchmentExtinctionAndPureNatContrapositiveCore
import CollatzAnalytic.SupercriticalLinearRankGrowthAndTandemClimbABCCore

/-!
# Supercritical Damping Persistence, Riesz Propagation, & Superlinear Rank Growth (`#458`)

Resolves Tier 3C Open Question 1 Part 2 and Open Question 2 Part 1 from Campaign 64:
1. **Uniform Supercritical Integrating-Factor Floor (`0` Extra Premises Inside `∑ 1/u ≤ C`):**
   Proves `Real.exp (-(2 / 3 * syrFullHarmonicTail u (N₁ - 1))) ≤ spineDampingProd u N₁ N₂`
   (and hence `≥ exp(-(2 / 3 * C)) > 0`, converging uniformly to `1` as `N₁ → ∞`).
2. **Global Spine Riesz `(C, 2)` Positivity Propagation & `¬ AlmostAllBoundedOrbits`:**
   Positive Riesz `(C, 2)` `limsup ≥ η > 0` at **any single** supercritical spine node
   `u N₁` propagates a uniform positive Riesz `(C, 2)` floor and uniform positive upper natural
   density `> δ_* > 0` to **all** subsequent spine nodes `u N₂` (`N₁ ≤ N₂`), directly refuting
   `AlmostAllBoundedOrbits`.
3. **Fixed-Origin Uniform Superlinear Rearranged Rank Growth vs `DE-0152`:**
   Upgrades `#453` from fixed tail origin `N` to fixed global origin `N = 0`: for every `Λ > 0`,
   all sufficiently large `S : Finset ℕ` satisfy `Λ * |S| ≤ max_{k ∈ S} u (k + 1)`, while
   certifying `DE-0152` (`L_k = 2^{2^{k+1}}`, `V_k = (k+1)^2 2^{2^{k+1}}`) to prove pointwise
   `m log m` lower bounds fail even for convergent positive series `∑ 1 / x_m < ∞`.
-/

namespace CollatzAnalytic.SupercriticalDampingPersistenceAndSuperlinearRankCore

open scoped BigOperators Classical
open Filter
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
open CollatzAnalytic.RieszC2ZeroDensityOptionalStoppingBase
open CollatzAnalytic.RieszC2IntegratingFactorDampingAndSubsequenceTriggerCore
open CollatzAnalytic.SupercriticalConeSeriesSandwichAndParityFreeABCCore
open CollatzAnalytic.SupercriticalLinearRankGrowthAndTandemClimbABCCore
open CollatzAnalytic.OrbitTailCatchmentExtinctionAndPureNatContrapositiveCore

/-! ## 1. Uniform Supercritical Integrating-Factor Damping Floor -/

private lemma sdps_exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-(2 * x)) ≤ 1 - x := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h1_nn : 0 ≤ 1 + x := by linarith
  have hsq : (1 + x) ^ 2 ≤ Real.exp (2 * x) := by
    calc (1 + x) ^ 2 = (1 + x) * (1 + x) := by ring
      _ ≤ Real.exp x * Real.exp x := mul_le_mul h1 h1 h1_nn (Real.exp_pos x).le
      _ = Real.exp (x + x) := (Real.exp_add x x).symm
      _ = Real.exp (2 * x) := by ring_nf
  have h1mx : 0 ≤ 1 - x := by linarith
  have hcube : 1 ≤ (1 - x) * (1 + x) ^ 2 := by
    have hx2 : x ^ 2 ≤ x * (1 / 2) := by nlinarith
    have hpoly : (1 - x) * (1 + x) ^ 2 = 1 + x * (1 - x - x ^ 2) := by ring
    nlinarith
  have hprod : 1 ≤ (1 - x) * Real.exp (2 * x) :=
    hcube.trans (mul_le_mul_of_nonneg_left hsq h1mx)
  calc Real.exp (-(2 * x)) = 1 * Real.exp (-(2 * x)) := (one_mul _).symm
    _ ≤ ((1 - x) * Real.exp (2 * x)) * Real.exp (-(2 * x)) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = 1 - x := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma sdps_prod_exp_neg_eq {f : ℕ → ℝ} (N₁ N₂ : ℕ) :
    ∏ s ∈ Finset.Ico N₁ N₂, Real.exp (f s) = Real.exp (∑ s ∈ Finset.Ico N₁ N₂, f s) := by
  classical
  induction Finset.Ico N₁ N₂ using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, Real.exp_add, ih]

private lemma sdps_finset_Ico_harm_le_tail {u : ℕ → ℕ} (_hu : IsNonperiodicSyracuseOrbit u)
    {C : ℝ} (_hC : 0 < C)
    (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C)
    {N₁ N₂ : ℕ} (hN₁ : 1 ≤ N₁) :
    ∑ s ∈ Finset.Ico N₁ N₂, (1 : ℝ) / (u s : ℝ) ≤ syrFullHarmonicTail u (N₁ - 1) ∧
    syrFullHarmonicTail u (N₁ - 1) ≤ C := by
  have hs_summ : Summable (fun k : ℕ => (1 : ℝ) / (u ((N₁ - 1) + k + 1) : ℝ)) := by
    refine summable_of_sum_range_le (c := C) (fun _ => by positivity) (fun m => ?_)
    have hbij :
        ∑ k ∈ Finset.range m, (1 : ℝ) / (u ((N₁ - 1) + k + 1) : ℝ) =
          ∑ t ∈ Finset.Icc N₁ ((N₁ - 1) + m), (1 : ℝ) / (u t : ℝ) := by
      refine Finset.sum_bij (fun k _ => (N₁ - 1) + k + 1)
        (fun k hk => by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun t ht => ⟨t - N₁, by simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega, by
          simp only [Finset.mem_Icc] at ht; have := hN₁; omega⟩)
        (fun _ _ => rfl)
    rw [hbij]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 ((N₁ - 1) + m))
      (fun t ht => by simp only [Finset.mem_Icc] at ht ⊢; have := hN₁; omega)
      (fun _ _ _ => by positivity)).trans (hser _)
  have htail_le_C : syrFullHarmonicTail u (N₁ - 1) ≤ C := by
    unfold syrFullHarmonicTail
    refine hs_summ.tsum_le_of_sum_range_le (fun m => ?_)
    have hbij :
        ∑ k ∈ Finset.range m, (1 : ℝ) / (u ((N₁ - 1) + k + 1) : ℝ) =
          ∑ t ∈ Finset.Icc N₁ ((N₁ - 1) + m), (1 : ℝ) / (u t : ℝ) := by
      refine Finset.sum_bij (fun k _ => (N₁ - 1) + k + 1)
        (fun k hk => by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
        (fun _ _ _ _ h => by omega)
        (fun t ht => ⟨t - N₁, by simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢; omega, by
          simp only [Finset.mem_Icc] at ht; have := hN₁; omega⟩)
        (fun _ _ => rfl)
    rw [hbij]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 ((N₁ - 1) + m))
      (fun t ht => by simp only [Finset.mem_Icc] at ht ⊢; have := hN₁; omega)
      (fun _ _ _ => by positivity)).trans (hser _)
  have hsum_ico :
      ∑ s ∈ Finset.Ico N₁ N₂, (1 : ℝ) / (u s : ℝ) =
        ∑ k ∈ Finset.range (N₂ - N₁), (1 : ℝ) / (u ((N₁ - 1) + k + 1) : ℝ) := by
    refine Finset.sum_bij (fun s _ => s - N₁)
      (fun s hs => by simp only [Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega)
      (fun s₁ hs₁ s₂ hs₂ h => by simp only [Finset.mem_Ico] at hs₁ hs₂; omega)
      (fun k hk => ⟨N₁ + k, by simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega, by omega⟩)
      (fun s hs => by
        simp only [Finset.mem_Ico] at hs
        have heq : (N₁ - 1) + (s - N₁) + 1 = s := by omega
        rw [heq])
  refine ⟨?_, htail_le_C⟩
  rw [hsum_ico]
  exact hs_summ.sum_le_tsum (Finset.range (N₂ - N₁)) (fun _ _ => by positivity)

/-- **Uniform Supercritical Integrating-Factor Floor (`0` Extra Premises Inside `∑ 1/u ≤ C`):**
Along any harmonic-convergent non-periodic Syracuse orbit (`∑ 1/u ≤ C`), for all `1 ≤ N₁ ≤ N₂`:
1. `exp(-(2 / 3 * syrFullHarmonicTail u (N₁ - 1))) ≤ spineDampingProd u N₁ N₂`;
2. `exp(-(2 / 3 * C)) ≤ spineDampingProd u N₁ N₂`;
3. `∀ η > 0, ∃ N₀ ≥ 1, ∀ N₁ N₂, N₀ ≤ N₁ → N₁ ≤ N₂ → 1 - η ≤ spineDampingProd u N₁ N₂`. -/
theorem supercritical_integrating_factor_damping_floor
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) :
    (∀ N₁ N₂ : ℕ, 1 ≤ N₁ →
      Real.exp (-(2 / 3 * syrFullHarmonicTail u (N₁ - 1))) ≤ spineDampingProd u N₁ N₂ ∧
      Real.exp (-(2 / 3 * C)) ≤ spineDampingProd u N₁ N₂) ∧
    (∀ {η : ℝ}, 0 < η → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N₁ N₂ : ℕ, N₀ ≤ N₁ → N₁ ≤ N₂ →
      1 - η ≤ spineDampingProd u N₁ N₂) := by
  have hbase : ∀ N₁ N₂ : ℕ, 1 ≤ N₁ →
      Real.exp (-(2 / 3 * syrFullHarmonicTail u (N₁ - 1))) ≤ spineDampingProd u N₁ N₂ ∧
      Real.exp (-(2 / 3 * C)) ≤ spineDampingProd u N₁ N₂ := by
    intro N₁ N₂ hN₁
    have hstep : ∀ s ∈ Finset.Ico N₁ N₂,
        Real.exp (-(2 / 3 * (1 / (u s : ℝ)))) ≤ 1 - 1 / (3 * (u s : ℝ) + 1) := by
      intro s _
      have hus1 : (1 : ℝ) ≤ (u s : ℝ) := by exact_mod_cast (hu.1 s).1
      let x : ℝ := 1 / (3 * (u s : ℝ) + 1)
      have hx0 : 0 ≤ x := by positivity
      have hx_half : x ≤ 1 / 2 := by
        dsimp [x]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hx_le : x ≤ 1 / (3 * (u s : ℝ)) := by
        dsimp [x]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hexp_le : Real.exp (-(2 / 3 * (1 / (u s : ℝ)))) ≤ Real.exp (-(2 * x)) := by
        apply Real.exp_le_exp.mpr
        have h2x : 2 * x ≤ 2 / 3 * (1 / (u s : ℝ)) := by
          have : 2 / 3 * (1 / (u s : ℝ)) = 2 * (1 / (3 * (u s : ℝ))) := by ring
          linarith
        linarith
      exact hexp_le.trans (sdps_exp_neg_two_mul_le_one_sub hx0 hx_half)
    have hprod_le :
        ∏ s ∈ Finset.Ico N₁ N₂, Real.exp (-(2 / 3 * (1 / (u s : ℝ)))) ≤
          spineDampingProd u N₁ N₂ := by
      unfold spineDampingProd
      exact Finset.prod_le_prod₀ (fun s _ => (Real.exp_pos _).le) hstep
    rw [sdps_prod_exp_neg_eq] at hprod_le
    have hsum_eq :
        ∑ s ∈ Finset.Ico N₁ N₂, -(2 / 3 * (1 / (u s : ℝ))) =
          -(2 / 3 * ∑ s ∈ Finset.Ico N₁ N₂, (1 : ℝ) / (u s : ℝ)) := by
      rw [Finset.sum_neg_distrib, Finset.mul_sum]
    rw [hsum_eq] at hprod_le
    obtain ⟨htail, _htailC⟩ := sdps_finset_Ico_harm_le_tail hu hC hser hN₁
    have h1 : Real.exp (-(2 / 3 * syrFullHarmonicTail u (N₁ - 1))) ≤ spineDampingProd u N₁ N₂ := by
      calc Real.exp (-(2 / 3 * syrFullHarmonicTail u (N₁ - 1)))
          ≤ Real.exp (-(2 / 3 * ∑ s ∈ Finset.Ico N₁ N₂, (1 : ℝ) / (u s : ℝ))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ ≤ spineDampingProd u N₁ N₂ := hprod_le
    have h2 : Real.exp (-(2 / 3 * C)) ≤ spineDampingProd u N₁ N₂ := by
      calc Real.exp (-(2 / 3 * C))
          ≤ Real.exp (-(2 / 3 * syrFullHarmonicTail u (N₁ - 1))) :=
            Real.exp_le_exp.mpr (by linarith)
        _ ≤ spineDampingProd u N₁ N₂ := h1
    exact ⟨h1, h2⟩
  refine ⟨hbase, fun {η} hη => ?_⟩
  have htend := (supercritical_sublevel_occupation_and_linear_rank_growth hu hC hser).1.2
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) (3 * η / 2) (by positivity)
  refine ⟨M + 1, by omega, fun N₁ N₂ hN₁ _ => ?_⟩
  have hMN : M ≤ N₁ - 1 := by omega
  have hdist := hM (N₁ - 1) hMN
  have hnn := (supercritical_sublevel_occupation_and_linear_rank_growth hu hC hser).1.1 (N₁ - 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn.le] at hdist
  have h1m : 1 - 2 / 3 * syrFullHarmonicTail u (N₁ - 1) ≤
      Real.exp (-(2 / 3 * syrFullHarmonicTail u (N₁ - 1))) := by
    linarith [Real.add_one_le_exp (-(2 / 3 * syrFullHarmonicTail u (N₁ - 1)))]
  have h23 : 2 / 3 * syrFullHarmonicTail u (N₁ - 1) ≤ η := by linarith
  exact (by linarith : 1 - η ≤ 1 - 2 / 3 * syrFullHarmonicTail u (N₁ - 1)).trans
    (h1m.trans (hbase N₁ N₂ (by omega)).1)

/-! ## 2. Global Spine Riesz `(C, 2)` Positivity Propagation & `¬ AlmostAllBoundedOrbits` -/

/-- **Global Spine Riesz `(C, 2)` Positivity Propagation (`0` Extra Premises Inside `∑ 1/u ≤ C`):**
If `spineFullRieszC2Pot (u N₁) H` exceeds `η > 0` infinitely often at **any single** spine node
`N₁ ≥ 1` inside a harmonic-convergent orbit (`∑ 1/u ≤ C`), then:
1. **Every** subsequent node `N₂ ≥ N₁` inherits a uniform positive Riesz `(C, 2)` floor `η_* := (1/2) exp(-(2/3) C) η`;
2. Every `ReachesSeed (u N₂)` (`N₂ ≥ N₁`) carries uniform positive upper natural density `> δ_* > 0`;
3. `¬ AlmostAllBoundedOrbits`. -/
theorem supercritical_single_node_riesz_propagates_to_global_nat_density
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C)
    {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {η : ℝ} (hη : 0 < η)
    (hpos : ∀ H₀ : ℕ, 2 ≤ H₀ → ∃ H : ℕ, H₀ ≤ H ∧ η ≤ spineFullRieszC2Pot (u N₁) H) :
    (∀ N₂ : ℕ, N₁ ≤ N₂ → ∀ H₀ : ℕ, 2 ≤ H₀ → ∃ H : ℕ, H₀ ≤ H ∧
      ((1 / 2) * Real.exp (-(2 / 3 * C)) * η) / 2 < spineFullRieszC2Pot (u N₂) H) ∧
    (∃ δ_star : ℝ, 0 < δ_star ∧ ∀ N₂ : ℕ, N₁ ≤ N₂ → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      δ_star * (X : ℝ) < (seedReachCount (ReachesSeed (u N₂)) X : ℝ)) ∧
    ¬ AlmostAllBoundedOrbits := by
  let η_star : ℝ := (1 / 2) * Real.exp (-(2 / 3 * C)) * η
  have hη_star : 0 < η_star := by positivity
  have hprop : ∀ N₂ : ℕ, N₁ ≤ N₂ → ∀ H₀ : ℕ, 2 ≤ H₀ → ∃ H : ℕ, H₀ ≤ H ∧
      η_star / 2 < spineFullRieszC2Pot (u N₂) H := by
    intro N₂ hN₁₂ H₀ hH0
    rcases Nat.eq_or_lt_of_le hN₁₂ with rfl | hlt
    · obtain ⟨H, hHH0, hH⟩ := hpos H₀ hH0
      have hexp_le1 : Real.exp (-(2 / 3 * C)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; linarith
      have hcmp : η_star / 2 < η := by
        dsimp [η_star]
        nlinarith [Real.exp_pos (-(2 / 3 * C))]
      exact ⟨H, hHH0, lt_of_lt_of_le hcmp hH⟩
    · have hε : 0 < η_star / 2 := by positivity
      obtain ⟨H₁, _, hpers⟩ :=
        (riesz_c2_integrating_factor_damping_and_persistence hu).2 N₁ N₂ hN₁ hlt hε
      obtain ⟨H, hH_ge, hH_η⟩ := hpos (max H₀ H₁) (le_trans hH0 (le_max_left _ _))
      have hHH0 : H₀ ≤ H := le_trans (le_max_left _ _) hH_ge
      have hHH1 : H₁ ≤ H := le_trans (le_max_right _ _) hH_ge
      have hdamp := ((supercritical_integrating_factor_damping_floor hu hC hser).1 N₁ N₂ hN₁).2
      have hmul : 2 * η_star ≤ spineDampingProd u N₁ N₂ * spineFullRieszC2Pot (u N₁) H := by
        have : 2 * η_star = Real.exp (-(2 / 3 * C)) * η := by dsimp [η_star]; ring
        rw [this]
        have hd_nn : 0 ≤ spineDampingProd u N₁ N₂ := (Real.exp_pos _).le.trans hdamp
        exact mul_le_mul hdamp hH_η hη.le hd_nn
      have hlow := hpers H hHH1
      refine ⟨H, hHH0, ?_⟩
      linarith
  have hdens : ∃ δ_star : ℝ, 0 < δ_star ∧ ∀ N₂ : ℕ, N₁ ≤ N₂ → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
      δ_star * (X : ℝ) < (seedReachCount (ReachesSeed (u N₂)) X : ℝ) := by
    -- Construct uniform `δ_star` from `#451`'s explicit `C_joint` formula at `η_star / 2`!
    obtain ⟨δ_star, hδ_pos, hN1_dens⟩ :=
      positive_riesz_or_cesaro_limsup_forces_positive_upper_nat_density
        (by
          have hge1 := (hu.1 N₁).1
          have hodd := (hu.1 N₁).2
          have hc3 := ssb_orbit_coprime_three hu hN₁
          have hne1 : u N₁ ≠ 1 := by
            intro h1
            rcases hu.2.2 N₁ with ⟨a, _, ha_eq⟩
            rw [h1] at ha_eq
            have hp : 1 ≤ 2 ^ a := Nat.one_le_pow _ 2 (by decide)
            have hu1_odd := (hu.1 (N₁ + 1)).2
            have hpow : 2 ^ a * u (N₁ + 1) = 4 := by omega
            have hu1_le : u (N₁ + 1) ≤ 4 := by nlinarith
            have h13 : u (N₁ + 1) = 1 ∨ u (N₁ + 1) = 3 := by omega
            rcases h13 with h1' | h3'
            · exact absurd (hu.2.1 (h1.trans h1'.symm)) (by omega)
            · rw [h3'] at hpow; have h3dvd : 3 ∣ 4 := ⟨2 ^ a, by omega⟩; omega
          omega)
        (hu.1 N₁).2 (ssb_orbit_coprime_three hu hN₁)
        (fun j hj heq => by
          rcases ssb_orbit_forward_pos hu j N₁ hj with ⟨e, k, hk1, hform⟩
          rw [hform] at heq
          have he0 : e = 0 := by
            by_contra hne
            have hu_odd := (hu.1 N₁).2
            have hev : (2 ^ e * u (N₁ + k)) % 2 = 0 :=
              Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 hne) _)
            omega
          subst he0; rw [pow_zero, one_mul] at heq
          have hkeq := hu.2.1 heq; omega)
        (by positivity : 0 < η_star / 2)
        (fun H₀ hH0 => let ⟨H, hHH0, hH⟩ := hprop N₁ le_rfl H₀ hH0; ⟨H, hHH0, Or.inr hH⟩)
    refine ⟨δ_star, hδ_pos, fun N₂ hN₁₂ X₀ => ?_⟩
    obtain ⟨X, hX_ge, hX_gt⟩ := hN1_dens X₀
    have hstep_reach : ∀ N a_d : ℕ, ∃ Δ : ℕ, iterShortcut Δ (u N) = u (N + a_d) := by
      intro N a_d
      induction a_d with
      | zero => exact ⟨0, by simp [iterShortcut]⟩
      | succ m ih =>
          obtain ⟨Δ₁, hΔ1⟩ := ih
          rcases hu.2.2 (N + m) with ⟨a, ha1, ha_eq⟩
          have hsc : shortcutStep (u (N + m)) = 2 ^ (a - 1) * u (N + m + 1) := by
            have hodd := (hu.1 (N + m)).2
            unfold shortcutStep; simp only [show u (N + m) % 2 ≠ 0 by omega, ↓reduceIte]
            have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha1]
            rw [← ha_eq, hpow, mul_assoc, Nat.mul_div_right _ (by decide)]
          have hit_pow : ∀ y k j : ℕ, j ≤ k → iterShortcut j (2 ^ k * y) = 2 ^ (k - j) * y := by
            intro y k j hj
            induction j with
            | zero => simp [iterShortcut]
            | succ r ihr =>
                rw [iterShortcut_succ_right, ihr (by omega)]
                have hev : (2 ^ (k - r) * y) % 2 = 0 :=
                  Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) y)
                unfold shortcutStep; simp only [hev, ↓reduceIte]
                rw [show 2 ^ (k - r) = 2 ^ (k - (r + 1)) * 2 by
                  rw [← pow_succ, show k - (r + 1) + 1 = k - r by omega], mul_right_comm,
                  Nat.mul_div_cancel _ (by decide)]
          have hiter_a : iterShortcut a (u (N + m)) = u (N + m + 1) := by
            rw [show a = 1 + (a - 1) by omega, iterShortcut_add]
            change iterShortcut (a - 1) (shortcutStep (u (N + m))) = u (N + m + 1)
            rw [hsc]
            simpa [Nat.sub_self, pow_zero, one_mul] using hit_pow (u (N + m + 1)) (a - 1) (a - 1) le_rfl
          exact ⟨Δ₁ + a, by rw [iterShortcut_add, hΔ1, hiter_a, Nat.add_assoc]⟩
    obtain ⟨Δ, hΔ⟩ := hstep_reach N₁ (N₂ - N₁)
    rw [Nat.add_sub_cancel' hN₁₂] at hΔ
    have hsub : seedReachCount (ReachesSeed (u N₁)) X ≤ seedReachCount (ReachesSeed (u N₂)) X := by
      unfold seedReachCount
      refine Finset.card_le_card fun n hn => ?_
      simp only [Finset.mem_filter] at hn ⊢
      rcases hn with ⟨hnIcc, k, hk⟩
      exact ⟨hnIcc, ⟨k + Δ, by rw [iterShortcut_add, hk, hΔ]⟩⟩
    have hle : (seedReachCount (ReachesSeed (u N₁)) X : ℝ) ≤ (seedReachCount (ReachesSeed (u N₂)) X : ℝ) := by
      exact_mod_cast hsub
    exact ⟨X, hX_ge, lt_of_lt_of_le hX_gt hle⟩
  refine ⟨hprop, hdens, fun haa => ?_⟩
  obtain ⟨H₀, hH0, hvan⟩ :=
    (unconditional_orbit_tail_catchment_extinction_and_pure_nat_riesz_contrapositive).2.2.2
      haa hu hN₁ (by positivity : 0 < η_star / 2)
  obtain ⟨H, hHH0, hHgt⟩ := hprop N₁ le_rfl H₀ hH0
  linarith [(hvan H hHH0).2]

/-! ## 3. Fixed-Origin Uniform Superlinear Rearranged Growth vs `DE-0152` -/

/-- Dyadic-plateau block length `L_k = 2^{2^{k+1}}` for `DE-0152`. -/
def de0152BlockLen (k : ℕ) : ℕ :=
  2 ^ (2 ^ (k + 1))

/-- Dyadic-plateau block value `V_k = (k+1)^2 * 2^{2^{k+1}}` for `DE-0152`. -/
noncomputable def de0152BlockVal (k : ℕ) : ℝ :=
  ((k + 1 : ℝ) ^ 2) * (2 : ℝ) ^ (2 ^ (k + 1))

/-- Cumulative sorted rank `m_K = ∑_{j=0}^K L_j` for `DE-0152`. -/
def de0152CumRank (K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (K + 1), de0152BlockLen j

private lemma sdps_pow_three_le_two_pow : ∀ {n : ℕ}, 10 ≤ n → n ^ 3 ≤ 2 ^ n
  | n, hn => by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
          have h1 : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
            have h10m : 10 * m ≤ m * m := by nlinarith
            nlinarith
          have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          nlinarith

/-- **`0`-Premise `DE-0152` Dyadic-Plateau Falsification of Pointwise `m log m` Bounds:**
Despite `∑ L_k / V_k = ∑ 1/(k+1)^2 < ∞`, for every `c > 0`, `∃ K`,
`V_K < c * m_K * Real.log m_K`, falsifying pointwise `m log m` rearranged lower bounds on
arbitrary convergent positive series `∑ 1 / x_m < ∞`. -/
theorem de0152_dyadic_plateau_falsifies_mlogm_bound :
    Summable (fun k : ℕ => (de0152BlockLen k : ℝ) / de0152BlockVal k) ∧
    (∀ K : ℕ, de0152BlockLen K ≤ de0152CumRank K ∧ de0152CumRank K ≤ 2 * de0152BlockLen K) ∧
    (∀ c : ℝ, 0 < c → ∃ K : ℕ,
      de0152BlockVal K < c * (de0152CumRank K : ℝ) * Real.log (de0152CumRank K : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · have heq : (fun k : ℕ => (de0152BlockLen k : ℝ) / de0152BlockVal k) =
        fun k : ℕ => (1 : ℝ) / (((k : ℝ) + 1) ^ 2) := by
      funext k
      unfold de0152BlockLen de0152BlockVal
      have h2p : (2 : ℝ) ^ (2 ^ (k + 1)) ≠ 0 := by positivity
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [h2p, hk1]
    rw [heq]
    have hps := Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)
    have hs1 := (summable_nat_add_iff 1).mpr hps
    refine hs1.congr fun k => ?_
    simp only [one_div, Nat.cast_add, Nat.cast_one]
  · intro K
    refine ⟨?_, ?_⟩
    · unfold de0152CumRank
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self K))
    · induction K with
      | zero => simp [de0152CumRank, de0152BlockLen]
      | succ k ih =>
          have hsplit : de0152CumRank (k + 1) = de0152CumRank k + de0152BlockLen (k + 1) := by
            unfold de0152CumRank; rw [Finset.sum_range_succ]
          have hstep : de0152BlockLen (k + 1) = de0152BlockLen k * de0152BlockLen k := by
            unfold de0152BlockLen
            rw [← pow_add, show 2 ^ (k + 1) + 2 ^ (k + 1) = 2 ^ (k + 2) by rw [pow_succ]; ring]
          have h4 : 4 ≤ de0152BlockLen k := by
            unfold de0152BlockLen
            have h2k : 2 ≤ 2 ^ (k + 1) := by
              have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            exact (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) h2k)
          have hle_dbl : 2 * de0152BlockLen k ≤ de0152BlockLen (k + 1) := by
            rw [hstep]; nlinarith
          omega
  · intro c hc
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / (c * Real.log 2))
    let K : ℕ := max K₀ 10
    refine ⟨K, ?_⟩
    have _hK_10 : 10 ≤ K := le_max_right _ _
    have _hK_K₀ : K₀ ≤ K := le_max_left _ _
    have hpow3 : (K + 1) ^ 3 ≤ 2 ^ (K + 1) := sdps_pow_three_le_two_pow (by omega)
    have hpow3R : ((K + 1 : ℝ) ^ 3) ≤ (2 : ℝ) ^ (K + 1) := by exact_mod_cast hpow3
    have hKc : 1 < c * Real.log 2 * ((K : ℝ) + 1) := by
      have hgt : 1 / (c * Real.log 2) < (K : ℝ) + 1 :=
        lt_of_lt_of_le hK₀ (by exact_mod_cast (by omega : K₀ ≤ K + 1))
      have hm := (div_lt_iff₀ (mul_pos hc hl2)).mp hgt
      linarith
    have hKsq_lt : (K + 1 : ℝ) ^ 2 < c * ((2 : ℝ) ^ (K + 1)) * Real.log 2 := by
      calc (K + 1 : ℝ) ^ 2 = 1 * (K + 1 : ℝ) ^ 2 := (one_mul _).symm
        _ < (c * Real.log 2 * ((K : ℝ) + 1)) * (K + 1 : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_right hKc (by positivity)
        _ = c * ((K + 1 : ℝ) ^ 3) * Real.log 2 := by ring
        _ ≤ c * ((2 : ℝ) ^ (K + 1)) * Real.log 2 := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow3R hc.le) hl2.le
    have hcum_ge : (de0152BlockLen K : ℝ) ≤ (de0152CumRank K : ℝ) := by
      exact_mod_cast (show de0152BlockLen K ≤ de0152CumRank K by
        unfold de0152CumRank
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_self K)))
    have hlen_pos : (0 : ℝ) < (de0152BlockLen K : ℝ) := by
      unfold de0152BlockLen; positivity
    have hlog_ge : (2 : ℝ) ^ (K + 1) * Real.log 2 ≤ Real.log (de0152CumRank K : ℝ) := by
      have hpow_le : ((2 : ℝ) ^ (2 ^ (K + 1))) ≤ (de0152CumRank K : ℝ) := by
        simpa [de0152BlockLen] using hcum_ge
      calc (2 : ℝ) ^ (K + 1) * Real.log 2
          = Real.log ((2 : ℝ) ^ (2 ^ (K + 1))) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log (de0152CumRank K : ℝ) := Real.log_le_log (by positivity) hpow_le
    calc de0152BlockVal K
        = ((K + 1 : ℝ) ^ 2) * (de0152BlockLen K : ℝ) := by
          unfold de0152BlockVal de0152BlockLen; push_cast; ring
      _ < (c * ((2 : ℝ) ^ (K + 1)) * Real.log 2) * (de0152BlockLen K : ℝ) :=
          mul_lt_mul_of_pos_right hKsq_lt hlen_pos
      _ = c * (de0152BlockLen K : ℝ) * ((2 : ℝ) ^ (K + 1) * Real.log 2) := by ring
      _ ≤ c * (de0152CumRank K : ℝ) * Real.log (de0152CumRank K : ℝ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hcum_ge hc.le) hlog_ge (by positivity) ?_
          positivity

/-- **Fixed-Origin Superlinear Rearranged Rank Growth (`|S| / max_{k ∈ S} u(k+1) → 0`):**
Inside `∑ 1/u(t) ≤ C`, for every slope `Λ : ℝ`, there exists `M_Λ : ℕ` such that **every**
`S : Finset ℕ` with `M_Λ ≤ S.card` attains `Λ * S.card ≤ u (k + 1)` at some `k ∈ S`. -/
theorem fixed_origin_superlinear_rank_growth
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
    (hser : ∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) :
    ∀ Λ : ℝ, ∃ M_Λ : ℕ, ∀ S : Finset ℕ, M_Λ ≤ S.card →
      ∃ k ∈ S, Λ * (S.card : ℝ) ≤ (u (k + 1) : ℝ) := by
  intro Λ
  by_cases hΛ : Λ ≤ 0
  · refine ⟨1, fun S hS => ?_⟩
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hbad : Λ * (S.card : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hΛ (Nat.cast_nonneg _)
    exact ⟨k, hk, hbad.trans (Nat.cast_nonneg _)⟩
  · have hΛ_pos : 0 < Λ := not_le.mp hΛ
    have htend := (supercritical_sublevel_occupation_and_linear_rank_growth hu hC hser).1.2
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend) (1 / (2 * Λ)) (by positivity)
    refine ⟨max (2 * N₀) 2, fun S hS => ?_⟩
    let S_lt := S.filter (fun k => k < N₀)
    let S_tail := S.filter (fun k => N₀ ≤ k)
    have hpart : S = S_lt ∪ S_tail := by
      ext k
      simp only [S_lt, S_tail, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hk
        by_cases hkn : k < N₀
        · exact Or.inl ⟨hk, hkn⟩
        · exact Or.inr ⟨hk, not_lt.mp hkn⟩
      · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    have hdisj : Disjoint S_lt S_tail := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [S_lt, S_tail, Finset.mem_filter] at h1 h2; omega
    have hcard_sum : S.card = S_lt.card + S_tail.card := by
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    have hlt_le : S_lt.card ≤ N₀ := by
      calc S_lt.card ≤ (Finset.range N₀).card := Finset.card_le_card fun k hk => by
            simp only [S_lt, Finset.mem_filter, Finset.mem_range] at hk ⊢; exact hk.2
        _ = N₀ := Finset.card_range N₀
    have h2N0 : 2 * N₀ ≤ S.card := le_trans (le_max_left _ _) hS
    have _h2_le : 2 ≤ S.card := le_trans (le_max_right _ _) hS
    have htail_pos : S_tail.Nonempty := Finset.card_pos.mp (by omega : 0 < S_tail.card)
    have htail_half : (S.card : ℝ) / 2 ≤ (S_tail.card : ℝ) := by
      have : S.card ≤ 2 * S_tail.card := by omega
      have hR : (S.card : ℝ) ≤ 2 * (S_tail.card : ℝ) := by exact_mod_cast this
      linarith
    let S_shift := S_tail.image (fun k => k - N₀)
    have hshift_non : S_shift.Nonempty := htail_pos.image _
    have hshift_card : S_shift.card = S_tail.card := by
      refine Finset.card_image_of_injOn fun a ha b hb heq => ?_
      simp only [Finset.mem_coe, S_tail, Finset.mem_filter] at ha hb
      omega
    obtain ⟨k', hk', hk'_bd⟩ :=
      (supercritical_sublevel_occupation_and_linear_rank_growth hu hC hser).2.2.1 N₀ S_shift hshift_non
    rcases Finset.mem_image.mp hk' with ⟨k, hk_tail, hk_sub⟩
    have hk_mem := Finset.mem_filter.mp hk_tail
    have hkS : k ∈ S := hk_mem.1
    have hk_N0 : N₀ ≤ k := hk_mem.2
    have hadd_k : N₀ + k' + 1 = k + 1 := by rw [← hk_sub]; omega
    rw [hadd_k, hshift_card] at hk'_bd
    have htail_dist := hN₀ N₀ le_rfl
    have htail_pos_v := (supercritical_sublevel_occupation_and_linear_rank_growth hu hC hser).1.1 N₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htail_pos_v.le] at htail_dist
    have hinv : 2 * Λ ≤ 1 / syrFullHarmonicTail u N₀ := by
      have : 1 / (1 / (2 * Λ)) < 1 / syrFullHarmonicTail u N₀ :=
        one_div_lt_one_div_of_lt htail_pos_v htail_dist
      have h1d : 1 / (1 / (2 * Λ)) = 2 * Λ := by field_simp
      linarith
    have hfinal : Λ * (S.card : ℝ) ≤ (S_tail.card : ℝ) / syrFullHarmonicTail u N₀ := by
      have hsc_nn : 0 ≤ (S.card : ℝ) / 2 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
      have hinv_nn : 0 ≤ 1 / syrFullHarmonicTail u N₀ := div_nonneg zero_le_one htail_pos_v.le
      calc Λ * (S.card : ℝ) = (2 * Λ) * ((S.card : ℝ) / 2) := by ring
        _ ≤ (1 / syrFullHarmonicTail u N₀) * (S_tail.card : ℝ) :=
            mul_le_mul hinv htail_half hsc_nn hinv_nn
        _ = (S_tail.card : ℝ) / syrFullHarmonicTail u N₀ := by ring
    exact ⟨k, hkS, hfinal.trans hk'_bd⟩

/-- **Principal Declaration `#458`:**
Uniform supercritical integrating-factor damping floor (`≥ exp(-(2/3) H_{N₁-1}) ≥ exp(-(2/3) C)`),
global propagation of single-node Riesz `(C, 2)` positivity across all future spine nodes to
uniform positive upper natural density and `¬ AlmostAllBoundedOrbits`, fixed-origin uniform
superlinear rearranged rank growth (`|S| / max_{k ∈ S} u(k+1) → 0`), and `DE-0152` dyadic-plateau
falsification of pointwise `m log m` lower bounds. -/
theorem supercritical_damping_riesz_propagation_and_de0152_superlinear_rank_growth :
    (∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u → ∀ {C : ℝ}, 0 < C →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      (∀ N₁ N₂ : ℕ, 1 ≤ N₁ →
        Real.exp (-(2 / 3 * syrFullHarmonicTail u (N₁ - 1))) ≤ spineDampingProd u N₁ N₂ ∧
        Real.exp (-(2 / 3 * C)) ≤ spineDampingProd u N₁ N₂) ∧
      (∀ {η : ℝ}, 0 < η → ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N₁ N₂ : ℕ, N₀ ≤ N₁ → N₁ ≤ N₂ →
        1 - η ≤ spineDampingProd u N₁ N₂)) ∧
    (∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u → ∀ {C : ℝ}, 0 < C →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ {N₁ : ℕ}, 1 ≤ N₁ → ∀ {η : ℝ}, 0 < η →
      (∀ H₀ : ℕ, 2 ≤ H₀ → ∃ H : ℕ, H₀ ≤ H ∧ η ≤ spineFullRieszC2Pot (u N₁) H) →
      (∀ N₂ : ℕ, N₁ ≤ N₂ → ∀ H₀ : ℕ, 2 ≤ H₀ → ∃ H : ℕ, H₀ ≤ H ∧
        ((1 / 2) * Real.exp (-(2 / 3 * C)) * η) / 2 < spineFullRieszC2Pot (u N₂) H) ∧
      (∃ δ_star : ℝ, 0 < δ_star ∧ ∀ N₂ : ℕ, N₁ ≤ N₂ → ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
        δ_star * (X : ℝ) < (seedReachCount (ReachesSeed (u N₂)) X : ℝ)) ∧
      ¬ AlmostAllBoundedOrbits) ∧
    (∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u → ∀ {C : ℝ}, 0 < C →
      (∀ M : ℕ, ∑ t ∈ Finset.Icc 1 M, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ Λ : ℝ, ∃ M_Λ : ℕ, ∀ S : Finset ℕ, M_Λ ≤ S.card →
        ∃ k ∈ S, Λ * (S.card : ℝ) ≤ (u (k + 1) : ℝ)) ∧
    (Summable (fun k : ℕ => (de0152BlockLen k : ℝ) / de0152BlockVal k) ∧
      (∀ K : ℕ, de0152BlockLen K ≤ de0152CumRank K ∧ de0152CumRank K ≤ 2 * de0152BlockLen K) ∧
      (∀ c : ℝ, 0 < c → ∃ K : ℕ,
        de0152BlockVal K < c * (de0152CumRank K : ℝ) * Real.log (de0152CumRank K : ℝ))) :=
  ⟨fun {_u} hu {_C} hC hser => supercritical_integrating_factor_damping_floor hu hC hser,
   fun {_u} hu {_C} hC hser {_N₁} hN₁ {_η} hη hpos =>
     supercritical_single_node_riesz_propagates_to_global_nat_density hu hC hser hN₁ hη hpos,
   fun {_u} hu {_C} hC hser Λ => fixed_origin_superlinear_rank_growth hu hC hser Λ,
   de0152_dyadic_plateau_falsifies_mlogm_bound⟩

end CollatzAnalytic.SupercriticalDampingPersistenceAndSuperlinearRankCore

-- APAF Bioinformatics | SupercriticalDampingPersistenceAndSuperlinearRankCore.lean | Approved | 2026-12-16