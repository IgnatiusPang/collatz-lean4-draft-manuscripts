/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.RieszC2IntegratingFactorDampingAndSubsequenceTriggerCore
import CollatzAnalytic.CanonicalOffSpineLowRayLinearHarmonicStarvationCore
import CollatzAnalytic.UnconditionalTao2019DischargeAndTier3CCascadeCore

/-!
# Unconditional Cofinite Off-Spine Riesz `(C, 2)` Extinction & `DE-0150` Kakutani Inheritance (`#451`)

Resolves Tier 3C Open Question 1 from Campaign 63 (`#445..#446`):
1. **Quantitative Upper-Density Optional-Stopping Bound (`0` Premises):** Generalises `#445`
   from `HasNaturalDensityZero` to any explicit finite-threshold upper-density cap `≤ δ` on an
   arbitrary non-periodic odd `3`-coprime seed `w ≥ 5`.
2. **Unconditional Cofinite Off-Spine Riesz `(C, 2)` & Cesàro Extinction (`0` Premises):**
   Pairs `#420` (`unconditional_tao_remark116_nat_density_zero_above_floor`) with `#433`
   (`full_fan_exception_free_collatzMinBound_horizon`) to prove with `0` premises that for every
   `ε > 0`, past a finite step `N_ε`, **every** valid off-spine side root `w_{t, a}` across the
   entire infinite fan satisfies `spineFullCesaroPot w_{t, a} H ≤ ε` and
   `spineFullRieszC2Pot w_{t, a} H ≤ ε` for all `H ≥ H₀`.
3. **`DE-0150` Multi-Ray Kakutani Inheritance & Fixed-Spine Saturation (`0` Premises):**
   Proves `unnormTowerCesaroMean (c_a(r)) D ≤ (2^a (D + 1) / (3 D)) M_{D + 1}(r)` explaining why
   every bounded-exponent off-spine ray inherits Kakutani-well starvation, and proves
   `ReachesSeed (u 0) n → ReachesSeed (u s) n ∧ ¬ CollatzMinBound (u 0) n` explaining why
   `TaoNatDensityZeroAboveFloor` cannot act directly on fixed spine nodes `u s`.
-/

namespace CollatzAnalytic.OffSpineRieszC2ExtinctionAndDE0150KakutaniCore

open CollatzAnalytic
open scoped BigOperators Classical
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore
open CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore
open CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
open CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore
open CollatzAnalytic.TauberianWinWinCollapseAndJointSideBranchCore
open CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
open CollatzAnalytic.UntruncatedTsumSideRayCesaroAndTopShellTailFoldCore
open CollatzAnalytic.RieszC2ZeroDensityOptionalStoppingBase
open CollatzAnalytic.RieszC2IntegratingFactorDampingAndSubsequenceTriggerCore
open CollatzAnalytic.CanonicalOffSpineLowRayLinearHarmonicStarvationCore
open CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore
open CollatzAnalytic.UnconditionalTao2019DischargeAndTier3CCascadeCore

/-! ## 1. Quantitative Finite-Threshold Upper-Density Riesz `(C, 2)` & Cesàro Bound -/

private lemma logHarmonicSum_three_pow_div_le_of_density_cap (P : ℕ → Prop) [DecidablePred P]
    {N₀ : ℕ} (hN₀1 : 1 ≤ N₀) {δ ε_h : ℝ} (hδ : 0 ≤ δ) (hε_h : 0 < ε_h)
    (hdens : ∀ n : ℕ, N₀ ≤ n → (((Finset.Icc 1 n).filter P).card : ℝ) / (n : ℝ) ≤ δ) :
    ∃ D₁ : ℕ, 1 ≤ D₁ ∧ ∀ D : ℕ, D₁ ≤ D →
      logHarmonicSum P (3 ^ D) / (D : ℝ) ≤ 2 * δ + ε_h := by
  let B : ℝ := ∑ n ∈ Finset.Icc (1 : ℕ) (N₀ - 1),
    (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))
  have hB0 : 0 ≤ B := Finset.sum_nonneg (fun _ _ => by positivity)
  obtain ⟨D₁, hD₁⟩ := exists_nat_gt ((B + 2 * δ + 1) / ε_h)
  refine ⟨max D₁ N₀, le_max_of_le_right hN₀1, fun D hD => ?_⟩
  have hD1 : 1 ≤ D := le_trans hN₀1 (le_trans (le_max_right D₁ N₀) hD)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hpow1 : 1 ≤ 3 ^ D := Nat.one_le_pow D 3 (by decide)
  have hpow_ge : N₀ ≤ 3 ^ D := by
    have hD_N₀ : N₀ ≤ D := le_trans (le_max_right D₁ N₀) hD
    have hlin : D < 3 ^ D := Nat.lt_pow_self (by decide : 1 < 3)
    omega
  have habel := abel_summation_indicator_bound P (3 ^ D) hpow1
  have htop : (((Finset.Icc 1 (3 ^ D)).filter P).card : ℝ) / ((3 ^ D : ℕ) : ℝ) ≤ δ :=
    hdens (3 ^ D) hpow_ge
  have htail :
      ∑ n ∈ Finset.Icc (1 : ℕ) (3 ^ D - 1),
        (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) ≤
        B + δ * (1 + 2 * (D : ℝ)) := by
    by_cases hle : 3 ^ D - 1 ≤ N₀ - 1
    · have hsub : Finset.Icc (1 : ℕ) (3 ^ D - 1) ⊆ Finset.Icc (1 : ℕ) (N₀ - 1) := by
        intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
      have hle_B : ∑ n ∈ Finset.Icc (1 : ℕ) (3 ^ D - 1),
          (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) ≤ B :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      have hextra : 0 ≤ δ * (1 + 2 * (D : ℝ)) := by positivity
      linarith
    · have hsplit :
          Finset.Icc (1 : ℕ) (3 ^ D - 1) =
            Finset.Icc (1 : ℕ) (N₀ - 1) ∪ Finset.Icc N₀ (3 ^ D - 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc (1 : ℕ) (N₀ - 1)) (Finset.Icc N₀ (3 ^ D - 1)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hhi :
          ∑ n ∈ Finset.Icc N₀ (3 ^ D - 1),
            (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) ≤
            δ * (1 + 2 * (D : ℝ)) := by
        calc ∑ n ∈ Finset.Icc N₀ (3 ^ D - 1),
              (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1))
            ≤ ∑ n ∈ Finset.Icc N₀ (3 ^ D - 1), δ * (1 / ((n : ℝ) + 1)) := by
              apply Finset.sum_le_sum
              intro n hn
              simp only [Finset.mem_Icc] at hn
              have hn_dens := hdens n hn.1
              have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : 0 < n + 1)
              have hdiv_eq :
                  (((Finset.Icc 1 n).filter P).card : ℝ) / ((n : ℝ) * ((n : ℝ) + 1)) =
                    ((((Finset.Icc 1 n).filter P).card : ℝ) / (n : ℝ)) * (1 / ((n : ℝ) + 1)) := by
                field_simp
              rw [hdiv_eq]
              exact mul_le_mul_of_nonneg_right hn_dens (by positivity)
          _ = δ * ∑ n ∈ Finset.Icc N₀ (3 ^ D - 1), (1 / ((n : ℝ) + 1)) := by
              rw [Finset.mul_sum]
          _ ≤ δ * ∑ n ∈ Finset.Icc (1 : ℕ) (3 ^ D), (1 / (n : ℝ)) := by
              apply mul_le_mul_of_nonneg_left _ hδ
              have hinj :
                  ∑ n ∈ Finset.Icc N₀ (3 ^ D - 1), (1 / ((n : ℝ) + 1)) =
                    ∑ m ∈ Finset.Icc (N₀ + 1) (3 ^ D), (1 / (m : ℝ)) := by
                refine Finset.sum_bij (fun n _ => n + 1)
                  (fun n hn => by simp only [Finset.mem_Icc] at hn ⊢; omega)
                  (fun _ _ _ _ h => by omega)
                  (fun m hm => ⟨m - 1, by simp only [Finset.mem_Icc] at hm ⊢; omega, by
                    simp only [Finset.mem_Icc] at hm; omega⟩)
                  (fun n _ => by simp [Nat.cast_add, Nat.cast_one])
              rw [hinj]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
              · intro _ _ _; positivity
          _ ≤ δ * (1 + 2 * (D : ℝ)) := mul_le_mul_of_nonneg_left (harmonic_three_pow_le D) hδ
      linarith
  have hbd : logHarmonicSum P (3 ^ D) ≤ δ + B + δ * (1 + 2 * (D : ℝ)) := by
    have hlog_eq : logHarmonicSum P (3 ^ D) = ∑ n ∈ Finset.Icc 1 (3 ^ D) with P n, (1 / (n : ℝ)) := by
      unfold logHarmonicSum
      congr 1
      ext x
      simp
    linarith
  have hD_lt : (B + 2 * δ + 1) / ε_h < (D : ℝ) := by
    have : (D₁ : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_trans (le_max_left D₁ N₀) hD
    linarith
  have hB_D : (B + 2 * δ) / (D : ℝ) ≤ ε_h := by
    rw [div_le_iff₀ hD_pos]
    have hmul : B + 2 * δ + 1 < (D : ℝ) * ε_h := (div_lt_iff₀ hε_h).mp hD_lt
    linarith
  calc logHarmonicSum P (3 ^ D) / (D : ℝ)
      ≤ (δ + B + δ * (1 + 2 * (D : ℝ))) / (D : ℝ) :=
        div_le_div_of_nonneg_right hbd hD_pos.le
    _ = (B + 2 * δ) / (D : ℝ) + 2 * δ := by field_simp; ring
    _ ≤ ε_h + 2 * δ := by linarith
    _ = 2 * δ + ε_h := by ring

/-- **Quantitative Upper-Density Optional-Stopping Riesz `(C, 2)` Bound (`0` Premises):**
For any non-periodic `3`-coprime odd seed `w ≥ 5` whose backward tree density above a finite
threshold `N₀` stays below `min (ε / 336) ((ε / 6)^3 / C_joint)`, both `spineFullCesaroPot w H`
and `spineFullRieszC2Pot w H` are `≤ ε` for all sufficiently large `H`. -/
theorem quantitative_upper_density_seed_riesz_c2_and_cesaro_bound
    (w : ℕ) (hw5 : 5 ≤ w) (hw_odd : w % 2 = 1) (hw3 : w % 3 ≠ 0)
    (hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w)
    {C_joint : ℝ} (hCj_pos : 0 < C_joint)
    (hCj : ∀ (R : Finset ℕ) (X D : ℕ), 9 ≤ X → 1 ≤ D → D ≤ Nat.log 3 X →
      (∀ r ∈ R, 5 ≤ r ∧ r % 2 = 1 ∧ r % 3 ≠ 0 ∧ (∀ j, 1 ≤ j → iterShortcut j r ≠ r) ∧ r ≤ X) →
      (∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → ∀ m, ReachesSeed r₁ m → ¬ ReachesSeed r₂ m) →
      (∑ r ∈ R, (1 / (r : ℝ)) * optStopTerm2 r X D) ^ 3 ≤
        C_joint * (∑ r ∈ R, ((oddAllSet r X).card : ℝ) / (X : ℝ)))
    {ε : ℝ} (hε : 0 < ε) {N₀ : ℕ} (hN₀ : 1 ≤ N₀)
    (hdens : ∀ X : ℕ, N₀ ≤ X →
      (((Finset.Icc 1 X).filter (ReachesSeed w)).card : ℝ) / (X : ℝ) ≤
        min (ε / 336) ((ε / 6) ^ 3 / C_joint)) :
    ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
      spineFullCesaroPot w H ≤ ε ∧ spineFullRieszC2Pot w H ≤ ε := by
  classical
  let δ₁ : ℝ := ε / 336
  let δ₂ : ℝ := (ε / 6) ^ 3 / C_joint
  have hδ₁_nn : 0 ≤ δ₁ := by positivity
  have hεh : 0 < ε / 168 := by positivity
  have hdens₁ : ∀ n : ℕ, N₀ ≤ n →
      (((Finset.Icc 1 n).filter (ReachesSeed w)).card : ℝ) / (n : ℝ) ≤ δ₁ := fun n hn =>
    (hdens n hn).trans (min_le_left _ _)
  obtain ⟨D₁, _, hD₁⟩ := logHarmonicSum_three_pow_div_le_of_density_cap (ReachesSeed w) hN₀ hδ₁_nn hεh hdens₁
  obtain ⟨D₃, hD₃⟩ := exists_nat_gt (84 / ε)
  let D₀ : ℕ := max (max D₁ N₀) (max (max 2 D₃) w)
  have hces_vanish : ∀ D : ℕ, D₀ ≤ D → spineFullCesaroPot w D ≤ ε / 2 := by
    intro D hD
    have hD_D₁ : D₁ ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
    have hD_N₀ : N₀ ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
    have hD_2 : 2 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hD)
    have hD_D₃ : D₃ ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hD)
    have hD_w : w ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD)
    have hX_ge : w ≤ 3 ^ D := le_trans hD_w (le_of_lt (Nat.lt_pow_self (by decide : 1 < 3)))
    have hX9 : 9 ≤ 3 ^ D := by
      have : 3 ^ 2 ≤ 3 ^ D := Nat.pow_le_pow_right (by decide : 1 ≤ 3) hD_2
      omega
    have hD_pow : N₀ ≤ 3 ^ D := le_trans hD_N₀ (le_of_lt (Nat.lt_pow_self (by decide : 1 < 3)))
    have hlog3 : Nat.log 3 (3 ^ D) = D := Nat.log_pow (by decide : 1 < 3) D
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have ht1_sum := optStopTerm1_sum_le_fourteen_mul_tree_harmonic
      (w := w) (X := 3 ^ D) (D := D - 1) hw5 hw_odd hw3 hnp
    have ht1_div :
        (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 w (3 ^ D) d / (w : ℝ) ≤ ε / 6 := by
      have hpull :
          (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 w (3 ^ D) d / (w : ℝ) =
            (1 / ((D : ℝ) * (w : ℝ))) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 w (3 ^ D) d := by
        rw [← Finset.sum_div]; field_simp
      rw [hpull]
      have hscaled :
          (1 / ((D : ℝ) * (w : ℝ))) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 w (3 ^ D) d ≤
            14 * (logHarmonicSum (ReachesSeed w) (3 ^ D) / (D : ℝ)) := by
        calc (1 / ((D : ℝ) * (w : ℝ))) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 w (3 ^ D) d
            ≤ (1 / ((D : ℝ) * (w : ℝ))) *
                (14 * (w : ℝ) * logHarmonicSum (ReachesSeed w) (3 ^ D)) :=
              mul_le_mul_of_nonneg_left ht1_sum (by positivity)
          _ = 14 * (logHarmonicSum (ReachesSeed w) (3 ^ D) / (D : ℝ)) := by
              field_simp
      calc (1 / ((D : ℝ) * (w : ℝ))) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 w (3 ^ D) d
          ≤ 14 * (logHarmonicSum (ReachesSeed w) (3 ^ D) / (D : ℝ)) := hscaled
        _ ≤ 14 * (2 * δ₁ + ε / 168) := mul_le_mul_of_nonneg_left (hD₁ D hD_D₁) (by norm_num)
        _ = ε / 6 := by dsimp [δ₁]; ring
    have ht2_each : ∀ d ∈ Finset.Icc 1 (D - 1),
        optStopTerm2 w (3 ^ D) d / (w : ℝ) ≤ ε / 6 := by
      intro d hd
      simp only [Finset.mem_Icc] at hd
      have hd_log : d ≤ Nat.log 3 (3 ^ D) := by rw [hlog3]; omega
      have hsing : ∀ r ∈ ({w} : Finset ℕ),
          5 ≤ r ∧ r % 2 = 1 ∧ r % 3 ≠ 0 ∧ (∀ j, 1 ≤ j → iterShortcut j r ≠ r) ∧ r ≤ 3 ^ D := by
        intro r hr; simp only [Finset.mem_singleton] at hr; subst hr
        exact ⟨hw5, hw_odd, hw3, hnp, hX_ge⟩
      have hdisj : ∀ r₁ ∈ ({w} : Finset ℕ), ∀ r₂ ∈ ({w} : Finset ℕ), r₁ ≠ r₂ →
          ∀ m, ReachesSeed r₁ m → ¬ ReachesSeed r₂ m := by
        intro r₁ hr₁ r₂ hr₂ hne; simp only [Finset.mem_singleton] at hr₁ hr₂; subst hr₁ hr₂
        exact absurd rfl hne
      have hcub := hCj ({w}) (3 ^ D) d hX9 hd.1 hd_log hsing hdisj
      simp only [Finset.sum_singleton] at hcub
      have hodd_sub : (oddAllSet w (3 ^ D)).card ≤ ((Finset.Icc 1 (3 ^ D)).filter (ReachesSeed w)).card := by
        apply Finset.card_le_card
        intro p hp
        simp only [oddAllSet, reachCop3Set, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1.1, hp.1.2.2⟩
      have hodd_dens : ((oddAllSet w (3 ^ D)).card : ℝ) / ((3 ^ D : ℕ) : ℝ) ≤ δ₂ := by
        calc ((oddAllSet w (3 ^ D)).card : ℝ) / ((3 ^ D : ℕ) : ℝ)
            ≤ (((Finset.Icc 1 (3 ^ D)).filter (ReachesSeed w)).card : ℝ) / ((3 ^ D : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hodd_sub) (by positivity)
          _ ≤ δ₂ := (hdens (3 ^ D) hD_pow).trans (min_le_right _ _)
      have hnonneg2 := (syracuse_bounded_horizon_optional_stopping (D := d) hX_ge).2.1
      have hdiv_nonneg : 0 ≤ optStopTerm2 w (3 ^ D) d / (w : ℝ) := div_nonneg hnonneg2 hw_pos.le
      have hpow3 : (optStopTerm2 w (3 ^ D) d / (w : ℝ)) ^ 3 ≤ (ε / 6) ^ 3 := by
        calc (optStopTerm2 w (3 ^ D) d / (w : ℝ)) ^ 3
            = (1 / (w : ℝ) * optStopTerm2 w (3 ^ D) d) ^ 3 := by ring
          _ ≤ C_joint * (((oddAllSet w (3 ^ D)).card : ℝ) / ((3 ^ D : ℕ) : ℝ)) := hcub
          _ ≤ C_joint * δ₂ := mul_le_mul_of_nonneg_left hodd_dens hCj_pos.le
          _ = (ε / 6) ^ 3 := by dsimp [δ₂]; field_simp
      have _ := hdiv_nonneg
      exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) hpow3
    have ht2_div :
        (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm2 w (3 ^ D) d / (w : ℝ) ≤ ε / 6 := by
      calc (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm2 w (3 ^ D) d / (w : ℝ)
          ≤ (1 / (D : ℝ)) * ∑ _d ∈ Finset.Icc 1 (D - 1), (ε / 6) := by
            apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum ht2_each) (by positivity)
        _ = ((Finset.Icc 1 (D - 1)).card : ℝ) / (D : ℝ) * (ε / 6) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (ε / 6) := by
            apply mul_le_mul_of_nonneg_right _ (by linarith)
            rw [div_le_one hD_pos]
            exact_mod_cast (show (Finset.Icc 1 (D - 1)).card ≤ D by rw [Nat.card_Icc]; omega)
        _ = ε / 6 := one_mul _
    have hk1_le : (1 / (D : ℝ)) * (towerEigVec 1 w / (w : ℝ)) ≤ ε / 6 := by
      have htev1 : towerEigVec 1 w ≤ 14 := by
        simpa using towerEigVec_le_fourteen_mul_two_pow (k := 1) (r := w) le_rfl hw3
      have hD_lt : 84 / ε < (D : ℝ) := lt_of_lt_of_le hD₃ (by exact_mod_cast hD_D₃)
      have hD_inv : 14 ≤ ε / 6 * (D : ℝ) := by
        have hmul := (div_lt_iff₀ hε).mp hD_lt
        linarith
      calc (1 / (D : ℝ)) * (towerEigVec 1 w / (w : ℝ))
          ≤ (1 / (D : ℝ)) * (14 / 1) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact div_le_div₀ (by positivity) htev1 (by norm_num) (by exact_mod_cast (by omega : (1 : ℕ) ≤ w))
        _ ≤ ε / 6 := by
            rw [div_one, one_div_mul_eq_div, div_le_iff₀ hD_pos]
            exact hD_inv
    have hsplit_eq :
        spineFullCesaroPot w D =
          (1 / (D : ℝ)) * (towerEigVec 1 w / (w : ℝ)) +
          (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm1 w (3 ^ D) d / (w : ℝ) +
          (1 / (D : ℝ)) * ∑ d ∈ Finset.Icc 1 (D - 1), optStopTerm2 w (3 ^ D) d / (w : ℝ) := by
      unfold spineFullCesaroPot
      have hIcc_D : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_D, Finset.sum_insert (by simp)]
      have hshift :
          ∑ k ∈ Finset.Icc 2 D, towerEigVec k w / (w : ℝ) =
            ∑ d ∈ Finset.Icc 1 (D - 1),
              (optStopTerm1 w (3 ^ D) d / (w : ℝ) + optStopTerm2 w (3 ^ D) d / (w : ℝ)) := by
        refine Finset.sum_bij (fun k _ => k - 1)
          (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun k₁ hk₁ k₂ hk₂ h => by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
          (fun d hd => ⟨d + 1, by simp only [Finset.mem_Icc] at hd ⊢; omega, by simp⟩)
          (fun k hk => by
            simp only [Finset.mem_Icc] at hk
            have hk_eq : (k - 1) + 1 = k := by omega
            have hopt := (syracuse_bounded_horizon_optional_stopping (D := k - 1) hX_ge).2.2.1
            rw [hk_eq] at hopt
            rw [hopt, add_div])
      rw [hshift, Finset.sum_add_distrib]
      ring
    linarith
  let M_head : ℝ := ∑ D ∈ Finset.Icc 1 (D₀ - 1), spineFullCesaroPot w D
  have hM_nonneg : 0 ≤ M_head := Finset.sum_nonneg (fun d _ => spineFullCesaroPot_nonneg w d)
  obtain ⟨H₁, hH₁⟩ := exists_nat_gt (2 * M_head / ε)
  refine ⟨max H₁ (max D₀ 2), le_max_of_le_right (le_max_right D₀ 2), fun H hH => ?_⟩
  have hHD₀ : D₀ ≤ H := le_trans (le_trans (le_max_left D₀ 2) (le_max_right H₁ _)) hH
  have hHH₁ : H₁ ≤ H := le_trans (le_max_left H₁ _) hH
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hces_H : spineFullCesaroPot w H ≤ ε := by linarith [hces_vanish H hHD₀]
  have hIcc : Finset.Icc 1 H = Finset.Icc 1 (D₀ - 1) ∪ Finset.Icc D₀ H := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 (D₀ - 1)) (Finset.Icc D₀ H) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hsum_tail : ∑ D ∈ Finset.Icc D₀ H, spineFullCesaroPot w D ≤ (H : ℝ) * (ε / 2) := by
    calc ∑ D ∈ Finset.Icc D₀ H, spineFullCesaroPot w D
        ≤ ∑ _D ∈ Finset.Icc D₀ H, (ε / 2) :=
          Finset.sum_le_sum (fun D hD => hces_vanish D (Finset.mem_Icc.mp hD).1)
      _ = ((Finset.Icc D₀ H).card : ℝ) * (ε / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (H : ℝ) * (ε / 2) := by
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          exact_mod_cast (show (Finset.Icc D₀ H).card ≤ H by rw [Nat.card_Icc]; omega)
  have hhead_le : M_head / (H : ℝ) ≤ ε / 2 := by
    rw [div_le_iff₀ hH_pos]
    have hH_gt : 2 * M_head / ε < (H : ℝ) := lt_of_lt_of_le hH₁ (by exact_mod_cast hHH₁)
    nlinarith [(div_lt_iff₀ hε).mp hH_gt]
  have hriesz_H : spineFullRieszC2Pot w H ≤ ε := by
    calc spineFullRieszC2Pot w H
        = (1 / (H : ℝ)) * (M_head + ∑ D ∈ Finset.Icc D₀ H, spineFullCesaroPot w D) := by
          unfold spineFullRieszC2Pot; rw [hIcc, Finset.sum_union hdisj]
      _ ≤ (1 / (H : ℝ)) * (M_head + (H : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = M_head / (H : ℝ) + ε / 2 := by field_simp
      _ ≤ ε := by linarith
  exact ⟨hces_H, hriesz_H⟩

/-! ## 2. Unconditional Cofinite Off-Spine Riesz `(C, 2)` & Cesàro Extinction (`0` Premises) -/

/-- **Unconditional Cofinite Off-Spine Riesz `(C, 2)` & Cesàro Extinction (`0` Premises):**
For every non-periodic Syracuse orbit `u` and every `ε > 0`, there exists `N_ε ≥ 1` such that
for **all** `t ≥ N_ε` and **all** valid off-spine rays `a` (`isValidSideRay u hu t a`),
`w_{t,a} = syrPreimageChild (u t) a` satisfies both `spineFullCesaroPot w_{t,a} H ≤ ε` and
`spineFullRieszC2Pot w_{t,a} H ≤ ε` for all sufficiently large `H`. -/
theorem unconditional_cofinite_off_spine_riesz_c2_and_cesaro_extinction
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ∀ {ε : ℝ}, 0 < ε → ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ t a : ℕ, N_ε ≤ t →
      isValidSideRay u hu t a →
      ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
        spineFullCesaroPot (syrPreimageChild (u t) a) H ≤ ε ∧
        spineFullRieszC2Pot (syrPreimageChild (u t) a) H ≤ ε := by
  classical
  intro ε hε
  obtain ⟨C_joint, hCj_pos, hCj⟩ := joint_roots_wt_cancelled_optStopTerm2_bound
  let δ : ℝ := min (ε / 336) ((ε / 6) ^ 3 / C_joint)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨M_ε, X₁, hX1⟩ := unconditional_tao_remark116_nat_density_zero_above_floor δ hδ
  obtain ⟨N_rec, _, hB, hrec⟩ :=
    unconditional_arbitrarily_high_strict_tail_record hu 1 (max (2 * M_ε + 2) 5)
  have hM_lo : 2 * M_ε + 2 < u N_rec := lt_of_le_of_lt (le_max_left _ _) hB
  obtain ⟨N_star, hN_rec_star, hfan⟩ :=
    full_fan_exception_free_collatzMinBound_horizon hu M_ε N_rec hM_lo hrec
  refine ⟨N_star + 1, by omega, fun t a ht hval => ?_⟩
  have ht1 : 1 ≤ t := by omega
  have hrec_lt : N_rec < t := by omega
  have hu5 : 5 ≤ u t := by
    have hgt : max (2 * M_ε + 2) 5 < u N_rec := hB
    have huN5 : 5 ≤ u N_rec := (le_max_right _ _).trans hgt.le
    have hut : u N_rec + 2 ≤ u t := hrec t hrec_lt
    omega
  have hprops := (full_fan_side_ray_disjoint_trees hu).1 t a ht1 hval
  have hw5 : 5 ≤ syrPreimageChild (u t) a := hprops.2.2.2.2.2.2.2 hu5
  have hw_odd : syrPreimageChild (u t) a % 2 = 1 := hprops.2.2.1
  have hw3 : syrPreimageChild (u t) a % 3 ≠ 0 := hprops.2.2.2.1
  have hnp : ∀ j : ℕ, 1 ≤ j → iterShortcut j (syrPreimageChild (u t) a) ≠ syrPreimageChild (u t) a :=
    hprops.2.2.2.2.2.2.1
  have hdens : ∀ X : ℕ, max X₁ 1 ≤ X →
      (((Finset.Icc 1 X).filter (ReachesSeed (syrPreimageChild (u t) a))).card : ℝ) / (X : ℝ) ≤ δ := by
    intro X hX
    have hXX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
    have hX1_le : 1 ≤ X := le_trans (le_max_right _ _) hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1_le
    have hsub :
        ((Finset.Icc 1 X).filter (ReachesSeed (syrPreimageChild (u t) a))).card ≤
          seedReachCount (CollatzMinBound M_ε) X := by
      unfold seedReachCount
      apply Finset.card_le_card
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨hn.1, hfan t a ht hval n hn.2⟩
    have hsub_r :
        (((Finset.Icc 1 X).filter (ReachesSeed (syrPreimageChild (u t) a))).card : ℝ) ≤
          (seedReachCount (CollatzMinBound M_ε) X : ℝ) := by exact_mod_cast hsub
    have hbd := hX1 X hXX₁
    exact (div_le_div_of_nonneg_right hsub_r hX_pos.le).trans
      ((div_le_iff₀ hX_pos).mpr hbd)
  exact quantitative_upper_density_seed_riesz_c2_and_cesaro_bound
    (syrPreimageChild (u t) a) hw5 hw_odd hw3 hnp hCj_pos
    (fun R X D hX9 hD1 hDlog hR hdisj => by
      simpa only [Finset.sum_div] using (hCj R X D hX9 hD1 hDlog hR hdisj).1)
    hε (le_max_right X₁ 1) hdens

/-! ## 3. `DE-0150`: Multi-Ray Kakutani Inheritance & Fixed-Spine Saturation (`0` Premises) -/

private lemma syr_iter_sum_exp {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (s : ℕ) :
    iterShortcut (∑ j ∈ Finset.range s, syrExp u hu j) (u 0) = u s := by
  induction s with
  | zero => simp [iterShortcut]
  | succ s ih =>
      rw [Finset.sum_range_succ, iterShortcut_add, ih]
      let a := syrExp u hu s
      have ha_spec : 1 ≤ a ∧ 2 ^ a * u (s + 1) = 3 * u s + 1 := (hu.2.2 s).choose_spec
      have hodd := (hu.1 s).2
      have ha1 := ha_spec.1
      have ha_eq := ha_spec.2
      have hsc : shortcutStep (u s) = 2 ^ (a - 1) * u (s + 1) := by
        unfold shortcutStep
        simp only [show u s % 2 ≠ 0 by omega, ↓reduceIte]
        have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel ha1]
        have hmul : 3 * u s + 1 = 2 * (2 ^ (a - 1) * u (s + 1)) := by
          calc 3 * u s + 1 = 2 ^ a * u (s + 1) := ha_eq.symm
            _ = 2 * (2 ^ (a - 1) * u (s + 1)) := by rw [hpow, mul_assoc]
        omega
      have ha_split : a = 1 + (a - 1) := by omega
      change iterShortcut a (u s) = u (s + 1)
      rw [ha_split, iterShortcut_add]
      change iterShortcut (a - 1) (shortcutStep (u s)) = u (s + 1)
      rw [hsc]
      have hpow_step : ∀ k m : ℕ, iterShortcut k (2 ^ k * m) = m := fun k m => by
        induction k generalizing m with
        | zero => simp [iterShortcut]
        | succ k' ih' =>
            have hev : (2 ^ (k' + 1) * m) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
            have hsc2 : shortcutStep (2 ^ (k' + 1) * m) = 2 ^ k' * m := by
              unfold shortcutStep
              simp only [hev, ↓reduceIte]
              rw [pow_succ', mul_assoc, Nat.mul_div_right _ (by decide)]
            calc iterShortcut (k' + 1) (2 ^ (k' + 1) * m)
                = iterShortcut k' (shortcutStep (2 ^ (k' + 1) * m)) := rfl
              _ = iterShortcut k' (2 ^ k' * m) := by rw [hsc2]
              _ = m := ih' m
      exact hpow_step (a - 1) (u (s + 1))

/-- **`DE-0150` Backward Multi-Ray Kakutani Inheritance & Fixed-Spine Saturation (`0` Premises):**
1. Every valid preimage `c_a(r) = syrPreimageChild r a` inherits `r`'s starvation:
   `((3 : ℝ) / 2^a) v^{(k)}(c_a(r)) ≤ v^{(k+1)}(r)` and
   `unnormTowerCesaroMean (c_a(r)) D ≤ (2^a (D + 1) / (3 D)) * unnormTowerCesaroMean r (D + 1)`.
2. For every spine index `s`, `ReachesSeed (u 0) ⊆ ReachesSeed (u s)` and every element in
   `ReachesSeed (u 0)` violates `CollatzMinBound (u 0)`. -/
theorem de0150_backward_kakutani_well_inheritance_and_spine_floor_saturation :
    (∀ (r a k : ℕ), 1 ≤ k → isValidSyrPreimageExp r a →
      ((3 : ℝ) / (2 : ℝ) ^ a) * towerEigVec k (syrPreimageChild r a) ≤ towerEigVec (k + 1) r) ∧
    (∀ (r a D : ℕ), 1 ≤ D → isValidSyrPreimageExp r a →
      unnormTowerCesaroMean (syrPreimageChild r a) D ≤
        ((2 : ℝ) ^ a * ((D : ℝ) + 1) / (3 * (D : ℝ))) * unnormTowerCesaroMean r (D + 1)) ∧
    (∀ {u : ℕ → ℕ} (_hu : IsNonperiodicSyracuseOrbit u) (s n : ℕ),
      ReachesSeed (u 0) n → ReachesSeed (u s) n ∧ ¬ CollatzMinBound (u 0) n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r a k hk hval
    obtain ⟨hsum, _, hsum_eq⟩ := towerEigVec_eq_tsum_stepRayTerm hk r
    have hle := Summable.le_tsum hsum a (fun b _ => stepRayTerm_nonneg hk r b)
    rw [← hsum_eq] at hle
    have hterm : stepRayTerm k r a = ((3 : ℝ) / (2 : ℝ) ^ a) * towerEigVec k (syrPreimageChild r a) := by
      unfold stepRayTerm; simp [hval]
    linarith
  · intro r a D hD hval
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    have hD1_pos : (0 : ℝ) < (D : ℝ) + 1 := by linarith
    have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ a := by positivity
    have hsum_k :
        ((3 : ℝ) / (2 : ℝ) ^ a) * ∑ k ∈ Finset.Icc 1 D, towerEigVec k (syrPreimageChild r a) ≤
          ∑ k ∈ Finset.Icc 1 D, towerEigVec (k + 1) r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      obtain ⟨hsum, _, hsum_eq⟩ := towerEigVec_eq_tsum_stepRayTerm hk1 r
      have hle := Summable.le_tsum hsum a (fun b _ => stepRayTerm_nonneg hk1 r b)
      rw [← hsum_eq] at hle
      have hterm : stepRayTerm k r a = ((3 : ℝ) / (2 : ℝ) ^ a) * towerEigVec k (syrPreimageChild r a) := by
        unfold stepRayTerm; simp [hval]
      linarith
    have hshift :
        ∑ k ∈ Finset.Icc 1 D, towerEigVec (k + 1) r ≤
          ∑ j ∈ Finset.Icc 1 (D + 1), towerEigVec j r := by
      have hinj :
          ∑ k ∈ Finset.Icc 1 D, towerEigVec (k + 1) r =
            ∑ j ∈ Finset.Icc 2 (D + 1), towerEigVec j r := by
        refine Finset.sum_bij (fun k _ => k + 1)
          (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun j hj => ⟨j - 1, by simp only [Finset.mem_Icc] at hj ⊢; omega, by
            simp only [Finset.mem_Icc] at hj; omega⟩)
          (fun _ _ => rfl)
      rw [hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => towerEigVec_nonneg_all j r)
      intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
    have hmain := le_trans hsum_k hshift
    have hinv :
        ∑ k ∈ Finset.Icc 1 D, towerEigVec k (syrPreimageChild r a) ≤
          ((2 : ℝ) ^ a / 3) * ∑ j ∈ Finset.Icc 1 (D + 1), towerEigVec j r := by
      have h32 : 0 < (3 : ℝ) / (2 : ℝ) ^ a := by positivity
      calc ∑ k ∈ Finset.Icc 1 D, towerEigVec k (syrPreimageChild r a)
          = ((2 : ℝ) ^ a / 3) *
              (((3 : ℝ) / (2 : ℝ) ^ a) * ∑ k ∈ Finset.Icc 1 D, towerEigVec k (syrPreimageChild r a)) := by
            field_simp [h2a_pos.ne']
        _ ≤ ((2 : ℝ) ^ a / 3) * ∑ j ∈ Finset.Icc 1 (D + 1), towerEigVec j r :=
            mul_le_mul_of_nonneg_left hmain (by positivity)
    unfold unnormTowerCesaroMean
    rw [Nat.cast_add, Nat.cast_one]
    calc (1 / (D : ℝ)) * ∑ k ∈ Finset.Icc 1 D, towerEigVec k (syrPreimageChild r a)
        ≤ (1 / (D : ℝ)) * (((2 : ℝ) ^ a / 3) * ∑ j ∈ Finset.Icc 1 (D + 1), towerEigVec j r) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = ((2 : ℝ) ^ a * ((D : ℝ) + 1) / (3 * (D : ℝ))) *
            ((1 / ((D : ℝ) + 1)) * ∑ j ∈ Finset.Icc 1 (D + 1), towerEigVec j r) := by
          field_simp [hD_pos.ne', hD1_pos.ne']
  · intro u hu s n ⟨k, hk⟩
    refine ⟨⟨k + ∑ j ∈ Finset.range s, syrExp u hu j, ?_⟩, fun hmin => ?_⟩
    · rw [iterShortcut_add, hk, syr_iter_sum_exp hu s]
    · have hlt := hmin k
      omega

/-- **Principal Declaration `#451`:**
Unconditional cofinite off-spine Riesz `(C, 2)` and Cesàro extinction uniformly across all valid
off-spine rays (`0` premises via `#420` + `#433`), coupled with `DE-0150` backward multi-ray
Kakutani-well inheritance and fixed-spine `ReachesSeed` floor saturation. -/
theorem unconditional_off_spine_riesz_c2_extinction_and_de0150_kakutani_inheritance :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {ε : ℝ}, 0 < ε →
      ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ t a : ℕ, N_ε ≤ t → isValidSideRay u hu t a →
        ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
          spineFullCesaroPot (syrPreimageChild (u t) a) H ≤ ε ∧
          spineFullRieszC2Pot (syrPreimageChild (u t) a) H ≤ ε) ∧
    (∀ (r a k : ℕ), 1 ≤ k → isValidSyrPreimageExp r a →
      ((3 : ℝ) / (2 : ℝ) ^ a) * towerEigVec k (syrPreimageChild r a) ≤ towerEigVec (k + 1) r) ∧
    (∀ (r a D : ℕ), 1 ≤ D → isValidSyrPreimageExp r a →
      unnormTowerCesaroMean (syrPreimageChild r a) D ≤
        ((2 : ℝ) ^ a * ((D : ℝ) + 1) / (3 * (D : ℝ))) * unnormTowerCesaroMean r (D + 1)) ∧
    (∀ {u : ℕ → ℕ} (_hu : IsNonperiodicSyracuseOrbit u) (s n : ℕ),
      ReachesSeed (u 0) n → ReachesSeed (u s) n ∧ ¬ CollatzMinBound (u 0) n) :=
  ⟨fun hu _ hε => unconditional_cofinite_off_spine_riesz_c2_and_cesaro_extinction hu hε,
   de0150_backward_kakutani_well_inheritance_and_spine_floor_saturation⟩

end CollatzAnalytic.OffSpineRieszC2ExtinctionAndDE0150KakutaniCore

-- APAF Bioinformatics | OffSpineRieszC2ExtinctionAndDE0150KakutaniCore.lean | Approved | 2026-12-16
