/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.AbelianSummationByPartsAndSubcriticalSaturationBase
import CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore
import CollatzAnalytic.UnconditionalTao2019DischargeAndTier3CCascadeCore

/-!
# Abelian Tauberian Win-Win Collapse & Joint Side-Branch Obstruction (`Track 59B`, `#424`)

Collapses `#423`'s pointwise empirical `∨` unconditionally via Abelian summation by parts across
`[Nat.sqrt X, X]`, and establishes the joint multi-root `w_t`-cancellation optional stopping bound
linking `#420`'s unconditional natural-density-zero discharge to `PostRecordTrapFreeCesaroValleyLogDensity`:

1. **`pointwise_cesaro_floor_forces_undivided_log_density` (`#424`):**
   Under `PointwiseSeedCesaroTowerFloor`, every odd `3`-coprime non-periodic seed `w ≥ 5`
   unconditionally attains an undivided lower bound `c_w * log X ≤ logHarmonicSum (ReachesSeed w) X`
   for all `X ≥ X_w` (eliminating `∨` completely without assuming tree natural-density zero).
2. **`joint_roots_wt_cancelled_optStopTerm2_bound` (`#424`):**
   Multiplying optional stopping at each eligible pairwise tree-disjoint root `w ∈ T` by `1 / w`
   cancels the `w` factor inside `(2 * w / (3 * X))`, bounding
   `(∑ w ∈ T, (1 / w) * optStopTerm2 w X d)^3 ≤ C_top * (∑ w ∈ T, |oddAllSet w X| / X) ≤ C_top`
   uniformly in `|T|` and `X`.
3. **`uniform_floor_and_vanishing_density_imply_trap_free_cesaro` (`DE-0141`, `#424`):**
   Shows how uniform post-record Cesàro floor plus `JointPostRecordVanishingNatDensity`
   (or an unconditional `#420` `CollatzMinBound M` threshold on backward paths) drives `Term₂ = o(1)`
   into `PostRecordTrapFreeCesaroValleyLogDensity` with universal `c₀ = c_fl / (56 * log 3)`.
-/

namespace CollatzAnalytic.TauberianWinWinCollapseAndJointSideBranchCore

open scoped BigOperators Classical
open Real CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
open CollatzAnalytic.BackwardTreeGenerationDisjointnessAndPathExcessBase
open CollatzAnalytic.TreeMartingaleExactDualityAndOptionalStoppingCore
open CollatzAnalytic.CriticalAlphaOneTreeGrowthAndErdosReciprocalCore
open CollatzAnalytic.DoobMaximalTopShellInjectivityAndLiminfAlphaOneCore
open CollatzAnalytic.SyracuseSiblingRayRenormalisationAndMod27TaoClosureCore
open CollatzAnalytic.ModNineKirchhoffHarmonicFluxAndZeroDriftCore
open CollatzAnalytic.MartingaleDifferenceTraceAndStarvationEscapeCore
open CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore
open CollatzAnalytic.AbelianSummationByPartsAndSubcriticalSaturationBase
open CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore
open CollatzAnalytic.PostRecordTopTritEquidistributionTaoClosureCore
open CollatzAnalytic.UnconditionalTao2019DischargeAndTier3CCascadeCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore

/-! ## 1. Abelian Tauberian Collapse of `#423`'s `∨` across `[Nat.sqrt X, X]` -/

lemma oddAllSet_card_le_seedReachCount (w X : ℕ) :
    (oddAllSet w X).card ≤ seedReachCount (ReachesSeed w) X := by
  refine Finset.card_le_card fun p hp => ?_
  have hrc := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  exact Finset.mem_filter.mpr ⟨hrc.1, hrc.2.2⟩

private lemma logHarmonicSum_mono (S : ℕ → Prop) {Y X : ℕ} (hYX : Y ≤ X) :
    logHarmonicSum S Y ≤ logHarmonicSum S X := by
  unfold logHarmonicSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun _ _ _ => by positivity)
  rcases Finset.mem_filter.mp hn with ⟨hn_Icc, hSn⟩
  rcases Finset.mem_Icc.mp hn_Icc with ⟨h1, hY⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, hY.trans hYX⟩, hSn⟩

private lemma sqrt_log_bounds {X : ℕ} (hX : 256 ≤ X) :
    16 ≤ Nat.sqrt X ∧
    Nat.sqrt X ≤ X ∧
    Real.log (X : ℝ) ≤ 3 * Real.log ((Nat.sqrt X : ℕ) : ℝ) ∧
    Real.log (X : ℝ) ≤ 4 * Real.log (((X : ℝ) + 1) / (((Nat.sqrt X : ℕ) : ℝ) + 1)) := by
  set M := Nat.sqrt X
  have hM16 : 16 ≤ M := Nat.le_sqrt.mpr (by omega : 16 * 16 ≤ X)
  have hM2_le : M ^ 2 ≤ X := by simpa [sq] using Nat.sqrt_le X
  have hM_le_X : M ≤ X := (Nat.le_self_pow (by decide : 2 ≠ 0) M).trans hM2_le
  have hlt_succ : X < (M + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt X
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_le_M3 : (X : ℝ) ≤ (M : ℝ) ^ 3 := by
    have hN : X ≤ M ^ 3 := by
      have hm2 : (M + 1) ^ 2 ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h4m : (2 * M) ^ 2 = 4 * M ^ 2 := by ring
      have hm3 : 4 * M ^ 2 ≤ M * M ^ 2 := Nat.mul_le_mul_right _ (by omega : 4 ≤ M)
      have hm_eq : M * M ^ 2 = M ^ 3 := by ring
      omega
    exact_mod_cast hN
  have hlog3 : Real.log (X : ℝ) ≤ 3 * Real.log (M : ℝ) := by
    have hl := Real.log_le_log hX_pos hX_le_M3
    rw [Real.log_pow] at hl
    exact hl
  have hdiv_pow : (X : ℝ) ≤ (((X : ℝ) + 1) / ((M : ℝ) + 1)) ^ 4 := by
    have hM16_R : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM16
    have hM1_le : (M : ℝ) + 1 ≤ 2 * (M : ℝ) := by linarith only [hM16_R]
    have hM4 : ((M : ℝ) + 1) ^ 4 ≤ 16 * (M : ℝ) ^ 4 := by
      calc ((M : ℝ) + 1) ^ 4 ≤ (2 * (M : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) hM1_le 4
        _ = 16 * (M : ℝ) ^ 4 := by ring
    have hM2_R : (M : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hM2_le
    have h16X : 16 * (M : ℝ) ^ 4 ≤ (X : ℝ) ^ 3 := by
      have hM4_le : (M : ℝ) ^ 4 ≤ (X : ℝ) ^ 2 := by
        calc (M : ℝ) ^ 4 = ((M : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hM2_R 2
      have h16_le : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 16 ≤ X)
      calc 16 * (M : ℝ) ^ 4 ≤ 16 * (X : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hM4_le (by positivity)
        _ ≤ (X : ℝ) * (X : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h16_le (by positivity)
        _ = (X : ℝ) ^ 3 := by ring
    have hX4 : (X : ℝ) * ((M : ℝ) + 1) ^ 4 ≤ ((X : ℝ) + 1) ^ 4 := by
      calc (X : ℝ) * ((M : ℝ) + 1) ^ 4 ≤ (X : ℝ) * (X : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left (hM4.trans h16X) hX_pos.le
        _ = (X : ℝ) ^ 4 := by ring
        _ ≤ ((X : ℝ) + 1) ^ 4 := pow_le_pow_left₀ hX_pos.le (by linarith) 4
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact hX4
  have hlog4 : Real.log (X : ℝ) ≤ 4 * Real.log (((X : ℝ) + 1) / ((M : ℝ) + 1)) := by
    have hl := Real.log_le_log hX_pos hdiv_pow
    rw [Real.log_pow] at hl
    exact hl
  exact ⟨hM16, hM_le_X, hlog3, hlog4⟩

/-- **Unconditional Abelian Tauberian Collapse of `#423`'s `∨` (`Track 59B`, `#424`):**
Under `PointwiseSeedCesaroTowerFloor`, every odd `3`-coprime non-periodic root `w ≥ 5` attains
an **undivided** positive log-density lower bound `c_w * log X ≤ logHarmonicSum (ReachesSeed w) X`
for all sufficiently large `X ≥ X₀` (no `∨` disjunction remaining). -/
theorem pointwise_cesaro_floor_forces_undivided_log_density
    (hfl : PointwiseSeedCesaroTowerFloor) :
    ∀ w : ℕ, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 → (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) →
      ∃ c_w : ℝ, 0 < c_w ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        c_w * Real.log (X : ℝ) ≤ logHarmonicSum (ReachesSeed w) X := by
  intro w hw5 hwo hw3 hnp
  obtain ⟨c_fl, hcfl_pos, D₀, hD_bd⟩ := hfl w hw5 hwo hw3 hnp
  obtain ⟨c₂, hc2_pos, hwin⟩ := unconditional_doob_l32_log_free_empirical_win_win
  have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let cA : ℝ := c_fl / (168 * Real.log 3 * (w : ℝ))
  let cB : ℝ := c₂ * (c_fl / (w : ℝ)) ^ 3 / 4
  have hcA_pos : 0 < cA := by dsimp [cA]; positivity
  have hcB_pos : 0 < cB := by dsimp [cB]; positivity
  let Y₀ : ℕ := max (max w 9) (3 ^ D₀)
  refine ⟨min cA cB, lt_min hcA_pos hcB_pos, max ((Y₀ + 2) ^ 2) 256, fun X hX => ?_⟩
  set M := Nat.sqrt X
  obtain ⟨hM16, hMX, hlog3, hlog4⟩ := sqrt_log_bounds ((le_max_right _ _).trans hX)
  have hY0_le_M : Y₀ ≤ M := by
    have hsq_lt : (Y₀ + 2) ^ 2 ≤ X := (le_max_left _ _).trans hX
    have hle : Y₀ + 2 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by rw [← sq]; exact hsq_lt)
    omega
  have hvBar_ge : ∀ Y ∈ Finset.Icc M X,
      c_fl ≤ (∑ d ∈ Finset.Icc 1 (Nat.log 3 Y), towerEigVec (d + 1) w) /
        ((Nat.log 3 Y : ℕ) : ℝ) := fun Y hY => by
    have hY_ge_Y0 : Y₀ ≤ Y := hY0_le_M.trans (Finset.mem_Icc.mp hY).1
    have h3D_le : 3 ^ D₀ ≤ Y := (le_max_right _ _).trans hY_ge_Y0
    have hD_le : D₀ ≤ Nat.log 3 Y := Nat.le_log_of_pow_le (by decide) h3D_le
    have hD1 : 1 ≤ Nat.log 3 Y :=
      Nat.le_log_of_pow_le (by decide) ((by omega : 3 ≤ 9).trans ((le_max_right w 9).trans ((le_max_left _ _).trans hY_ge_Y0)))
    have hD_pos : (0 : ℝ) < ((Nat.log 3 Y : ℕ) : ℝ) := by exact_mod_cast hD1
    rw [le_div_iff₀ hD_pos]
    simpa [mul_comm] using hD_bd (Nat.log 3 Y) hD_le
  by_cases hex : ∃ Y ∈ Finset.Icc M X,
      (c_fl / (56 * Real.log 3 * (w : ℝ))) * Real.log (Y : ℝ) ≤ logHarmonicSum (ReachesSeed w) Y
  · rcases hex with ⟨Y, hY, hY_bd⟩
    have hY_icc := Finset.mem_Icc.mp hY
    have hlogM_le_Y : Real.log (M : ℝ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hY_icc.1)
    have hfac_nn : 0 ≤ c_fl / (56 * Real.log 3 * (w : ℝ)) := by positivity
    have h1 : cA * Real.log (X : ℝ) ≤ (c_fl / (56 * Real.log 3 * (w : ℝ))) * Real.log (Y : ℝ) := by
      have hX_split : cA * Real.log (X : ℝ) = (c_fl / (56 * Real.log 3 * (w : ℝ))) * (Real.log (X : ℝ) / 3) := by
        dsimp [cA]; ring
      rw [hX_split]
      exact mul_le_mul_of_nonneg_left (by linarith only [hlog3, hlogM_le_Y]) hfac_nn
    have hmin : min cA cB * Real.log (X : ℝ) ≤ cA * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.log_nonneg (by exact_mod_cast ((by omega : 1 ≤ 256).trans ((le_max_right _ _).trans hX))))
    exact hmin.trans (h1.trans (hY_bd.trans (logHarmonicSum_mono (ReachesSeed w) hY_icc.2)))
  · have hex_not : ∀ Y ∈ Finset.Icc M X,
        ¬ ((c_fl / (56 * Real.log 3 * (w : ℝ))) * Real.log (Y : ℝ) ≤ logHarmonicSum (ReachesSeed w) Y) :=
      fun Y hY hle => hex ⟨Y, hY, hle⟩
    have hces : ∀ Y ∈ Finset.Icc M X,
        (c₂ * (c_fl / (w : ℝ)) ^ 3) * (Y : ℝ) ≤ (seedReachCount (ReachesSeed w) Y : ℝ) := fun Y hY => by
      have hY_ge_Y0 : Y₀ ≤ Y := hY0_le_M.trans (Finset.mem_Icc.mp hY).1
      have hY_max : max w 9 ≤ Y := (le_max_left _ _).trans hY_ge_Y0
      have hw_res := hwin w Y hw5 hwo hw3 hnp hY_max
      dsimp only at hw_res
      set vBar := (∑ d ∈ Finset.Icc 1 (Nat.log 3 Y), towerEigVec (d + 1) w) / ((Nat.log 3 Y : ℕ) : ℝ)
      have hv_ge : c_fl ≤ vBar := hvBar_ge Y hY
      have hY_pos : 0 ≤ Real.log (Y : ℝ) :=
        Real.log_nonneg (by exact_mod_cast ((by omega : 1 ≤ 9).trans ((le_max_right w 9).trans hY_max)))
      have hnot_left : ¬ (vBar / (56 * Real.log 3 * (w : ℝ))) * Real.log (Y : ℝ) ≤
          logHarmonicSum (ReachesSeed w) Y := by
        intro hl
        have hcmp : (c_fl / (56 * Real.log 3 * (w : ℝ))) * Real.log (Y : ℝ) ≤
            (vBar / (56 * Real.log 3 * (w : ℝ))) * Real.log (Y : ℝ) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv_ge (by positivity)) hY_pos
        exact hex_not Y hY (hcmp.trans hl)
      have hright := hw_res.resolve_left hnot_left
      have hcub : c₂ * (c_fl / (w : ℝ)) ^ 3 * (Y : ℝ) ≤ c₂ * (vBar / (w : ℝ)) ^ 3 * (Y : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hc2_pos.le) (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hv_ge hw_pos.le) 3
      have hrc : ((oddAllSet w Y).card : ℝ) ≤ (seedReachCount (ReachesSeed w) Y : ℝ) := by
        exact_mod_cast oddAllSet_card_le_seedReachCount w Y
      exact hcub.trans (hright.trans hrc)
    have habel := cesaro_linear_counting_implies_logHarmonic_lower_bound (ReachesSeed w)
      (by positivity : 0 < c₂ * (c_fl / (w : ℝ)) ^ 3) (by omega : 1 ≤ M) hMX hces
    have hcB_le : cB * Real.log (X : ℝ) ≤
        (c₂ * (c_fl / (w : ℝ)) ^ 3) * Real.log (((X : ℝ) + 1) / ((M : ℝ) + 1)) := by
      have hrew : cB * Real.log (X : ℝ) = (c₂ * (c_fl / (w : ℝ)) ^ 3) * (Real.log (X : ℝ) / 4) := by
        dsimp [cB]; ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (by linarith only [hlog4]) (by positivity)
    have hmin : min cA cB * Real.log (X : ℝ) ≤ cB * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _)
        (Real.log_nonneg (by exact_mod_cast ((by omega : 1 ≤ 256).trans ((le_max_right _ _).trans hX))))
    exact hmin.trans (hcB_le.trans habel)

/-! ## 2. Joint Multi-Root `w_t`-Cancellation & `#420` Side-Branch Obstruction (`DE-0141`) -/

/-- **Joint Multi-Root `w_t`-Cancellation Doob `$L^{3/2}$` Cube Bound (`Track 59B`, `#424`):**
Multiplying each root's `optStopTerm2 w X d` by `1 / w` cancels `w` cleanly before applying `(3/2, 3)`
Hölder on the pairwise-disjoint union `U_joint = ⋃_{w ∈ T} oddAllSet w X`, yielding
`(∑ w ∈ T, (1 / w) * optStopTerm2 w X d)^3 ≤ C_top * (∑ w ∈ T, |oddAllSet w X| / X) ≤ C_top`
with **zero dependence on `|T|`**. -/
theorem joint_roots_wt_cancelled_optStopTerm2_bound :
    ∃ C_joint : ℝ, 0 < C_joint ∧ ∀ (T : Finset ℕ) (X d : ℕ),
      9 ≤ X → 1 ≤ d → d ≤ Nat.log 3 X →
      (∀ w ∈ T, 5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧
        (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) ∧ w ≤ X) →
      (∀ w₁ ∈ T, ∀ w₂ ∈ T, w₁ ≠ w₂ → ∀ m : ℕ, ReachesSeed w₁ m → ¬ ReachesSeed w₂ m) →
      (∑ w ∈ T, (1 / (w : ℝ)) * optStopTerm2 w X d) ^ 3 ≤
        C_joint * ((∑ w ∈ T, ((oddAllSet w X).card : ℝ)) / (X : ℝ)) ∧
      ∑ w ∈ T, (oddAllSet w X).card ≤ X := by
  obtain ⟨M₃₂, hM_pos, hM_bd⟩ := unconditional_towerMaxEnv_l32_uniform_bound
  refine ⟨(128 / 27 : ℝ) * M₃₂ ^ 2, by positivity,
    fun T X d hX9 hd1 hd_log hw_elig hdisj => ?_⟩
  have hdisj_sets : (T : Set ℕ).PairwiseDisjoint (fun w => oddAllSet w X) := by
    intro w₁ hw1 w₂ hw2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    have hr1 : ReachesSeed w₁ p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp1).1).2.2
    have hr2 : ReachesSeed w₂ p := (Finset.mem_filter.mp (Finset.mem_filter.mp hp2).1).2.2
    exact hdisj w₁ hw1 w₂ hw2 hne p hr1 hr2
  let U_joint : Finset ℕ := T.biUnion (fun w => oddAllSet w X)
  have hU_sub_Icc : U_joint ⊆ Finset.Icc 1 X := fun p hp => by
    rcases Finset.mem_biUnion.mp hp with ⟨w, _, hpw⟩
    exact Finset.mem_filter.mp (Finset.mem_filter.mp hpw).1 |>.1
  have hcard_eq : ∑ w ∈ T, (oddAllSet w X).card = U_joint.card :=
    (Finset.card_biUnion hdisj_sets).symm
  have hcard_le_X : ∑ w ∈ T, (oddAllSet w X).card ≤ X := by
    rw [hcard_eq]
    calc U_joint.card ≤ (Finset.Icc 1 X).card := Finset.card_le_card hU_sub_Icc
      _ = X := by simp
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hterm_le : ∀ w ∈ T, (1 / (w : ℝ)) * optStopTerm2 w X d ≤
      (2 / (3 * (X : ℝ))) * ∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p) := fun w hw => by
    obtain ⟨hw5, hwo, hw3, hnp, hwX⟩ := hw_elig w hw
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hopt := optStopTerm2_le_two_div_three_X_mul_sum hw5 hwo hw3 hnp hwX (d := d)
    have hm := mul_le_mul_of_nonneg_left hopt (by positivity : (0 : ℝ) ≤ 1 / (w : ℝ))
    have hid1 : (1 / (w : ℝ)) * ((2 * (w : ℝ) / (3 * (X : ℝ))) *
          ∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p)) =
        (2 / (3 * (X : ℝ))) * ∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p) := by
      field_simp [hw_pos.ne']
    exact hm.trans_eq hid1
  have hsum_le : ∑ w ∈ T, (1 / (w : ℝ)) * optStopTerm2 w X d ≤
      (2 / (3 * (X : ℝ))) * ∑ p ∈ U_joint, towerMaxEnv (d + 1) (topShellTarget X p) := by
    calc ∑ w ∈ T, (1 / (w : ℝ)) * optStopTerm2 w X d
        ≤ ∑ w ∈ T, (2 / (3 * (X : ℝ))) *
            ∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p) :=
          Finset.sum_le_sum hterm_le
      _ = (2 / (3 * (X : ℝ))) *
            ∑ w ∈ T, ∑ p ∈ oddAllSet w X, towerMaxEnv (d + 1) (topShellTarget X p) := by
          rw [← Finset.mul_sum]
      _ = (2 / (3 * (X : ℝ))) * ∑ p ∈ U_joint, towerMaxEnv (d + 1) (topShellTarget X p) := by
          rw [← Finset.sum_biUnion hdisj_sets]
  have hU_spec : ∀ p ∈ U_joint, 1 ≤ p ∧ p ≤ X ∧ p % 2 = 1 ∧ p % 3 ≠ 0 := fun p hp => by
    rcases Finset.mem_biUnion.mp hp with ⟨w, _, hpw⟩
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hpw).1).1
    exact ⟨h1.1, h1.2, (Finset.mem_filter.mp hpw).2, (Finset.mem_filter.mp (Finset.mem_filter.mp hpw).1).2.1⟩
  have hcube_U := oddSet_towerMaxEnv_sum_cube_le U_joint hU_spec (by omega) hd_log
  have hsum_nn : 0 ≤ ∑ w ∈ T, (1 / (w : ℝ)) * optStopTerm2 w X d :=
    Finset.sum_nonneg fun w hw => mul_nonneg (by positivity)
      ((syracuse_bounded_horizon_optional_stopping (hw_elig w hw).2.2.2.2).2.1)
  have hcube : (∑ w ∈ T, (1 / (w : ℝ)) * optStopTerm2 w X d) ^ 3 ≤
      (2 / (3 * (X : ℝ))) ^ 3 *
        (16 * (U_joint.card : ℝ) * (X : ℝ) ^ 2 *
          (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2) := by
    calc (∑ w ∈ T, (1 / (w : ℝ)) * optStopTerm2 w X d) ^ 3
        ≤ ((2 / (3 * (X : ℝ))) * ∑ p ∈ U_joint, towerMaxEnv (d + 1) (topShellTarget X p)) ^ 3 :=
          pow_le_pow_left₀ hsum_nn hsum_le 3
      _ = (2 / (3 * (X : ℝ))) ^ 3 *
            (∑ p ∈ U_joint, towerMaxEnv (d + 1) (topShellTarget X p)) ^ 3 := mul_pow _ _ 3
      _ ≤ (2 / (3 * (X : ℝ))) ^ 3 *
            (16 * (U_joint.card : ℝ) * (X : ℝ) ^ 2 *
              (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2) :=
          mul_le_mul_of_nonneg_left hcube_U (by positivity)
  have hmean_nn : 0 ≤ coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ)) := by
    unfold coprimeMean
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (towerMaxEnv_nonneg _ _) _)
      (Nat.cast_nonneg _)
  have hmean_sq : (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2 ≤ M₃₂ ^ 2 :=
    pow_le_pow_left₀ hmean_nn (hM_bd (d + 1) (by omega)) 2
  have hcard_R : (U_joint.card : ℝ) = ∑ w ∈ T, ((oddAllSet w X).card : ℝ) := by
    exact_mod_cast hcard_eq.symm
  have halg : (2 / (3 * (X : ℝ))) ^ 3 *
      (16 * (U_joint.card : ℝ) * (X : ℝ) ^ 2 *
        (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2) ≤
      ((128 / 27 : ℝ) * M₃₂ ^ 2) * ((∑ w ∈ T, ((oddAllSet w X).card : ℝ)) / (X : ℝ)) := by
    have heq : (2 / (3 * (X : ℝ))) ^ 3 *
        (16 * (U_joint.card : ℝ) * (X : ℝ) ^ 2 *
          (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2) =
        ((128 / 27 : ℝ) *
          (coprimeMean (d + 1) (fun r => (towerMaxEnv (d + 1) r) ^ (3 / 2 : ℝ))) ^ 2) *
          ((U_joint.card : ℝ) / (X : ℝ)) := by
      field_simp [hX_pos.ne']; ring
    rw [heq, hcard_R]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmean_sq (by positivity))
      (div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hX_pos.le)
  exact ⟨hcube.trans halg, hcard_le_X⟩

/-- Uniform post-record Cesàro tower floor across all post-record side roots (`N_rec + 1 ≤ t`). -/
def UniformPostRecordCesaroTowerFloor : Prop :=
  ∃ c_fl : ℝ, 0 < c_fl ∧ ∀ (u : ℕ → ℕ) (_hu : IsNonperiodicSyracuseOrbit u)
    (N_rec : ℕ) (_hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) {t : ℕ}, N_rec + 1 ≤ t →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      (D : ℝ) * c_fl ≤ ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (orbitLiveSideRoot u t)

/-- Joint vanishing natural density for any finite family of post-record side-branch trees. -/
def JointPostRecordVanishingNatDensity : Prop :=
  ∀ (u : ℕ → ℕ) (_hu : IsNonperiodicSyracuseOrbit u)
    (N_rec : ℕ) (_hrec : ∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m)
    (T : Finset ℕ), (∀ t ∈ T, N_rec + 1 ≤ t) →
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ t ∈ T, ((oddAllSet (orbitLiveSideRoot u t) X).card : ℝ)) ≤ ε * (X : ℝ)

/-- **Unconditional `#420` Bridge (`CollatzMinBound M` Paths Have Vanishing Joint Density):**
For any `ε > 0`, `#420` (`unconditional_tao_remark116_nat_density_zero_above_floor`) yields `M, X₀`
such that whenever backward paths from `T` lie in `CollatzMinBound M`, their joint `oddAllSet`
count is `≤ ε * X` for all `X ≥ X₀`. -/
theorem unconditional_tao_remark116_kills_above_floor_joint_oddAllSet
    (T : Finset ℕ) (w_fn : ℕ → ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ M X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∀ t ∈ T, ∀ n ∈ oddAllSet (w_fn t) X, CollatzMinBound M n) →
      (∑ t ∈ T, ((oddAllSet (w_fn t) X).card : ℝ)) ≤ ε * (X : ℝ) := by
  intro ε hε
  let K : ℕ := T.card + 1
  obtain ⟨M, X₁, hX1⟩ := unconditional_tao_remark116_nat_density_zero_above_floor (ε / (K : ℝ)) (by positivity)
  refine ⟨M, X₁, fun X hX hcov => ?_⟩
  have hper : ∀ t ∈ T, ((oddAllSet (w_fn t) X).card : ℝ) ≤ (ε / (K : ℝ)) * (X : ℝ) := fun t ht => by
    have hsub : oddAllSet (w_fn t) X ⊆ (Finset.Icc 1 X).filter (CollatzMinBound M) := fun n hn => by
      have hIcc := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
      exact Finset.mem_filter.mpr ⟨hIcc, hcov t ht n hn⟩
    have hle : ((oddAllSet (w_fn t) X).card : ℝ) ≤ (seedReachCount (CollatzMinBound M) X : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hle.trans (hX1 X hX)
  calc ∑ t ∈ T, ((oddAllSet (w_fn t) X).card : ℝ)
      ≤ ∑ _t ∈ T, (ε / (K : ℝ)) * (X : ℝ) := Finset.sum_le_sum hper
    _ = (T.card : ℝ) * ((ε / (K : ℝ)) * (X : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (K : ℝ) * ((ε / (K : ℝ)) * (X : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp [K]; push_cast; linarith
    _ = ε * (X : ℝ) := by
        have hK_ne : (K : ℝ) ≠ 0 := by dsimp [K]; positivity
        field_simp [hK_ne]

/-- **Joint `w_t`-Cancelled Optional Stopping Forces `PostRecordTrapFreeCesaroValleyLogDensity`
(`DE-0141`, `#424`):**
Under `UniformPostRecordCesaroTowerFloor` + `JointPostRecordVanishingNatDensity`, joint
`w_t`-cancelled optional stopping forces `Term₂ = o(1)` and discharges
`PostRecordTrapFreeCesaroValleyLogDensity` with universal constant `c₀ = c_fl / (56 * Real.log 3)`. -/
theorem uniform_floor_and_vanishing_density_imply_trap_free_cesaro
    (hfl : UniformPostRecordCesaroTowerFloor) (hvan : JointPostRecordVanishingNatDensity) :
    PostRecordTrapFreeCesaroValleyLogDensity := by
  obtain ⟨c_fl, hcfl_pos, hfl_u⟩ := hfl
  obtain ⟨C_joint, hCj_pos, hjoint⟩ := joint_roots_wt_cancelled_optStopTerm2_bound
  have hl3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨c_fl / (56 * Real.log 3), by positivity, fun u hu N_rec hrec F N => ?_⟩
  intro T
  by_cases hT_emp : T = ∅
  · refine ⟨2, fun X hX => ?_⟩
    simp [hT_emp]
  have hT_nonemp : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT_emp
  have hT_mem : ∀ t ∈ T, N_rec + 1 ≤ t := fun t ht =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1
  have hT_elig : ∀ t ∈ T, 5 ≤ orbitLiveSideRoot u t ∧ (orbitLiveSideRoot u t) % 2 = 1 ∧
      (orbitLiveSideRoot u t) % 3 ≠ 0 ∧ (∀ j : ℕ, 1 ≤ j → iterShortcut j (orbitLiveSideRoot u t) ≠ orbitLiveSideRoot u t) := by
    intro t ht
    have he := post_record_sideRoot_kirchhoff_eligible hu N_rec hrec (hT_mem t ht)
    dsimp only at he
    have h5 : 5 ≤ orbitLiveSideRoot u t := by omega
    exact ⟨h5, he.2.1, he.2.2.1, he.2.2.2⟩
  have hper_D0 : ∀ t ∈ T, ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      (D : ℝ) * c_fl ≤ ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (orbitLiveSideRoot u t) :=
    fun t ht => hfl_u u hu N_rec hrec (hT_mem t ht)
  choose Dfn hDfn using hper_D0
  let D_max : ℕ := T.attach.sup (fun p => Dfn p.1 p.2)
  let W_max : ℕ := T.sup (fun t => orbitLiveSideRoot u t)
  let S_inv : ℝ := ∑ t ∈ T, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ)
  have hSinv_pos : 0 < S_inv := Finset.sum_pos (fun t ht => by
    have h5 := (hT_elig t ht).1
    positivity) hT_nonemp
  let ε₀ : ℝ := ((c_fl * S_inv / 2) ^ 3) / C_joint
  have hε0_pos : 0 < ε₀ := by dsimp [ε₀]; positivity
  obtain ⟨X_van, hXvan⟩ := hvan u hu N_rec hrec T hT_mem ε₀ hε0_pos
  let X₀ : ℕ := max (max W_max 9) (max (3 ^ D_max) X_van)
  refine ⟨X₀, fun X hX => ?_⟩
  have hX9 : 9 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX_van : X_van ≤ X := (le_max_right _ _).trans ((le_max_right _ _).trans hX)
  have hX_3D : 3 ^ D_max ≤ X := (le_max_left _ _).trans ((le_max_right _ _).trans hX)
  let D : ℕ := Nat.log 3 X
  have hD2 : 2 ≤ D := Nat.le_log_of_pow_le (by decide) (by norm_num; exact hX9)
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hwX : ∀ t ∈ T, orbitLiveSideRoot u t ≤ X := fun t ht =>
    (Finset.le_sup (f := fun s => orbitLiveSideRoot u s) ht).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans hX))
  have hD_ge : ∀ (t : ℕ) (ht : t ∈ T), Dfn t ht ≤ D := fun t ht =>
    (Finset.le_sup (f := fun p : {s // s ∈ T} => Dfn p.1 p.2) (Finset.mem_attach T ⟨t, ht⟩)).trans
      (Nat.le_log_of_pow_le (by decide) hX_3D)
  have hfl_sum : (D : ℝ) * c_fl * S_inv ≤
      ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) *
        ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (orbitLiveSideRoot u t) := by
    calc (D : ℝ) * c_fl * S_inv
        = ((D : ℝ) * c_fl) * ∑ t ∈ T, (1 : ℝ) / (orbitLiveSideRoot u t : ℝ) := by dsimp [S_inv]
      _ = ∑ t ∈ T, ((D : ℝ) * c_fl) * ((1 : ℝ) / (orbitLiveSideRoot u t : ℝ)) := Finset.mul_sum _ _ _
      _ = ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * ((D : ℝ) * c_fl) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) *
            ∑ d ∈ Finset.Icc 1 D, towerEigVec (d + 1) (orbitLiveSideRoot u t) := by
          refine Finset.sum_le_sum fun t ht => mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact hDfn t ht D (hD_ge t ht)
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
    have hdisj := (nonperiodic_orbit_live_sideBranch_disjoint_trees hu).2.1 t₁ t₂
      (by have := hT_mem t₁ ht1; omega) (by have := hT_mem t₂ ht2; omega) hne
    have hs1 : ReachesSeed (orbitLiveSideRoot u t₁) (orbitLiveSideRoot u t₁) := ⟨0, rfl⟩
    have hs2 : ReachesSeed (orbitLiveSideRoot u t₂) (orbitLiveSideRoot u t₁) := by rw [heq]; exact ⟨0, rfl⟩
    exact absurd ⟨hs1, hs2⟩ (hdisj _)
  have ht2_each : ∀ d ∈ Finset.Icc 1 D,
      ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d ≤
        c_fl * S_inv / 2 := fun d hd => by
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
      have htne : t₁ ≠ t₂ := fun heq => hne (by rw [heq])
      exact (nonperiodic_orbit_live_sideBranch_disjoint_trees hu).2.1 t₁ t₂
        (by have := hT_mem t₁ ht1; omega) (by have := hT_mem t₂ ht2; omega) htne m ⟨hr1, hr2⟩
    have hj := (hjoint W_set X d hX9 hd_m.1 hd_m.2 hW_elig hW_disj).1
    have hsum_img1 : ∑ w ∈ W_set, (1 / (w : ℝ)) * optStopTerm2 w X d =
        ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d :=
      Finset.sum_image hroot_inj
    have hsum_img2 : ∑ w ∈ W_set, ((oddAllSet w X).card : ℝ) =
        ∑ t ∈ T, ((oddAllSet (orbitLiveSideRoot u t) X).card : ℝ) :=
      Finset.sum_image hroot_inj
    rw [hsum_img1, hsum_img2] at hj
    have hvanX := hXvan X hX_van
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hj2 : (∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d) ^ 3 ≤
        (c_fl * S_inv / 2) ^ 3 := by
      calc (∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d) ^ 3
          ≤ C_joint * ((∑ t ∈ T, ((oddAllSet (orbitLiveSideRoot u t) X).card : ℝ)) / (X : ℝ)) := hj
        _ ≤ C_joint * ε₀ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hX_pos).mpr hvanX) hCj_pos.le
        _ = (c_fl * S_inv / 2) ^ 3 := by dsimp [ε₀]; field_simp [hCj_pos.ne']
    have hsum_nn : 0 ≤ ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d :=
      Finset.sum_nonneg fun t ht => mul_nonneg (by positivity)
        ((syracuse_bounded_horizon_optional_stopping (hwX t ht)).2.1)
    by_contra hlt
    have hgt : c_fl * S_inv / 2 <
        ∑ t ∈ T, (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d := lt_of_not_ge hlt
    have hpow := pow_lt_pow_left₀ hgt (by positivity : 0 ≤ c_fl * S_inv / 2) (by decide : 3 ≠ 0)
    linarith only [hpow, hj2]
  have ht2_sum : ∑ d ∈ Finset.Icc 1 D, ∑ t ∈ T,
        (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d ≤
      (D : ℝ) * c_fl * S_inv / 2 := by
    calc ∑ d ∈ Finset.Icc 1 D, ∑ t ∈ T,
          (1 / (orbitLiveSideRoot u t : ℝ)) * optStopTerm2 (orbitLiveSideRoot u t) X d
        ≤ ∑ _d ∈ Finset.Icc 1 D, (c_fl * S_inv / 2) := Finset.sum_le_sum ht2_each
      _ = (D : ℝ) * c_fl * S_inv / 2 := by
          rw [Finset.sum_const, Nat.card_Icc, show D + 1 - 1 = D by omega, nsmul_eq_mul]; ring
  have hlog_D : Real.log (X : ℝ) / (2 * Real.log 3) ≤ (D : ℝ) := by
    have hlt_pow : X < 3 ^ (D + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 3) X
    have hlt_R : (X : ℝ) < (3 : ℝ) ^ (D + 1) := by exact_mod_cast hlt_pow
    have hln := Real.log_lt_log (by exact_mod_cast (by omega : 0 < X)) hlt_R
    rw [Real.log_pow] at hln; push_cast at hln
    have hD_ge_half : (D : ℝ) + 1 ≤ 2 * (D : ℝ) := by
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
      linarith only [this]
    have hln_le : Real.log (X : ℝ) ≤ 2 * (D : ℝ) * Real.log 3 := by nlinarith only [hln, hD_ge_half, hl3_pos]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hln_le])
  have hmain : (D : ℝ) * c_fl * S_inv / 2 ≤ 14 * ∑ t ∈ T, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X := by
    linarith only [hfl_sum, hopt_id, ht1_sum, ht2_sum]
  calc (c_fl / (56 * Real.log 3)) * S_inv * Real.log (X : ℝ)
      = (c_fl * S_inv / 2) * (Real.log (X : ℝ) / (2 * Real.log 3)) / 14 := by ring
    _ ≤ (c_fl * S_inv / 2) * (D : ℝ) / 14 := by
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_D (by positivity)) (by norm_num)
    _ = ((D : ℝ) * c_fl * S_inv / 2) / 14 := by ring
    _ ≤ ∑ t ∈ T, logHarmonicSum (ReachesSeed (orbitLiveSideRoot u t)) X := by
        linarith only [hmain]

/-- **Principal Declaration `#424` (`Track 59B`: Abelian Tauberian Collapse of `#423`'s `∨`,
Joint Multi-Root `w_t`-Cancellation Doob `$L^{3/2}$` Bound, & `DE-0141` `#420` Side-Branch Bridge):** -/
theorem tauberian_win_win_collapse_and_joint_sidebranch_tao_obstruction :
    (PointwiseSeedCesaroTowerFloor →
      ∀ w : ℕ, 5 ≤ w → w % 2 = 1 → w % 3 ≠ 0 → (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) →
        ∃ c_w : ℝ, 0 < c_w ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          c_w * Real.log (X : ℝ) ≤ logHarmonicSum (ReachesSeed w) X) ∧
    (∃ C_joint : ℝ, 0 < C_joint ∧ ∀ (T : Finset ℕ) (X d : ℕ),
      9 ≤ X → 1 ≤ d → d ≤ Nat.log 3 X →
      (∀ w ∈ T, 5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧
        (∀ j : ℕ, 1 ≤ j → iterShortcut j w ≠ w) ∧ w ≤ X) →
      (∀ w₁ ∈ T, ∀ w₂ ∈ T, w₁ ≠ w₂ → ∀ m : ℕ, ReachesSeed w₁ m → ¬ ReachesSeed w₂ m) →
      (∑ w ∈ T, (1 / (w : ℝ)) * optStopTerm2 w X d) ^ 3 ≤
        C_joint * ((∑ w ∈ T, ((oddAllSet w X).card : ℝ)) / (X : ℝ)) ∧
      ∑ w ∈ T, (oddAllSet w X).card ≤ X) ∧
    (UniformPostRecordCesaroTowerFloor → JointPostRecordVanishingNatDensity →
      PostRecordTrapFreeCesaroValleyLogDensity) :=
  ⟨pointwise_cesaro_floor_forces_undivided_log_density,
   joint_roots_wt_cancelled_optStopTerm2_bound,
   uniform_floor_and_vanishing_density_imply_trap_free_cesaro⟩

end CollatzAnalytic.TauberianWinWinCollapseAndJointSideBranchCore

-- APAF Bioinformatics | TauberianWinWinCollapseAndJointSideBranchCore.lean | Approved | 2026-12-15
