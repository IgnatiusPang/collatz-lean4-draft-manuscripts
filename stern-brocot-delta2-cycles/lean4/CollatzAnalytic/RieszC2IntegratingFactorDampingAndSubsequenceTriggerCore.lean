/-
Riesz (C, 2) Integrating-Factor Damping, Single-Subsequence Limsup Trigger,
and DE-0148 Zero-Density Optional-Stopping Duality (#445)
-/

import CollatzAnalytic.RieszC2ZeroDensityOptionalStoppingBase

namespace CollatzAnalytic.RieszC2IntegratingFactorDampingAndSubsequenceTriggerCore

open CollatzAnalytic
open CollatzAnalytic.RieszC2ParallelogramBalanceAndSpinePotentialLimitCore
open CollatzAnalytic.RieszC2ZeroDensityOptionalStoppingBase
open CollatzAnalytic.FullFanCesaroFluxVanishingAndSpinePotentialCauchyCore
open CollatzAnalytic.ModThreePowMartingaleTowerResolventBase
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.SpineSideBranchRayConservationAndParallelogramTelescopingCore
open CollatzAnalytic.UntruncatedTsumSideRayCesaroAndTopShellTailFoldCore

/-- Step-wise integrating factor `∏_{s ∈ [N₁, N₂)} (1 - 1 / (3 u(s) + 1))`
for the `(C, 2)` spine balance equation. -/
noncomputable def spineDampingProd (u : ℕ → ℕ) (N₁ N₂ : ℕ) : ℝ :=
  ∏ s ∈ Finset.Ico N₁ N₂, (1 - 1 / (3 * (u s : ℝ) + 1))

private lemma prod_le_one_of_nonneg_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s)
      have ha1 := h1 a (Finset.mem_insert_self a s)
      have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have hs_le : ∏ i ∈ s, f i ≤ 1 :=
        ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
      nlinarith

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have ha0 := h0 a (Finset.mem_insert_self a s)
      have hale := hle a (Finset.mem_insert_self a s)
      have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      have hs_le := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => hle i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hale hs_le hs_nn (le_trans ha0 hale)

private lemma weighted_step_telescoping (w β : ℕ → ℝ) (N₁ N₂ : ℕ) (hN : N₁ ≤ N₂) :
    w N₂ - (∏ j ∈ Finset.Ico N₁ N₂, β j) * w N₁ =
      ∑ s ∈ Finset.Ico N₁ N₂, (∏ j ∈ Finset.Ico (s + 1) N₂, β j) * (w (s + 1) - β s * w s) := by
  induction N₂, hN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      have hIco_m : Finset.Ico N₁ (m + 1) = insert m (Finset.Ico N₁ m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hm_nmem : m ∉ Finset.Ico N₁ m := by simp
      rw [hIco_m, Finset.sum_insert hm_nmem, Finset.prod_insert hm_nmem]
      have hprod_each : ∀ s ∈ Finset.Ico N₁ m,
          ∏ j ∈ Finset.Ico (s + 1) (m + 1), β j = β m * ∏ j ∈ Finset.Ico (s + 1) m, β j := by
        intro s hs
        have hs' : s + 1 ≤ m := (Finset.mem_Ico.mp hs).2
        have hIco_s : Finset.Ico (s + 1) (m + 1) = insert m (Finset.Ico (s + 1) m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco_s, Finset.prod_insert (by simp)]
      have hsum_step :
          ∑ s ∈ Finset.Ico N₁ m,
            (∏ j ∈ Finset.Ico (s + 1) (m + 1), β j) * (w (s + 1) - β s * w s) =
            β m * ∑ s ∈ Finset.Ico N₁ m,
              (∏ j ∈ Finset.Ico (s + 1) m, β j) * (w (s + 1) - β s * w s) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        rw [hprod_each s hs, mul_assoc]
      have hm_self : ∏ j ∈ Finset.Ico (m + 1) (m + 1), β j = 1 := by simp
      rw [hm_self, one_mul, hsum_step, ← ih]
      ring

private lemma damping_factor_bounds {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (j : ℕ) :
    0 ≤ 1 - 1 / (3 * (u j : ℝ) + 1) ∧ 1 - 1 / (3 * (u j : ℝ) + 1) ≤ 1 := by
  have hj1 : (1 : ℝ) ≤ (u j : ℝ) := by exact_mod_cast (hu.1 j).1
  have hden : (1 : ℝ) < 3 * (u j : ℝ) + 1 := by linarith
  have hdiv_le : 1 / (3 * (u j : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hden.le (by positivity)
  have hdiv_nn : 0 ≤ 1 / (3 * (u j : ℝ) + 1) := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma spineFullRieszC2Pot_sub_spineRieszC2Pot (r H : ℕ) :
    spineFullRieszC2Pot r H - spineRieszC2Pot r H =
      (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) * (towerEigVec 1 r / (r : ℝ)) := by
  unfold spineFullRieszC2Pot spineRieszC2Pot spineFullCesaroPot spineCesaroPot
  have hterm :
      ∑ D ∈ Finset.Icc 1 H,
          (1 / (D : ℝ) * ∑ k ∈ Finset.Icc 1 D, towerEigVec k r / (r : ℝ) -
           1 / (D : ℝ) * ∑ k ∈ Finset.Icc 2 D, towerEigVec k r / (r : ℝ)) =
        (∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) * (towerEigVec 1 r / (r : ℝ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro D hD
    have hD1 : 1 ≤ D := (Finset.mem_Icc.mp hD).1
    have hIcc_D : Finset.Icc 1 D = insert 1 (Finset.Icc 2 D) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc_D, Finset.sum_insert (by simp)]
    ring
  rw [← mul_sub, ← Finset.sum_sub_distrib, hterm, mul_assoc]

private lemma one_step_riesz_c2_balance_rewrite {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    {s H : ℕ} (hs : 1 ≤ s) (hH : 1 ≤ H) :
    spineFullRieszC2Pot (u (s + 1)) H -
        (1 - 1 / (3 * (u s : ℝ) + 1)) * spineFullRieszC2Pot (u s) H =
      (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
        1 / (D : ℝ) * ∑ k ∈ Finset.Icc 1 D, ∑' a : ℕ, sideRayFluxTerm u hu k (s + 1) a) -
      (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
        1 / (D : ℝ) * (towerEigVec (D + 1) (u (s + 1)) / (u (s + 1) : ℝ))) +
      (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
        (towerEigVec 1 (u s) / (u s : ℝ)) +
      (spineFullRieszC2Pot (u (s + 1)) H - spineRieszC2Pot (u (s + 1)) H) -
      (spineFullRieszC2Pot (u s) H - spineRieszC2Pot (u s) H) := by
  have hid := riesz_c2_parallelogram_balance_identity hu hs (Nat.lt_succ_self s) hH
  have hIcc1 : Finset.Icc (s + 1) (s + 1) = {s + 1} := Finset.Icc_self (s + 1)
  have hIco1 : Finset.Ico s (s + 1) = {s} := Nat.Ico_succ_singleton s
  rw [hIcc1, hIco1] at hid
  simp only [Finset.sum_singleton, Nat.add_sub_cancel] at hid
  have hdiv :
      (1 - 1 / (3 * (u s : ℝ) + 1)) * spineFullRieszC2Pot (u s) H =
        spineFullRieszC2Pot (u s) H - spineFullRieszC2Pot (u s) H / (3 * (u s : ℝ) + 1) := by ring
  rw [hdiv]
  linarith

/-- **`0`-Premise 1-Step Integrating-Factor Upper Damping & Lower Persistence:**
1. Unconditional upper damping:
   `spineFullRieszC2Pot (u N₂) H ≤ C_bd * spineDampingProd u N₁ N₂ + ε`,
   with `C_bd := rieszSpineCu + 8 / 5 + 1`.
2. Unconditional lower persistence on every interval `1 ≤ N₁ < N₂`:
   `spineDampingProd u N₁ N₂ * spineFullRieszC2Pot (u N₁) H - ε ≤ spineFullRieszC2Pot (u N₂) H`. -/
theorem riesz_c2_integrating_factor_damping_and_persistence
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    (∀ {ε : ℝ}, 0 < ε → ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ N₁ N₂ : ℕ, N_ε ≤ N₁ → N₁ < N₂ →
      ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
        spineFullRieszC2Pot (u N₂) H ≤ (rieszSpineCu + 8 / 5 + 1) * spineDampingProd u N₁ N₂ + ε) ∧
    (∀ N₁ N₂ : ℕ, 1 ≤ N₁ → N₁ < N₂ → ∀ {ε : ℝ}, 0 < ε →
      ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
        spineDampingProd u N₁ N₂ * spineFullRieszC2Pot (u N₁) H - ε ≤ spineFullRieszC2Pot (u N₂) H) := by
  refine ⟨?_, ?_⟩
  · intro ε hε
    obtain ⟨N_ε, hN1, hside_eps⟩ := unconditional_untruncated_tsum_side_ray_cesaro_vanishing hu
      (by linarith : 0 < ε / 6)
    refine ⟨N_ε, hN1, fun N₁ N₂ hN₁ hlt => ?_⟩
    have hN₁1 : 1 ≤ N₁ := le_trans hN1 hN₁
    obtain ⟨D₀, hD₀2, hD₀⟩ := hside_eps N₁ N₂ hN₁ hlt
    obtain ⟨H_side, hHs2, hH_side⟩ := sideRay_riesz_c2_vanishing_of_cesaro hu N₁ N₂ D₀
      (by linarith : 0 < ε / 3) hD₀2 (fun D hD => by linarith [hD₀ D hD])
    obtain ⟨H_bot1, _, hH_bot1⟩ := bot_edge_riesz_c2_vanishing u N₁ N₂ (by linarith : 0 < ε / 3)
    obtain ⟨H_bot2, _, hH_bot2⟩ :=
      bot_edge_riesz_c2_vanishing u (N₁ + 1) (N₂ + 1) (by linarith : 0 < ε / 3)
    obtain ⟨H_bd, hHbd2, hH_bd⟩ := spineFullRieszC2Pot_uniform_bound hu N₁ hN₁1
    refine ⟨max (max H_side H_bot1) (max H_bot2 H_bd),
      le_trans hHbd2 (le_trans (le_max_right _ _) (le_max_right _ _)), fun H hH => ?_⟩
    have hHs : H_side ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hH
    have hHb1 : H_bot1 ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hH
    have hHb2 : H_bot2 ≤ H := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hH
    have hHbd : H_bd ≤ H := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hH
    have hH1 : 1 ≤ H := le_trans (by decide : 1 ≤ 2) (le_trans hHbd2 hHbd)
    let β : ℕ → ℝ := fun s => 1 - 1 / (3 * (u s : ℝ) + 1)
    let w : ℕ → ℝ := fun s => spineFullRieszC2Pot (u s) H
    have htel := weighted_step_telescoping w β N₁ N₂ hlt.le
    have hstep_ub : ∀ s ∈ Finset.Ico N₁ N₂,
        (∏ j ∈ Finset.Ico (s + 1) N₂, β j) * (w (s + 1) - β s * w s) ≤
          (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
            1 / (D : ℝ) * ∑ k ∈ Finset.Icc 1 D, ∑' a : ℕ, sideRayFluxTerm u hu k (s + 1) a) +
          (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) * (towerEigVec 1 (u s) / (u s : ℝ)) +
          (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
            (towerEigVec 1 (u (s + 1)) / (u (s + 1) : ℝ)) := by
      intro s hs
      have hs1 : 1 ≤ s := le_trans hN₁1 (Finset.mem_Ico.mp hs).1
      have hbal := one_step_riesz_c2_balance_rewrite hu hs1 hH1
      have htop_nn : 0 ≤ 1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
          1 / (D : ℝ) * (towerEigVec (D + 1) (u (s + 1)) / (u (s + 1) : ℝ)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
          mul_nonneg (by positivity) (div_nonneg (towerEigVec_nonneg_all _ _) (by positivity))))
      have hδ_nn : 0 ≤ w s - spineRieszC2Pot (u s) H := by
        dsimp [w]; rw [spineFullRieszC2Pot_sub_spineRieszC2Pot]
        exact mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity)))
          (div_nonneg (towerEigVec_nonneg_all _ _) (by positivity))
      have hdiff_le :
          w (s + 1) - β s * w s ≤
            (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
              1 / (D : ℝ) * ∑ k ∈ Finset.Icc 1 D, ∑' a : ℕ, sideRayFluxTerm u hu k (s + 1) a) +
            (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) * (towerEigVec 1 (u s) / (u s : ℝ)) +
            (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
              (towerEigVec 1 (u (s + 1)) / (u (s + 1) : ℝ)) := by
        dsimp [w, β]
        rw [hbal, spineFullRieszC2Pot_sub_spineRieszC2Pot]
        linarith
      have hP_nn : 0 ≤ ∏ j ∈ Finset.Ico (s + 1) N₂, β j :=
        Finset.prod_nonneg (fun j _ => (damping_factor_bounds hu j).1)
      have hP_le : ∏ j ∈ Finset.Ico (s + 1) N₂, β j ≤ 1 :=
        prod_le_one_of_nonneg_le_one _ β
          (fun j _ => (damping_factor_bounds hu j).1) (fun j _ => (damping_factor_bounds hu j).2)
      have hsr_nn : 0 ≤ 1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
          1 / (D : ℝ) * ∑ k ∈ Finset.Icc 1 D, ∑' a : ℕ, sideRayFluxTerm u hu k (s + 1) a := by
        refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun D _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg (fun k hk => tsum_nonneg (fun a =>
            sideRayFluxTerm_nonneg hu (Finset.mem_Icc.mp hk).1)))))
      have hbot_nn : 0 ≤ (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
          (towerEigVec 1 (u s) / (u s : ℝ)) :=
        mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity)))
          (div_nonneg (towerEigVec_nonneg_all _ _) (by positivity))
      have hbot2_nn : 0 ≤ (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
          (towerEigVec 1 (u (s + 1)) / (u (s + 1) : ℝ)) :=
        mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity)))
          (div_nonneg (towerEigVec_nonneg_all _ _) (by positivity))
      calc (∏ j ∈ Finset.Ico (s + 1) N₂, β j) * (w (s + 1) - β s * w s)
          ≤ (∏ j ∈ Finset.Ico (s + 1) N₂, β j) *
              ((1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
                1 / (D : ℝ) * ∑ k ∈ Finset.Icc 1 D, ∑' a : ℕ, sideRayFluxTerm u hu k (s + 1) a) +
              (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) * (towerEigVec 1 (u s) / (u s : ℝ)) +
              (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
                (towerEigVec 1 (u (s + 1)) / (u (s + 1) : ℝ))) :=
            mul_le_mul_of_nonneg_left hdiff_le hP_nn
        _ ≤ 1 * ((1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
                1 / (D : ℝ) * ∑ k ∈ Finset.Icc 1 D, ∑' a : ℕ, sideRayFluxTerm u hu k (s + 1) a) +
              (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) * (towerEigVec 1 (u s) / (u s : ℝ)) +
              (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
                (towerEigVec 1 (u (s + 1)) / (u (s + 1) : ℝ))) :=
            mul_le_mul_of_nonneg_right hP_le (by linarith)
        _ = _ := one_mul _
    have hsum_all := Finset.sum_le_sum hstep_ub
    rw [← htel] at hsum_all
    have hside_sum :
        ∑ s ∈ Finset.Ico N₁ N₂, 1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
          1 / (D : ℝ) * ∑ k ∈ Finset.Icc 1 D, ∑' a : ℕ, sideRayFluxTerm u hu k (s + 1) a ≤ ε / 3 := by
      have hre :
          ∑ s ∈ Finset.Ico N₁ N₂, 1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
            1 / (D : ℝ) * ∑ k ∈ Finset.Icc 1 D, ∑' a : ℕ, sideRayFluxTerm u hu k (s + 1) a =
          1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ) *
            ∑ t ∈ Finset.Icc (N₁ + 1) N₂, ∑ k ∈ Finset.Icc 1 D, ∑' a : ℕ, sideRayFluxTerm u hu k t a := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; apply Finset.sum_congr rfl; intro D _
        rw [← Finset.mul_sum]; congr 1
        refine Finset.sum_bij (fun s _ => s + 1)
          (fun s hs => by simp only [Finset.mem_Ico, Finset.mem_Icc] at hs ⊢; omega)
          (fun s₁ _ s₂ _ h => by omega)
          (fun t ht => ⟨t - 1, by simp only [Finset.mem_Icc, Finset.mem_Ico] at ht ⊢; omega, by
            simp only [Finset.mem_Icc] at ht; omega⟩)
          (fun _ _ => rfl)
      rw [hre]
      exact hH_side H hHs
    have hbot1_sum :
        ∑ s ∈ Finset.Ico N₁ N₂, (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
          (towerEigVec 1 (u s) / (u s : ℝ)) ≤ ε / 3 := by
      rw [← Finset.mul_sum]; exact hH_bot1 H hHb1
    have hbot2_sum :
        ∑ s ∈ Finset.Ico N₁ N₂, (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
          (towerEigVec 1 (u (s + 1)) / (u (s + 1) : ℝ)) ≤ ε / 3 := by
      rw [← Finset.mul_sum]
      have hre :
          ∑ s ∈ Finset.Ico N₁ N₂, towerEigVec 1 (u (s + 1)) / (u (s + 1) : ℝ) =
            ∑ t ∈ Finset.Ico (N₁ + 1) (N₂ + 1), towerEigVec 1 (u t) / (u t : ℝ) := by
        refine Finset.sum_bij (fun s _ => s + 1)
          (fun s hs => by simp only [Finset.mem_Ico] at hs ⊢; omega)
          (fun s₁ _ s₂ _ h => by omega)
          (fun t ht => ⟨t - 1, by simp only [Finset.mem_Ico] at ht ⊢; omega, by
            simp only [Finset.mem_Ico] at ht; omega⟩)
          (fun _ _ => rfl)
      rw [hre]; exact hH_bot2 H hHb2
    have hprod_nn : 0 ≤ spineDampingProd u N₁ N₂ :=
      Finset.prod_nonneg (fun j _ => (damping_factor_bounds hu j).1)
    have hbd_mul :
        spineDampingProd u N₁ N₂ * w N₁ ≤ (rieszSpineCu + 8 / 5 + 1) * spineDampingProd u N₁ N₂ := by
      rw [mul_comm (rieszSpineCu + 8 / 5 + 1)]
      exact mul_le_mul_of_nonneg_left (hH_bd H hHbd).1 hprod_nn
    simp only [Finset.sum_add_distrib] at hsum_all
    dsimp [w, β, spineDampingProd] at hsum_all hbd_mul ⊢
    linarith
  · intro N₁ N₂ hN₁ hlt ε hε
    have htop_all : ∃ H_top : ℕ, 2 ≤ H_top ∧ ∀ H : ℕ, H_top ≤ H →
        ∑ s ∈ Finset.Ico N₁ N₂,
          (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
            1 / (D : ℝ) * (towerEigVec (D + 1) (u (s + 1)) / (u (s + 1) : ℝ))) ≤ ε / 2 := by
      let m := (Finset.Ico N₁ N₂).card
      have hm1 : 1 ≤ m := Finset.card_pos.mpr ⟨N₁, Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩⟩
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hfin : ∀ s ∈ Finset.Ico N₁ N₂, ∃ H_s : ℕ, 2 ≤ H_s ∧ ∀ H : ℕ, H_s ≤ H →
          1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
            towerEigVec (D + 1) (u (s + 1)) / ((D : ℝ) * (u (s + 1) : ℝ)) ≤ ε / (2 * (m : ℝ)) :=
        fun s _ => abelian_top_edge_riesz_c2_vanishing hu (by omega : 1 ≤ s + 1) (by positivity)
      choose Hs hHs2 hHs using hfin
      obtain ⟨H₀, hH₀⟩ := finset_forall_nat_threshold (Finset.Ico N₁ N₂)
        (fun s H => 1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
          towerEigVec (D + 1) (u (s + 1)) / ((D : ℝ) * (u (s + 1) : ℝ)) ≤ ε / (2 * (m : ℝ)))
        (fun s hs => ⟨Hs s hs, hHs2 s hs, fun H hH => hHs s hs H hH⟩)
      refine ⟨max H₀ 2, le_max_right _ _, fun H hH => ?_⟩
      calc ∑ s ∈ Finset.Ico N₁ N₂,
            (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
              1 / (D : ℝ) * (towerEigVec (D + 1) (u (s + 1)) / (u (s + 1) : ℝ)))
          = ∑ s ∈ Finset.Ico N₁ N₂,
              (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
                towerEigVec (D + 1) (u (s + 1)) / ((D : ℝ) * (u (s + 1) : ℝ))) := by
            apply Finset.sum_congr rfl; intro s _
            congr 1; apply Finset.sum_congr rfl; intro D _; ring
        _ ≤ ∑ _s ∈ Finset.Ico N₁ N₂, (ε / (2 * (m : ℝ))) :=
            Finset.sum_le_sum (fun s hs => hH₀.2 H (le_trans (le_max_left _ _) hH) s hs)
        _ = (m : ℝ) * (ε / (2 * (m : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ε / 2 := by field_simp
    obtain ⟨H_top, hHt2, hH_top⟩ := htop_all
    obtain ⟨H_bot, _, hH_bot⟩ := bot_edge_riesz_c2_vanishing u N₁ N₂ (by linarith : 0 < ε / 2)
    refine ⟨max H_top H_bot, le_trans hHt2 (le_max_left _ _), fun H hH => ?_⟩
    have hH1 : 1 ≤ H := le_trans (by decide : 1 ≤ 2) (le_trans hHt2 (le_trans (le_max_left _ _) hH))
    let β : ℕ → ℝ := fun s => 1 - 1 / (3 * (u s : ℝ) + 1)
    let w : ℕ → ℝ := fun s => spineFullRieszC2Pot (u s) H
    have htel := weighted_step_telescoping w β N₁ N₂ hlt.le
    have hstep_lb : ∀ s ∈ Finset.Ico N₁ N₂,
        -((1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
            1 / (D : ℝ) * (towerEigVec (D + 1) (u (s + 1)) / (u (s + 1) : ℝ))) +
          (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
            (towerEigVec 1 (u s) / (u s : ℝ))) ≤
          (∏ j ∈ Finset.Ico (s + 1) N₂, β j) * (w (s + 1) - β s * w s) := by
      intro s hs
      have hs1 : 1 ≤ s := le_trans hN₁ (Finset.mem_Ico.mp hs).1
      have hbal := one_step_riesz_c2_balance_rewrite hu hs1 hH1
      have hsr_nn : 0 ≤ 1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
          1 / (D : ℝ) * ∑ k ∈ Finset.Icc 1 D, ∑' a : ℕ, sideRayFluxTerm u hu k (s + 1) a :=
        mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg (fun k hk => tsum_nonneg (fun a =>
            sideRayFluxTerm_nonneg hu (Finset.mem_Icc.mp hk).1)))))
      have hbot_nn : 0 ≤ (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
          (towerEigVec 1 (u s) / (u s : ℝ)) :=
        mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity)))
          (div_nonneg (towerEigVec_nonneg_all _ _) (by positivity))
      have hbot2_nn : 0 ≤ (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
          (towerEigVec 1 (u (s + 1)) / (u (s + 1) : ℝ)) :=
        mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity)))
          (div_nonneg (towerEigVec_nonneg_all _ _) (by positivity))
      have htop_nn : 0 ≤ 1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
          1 / (D : ℝ) * (towerEigVec (D + 1) (u (s + 1)) / (u (s + 1) : ℝ)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ =>
          mul_nonneg (by positivity) (div_nonneg (towerEigVec_nonneg_all _ _) (by positivity))))
      have hdiff_ge :
          -((1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
              1 / (D : ℝ) * (towerEigVec (D + 1) (u (s + 1)) / (u (s + 1) : ℝ))) +
            (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
              (towerEigVec 1 (u s) / (u s : ℝ))) ≤ w (s + 1) - β s * w s := by
        dsimp [w, β]
        rw [hbal]
        simp only [spineFullRieszC2Pot_sub_spineRieszC2Pot]
        linarith
      have hP_nn : 0 ≤ ∏ j ∈ Finset.Ico (s + 1) N₂, β j :=
        Finset.prod_nonneg (fun j _ => (damping_factor_bounds hu j).1)
      have hP_le : ∏ j ∈ Finset.Ico (s + 1) N₂, β j ≤ 1 :=
        prod_le_one_of_nonneg_le_one _ β
          (fun j _ => (damping_factor_bounds hu j).1) (fun j _ => (damping_factor_bounds hu j).2)
      let Tval : ℝ :=
        (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
          1 / (D : ℝ) * (towerEigVec (D + 1) (u (s + 1)) / (u (s + 1) : ℝ))) +
        (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
          (towerEigVec 1 (u s) / (u s : ℝ))
      have hTval_nn : 0 ≤ Tval := add_nonneg htop_nn hbot_nn
      calc -Tval ≤ -(∏ j ∈ Finset.Ico (s + 1) N₂, β j) * Tval := by nlinarith
        _ = (∏ j ∈ Finset.Ico (s + 1) N₂, β j) * (-Tval) := by ring
        _ ≤ (∏ j ∈ Finset.Ico (s + 1) N₂, β j) * (w (s + 1) - β s * w s) :=
            mul_le_mul_of_nonneg_left hdiff_ge hP_nn
    have hsum_ge := Finset.sum_le_sum hstep_lb
    rw [← htel] at hsum_ge
    have hneg_add :
        ∑ x ∈ Finset.Ico N₁ N₂,
          -((1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
              1 / (D : ℝ) * (towerEigVec (D + 1) (u (x + 1)) / (u (x + 1) : ℝ))) +
            (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
              (towerEigVec 1 (u x) / (u x : ℝ))) =
          -(∑ x ∈ Finset.Ico N₁ N₂, 1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H,
              1 / (D : ℝ) * (towerEigVec (D + 1) (u (x + 1)) / (u (x + 1) : ℝ)) +
            ∑ x ∈ Finset.Ico N₁ N₂, (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
              (towerEigVec 1 (u x) / (u x : ℝ))) := by
      rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
    rw [hneg_add] at hsum_ge
    have ht_le := hH_top H (le_trans (le_max_left _ _) hH)
    have hb_le : ∑ s ∈ Finset.Ico N₁ N₂,
        (1 / (H : ℝ) * ∑ D ∈ Finset.Icc 1 H, 1 / (D : ℝ)) *
          (towerEigVec 1 (u s) / (u s : ℝ)) ≤ ε / 2 := by
      rw [← Finset.mul_sum]; exact hH_bot H (le_trans (le_max_right _ _) hH)
    dsimp [w, β] at hsum_ge
    unfold spineDampingProd
    linarith

private lemma spineDampingProd_le_exp {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u)
    (N₁ N₂ : ℕ) :
    spineDampingProd u N₁ N₂ ≤
      Real.exp (-((1 / 4 : ℝ) * ∑ s ∈ Finset.Ico N₁ N₂, 1 / (u s : ℝ))) := by
  have hstep : ∀ s ∈ Finset.Ico N₁ N₂,
      1 - 1 / (3 * (u s : ℝ) + 1) ≤ Real.exp (-(1 / 4 : ℝ) * (1 / (u s : ℝ))) := by
    intro s _
    have hs1 : (1 : ℝ) ≤ (u s : ℝ) := by exact_mod_cast (hu.1 s).1
    have h4 : (1 / 4 : ℝ) * (1 / (u s : ℝ)) ≤ 1 / (3 * (u s : ℝ) + 1) := by
      calc (1 / 4 : ℝ) * (1 / (u s : ℝ)) = 1 / (4 * (u s : ℝ)) := by ring
        _ ≤ 1 / (3 * (u s : ℝ) + 1) := one_div_le_one_div_of_le (by linarith) (by linarith)
    calc 1 - 1 / (3 * (u s : ℝ) + 1) ≤ 1 - (1 / 4 : ℝ) * (1 / (u s : ℝ)) := by linarith
      _ = -(1 / 4 : ℝ) * (1 / (u s : ℝ)) + 1 := by ring
      _ ≤ Real.exp (-(1 / 4 : ℝ) * (1 / (u s : ℝ))) := Real.add_one_le_exp _
  calc spineDampingProd u N₁ N₂
      ≤ ∏ s ∈ Finset.Ico N₁ N₂, Real.exp (-(1 / 4 : ℝ) * (1 / (u s : ℝ))) :=
        prod_le_prod_of_nonneg _ _ _ (fun s _ => (damping_factor_bounds hu s).1) hstep
    _ = Real.exp (∑ s ∈ Finset.Ico N₁ N₂, -(1 / 4 : ℝ) * (1 / (u s : ℝ))) := by
        rw [Real.exp_sum]
    _ = Real.exp (-((1 / 4 : ℝ) * ∑ s ∈ Finset.Ico N₁ N₂, 1 / (u s : ℝ))) := by
        congr 1; rw [← Finset.mul_sum]; ring

/-- **Single-Subsequence `limsup` Trigger (`0` Premises):**
1. Divergent harmonic sum `∑ 1 / u(t) = ∞` forces `lim_{t → ∞} limsup_{H → ∞} spineFullRieszC2Pot (u t) H = 0`.
2. Contrapositively, a positive `limsup` on even a single subsequence `t_m → ∞` forces
   `∑ 1 / u(t) ≤ C`. -/
theorem single_subsequence_riesz_c2_limsup_forces_harmonic_convergence
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    ((∀ B : ℝ, ∃ N : ℕ, B ≤ ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ)) →
      ∀ {ε : ℝ}, 0 < ε → ∃ N₂₀ : ℕ, 1 ≤ N₂₀ ∧ ∀ N₂ : ℕ, N₂₀ ≤ N₂ →
        ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H → spineFullRieszC2Pot (u N₂) H ≤ ε) ∧
    (∀ {c₀ : ℝ}, 0 < c₀ →
      (∀ N₀ : ℕ, ∃ t : ℕ, N₀ ≤ t ∧ ∀ H₀ : ℕ, ∃ H : ℕ, H₀ ≤ H ∧ c₀ ≤ spineFullRieszC2Pot (u t) H) →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) ≤ C) := by
  have hdiv_ext :
      (∀ B : ℝ, ∃ N : ℕ, B ≤ ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ)) →
        ∀ {ε : ℝ}, 0 < ε → ∃ N₂₀ : ℕ, 1 ≤ N₂₀ ∧ ∀ N₂ : ℕ, N₂₀ ≤ N₂ →
          ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H → spineFullRieszC2Pot (u N₂) H ≤ ε := by
    intro hdiv ε hε
    obtain ⟨N₁, hN₁1, hupper⟩ := (riesz_c2_integrating_factor_damping_and_persistence hu).1
      (by linarith : 0 < ε / 2)
    let Cbd : ℝ := rieszSpineCu + 8 / 5 + 1
    have hCbd : 0 < Cbd := by dsimp [Cbd]; linarith [rieszSpineCu_pos]
    let head : ℝ := ∑ t ∈ Finset.Icc 1 (N₁ - 1), 1 / (u t : ℝ)
    let B₀ : ℝ := head + 4 * max 0 (-Real.log (ε / (4 * Cbd)))
    obtain ⟨M₀, hM₀⟩ := hdiv B₀
    refine ⟨max M₀ (N₁ + 1), by omega, fun N₂ hN₂ => ?_⟩
    have hN₂_lt : N₁ < N₂ := by omega
    have hM₀_le : M₀ ≤ N₂ := le_trans (le_max_left _ _) hN₂
    have hsum_M₀ : ∑ t ∈ Finset.Icc 1 M₀, 1 / (u t : ℝ) ≤ ∑ t ∈ Finset.Icc 1 N₂, 1 / (u t : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => by
        simp only [Finset.mem_Icc] at ht ⊢; omega) (fun _ _ _ => by positivity)
    have hIcc_split : Finset.Icc 1 N₂ =
        Finset.Icc 1 (N₁ - 1) ∪ Finset.Ico N₁ N₂ ∪ {N₂} := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega
    have hdisj1 : Disjoint (Finset.Icc 1 (N₁ - 1)) (Finset.Ico N₁ N₂) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hx1 hx2; omega
    have hdisj2 : Disjoint (Finset.Icc 1 (N₁ - 1) ∪ Finset.Ico N₁ N₂) {N₂} := by
      rw [Finset.disjoint_right]; intro x hx
      simp only [Finset.mem_singleton] at hx; subst hx
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]; omega
    have hsum_tail :
        4 * max 0 (-Real.log (ε / (4 * Cbd))) - 1 ≤ ∑ s ∈ Finset.Ico N₁ N₂, 1 / (u s : ℝ) := by
      have htot : B₀ ≤ ∑ t ∈ Finset.Icc 1 N₂, 1 / (u t : ℝ) := le_trans hM₀ hsum_M₀
      rw [hIcc_split, Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton] at htot
      have huN₂1 : 1 / (u N₂ : ℝ) ≤ 1 := by
        have : (1 : ℝ) ≤ (u N₂ : ℝ) := by exact_mod_cast (hu.1 N₂).1
        exact div_le_one_of_le₀ this (by linarith)
      dsimp [B₀, head] at htot
      linarith
    have hexp_le : Real.exp (-((1 / 4 : ℝ) * ∑ s ∈ Finset.Ico N₁ N₂, 1 / (u s : ℝ))) ≤
        Real.exp (1 / 4 : ℝ) * (ε / (4 * Cbd)) := by
      have hneg_exp : Real.exp (-max 0 (-Real.log (ε / (4 * Cbd)))) ≤ ε / (4 * Cbd) := by
        calc Real.exp (-max 0 (-Real.log (ε / (4 * Cbd))))
            ≤ Real.exp (-(-Real.log (ε / (4 * Cbd)))) :=
              Real.exp_le_exp.mpr (neg_le_neg (le_max_right _ _))
          _ = ε / (4 * Cbd) := by rw [neg_neg, Real.exp_log (by positivity)]
      have harg : -((1 / 4 : ℝ) * ∑ s ∈ Finset.Ico N₁ N₂, 1 / (u s : ℝ)) ≤
          1 / 4 + (-max 0 (-Real.log (ε / (4 * Cbd)))) := by linarith
      calc Real.exp (-((1 / 4 : ℝ) * ∑ s ∈ Finset.Ico N₁ N₂, 1 / (u s : ℝ)))
          ≤ Real.exp (1 / 4 + (-max 0 (-Real.log (ε / (4 * Cbd))))) := Real.exp_le_exp.mpr harg
        _ = Real.exp (1 / 4 : ℝ) * Real.exp (-max 0 (-Real.log (ε / (4 * Cbd)))) := Real.exp_add _ _
        _ ≤ Real.exp (1 / 4 : ℝ) * (ε / (4 * Cbd)) :=
            mul_le_mul_of_nonneg_left hneg_exp (Real.exp_nonneg _)
    have hexp_quarter : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ (2 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]
        have hexp1 : Real.exp 1 ≤ 16 := by linarith [Real.exp_one_lt_d9]
        norm_num
        exact hexp1
      exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by norm_num) h4
    have hprod_le : Cbd * spineDampingProd u N₁ N₂ ≤ ε / 2 := by
      calc Cbd * spineDampingProd u N₁ N₂
          ≤ Cbd * Real.exp (-((1 / 4 : ℝ) * ∑ s ∈ Finset.Ico N₁ N₂, 1 / (u s : ℝ))) :=
            mul_le_mul_of_nonneg_left (spineDampingProd_le_exp hu N₁ N₂) hCbd.le
        _ ≤ Cbd * (Real.exp (1 / 4 : ℝ) * (ε / (4 * Cbd))) :=
            mul_le_mul_of_nonneg_left hexp_le hCbd.le
        _ ≤ Cbd * (2 * (ε / (4 * Cbd))) := by
            apply mul_le_mul_of_nonneg_left _ hCbd.le
            exact mul_le_mul_of_nonneg_right hexp_quarter (by positivity)
        _ = ε / 2 := by field_simp; ring
    obtain ⟨H₀, hH₀2, hH₀⟩ := hupper N₁ N₂ le_rfl hN₂_lt
    refine ⟨H₀, hH₀2, fun H hH => ?_⟩
    have hle := hH₀ H hH
    dsimp [Cbd] at hprod_le
    linarith
  refine ⟨hdiv_ext, ?_⟩
  intro c₀ hc₀ hsub
  by_contra hnot
  have hdiv : ∀ B : ℝ, ∃ N : ℕ, B ≤ ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) := by
    intro B
    by_contra hnb
    push Not at hnb
    exact hnot ⟨max B 1, by positivity, fun N => le_trans (hnb N).le (le_max_left _ _)⟩
  obtain ⟨N₂₀, _, hN₂₀⟩ := hdiv_ext hdiv (by linarith : 0 < c₀ / 2)
  obtain ⟨t, ht, hH⟩ := hsub N₂₀
  obtain ⟨H₀, _, hH₀⟩ := hN₂₀ t ht
  obtain ⟨H, hHge, hc₀_le⟩ := hH H₀
  linarith [hH₀ H hHge]

/-- **Principal Declaration `#445`:**
Unified `(C, 2)` integrating-factor damping & persistence, divergent-harmonic extinction,
single-subsequence `limsup` trigger, and `DE-0148` zero-density optional-stopping duality
(`0` premises). -/
theorem riesz_c2_integrating_factor_damping_subsequence_trigger_and_de0148
    {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) :
    (∀ s : ℕ, 1 ≤ s → HasNaturalDensityZero (ReachesSeed (u s)) →
      ∀ {ε : ℝ}, 0 < ε → ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
        spineFullRieszC2Pot (u s) H ≤ ε) ∧
    (∀ {ε : ℝ}, 0 < ε → ∃ N_ε : ℕ, 1 ≤ N_ε ∧ ∀ N₁ N₂ : ℕ, N_ε ≤ N₁ → N₁ < N₂ →
      ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
        spineFullRieszC2Pot (u N₂) H ≤ (rieszSpineCu + 8 / 5 + 1) * spineDampingProd u N₁ N₂ + ε) ∧
    (∀ N₁ N₂ : ℕ, 1 ≤ N₁ → N₁ < N₂ → ∀ {ε : ℝ}, 0 < ε →
      ∃ H₀ : ℕ, 2 ≤ H₀ ∧ ∀ H : ℕ, H₀ ≤ H →
        spineDampingProd u N₁ N₂ * spineFullRieszC2Pot (u N₁) H - ε ≤ spineFullRieszC2Pot (u N₂) H) ∧
    (∀ {c₀ : ℝ}, 0 < c₀ →
      (∀ N₀ : ℕ, ∃ t : ℕ, N₀ ≤ t ∧ ∀ H₀ : ℕ, ∃ H : ℕ, H₀ ≤ H ∧ c₀ ≤ spineFullRieszC2Pot (u t) H) →
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, 1 / (u t : ℝ) ≤ C) :=
  ⟨fun s hs hzero _ hε => single_spine_node_riesz_c2_vanishes_of_zero_densities hu s hs hzero hε,
   (riesz_c2_integrating_factor_damping_and_persistence hu).1,
   (riesz_c2_integrating_factor_damping_and_persistence hu).2,
   (single_subsequence_riesz_c2_limsup_forces_harmonic_convergence hu).2⟩

end CollatzAnalytic.RieszC2IntegratingFactorDampingAndSubsequenceTriggerCore

-- APAF Bioinformatics | RieszC2IntegratingFactorDampingAndSubsequenceTriggerCore.lean | Approved | 2026-12-16
