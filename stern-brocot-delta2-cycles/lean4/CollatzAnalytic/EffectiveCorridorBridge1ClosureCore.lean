/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore

/-!
# `DE-0103`-Safe Effective Sub-Logarithmic & Fractional Bounded-Corridor Bridge 1 Closures

Builds on `UniversalNonStubbornAndLyapunovBlockCore.corridorQ_lyapunov_block_contraction` to
close Bridge 1 without ineffective Roth-Ridout (`DE-0103`):

1. **`effective_sublog_corridor_closes_poly_bridge1`:**
   `EffectiveSubLogCorridorPinch` (`corridorQ ≤ 20 * 8^(K_eff L)` across `r ≤ L / 6` for
   `0 < circDist L ξ < L^8`) unconditionally yields `cellTV (a_poly L) L = O(L⁻¹)`,
   `w1Dist = O(L⁻¹)`, and Post-Meander `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` shell sparsity.
2. **`fractional_bounded_corridor_closes_threshold_a`:**
   `FractionalBoundedCorridorBudget ρ K₀ (R_corridor ρ K₀)` closes exponential `cellTV`,
   exponential `w1Dist`, and **Sub-Main Threshold A** `O(2^((H₂(log₃ 2) - δ₀) K))`
   unconditionally in `ρ ∈ (0, 1]` and `K₀`.
-/

namespace CollatzAnalytic.EffectiveCorridorBridge1ClosureCore

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore

/-- Effective sub-logarithmic corridor depth `K_eff L = L / (109351080 * (Nat.log 2 L + 1))`. -/
def K_eff (L : ℕ) : ℕ := L / (109351080 * (Nat.log 2 L + 1))

/-- **Effective Sub-Logarithmic Corridor Pinch (`DE-0103`-Safe Polynomial Band):**
every low-pass mode `0 < circDist L ξ < L ^ 8` stays inside `corridorQ ≤ 20 * 8^(K_eff L)` across
the first-half horizon `r ≤ L / 6`. -/
def EffectiveSubLogCorridorPinch : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ 8 →
      ∀ r : ℕ, r ≤ L / 6 → IsCorridorBoundedSlice L ξ (K_eff L) r

private lemma one_sub_inv_pow_le_half (n : ℕ) (hn : 1 ≤ n) :
    (1 - 1 / (n : ℝ)) ^ n ≤ 1 / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : 1 - 1 / (n : ℝ) ≤ Real.exp (-(1 / (n : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (n : ℝ)))
    linarith only [this]
  have hnn : 0 ≤ 1 - 1 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one hn_pos]
    exact_mod_cast hn
  have hpow := pow_le_pow_left₀ hnn h1 n
  rw [← Real.exp_nat_mul, show (n : ℝ) * -(1 / (n : ℝ)) = -1 by field_simp [hn_pos.ne'],
    Real.exp_neg] at hpow
  have hexp : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith only [Real.exp_one_gt_d9])
  exact hpow.trans (hexp.trans (by norm_num : (2 : ℝ)⁻¹ ≤ 1 / 2))

lemma lyap_contraction_303753_le_half :
    ((1 - 1 / 303753 : ℝ) ^ 303753) ≤ 1 / 2 := by
  simpa using one_sub_inv_pow_le_half 303753 (by decide)

private lemma pow_two_ge_linear_40 : ∀ k : ℕ, 40 ≤ k → 180 * 109351080 * (k + 1) ≤ 2 ^ k
  | 0, h => by omega
  | k + 1, h => by
      rcases eq_or_lt_of_le h with h40 | hgt
      · have hk : k = 39 := by omega
        subst hk; norm_num
      · have ih := pow_two_ge_linear_40 k (by omega)
        have hstep : (k + 2) ≤ 2 * (k + 1) := by omega
        calc 180 * 109351080 * (k + 1 + 1) ≤ 2 * (180 * 109351080 * (k + 1)) := by nlinarith
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

private lemma tiltedSliceMass_corridor_iter {L K₀ : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2))
    (hbdd : ∀ r : ℕ, r ≤ L / 6 → IsCorridorBoundedSlice L ξ K₀ r) :
    ∀ J : ℕ, (2 * K₀ + 5) * J ≤ L / 6 →
      tiltedSliceMass L ξ ((2 * K₀ + 5) * J) ≤ (1 - 1 / 303753 : ℝ) ^ J := by
  intro J
  induction J with
  | zero => intro _; rw [Nat.mul_zero, tiltedSliceMass_zero, pow_zero]
  | succ J ih =>
      intro hJ
      let B := 2 * K₀ + 5
      have hB_succ : B * (J + 1) = B * J + B := Nat.mul_succ B J
      have hJ' : B * J + B ≤ L / 6 := by rw [← hB_succ]; exact hJ
      have ih' := ih (by omega : B * J ≤ L / 6)
      let r₀ := B * J
      have hM_le : L / 2 ≤ L - 3 * (r₀ + 2 * K₀ + 3) := by dsimp [r₀, B] at *; omega
      have hdist_r : circDist L ξ < 2 ^ (L - 3 * (r₀ + 2 * K₀ + 3)) :=
        lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) hM_le)
      have hstep := corridorQ_lyapunov_block_contraction ξ
        (by dsimp [r₀, B] at *; omega : 3 * (r₀ + 2 * K₀ + 5) ≤ L)
        hξ hdist_r (fun i hi => hbdd (r₀ + i) (by dsimp [r₀, B] at *; omega))
      rw [show B * (J + 1) = r₀ + 2 * K₀ + 5 by dsimp [r₀, B]; ring, pow_succ']
      exact hstep.trans (mul_le_mul_of_nonneg_left ih' (by norm_num))

lemma poly_band_closes_of_swap3Avg_inv_nine {C_avg : ℝ} (hCavg : 0 < C_avg) (L₁ : ℕ)
    (havg : ∀ L : ℕ, L₁ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ 8 →
      swap3Avg L ξ ≤ C_avg / (L : ℝ) ^ 9) :
    ∃ C_poly : ℝ, 0 < C_poly ∧
      (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
      (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
      (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
            (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  let L_cut := max L₁ 64
  let term : ℕ → ℝ := fun L =>
    2 / (3 ^ a_poly L : ℝ) + cellTV (a_poly L) L (ballotProbH 1 1 L) + (3 ^ a_poly L : ℝ) / (2 ^ L : ℝ)
  let C_pref : ℝ := ∑ L ∈ Finset.Ico 2 L_cut, (L : ℝ) * term L
  have hCpref_nn : 0 ≤ C_pref := Finset.sum_nonneg fun L _ =>
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity))
  let C_tail : ℝ := 20 + 2 * C_avg
  let C_poly : ℝ := max C_tail C_pref + 1
  have hCpoly_pos : 0 < C_poly := by positivity
  have htail_bound : ∀ L : ℕ, L_cut ≤ L → term L ≤ C_tail / (L : ℝ) := by
    intro L hL
    have hL64 : 64 ≤ L := le_trans (le_max_right _ _) hL
    have hL1' : L₁ ≤ L := le_trans (le_max_left _ _) hL
    have hL8 : L ^ 8 ≤ 2 ^ L := pow_eight_le_two_pow_of_ge64 L hL64
    have hL4_pos : 0 < L ^ 4 := pow_pos (by omega) 4
    let H := 2 ^ L / L ^ 4
    let R := L ^ 8
    have hH1 : 1 ≤ H := Nat.le_div_iff_mul_le hL4_pos |>.mpr (by
      calc 1 * L ^ 4 = L ^ 4 := one_mul _
        _ ≤ L ^ 4 * L ^ 4 := Nat.le_mul_of_pos_right _ hL4_pos
        _ = L ^ 8 := by ring
        _ ≤ 2 ^ L := hL8)
    have hH_le_box : H * L ^ 4 ≤ 2 ^ L := Nat.div_mul_le_self _ _
    have h2L_le_2H : (2 : ℝ) ^ L ≤ 2 * (H : ℝ) * (L : ℝ) ^ 4 := by
      have hdiv : 2 ^ L < (H + 1) * L ^ 4 := by
        have hm := Nat.div_add_mod (2 ^ L) (L ^ 4); have hmod := Nat.mod_lt (2 ^ L) hL4_pos
        rw [mul_comm (L ^ 4) (2 ^ L / L ^ 4)] at hm
        change H * L ^ 4 + 2 ^ L % L ^ 4 = 2 ^ L at hm
        linarith only [hm, hmod]
      have hdiv' : 2 ^ L ≤ 2 * H * L ^ 4 := by
        calc 2 ^ L ≤ (H + 1) * L ^ 4 := hdiv.le
          _ ≤ (2 * H) * L ^ 4 := Nat.mul_le_mul_right _ (by omega : H + 1 ≤ 2 * H)
          _ = 2 * H * L ^ 4 := by ring
      exact_mod_cast hdiv'
    obtain ⟨ha1, hL_lt_3a, h3a_le⟩ := a_poly_bounds hL64
    have hH_le_div64 : H ≤ 2 ^ L / 64 := Nat.div_le_div_left
      (le_trans (by norm_num : 64 ≤ 64 ^ 4) (Nat.pow_le_pow_left hL64 4)) (by decide)
    have hdiv_3a : (2 ^ L + 3 ^ a_poly L - 1) / 3 ^ a_poly L ≤ 2 ^ L / 64 + 1 := by
      have h3a_64 : 64 < 3 ^ a_poly L := by omega
      exact le_trans (div_add_sub_one_div_le (2 ^ L) (3 ^ a_poly L) (by omega))
        (Nat.add_le_add_right (Nat.div_le_div_left h3a_64.le (by omega)) 1)
    have hHL : H + (2 ^ L + 3 ^ a_poly L - 1) / 3 ^ a_poly L + 1 ≤ 2 ^ L := by
      have h64_8 : 64 ^ 8 ≤ 2 ^ L := le_trans (Nat.pow_le_pow_left hL64 8) hL8
      have h2_8 : 2 ^ L ≥ 256 := by linarith only [h64_8, show (256 : ℕ) ≤ 64 ^ 8 by norm_num]
      omega
    have hR2 : 2 ≤ R := by
      dsimp [R]; exact le_trans (by norm_num : 2 ≤ 64 ^ 8) (Nat.pow_le_pow_left hL64 8)
    have hcell := ballot_cellTV_le_swap3Avg ha1 hH1 hR2 hL8 hHL
      (sum_ballotLiftIndH_one_pos L) (C_avg / (L : ℝ) ^ 9) (by positivity) (fun ξ hne hdist => havg L hL1' ξ hne hdist)
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hLr_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have h3a_R : (3 ^ a_poly L : ℝ) ≤ 3 * (L : ℝ) ^ 2 := by exact_mod_cast h3a_le
    have ht1 : 2 / (3 ^ a_poly L : ℝ) ≤ 2 / (L : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) hLr_pos (by exact_mod_cast hL_lt_3a.le)
    have ht2 : (3 ^ a_poly L : ℝ) / (2 ^ L : ℝ) ≤ 3 / (L : ℝ) := by
      calc (3 ^ a_poly L : ℝ) / (2 ^ L : ℝ) ≤ (3 * (L : ℝ) ^ 2) / (L : ℝ) ^ 8 :=
            div_le_div₀ (by positivity) h3a_R (by positivity) (by exact_mod_cast hL8)
        _ ≤ 3 / (L : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hLr_pos]
            calc (3 * (L : ℝ) ^ 2) * (L : ℝ) = 3 * (L : ℝ) ^ 3 := by ring
              _ ≤ 3 * (L : ℝ) ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLr_ge1 (by omega)) (by norm_num)
    have ht3a : ((3 ^ a_poly L : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) ≤ 3 / (L : ℝ) := by
      have hH_L4 : (H : ℝ) * (L : ℝ) ^ 4 ≤ (2 : ℝ) ^ L := by exact_mod_cast hH_le_box
      have hH_div : (H : ℝ) / (2 ^ L : ℝ) ≤ 1 / (L : ℝ) ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      calc ((3 ^ a_poly L : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) = (3 ^ a_poly L : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) := by ring
        _ ≤ (3 * (L : ℝ) ^ 2) * (1 / (L : ℝ) ^ 4) := mul_le_mul h3a_R hH_div (by positivity) (by positivity)
        _ ≤ 3 / (L : ℝ) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) hLr_pos]
            calc (3 * (L : ℝ) ^ 2) * (L : ℝ) = 3 * (L : ℝ) ^ 3 := by ring
              _ ≤ 3 * (L : ℝ) ^ 4 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLr_ge1 (by omega)) (by norm_num)
    have ht3b : ((3 ^ a_poly L : ℝ) / 2) * (1 / (2 ^ L : ℝ)) ≤ 2 / (L : ℝ) := by
      calc ((3 ^ a_poly L : ℝ) / 2) * (1 / (2 ^ L : ℝ)) = (1 / 2 : ℝ) * ((3 ^ a_poly L : ℝ) / (2 ^ L : ℝ)) := by ring
        _ ≤ (1 / 2 : ℝ) * (3 / (L : ℝ)) := mul_le_mul_of_nonneg_left ht2 (by norm_num)
        _ ≤ 2 / (L : ℝ) := by rw [show (1 / 2 : ℝ) * (3 / (L : ℝ)) = (3 / 2 : ℝ) / (L : ℝ) by ring]; exact div_le_div_of_nonneg_right (by norm_num) hLr_pos.le
    have ht3c : ((3 ^ a_poly L : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) ≤ 3 / (L : ℝ) := by
      have hdiv_le : (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)) ≤ 2 * (L : ℝ) ^ 4 / (L : ℝ) ^ 8 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hR_eq : (R : ℝ) = (L : ℝ) ^ 8 := by dsimp [R]; push_cast; rfl
        rw [hR_eq]
        calc (2 : ℝ) ^ L * (L : ℝ) ^ 8
            ≤ (2 * (H : ℝ) * (L : ℝ) ^ 4) * (L : ℝ) ^ 8 :=
              mul_le_mul_of_nonneg_right h2L_le_2H (by positivity)
          _ = (2 * (L : ℝ) ^ 4) * ((H : ℝ) * (L : ℝ) ^ 8) := by ring
      calc ((3 ^ a_poly L : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)))
          ≤ (3 * (L : ℝ) ^ 2 / 2) * (2 * (L : ℝ) ^ 4 / (L : ℝ) ^ 8) :=
            mul_le_mul (by linarith) hdiv_le (by positivity) (by positivity)
        _ = 3 * (L : ℝ) ^ 6 / (L : ℝ) ^ 8 := by ring
        _ ≤ 3 / (L : ℝ) := by
            rw [div_le_div_iff₀ (by positivity) hLr_pos]
            calc (3 * (L : ℝ) ^ 6) * (L : ℝ) = 3 * (L : ℝ) ^ 7 := by ring
              _ ≤ 3 * (L : ℝ) ^ 8 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLr_ge1 (by omega)) (by norm_num)
    have ht4_fac : 1 + (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) ≤ 2 := by
      have hH2 : (H : ℝ) + 1 ≤ 2 * (H : ℝ) := by exact_mod_cast (by omega : H + 1 ≤ 2 * H)
      have hH_L4 : (H : ℝ) * (L : ℝ) ^ 4 ≤ (2 : ℝ) ^ L := by exact_mod_cast hH_le_box
      have h6 : (6 : ℝ) ≤ (L : ℝ) ^ 2 := by
        have h64n : 64 ≤ L := hL64
        have hnat : 6 ≤ L ^ 2 := by nlinarith only [h64n]
        exact_mod_cast hnat
      have hnum_le : (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) ≤ (2 ^ L : ℝ) :=
        calc (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) ≤ (3 * (L : ℝ) ^ 2) * (2 * (H : ℝ)) :=
              mul_le_mul h3a_R hH2 (by positivity) (by positivity)
          _ = (6 * (L : ℝ) ^ 2) * (H : ℝ) := by ring
          _ ≤ ((L : ℝ) ^ 2 * (L : ℝ) ^ 2) * (H : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6 (by positivity)) (by positivity)
          _ = (H : ℝ) * (L : ℝ) ^ 4 := by ring
          _ ≤ (2 : ℝ) ^ L := hH_L4
      linarith [(div_le_one (by positivity : (0 : ℝ) < (2 ^ L : ℝ))).mpr hnum_le]
    have ht4 : (1 + (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * (C_avg / (L : ℝ) ^ 9) ≤
        2 * C_avg / (L : ℝ) := by
      have hRe : (R : ℝ) * (C_avg / (L : ℝ) ^ 9) = C_avg / (L : ℝ) := by
        dsimp [R]; push_cast; field_simp [hLr_pos.ne']
      rw [mul_assoc, hRe]
      calc (1 + (3 ^ a_poly L : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (C_avg / (L : ℝ))
          ≤ 2 * (C_avg / (L : ℝ)) := mul_le_mul_of_nonneg_right ht4_fac (by positivity)
        _ = 2 * C_avg / (L : ℝ) := by ring
    dsimp [term, C_tail]
    have hsplit : ((3 ^ a_poly L : ℝ) / 2) *
          (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) =
        ((3 ^ a_poly L : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) +
          ((3 ^ a_poly L : ℝ) / 2) * (1 / (2 ^ L : ℝ)) +
          ((3 ^ a_poly L : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) := by ring
    rw [hsplit] at hcell
    have hsum13 : 2 / (L : ℝ) + 3 / (L : ℝ) + 3 / (L : ℝ) + 2 / (L : ℝ) + 3 / (L : ℝ) ≤ 20 / (L : ℝ) := by
      rw [← add_div, ← add_div, ← add_div, ← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hLr_pos.le
    have h20 : (20 + 2 * C_avg) / (L : ℝ) = 20 / (L : ℝ) + 2 * C_avg / (L : ℝ) := by ring
    linarith only [ht1, ht2, ht3a, ht3b, ht3c, ht4, hcell, hsum13, h20]
  have hterm_all : ∀ L : ℕ, 2 ≤ L → term L ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ)) := by
    intro L hL
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    rw [Real.rpow_neg hLr.le, Real.rpow_one, ← div_eq_mul_inv]
    by_cases hcut : L_cut ≤ L
    · exact (htail_bound L hcut).trans (div_le_div_of_nonneg_right (by dsimp [C_poly]; linarith [le_max_left C_tail C_pref]) hLr.le)
    · have hsingle : (L : ℝ) * term L ≤ C_pref := Finset.single_le_sum (f := fun j : ℕ => (j : ℝ) * term j)
        (fun j _ => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity)))
        (Finset.mem_Ico.mpr ⟨hL, Nat.lt_of_not_ge hcut⟩)
      have hdiv : term L ≤ C_pref / (L : ℝ) := (le_div_iff₀ hLr).mpr (by rw [mul_comm]; exact hsingle)
      exact hdiv.trans (div_le_div_of_nonneg_right (by dsimp [C_poly]; linarith [le_max_right C_tail C_pref]) hLr.le)
  have hcell_all : ∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ)) := fun L hL => by
    have h1 := hterm_all L hL; have hnn1 : 0 ≤ 2 / (3 ^ a_poly L : ℝ) := by positivity
    have hnn2 : 0 ≤ (3 ^ a_poly L : ℝ) / (2 ^ L : ℝ) := by positivity
    dsimp [term] at h1; linarith
  have hw1_all : ∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ)) := fun L hL => by
    have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
    have h1 := w1Dist_le_cell_mesh_add_w1CellDist (a_poly L) L hwL
    have h2 := w1CellDist_le_cellTV (a := a_poly L) hwL
    have h3 := hterm_all L hL; dsimp [term] at h3; linarith
  refine ⟨C_poly, hCpoly_pos, hcell_all, hw1_all, ?_⟩
  simpa using (m_step_prepending_cell_transport_and_log_depth_reduction).2.2.1 C_poly 1 a_poly hCpoly_pos (by norm_num) hterm_all

lemma poly8_le_half_pow_lyap {L : ℕ} (hL : 160 ≤ L) : L ^ 8 ≤ 2 ^ (L / 2) := by
  let m := L / 2
  have hm : 80 ≤ m := (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)
  have hL_le : L ≤ 4 * (m - 16) := by dsimp [m]; omega
  have hpow := pow_eight_le_two_pow_of_ge64 (m - 16) (by omega)
  calc L ^ 8 ≤ (4 * (m - 16)) ^ 8 := Nat.pow_le_pow_left hL_le 8
    _ = 2 ^ 16 * (m - 16) ^ 8 := by rw [mul_pow, show 4 ^ 8 = 2 ^ 16 by decide]
    _ ≤ 2 ^ 16 * 2 ^ (m - 16) := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ m := by rw [← pow_add, show 16 + (m - 16) = m by omega]

private lemma k_eff_step_bound {L D : ℕ} (hD_eq : Nat.log 2 L + 1 = D)
    (hlin : 180 * 109351080 * D ≤ L) :
    2 * (L / (109351080 * D)) + 5 ≤ L / (20047698 * D) := by
  have hD_pos : 1 ≤ D := by rw [← hD_eq]; exact Nat.le_add_left 1 _
  have hd1 : 0 < 54675540 * D := Nat.mul_pos (by decide) hD_pos
  have hd2 : 0 < 20047698 * D := Nat.mul_pos (by decide) hD_pos
  have hc1 : 2 * 54675540 = 109351080 := by norm_num
  have hc2 : 2 * 20047698 ≤ 54675540 := by norm_num
  have hc3 : 10 * 20047698 ≤ 180 * 109351080 := by norm_num
  have h2k : 2 * (L / (109351080 * D)) ≤ L / (54675540 * D) := by
    refine (Nat.le_div_iff_mul_le hd1).mpr ?_
    calc 2 * (L / (109351080 * D)) * (54675540 * D)
        = (L / (109351080 * D)) * (2 * (54675540 * D)) := by
            rw [mul_assoc 2, mul_left_comm 2 (L / (109351080 * D)) (54675540 * D)]
      _ = (L / (109351080 * D)) * ((2 * 54675540) * D) := by rw [mul_assoc 2 54675540 D]
      _ = (L / (109351080 * D)) * (109351080 * D) := by rw [hc1]
      _ ≤ L := Nat.div_mul_le_self _ _
  have h5_le : (L / (54675540 * D) + 5) * (20047698 * D) ≤ L := by
    have hdiv_le : (L / (54675540 * D)) * (54675540 * D) ≤ L := Nat.div_mul_le_self _ _
    have h2 : 2 * ((L / (54675540 * D)) * (20047698 * D)) ≤ (L / (54675540 * D)) * (54675540 * D) := by
      calc 2 * ((L / (54675540 * D)) * (20047698 * D))
          = (L / (54675540 * D)) * (2 * (20047698 * D)) := by
              rw [mul_left_comm 2 (L / (54675540 * D)) (20047698 * D)]
        _ = (L / (54675540 * D)) * ((2 * 20047698) * D) := by rw [mul_assoc 2 20047698 D]
        _ ≤ (L / (54675540 * D)) * (54675540 * D) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right D hc2)
    have h5 : 2 * (5 * (20047698 * D)) ≤ 180 * 109351080 * D := by
      calc 2 * (5 * (20047698 * D)) = (10 * 20047698) * D := by
              rw [← mul_assoc 2 5, show 2 * 5 = 10 by decide, mul_assoc]
        _ ≤ (180 * 109351080) * D := Nat.mul_le_mul_right D hc3
    have h2sum : 2 * ((L / (54675540 * D) + 5) * (20047698 * D)) ≤ 2 * L := by
      rw [Nat.add_mul, Nat.mul_add]
      have hL2 : 2 * L = L + L := two_mul L
      rw [hL2]
      exact Nat.add_le_add (h2.trans hdiv_le) (h5.trans hlin)
    exact Nat.le_of_mul_le_mul_left h2sum (by decide : 0 < 2)
  have hplus : L / (54675540 * D) + 5 ≤ L / (20047698 * D) := (Nat.le_div_iff_mul_le hd2).mpr h5_le
  exact (Nat.add_le_add_right h2k 5).trans hplus

/-- **`DE-0103`-Safe Effective Sub-Logarithmic Corridor Bridge 1 Closure:**
`EffectiveSubLogCorridorPinch` unconditionally closes `cellTV -> 0`, `w1Dist -> 0`, and
Post-Meander `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` shell sparsity without Roth-Ridout. -/
theorem effective_sublog_corridor_closes_poly_bridge1 (hpinch : EffectiveSubLogCorridorPinch) :
    ∃ C_poly : ℝ, 0 < C_poly ∧
      (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
      (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
      (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
            (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  obtain ⟨L₀, hL0⟩ := hpinch
  obtain ⟨c₀, hc₀_pos, hspitzer⟩ := spitzer_ballot_k_inv_three_halves_lower_bound
  let L₁ := max L₀ (2 ^ 40)
  have havg : ∀ L : ℕ, L₁ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ 8 →
      swap3Avg L ξ ≤ (1 / c₀) / (L : ℝ) ^ 9 := by
    intro L hL ξ hξ hdist
    have hL0' : L₀ ≤ L := le_trans (le_max_left _ _) hL
    have hL40 : 2 ^ 40 ≤ L := le_trans (le_max_right _ _) hL
    have hL160 : 160 ≤ L := le_trans (by norm_num : 160 ≤ 2 ^ 40) hL40
    have hL_pos : 1 ≤ L := by omega
    have hdist_half : circDist L ξ < 2 ^ (L / 2) := lt_of_lt_of_le hdist (poly8_le_half_pow_lyap hL160)
    have hlog40 : 40 ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hL40
    have hlin_L : 180 * 109351080 * (Nat.log 2 L + 1) ≤ L :=
      le_trans (pow_two_ge_linear_40 (Nat.log 2 L) hlog40) (Nat.pow_log_le_self 2 (by omega))
    let K := K_eff L
    let B := 2 * K + 5
    have hB_le : B ≤ L / (20047698 * (Nat.log 2 L + 1)) := k_eff_step_bound rfl hlin_L
    let J := (L / 6) / B
    have hJ_ge : 11 * 303753 * (Nat.log 2 L + 1) ≤ J := by
      have hB_pos : 0 < B := by dsimp [B]; omega
      refine (Nat.le_div_iff_mul_le hB_pos).mpr ?_
      refine (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr ?_
      have hc6 : 11 * 303753 * 6 = 20047698 := by norm_num
      calc (11 * 303753 * (Nat.log 2 L + 1) * B) * 6
          = B * ((11 * 303753 * 6) * (Nat.log 2 L + 1)) := by
              rw [mul_assoc, mul_left_comm _ B, mul_right_comm (11 * 303753) (Nat.log 2 L + 1) 6]
        _ = B * (20047698 * (Nat.log 2 L + 1)) := by rw [hc6]
        _ ≤ L := (Nat.mul_le_mul_right _ hB_le).trans (Nat.div_mul_le_self _ _)
    have hJ_bound : B * J ≤ L / 6 := by rw [Nat.mul_comm B J]; exact Nat.div_mul_le_self _ _
    have hmass := tiltedSliceMass_corridor_iter ξ hξ hdist_half (hL0 L hL0' ξ hξ hdist) J hJ_bound
    have h3J : 3 * ((2 * K_eff L + 5) * J) ≤ L := by change 3 * (B * J) ≤ L; omega
    have htilted_le : tiltedTransferDP L ξ ≤ (1 - 1 / 303753 : ℝ) ^ J :=
      (tiltedTransferDP_le_sliceMass ξ h3J).trans hmass
    have hpow_le : (1 - 1 / 303753 : ℝ) ^ J ≤ (1 / 2 : ℝ) ^ (11 * (Nat.log 2 L + 1)) := by
      have hJ_ge' : 303753 * (11 * (Nat.log 2 L + 1)) ≤ J := by
        rw [← Nat.mul_assoc, Nat.mul_comm 303753 11]
        exact hJ_ge
      have h1 : (1 - 1 / 303753 : ℝ) ^ J ≤ (1 - 1 / 303753 : ℝ) ^ (303753 * (11 * (Nat.log 2 L + 1))) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hJ_ge'
      rw [pow_mul] at h1
      exact h1.trans (pow_le_pow_left₀ (by norm_num) lyap_contraction_303753_le_half _)
    have hL_lt_pow : (L : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 L + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) L).le
    have hinv_le : (1 / 2 : ℝ) ^ (11 * (Nat.log 2 L + 1)) ≤ 1 / (L : ℝ) ^ 11 := by
      have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      have hdiv1 : (1 / 2 : ℝ) ^ (Nat.log 2 L + 1) ≤ 1 / (L : ℝ) := by
        rw [div_pow, one_pow, one_div, one_div]
        exact inv_anti₀ hLr hL_lt_pow
      rw [mul_comm 11, pow_mul]
      simpa [one_div, inv_pow] using pow_le_pow_left₀ (by positivity) hdiv1 11
    have hsp := hspitzer L hL_pos
    have h2H_pos : 0 < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
    have hB_pos : 0 < ((SwapHypercubeCore.ballotWords L).card : ℝ) :=
      lt_of_lt_of_le (by positivity) hsp
    have hdp_le : swap3TransferDP L ξ ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (1 / (L : ℝ) ^ 11) :=
      (swap3TransferDP_le_two_pow_binEntropy_mul_tilted hL_pos ξ).trans
        (mul_le_mul_of_nonneg_left (htilted_le.trans (hpow_le.trans hinv_le)) h2H_pos.le)
    have hlow_inv : (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ ≤
        ((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hB_pos (by positivity)]
      rw [div_le_iff₀ (show (0 : ℝ) < (L : ℝ) * Real.sqrt (L : ℝ) by positivity)] at hsp
      linarith only [hsp]
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hsq_le : (L : ℝ) * Real.sqrt (L : ℝ) ≤ (L : ℝ) ^ 2 := by
      have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
      nlinarith only [Real.sqrt_nonneg (L : ℝ), Real.mul_self_sqrt hLr_pos.le, h1L]
    calc swap3Avg L ξ = swap3TransferDP L ξ * (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ := by
          rw [swap3Avg_eq_transfer_dp, div_eq_mul_inv]
      _ ≤ ((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (1 / (L : ℝ) ^ 11)) *
            (((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) :=
          mul_le_mul hdp_le hlow_inv (inv_nonneg.mpr hB_pos.le) (by positivity)
      _ = ((L : ℝ) * Real.sqrt (L : ℝ) / c₀) * (1 / (L : ℝ) ^ 11) := by
          field_simp [hc₀_pos.ne', h2H_pos.ne']
      _ ≤ ((L : ℝ) ^ 2 / c₀) * (1 / (L : ℝ) ^ 11) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq_le hc₀_pos.le) (by positivity)
      _ = (1 / c₀) / (L : ℝ) ^ 9 := by field_simp [hLr_pos.ne']
  exact poly_band_closes_of_swap3Avg_inv_nine (by positivity) L₁ havg

/-- Checkpoint denominator `K_corridor ρ K₀ = ⌈36 * (2 * K₀ + 5) * 303753 / ρ⌉ + 1`. -/
noncomputable def K_corridor (ρ : ℝ) (K₀ : ℕ) : ℕ :=
  Nat.ceil ((36 * ((2 * K₀ + 5 : ℕ) : ℝ) * 303753) / ρ) + 1

/-- Exponential cutoff `R_corridor ρ K₀ L = 2 ^ ⌊L / (4 * K_corridor ρ K₀)⌋`. -/
noncomputable def R_corridor (ρ : ℝ) (K₀ L : ℕ) : ℕ := 2 ^ (L / (4 * K_corridor ρ K₀))

/-- Exponential depth schedule `a_corridor ρ K₀ L = L / (32 * K_corridor ρ K₀)` (capped at `1`). -/
noncomputable def a_corridor (ρ : ℝ) (K₀ L : ℕ) : ℕ :=
  if L < 64 * K_corridor ρ K₀ then 1 else L / (32 * K_corridor ρ K₀)

/-- **Fractional Bounded-Corridor Budget:**
at least `ρ ∈ (0, 1]` of the `J = ⌊(L / 6) / (2 * K₀ + 5)⌋` first-half blocks keep
`corridorQ ≤ 20 * 8 ^ K₀` across `[B * j, B * j + 2 * K₀ + 3]`. -/
def FractionalBoundedCorridorBudget (ρ : ℝ) (K₀ : ℕ) (R_fn : ℕ → ℕ) : Prop :=
  0 < ρ ∧ ρ ≤ 1 ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_fn L →
      let B := 2 * K₀ + 5
      let J := (L / 6) / B
      ρ * (J : ℝ) ≤ (((Finset.range J).filter (fun j =>
        ∀ i ≤ 2 * K₀ + 3, IsCorridorBoundedSlice L ξ K₀ (B * j + i))).card : ℝ)

private lemma tiltedSliceMass_corridor_fractional_iter {L K₀ : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist : circDist L ξ < 2 ^ (L / 2)) :
    ∀ J : ℕ, (2 * K₀ + 5) * J ≤ L / 6 →
      tiltedSliceMass L ξ ((2 * K₀ + 5) * J) ≤
        (1 - 1 / 303753 : ℝ) ^ ((Finset.range J).filter (fun j =>
          ∀ i ≤ 2 * K₀ + 3, IsCorridorBoundedSlice L ξ K₀ ((2 * K₀ + 5) * j + i))).card := by
  intro J
  induction J with
  | zero => intro _; rw [Nat.mul_zero, tiltedSliceMass_zero]; simp
  | succ J ih =>
      intro hJ
      let B := 2 * K₀ + 5
      have hB_succ : B * (J + 1) = B * J + B := Nat.mul_succ B J
      have hJ' : B * J + B ≤ L / 6 := by rw [← hB_succ]; exact hJ
      have ih' := ih (by omega : B * J ≤ L / 6)
      let P : ℕ → Prop := fun j => ∀ i ≤ 2 * K₀ + 3, IsCorridorBoundedSlice L ξ K₀ (B * j + i)
      have hcard_split : ((Finset.range (J + 1)).filter P).card =
          ((Finset.range J).filter P).card + (if P J then 1 else 0) := by
        rw [Finset.range_add_one, Finset.filter_insert]
        split_ifs with hg <;> simp [Finset.mem_range]
      change tiltedSliceMass L ξ (B * (J + 1)) ≤
        (1 - 1 / 303753 : ℝ) ^ ((Finset.range (J + 1)).filter P).card
      rw [hcard_split]
      by_cases hgood : P J
      · simp only [hgood, ↓reduceIte]
        let r₀ := B * J
        have hM_le : L / 2 ≤ L - 3 * (r₀ + 2 * K₀ + 3) := by dsimp [r₀, B] at *; omega
        have hdist_r : circDist L ξ < 2 ^ (L - 3 * (r₀ + 2 * K₀ + 3)) :=
          lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) hM_le)
        have hstep := corridorQ_lyapunov_block_contraction ξ
          (by dsimp [r₀, B] at *; omega : 3 * (r₀ + 2 * K₀ + 5) ≤ L) hξ hdist_r hgood
        rw [show B * (J + 1) = r₀ + 2 * K₀ + 5 by dsimp [r₀, B]; ring, pow_succ']
        exact hstep.trans (mul_le_mul_of_nonneg_left ih' (by norm_num))
      · simp only [hgood, ↓reduceIte, Nat.add_zero]
        exact (tiltedSliceMass_mono ξ (by rw [hB_succ]; omega : B * J ≤ B * (J + 1))).trans ih'

/-- **Shared Exponential Bridge 1 Closure Helper:**
Any `tiltedTransferDP L ξ ≤ 2^(-((1 / Kc) * L))` bound on `0 < circDist L ξ < 2^(L / (4 * Kc))`
with depth schedule `a_fn L = L / (32 * Kc)` (`L ≥ 64 * Kc`) closes exponential `cellTV`,
`w1Dist`, and **Sub-Main Threshold A** `O(2^((H₂(log₃ 2) - δ₀) * K))`. -/
lemma exp_band_closes_of_tilted_dp_exp_decay {Kc : ℕ} (hKc_pos : 0 < Kc)
    (a_fn : ℕ → ℕ) (ha_eq : ∀ L : ℕ, 64 * Kc ≤ L → a_fn L = L / (32 * Kc))
    (L₁ : ℕ)
    (hdp : ∀ L : ℕ, L₁ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < 2 ^ (L / (4 * Kc)) →
      tiltedTransferDP L ξ ≤ (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ)))) :
    ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
      (∀ L : ℕ, 1 ≤ L → cellTV (a_fn L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
      (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
      (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
        let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ))) := by
  obtain ⟨c₀, hc₀_pos, hspitzer⟩ := spitzer_ballot_k_inv_three_halves_lower_bound
  let γ_tv : ℝ := 1 / (64 * (Kc : ℝ))
  let β_avg : ℝ := 1 / (2 * (Kc : ℝ))
  have hγ_pos : 0 < γ_tv := by dsimp [γ_tv]; positivity
  have hβ_pos : 0 < β_avg := by dsimp [β_avg]; positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_poly_avg : ℝ := 4 * (4 / (Real.log 2 * β_avg)) ^ 2 + 1
  let C_avg : ℝ := C_poly_avg / c₀ + 1
  have hCavg_pos : 0 < C_avg := by positivity
  let L₁' := max L₁ 1
  have havg : ∀ L : ℕ, L₁' ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < 2 ^ (L / (4 * Kc)) →
      swap3Avg L ξ ≤ C_avg * (2 : ℝ) ^ (-β_avg * (L : ℝ)) := by
    intro L hL ξ hξ hdist
    have hL_pos : 1 ≤ L := le_trans (le_max_right _ _) hL
    have hL1' : L₁ ≤ L := le_trans (le_max_left _ _) hL
    have hLsqrt : (L : ℝ) * Real.sqrt (L : ℝ) ≤ C_poly_avg * (2 : ℝ) ^ (β_avg * (L : ℝ)) := by
      let u : ℝ := (Real.log 2 * β_avg / 2) * (L : ℝ)
      have hu_exp : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have hu_sq : u ^ 2 ≤ (2 : ℝ) ^ (β_avg * (L : ℝ)) := by
        calc u ^ 2 ≤ (Real.exp u) ^ 2 := pow_le_pow_left₀ (by positivity) hu_exp 2
          _ = Real.exp ((2 : ℕ) * u) := (Real.exp_nat_mul u 2).symm
          _ = (2 : ℝ) ^ (β_avg * (L : ℝ)) := by rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; dsimp [u]; ring
      have hL_le : (L : ℝ) = (2 / (Real.log 2 * β_avg)) * u := by
        dsimp [u]; field_simp [hlog2_pos.ne', hβ_pos.ne']
      have hcoef : (2 / (Real.log 2 * β_avg)) ^ 2 ≤ C_poly_avg := by
        have h4 : (4 / (Real.log 2 * β_avg)) ^ 2 = 4 * (2 / (Real.log 2 * β_avg)) ^ 2 := by ring
        dsimp [C_poly_avg]; linarith [sq_nonneg (2 / (Real.log 2 * β_avg))]
      have hL_sq : (L : ℝ) ^ 2 ≤ C_poly_avg * (2 : ℝ) ^ (β_avg * (L : ℝ)) := by
        calc (L : ℝ) ^ 2 = (2 / (Real.log 2 * β_avg)) ^ 2 * u ^ 2 := by rw [hL_le]; ring
          _ ≤ C_poly_avg * u ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg u)
          _ ≤ C_poly_avg * (2 : ℝ) ^ (β_avg * (L : ℝ)) := mul_le_mul_of_nonneg_left hu_sq (by positivity)
      have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
      have hsq_r : Real.sqrt (L : ℝ) ≤ (L : ℝ) := by
        have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
        nlinarith only [Real.sqrt_nonneg (L : ℝ), Real.mul_self_sqrt hLr_pos.le, h1L]
      calc (L : ℝ) * Real.sqrt (L : ℝ) ≤ (L : ℝ) * (L : ℝ) := mul_le_mul_of_nonneg_left hsq_r hLr_pos.le
        _ = (L : ℝ) ^ 2 := (sq _).symm
        _ ≤ C_poly_avg * (2 : ℝ) ^ (β_avg * (L : ℝ)) := hL_sq
    have hsp := hspitzer L hL_pos
    have h2H_pos : 0 < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
    have hB_posR : 0 < ((SwapHypercubeCore.ballotWords L).card : ℝ) := lt_of_lt_of_le (by positivity) hsp
    have h2β_eq : (2 * β_avg) * (L : ℝ) = (1 / (Kc : ℝ)) * (L : ℝ) := by dsimp [β_avg]; ring
    have hdp_le : swap3TransferDP L ξ ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (2 : ℝ) ^ (-((2 * β_avg) * (L : ℝ))) := by
      rw [h2β_eq]
      exact (swap3TransferDP_le_two_pow_binEntropy_mul_tilted hL_pos ξ).trans
        (mul_le_mul_of_nonneg_left (hdp L hL1' ξ hξ hdist) h2H_pos.le)
    have hlow_inv : (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ ≤
        ((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hB_posR (by positivity)]
      rw [div_le_iff₀ (show (0 : ℝ) < (L : ℝ) * Real.sqrt (L : ℝ) by positivity)] at hsp
      linarith only [hsp]
    have hmul_pow : (2 : ℝ) ^ (β_avg * (L : ℝ)) * (2 : ℝ) ^ (-((2 * β_avg) * (L : ℝ))) = (2 : ℝ) ^ (-β_avg * (L : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    calc swap3Avg L ξ = swap3TransferDP L ξ * (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ := by
          rw [swap3Avg_eq_transfer_dp, div_eq_mul_inv]
      _ ≤ ((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (2 : ℝ) ^ (-((2 * β_avg) * (L : ℝ)))) *
            (((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) :=
          mul_le_mul hdp_le hlow_inv (inv_nonneg.mpr hB_posR.le) (by positivity)
      _ = ((L : ℝ) * Real.sqrt (L : ℝ) / c₀) * (2 : ℝ) ^ (-((2 * β_avg) * (L : ℝ))) := by
          field_simp [hc₀_pos.ne', h2H_pos.ne']
      _ ≤ ((C_poly_avg * (2 : ℝ) ^ (β_avg * (L : ℝ))) / c₀) * (2 : ℝ) ^ (-((2 * β_avg) * (L : ℝ))) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hLsqrt hc₀_pos.le) (by positivity)
      _ = (C_poly_avg / c₀) * (2 : ℝ) ^ (-β_avg * (L : ℝ)) := by
          rw [show ((C_poly_avg * (2 : ℝ) ^ (β_avg * (L : ℝ))) / c₀) * (2 : ℝ) ^ (-((2 * β_avg) * (L : ℝ))) =
            (C_poly_avg / c₀) * ((2 : ℝ) ^ (β_avg * (L : ℝ)) * (2 : ℝ) ^ (-((2 * β_avg) * (L : ℝ)))) by ring, hmul_pow]
      _ ≤ C_avg * (2 : ℝ) ^ (-β_avg * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right (by dsimp [C_avg]; linarith) (by positivity)
  let L_cut := max L₁' (64 * Kc)
  let term : ℕ → ℝ := fun L =>
    2 / (3 ^ a_fn L : ℝ) + cellTV (a_fn L) L (ballotProbH 1 1 L) + (3 ^ a_fn L : ℝ) / (2 ^ L : ℝ)
  let C_pref : ℝ := ∑ L ∈ Finset.Ico 1 L_cut, term L * (2 : ℝ) ^ (γ_tv * (L : ℝ))
  let C_tail : ℝ := 20 + 6 * C_avg
  let C_exp : ℝ := max C_tail C_pref + 1
  have hCexp_pos : 0 < C_exp := by positivity
  have hterm_all : ∀ L : ℕ, 1 ≤ L → term L ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := fun L hL => by
    by_cases hcut : L_cut ≤ L
    · have hL64 : 64 * Kc ≤ L := le_trans (le_max_right _ _) hcut
      have hhelper := exp_tail_bound_helper hCavg_pos hKc_pos hL64 (havg L (le_trans (le_max_left _ _) hcut))
      rw [← ha_eq L hL64] at hhelper
      exact hhelper.trans (mul_le_mul_of_nonneg_right (by dsimp [C_exp]; linarith [le_max_left C_tail C_pref]) (by positivity))
    · have hcancel : (2 : ℝ) ^ (γ_tv * (L : ℝ)) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
      have hsingle : term L * (2 : ℝ) ^ (γ_tv * (L : ℝ)) ≤ C_pref :=
        Finset.single_le_sum (f := fun j : ℕ => term j * (2 : ℝ) ^ (γ_tv * (j : ℝ)))
          (fun j _ => mul_nonneg (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity)) (by positivity))
          (Finset.mem_Ico.mpr ⟨hL, Nat.lt_of_not_ge hcut⟩)
      calc term L = (term L * (2 : ℝ) ^ (γ_tv * (L : ℝ))) * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := by rw [mul_assoc, hcancel, mul_one]
        _ ≤ C_pref * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := mul_le_mul_of_nonneg_right hsingle (by positivity)
        _ ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := mul_le_mul_of_nonneg_right (by dsimp [C_exp]; linarith [le_max_right C_tail C_pref]) (by positivity)
  have hcell_all : ∀ L : ℕ, 1 ≤ L → cellTV (a_fn L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := fun L hL => by
    have h1 := hterm_all L hL
    have hnn1 : 0 ≤ 2 / (3 ^ a_fn L : ℝ) := by positivity
    have hnn2 : 0 ≤ (3 ^ a_fn L : ℝ) / (2 ^ L : ℝ) := by positivity
    dsimp only [term] at h1; linarith
  have hw1_all : ∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)) := fun L hL => by
    have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
    have h1 := w1Dist_le_cell_mesh_add_w1CellDist (a_fn L) L hwL
    have h2 := w1CellDist_le_cellTV (a := a_fn L) hwL
    have h3 := hterm_all L hL
    dsimp only [term] at h3; linarith
  exact ⟨γ_tv, C_exp, hγ_pos, hCexp_pos, hcell_all, hw1_all,
    (m_step_prepending_cell_transport_and_log_depth_reduction).2.2.2 C_exp γ_tv a_fn hCexp_pos hγ_pos hterm_all⟩

/-- Shared block-counting exponential tail helper for fractional Cramér contraction proofs. -/
lemma pow_one_sub_inv_le_two_pow_neg_div_Kc {ρ : ℝ} {B Kc D L cnt : ℕ}
    (hρ_pos : 0 < ρ) (hB_pos : 0 < B) (hD_pos : 0 < D)
    (hL12B : 12 * B ≤ L) (hceil : (36 * (B : ℝ) * (D : ℝ)) / ρ ≤ (Kc : ℝ))
    (hcnt : ρ * (((L / 6) / B : ℕ) : ℝ) ≤ (cnt : ℝ)) :
    (1 - 1 / (D : ℝ)) ^ cnt ≤ (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := by
  let J := (L / 6) / B
  have hKc_pos : 0 < Kc := by exact_mod_cast (lt_of_lt_of_le (by positivity) hceil : (0 : ℝ) < (Kc : ℝ))
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hJ_lb : L ≤ 12 * B * J := by
    have hq2 : 2 ≤ J := by dsimp [J]; exact (Nat.le_div_iff_mul_le hB_pos).mpr (by omega)
    have h1 : B * J + (L / 6) % B = L / 6 := Nat.div_add_mod (L / 6) B
    have h2 : (L / 6) % B < B := Nat.mod_lt (L / 6) hB_pos
    have h3 := Nat.div_add_mod L 6
    have h4 : L % 6 < 6 := Nat.mod_lt L (by decide : 0 < 6)
    have hBJ_le : B ≤ B * J := Nat.le_mul_of_pos_right B (by omega)
    rw [mul_assoc]; omega
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos
  have hpow_exp : (1 - 1 / (D : ℝ)) ^ cnt ≤ Real.exp (-(ρ * (J : ℝ)) / (D : ℝ)) := by
    have hnn : 0 ≤ 1 - 1 / (D : ℝ) := by rw [sub_nonneg, div_le_one hDr]; exact hD1
    have h1 : (1 - 1 / (D : ℝ)) ≤ Real.exp (-(1 / (D : ℝ))) := by linarith [Real.add_one_le_exp (-(1 / (D : ℝ)))]
    have hpow := pow_le_pow_left₀ hnn h1 cnt
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans (Real.exp_le_exp.mpr ?_)
    have hmul : (cnt : ℝ) * -(1 / (D : ℝ)) = -((cnt : ℝ) / (D : ℝ)) := by ring
    have hdiv := div_le_div_of_nonneg_right (hcnt : ρ * (J : ℝ) ≤ (cnt : ℝ)) hDr.le
    rw [hmul, neg_div, neg_le_neg_iff]; exact hdiv
  have hprod : 36 * (B : ℝ) * (D : ℝ) ≤ ρ * (Kc : ℝ) := by
    have := (div_le_iff₀ hρ_pos).mp hceil; linarith only [this]
  have hJr : (L : ℝ) ≤ 12 * (B : ℝ) * (J : ℝ) := by exact_mod_cast hJ_lb
  have hexp_le : -(ρ * (J : ℝ)) / (D : ℝ) ≤ Real.log 2 * (-((1 / (Kc : ℝ)) * (L : ℝ))) := by
    have h2 : (1 / (Kc : ℝ)) * (L : ℝ) ≤ ρ * (J : ℝ) / (D : ℝ) := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hDr]
      calc (L : ℝ) * (D : ℝ) ≤ (12 * (B : ℝ) * (J : ℝ)) * (D : ℝ) := mul_le_mul_of_nonneg_right hJr hDr.le
        _ ≤ (36 * (B : ℝ) * (D : ℝ)) * (J : ℝ) := by
            have h12_36 : (12 : ℝ) * (B : ℝ) * (D : ℝ) ≤ 36 * (B : ℝ) * (D : ℝ) := by
              linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) B) hDr.le]
            linarith only [mul_le_mul_of_nonneg_right h12_36 (Nat.cast_nonneg J)]
        _ ≤ (ρ * (Kc : ℝ)) * (J : ℝ) := mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg J)
        _ = ρ * (J : ℝ) * (Kc : ℝ) := by ring
    have hlog_neg : -(1 / (Kc : ℝ) * (L : ℝ)) ≤ Real.log 2 * -(1 / (Kc : ℝ) * (L : ℝ)) := by
      nlinarith [hlog2_le1, show 0 ≤ (1 / (Kc : ℝ)) * (L : ℝ) by positivity]
    rw [neg_div]; linarith
  calc (1 - 1 / (D : ℝ)) ^ cnt ≤ Real.exp (-(ρ * (J : ℝ)) / (D : ℝ)) := hpow_exp
    _ ≤ Real.exp (Real.log 2 * (-((1 / (Kc : ℝ)) * (L : ℝ)))) := Real.exp_le_exp.mpr hexp_le
    _ = (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := by rw [Real.rpow_def_of_pos (by norm_num)]

/-- **Fractional Bounded-Corridor Threshold A Closure:**
`FractionalBoundedCorridorBudget ρ K₀ (R_corridor ρ K₀)` closes exponential `cellTV`, `w1Dist`,
and **Sub-Main Threshold A** `O(2^((H₂(log₃ 2) - δ₀) K))` unconditionally in `ρ` and `K₀`. -/
theorem fractional_bounded_corridor_closes_threshold_a {ρ : ℝ} {K₀ : ℕ}
    (hbud : FractionalBoundedCorridorBudget ρ K₀ (R_corridor ρ K₀)) :
    ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
      (∀ L : ℕ, 1 ≤ L → cellTV (a_corridor ρ K₀ L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
      (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
      (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
        let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ))) := by
  rcases hbud with ⟨hρ_pos, _, L₀, hL₀⟩
  let Kc := K_corridor ρ K₀
  have hKc_pos : 0 < Kc := by dsimp [Kc]; unfold K_corridor; omega
  let B := 2 * K₀ + 5
  have hB_pos : 0 < B := by dsimp [B]; omega
  refine exp_band_closes_of_tilted_dp_exp_decay hKc_pos (a_corridor ρ K₀)
    (fun L hL => by unfold a_corridor; split_ifs with hlt <;> [exact absurd hlt (not_lt.mpr hL); rfl])
    (max L₀ (12 * B)) fun L hL ξ hξ hdist => ?_
  have hL0' : L₀ ≤ L := le_trans (le_max_left _ _) hL
  have hL12B : 12 * B ≤ L := le_trans (le_max_right _ _) hL
  have hdist_half : circDist L ξ < 2 ^ (L / 2) := lt_of_lt_of_le hdist
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_div_left (by omega : 2 ≤ 4 * Kc) (by decide)))
  let J := (L / 6) / B
  have hJ_bound : B * J ≤ L / 6 := by rw [Nat.mul_comm B J]; exact Nat.div_mul_le_self _ _
  have htilted_le : tiltedTransferDP L ξ ≤ (1 - 1 / 303753 : ℝ) ^ ((Finset.range J).filter (fun j =>
      ∀ i ≤ 2 * K₀ + 3, IsCorridorBoundedSlice L ξ K₀ (B * j + i))).card :=
    (tiltedTransferDP_le_sliceMass ξ (by change 3 * (B * J) ≤ L; omega)).trans
      (tiltedSliceMass_corridor_fractional_iter ξ hξ hdist_half J hJ_bound)
  have hceil : (36 * (B : ℝ) * 303753) / ρ ≤ (Kc : ℝ) := by
    dsimp [Kc, B]; unfold K_corridor; exact le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
  exact htilted_le.trans (by
    simpa [show ((303753 : ℕ) : ℝ) = 303753 by norm_num] using
      pow_one_sub_inv_le_two_pow_neg_div_Kc (D := 303753) hρ_pos hB_pos (by decide) hL12B hceil
        (hL₀ L hL0' ξ hξ hdist))

end CollatzAnalytic.EffectiveCorridorBridge1ClosureCore

-- APAF Bioinformatics | EffectiveCorridorBridge1ClosureCore.lean | Approved | 2026-12-12
