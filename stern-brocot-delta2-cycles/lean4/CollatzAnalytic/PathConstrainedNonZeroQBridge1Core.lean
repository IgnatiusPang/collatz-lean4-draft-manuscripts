/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PathConstrainedNonZeroQBase

/-!
# Path-Constrained Threshold A & Super-Polynomial `W_log` Bridge 1 (`Track 40A` Part 2)

Completes Track 40A on top of `PathConstrainedNonZeroQBase`:

1. **`path_nonzero_q_deep_ladder_budget_closes_threshold_a`:**
   Closes exponential `cellTV`, `w1Dist`, and **Sub-Main Threshold A** under the `DE-0108`-safe
   path-constrained budget `PathNonZeroQDeepLadderBudget W₀`.
2. **`log_cutoff_nonzero_q_budget_closes_superpoly_bridge1`:**
   Proves that logarithmic cutoff `W_log L = 2 * Nat.log 3 L + 1` closes sub-exponential
   `2^(-L / (K_subexp * (Nat.log 2 L + 1)))` Fourier decay, arbitrary-degree `O(L^(-A))`
   decay (`∀ A : ℕ`) for `cellTV (a_poly L)` and `w1Dist`, and Post-Meander `K^(-3/2 - η)`
   shell sparsity.
-/

namespace CollatzAnalytic.PathConstrainedNonZeroQBridge1Core

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore
open CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore
open CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore
open CollatzAnalytic.LadderLockPathAndZ3DualityBase
open CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore
open CollatzAnalytic.PathConstrainedNonZeroQBase

/-! ## 1. `DE-0108`-Safe Path-Constrained Sub-Main Threshold A -/

/-- **`DE-0108`-Safe Path-Constrained `q ≠ 0` Deep-Ladder Budget (`Track 40A`):**
Requires only `pathDeepLadderGainNZ L ξ W₀ (L / 6) ω ≤ L / 12` along actual paths `ω`. -/
def PathNonZeroQDeepLadderBudget (W₀ : ℕ) : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_lad W₀ L →
    ∀ ω : Fin (L / 6) → Fin 4, pathDeepLadderGainNZ L ξ W₀ (L / 6) ω ≤ L / 12

private lemma pnzq_greedy_from_tel {L W₀ M_w Kc : ℕ} (ξ : ZMod (2 ^ L))
    (hξ : ξ ≠ 0) (hdist_half : circDist L ξ < 2 ^ (L / 2))
    (hlog_bound : Nat.log 3 (circDist L ξ) ≤ L / 48)
    (hW_le : W₀ + 6 ≤ M_w) (_hMw_pos : 1 ≤ M_w) (hKc_ge : 26000000 * M_w ≤ Kc)
    (hL_big : 30000000 * M_w ≤ L) (ω : Fin (L / 6) → Fin 4)
    (hgain : pathDeepLadderGainNZ L ξ W₀ (L / 6) ω ≤ L / 12)
    (h3R : 3 * (L / 6) ≤ 2 * pathA 0 ω (L / 6)) :
    101250 * (L / Kc + 2) ≤ greedyNSCount L ξ (L / 6) 0 0 ω := by
  let R := L / 6
  have htel : pathA 0 ω R ≤ (W₀ + 6) * nsSlices L ξ R 0 0 ω + W₀ + 3 +
      Nat.log 3 (circDist L ξ) + pathDeepLadderGainNZ L ξ W₀ R ω :=
    (pathA_nonzero_q_path_telescoping (W₀ := W₀) ξ hξ hdist_half le_rfl ω).1
  have hns_le := nsSlices_le_three_mul_greedy_add_two L ξ R 0 0 ω
  have h3R' : 3 * R ≤ 2 * pathA 0 ω R := h3R
  have hL_6R : L ≤ 6 * R + 5 := by dsimp [R]; omega
  have hL_6W : L ≤ 4 * ((W₀ + 6) * nsSlices L ξ R 0 0 ω) + 4 * W₀ + 12 +
      4 * Nat.log 3 (circDist L ξ) + 4 * pathDeepLadderGainNZ L ξ W₀ R ω + 5 := by
    have h4tel := Nat.mul_le_mul_left 4 htel
    have h23R := Nat.mul_le_mul_left 2 h3R'
    omega
  have hW_ns : 4 * ((W₀ + 6) * nsSlices L ξ R 0 0 ω) ≤
      12 * M_w * greedyNSCount L ξ R 0 0 ω + 8 * M_w := by
    have hm1 : (W₀ + 6) * nsSlices L ξ R 0 0 ω ≤ M_w * nsSlices L ξ R 0 0 ω :=
      Nat.mul_le_mul_right _ hW_le
    have hm2 : M_w * nsSlices L ξ R 0 0 ω ≤ M_w * (3 * greedyNSCount L ξ R 0 0 ω + 2) :=
      Nat.mul_le_mul_left M_w hns_le
    nlinarith only [hm1, hm2]
  have hL_lb : L ≤ 12 * M_w * greedyNSCount L ξ R 0 0 ω + 12 * M_w + L / 12 + L / 3 + 5 := by
    have h4log : 4 * Nat.log 3 (circDist L ξ) ≤ 4 * (L / 48) := Nat.mul_le_mul_left 4 hlog_bound
    have h4gain : 4 * pathDeepLadderGainNZ L ξ W₀ R ω ≤ 4 * (L / 12) := Nat.mul_le_mul_left 4 hgain
    have h4_48 : 4 * (L / 48) ≤ L / 12 := by omega
    have h4_12 : 4 * (L / 12) ≤ L / 3 := by omega
    have h4W : 4 * W₀ + 12 ≤ 4 * M_w := by omega
    linarith only [hL_6W, hW_ns, h4W, h4log, h4gain, h4_48, h4_12]
  have hdiv_Kc : M_w * (L / Kc) ≤ L / 26000000 := by
    have hmul : (26000000 * M_w) * (L / Kc) ≤ L := by
      calc (26000000 * M_w) * (L / Kc) ≤ Kc * (L / Kc) := Nat.mul_le_mul_right (L / Kc) hKc_ge
        _ = (L / Kc) * Kc := Nat.mul_comm _ _
        _ ≤ L := Nat.div_mul_le_self L Kc
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 26000000)).mpr (by linarith only [hmul])
  have hc_rhs : 12 * M_w * (101250 * (L / Kc + 2)) + 12 * M_w + L / 12 + L / 3 + 5 < L := by
    have hpart2 : 1215000 * (M_w * (L / Kc)) ≤ 1215000 * (L / 26000000) :=
      Nat.mul_le_mul_left 1215000 hdiv_Kc
    have hsplit : 12 * M_w * (101250 * (L / Kc + 2)) + 12 * M_w =
        1215000 * (M_w * (L / Kc)) + 2430012 * M_w := by ring
    rw [hsplit]
    omega
  by_contra hlt_g
  have hg_le : greedyNSCount L ξ R 0 0 ω + 1 ≤ 101250 * (L / Kc + 2) := Nat.lt_of_not_ge hlt_g
  have h1 : 12 * M_w * (greedyNSCount L ξ R 0 0 ω + 1) ≤ 12 * M_w * (101250 * (L / Kc + 2)) :=
    Nat.mul_le_mul_left _ hg_le
  have h2 : 12 * M_w * greedyNSCount L ξ R 0 0 ω + 12 * M_w = 12 * M_w * (greedyNSCount L ξ R 0 0 ω + 1) := by ring
  linarith only [hL_lb, hc_rhs, h1, h2]

private lemma pnzq_tilted_dp_of_greedy {L Kc : ℕ} (hKc_pos : 0 < Kc) (hR_ge : 8 * (L / Kc + 2) ≤ L / 6)
    (ξ : ZMod (2 ^ L)) (hg : ∀ ω : Fin (L / 6) → Fin 4, 3 * (L / 6) ≤ 2 * pathA 0 ω (L / 6) →
      101250 * (L / Kc + 2) ≤ greedyNSCount L ξ (L / 6) 0 0 ω) :
    tiltedTransferDP L ξ ≤ (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := by
  let R := L / 6
  have hR3 : 3 * R ≤ L := by dsimp [R]; omega
  let c₀ : ℝ := 1 - 1 / 101250
  have hc₀_pos : 0 < c₀ := by dsimp [c₀]; norm_num
  let Kmin := 101250 * (L / Kc + 2)
  have hright : tailPathSum L ξ R 0 0 (fun ω => if 3 * R ≤ 2 * pathA 0 ω R then 1 else 0) ≤ c₀ ^ Kmin := by
    have hpt : ∀ ω : Fin R → Fin 4, (if 3 * R ≤ 2 * pathA 0 ω R then (1 : ℝ) else 0) ≤
        c₀ ^ Kmin * c₀ ^ (-(greedyNSCount L ξ R 0 0 ω : ℤ)) := fun ω => by
      split_ifs with h3R
      · have hle_g := hg ω h3R
        have hpow_le : c₀ ^ greedyNSCount L ξ R 0 0 ω ≤ c₀ ^ Kmin :=
          pow_le_pow_of_le_one hc₀_pos.le (by dsimp [c₀]; norm_num) hle_g
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (pow_pos hc₀_pos _)]
        exact hpow_le
      · positivity
    have h1 := tailPathSum_le_of_le L ξ R 0 0 _ _ hpt
    rw [tailPathSum_const_mul] at h1
    have hsm := greedy_three_spaced_supermartingale_le_one L ξ R 0 0 (by omega) (by omega)
    exact h1.trans ((mul_le_mul_of_nonneg_left hsm (by positivity)).trans_eq (mul_one _))
  have hhalf_rpow : (1 / 2 : ℝ) ^ (L / Kc + 1) ≤ (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := by
    have hKcR : (0 : ℝ) < (Kc : ℝ) := by exact_mod_cast hKc_pos
    have hdiv_mod := Nat.div_add_mod L Kc
    have hmod_lt : L % Kc < Kc := Nat.mod_lt L hKc_pos
    have hdivNat : L ≤ Kc * (L / Kc + 1) := by nlinarith only [hdiv_mod, hmod_lt]
    have hdivR : (L : ℝ) ≤ (Kc : ℝ) * ((L / Kc + 1 : ℕ) : ℝ) := by exact_mod_cast hdivNat
    have hlt : (1 / (Kc : ℝ)) * (L : ℝ) ≤ ((L / Kc + 1 : ℕ) : ℝ) := by
      rw [one_div_mul_eq_div, div_le_iff₀ hKcR]; linarith only [hdivR]
    have heq : (1 / 2 : ℝ) ^ (L / Kc + 1) = (2 : ℝ) ^ (-((L / Kc + 1 : ℕ) : ℝ)) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by norm_num)]
    rw [heq]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hlt])
  have hc0_half : c₀ ^ Kmin ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := by
    have hbase : c₀ ^ 101250 ≤ 1 / 2 := by
      have h1 : c₀ ≤ Real.exp (-(1 / 101250 : ℝ)) := by
        dsimp [c₀]; linarith only [Real.add_one_le_exp (-(1 / 101250 : ℝ))]
      have hpow := pow_le_pow_left₀ hc₀_pos.le h1 101250
      rw [← Real.exp_nat_mul] at hpow
      have harg : ((101250 : ℕ) : ℝ) * -(1 / 101250 : ℝ) = -1 := by norm_num
      rw [harg, Real.exp_neg] at hpow
      exact hpow.trans ((inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith only [Real.exp_one_gt_d9])).trans (by norm_num))
    have h1 : c₀ ^ Kmin ≤ (1 / 2 : ℝ) ^ (L / Kc + 2) := by
      dsimp [Kmin]; rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg hc₀_pos.le 101250) hbase _
    rw [pow_succ'] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hhalf_rpow (by norm_num))
  have hleft_half : (91 / 100 : ℝ) ^ R ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := by
    have hpow_R : (91 / 100 : ℝ) ^ R ≤ (91 / 100 : ℝ) ^ (8 * (L / Kc + 2)) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hR_ge
    have hpow_half : (91 / 100 : ℝ) ^ (8 * (L / Kc + 2)) ≤ (1 / 2 : ℝ) ^ (L / Kc + 2) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num : (91 / 100 : ℝ) ^ 8 ≤ 1 / 2) _
    rw [pow_succ'] at hpow_half
    exact hpow_R.trans (hpow_half.trans (mul_le_mul_of_nonneg_left hhalf_rpow (by norm_num)))
  have htot : tailPathSum L ξ R 0 0 (fun _ => 1) ≤
      tailPathSum L ξ R 0 0 (fun ω => if 2 * pathA 0 ω R < 3 * R then 1 else 0) +
        tailPathSum L ξ R 0 0 (fun ω => if 3 * R ≤ 2 * pathA 0 ω R then 1 else 0) := by
    rw [← tailPathSum_add]
    refine tailPathSum_le_of_le L ξ R 0 0 _ _ fun ω => ?_
    by_cases h : 2 * pathA 0 ω R < 3 * R <;> by_cases h2 : 3 * R ≤ 2 * pathA 0 ω R <;>
      simp only [h, h2, ↓reduceIte] <;> linarith
  have hdp_le : tiltedTransferDP L ξ ≤ tailPathSum L ξ R 0 0 (fun _ => 1) :=
    (tiltedTransferDP_le_sliceMass ξ hR3).trans_eq (tiltedSliceMass_eq_tailPathSum L ξ R)
  calc tiltedTransferDP L ξ ≤ tailPathSum L ξ R 0 0 (fun _ => 1) := hdp_le
    _ ≤ tailPathSum L ξ R 0 0 (fun ω => if 2 * pathA 0 ω R < 3 * R then 1 else 0) +
          tailPathSum L ξ R 0 0 (fun ω => if 3 * R ≤ 2 * pathA 0 ω R then 1 else 0) := htot
    _ ≤ (91 / 100 : ℝ) ^ R + c₀ ^ Kmin := add_le_add (cramer_left_tail_chernoff_91_100 L R ξ) hright
    _ ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) +
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := add_le_add hleft_half hc0_half
    _ = (2 : ℝ) ^ (-((1 / (Kc : ℝ)) * (L : ℝ))) := by ring

/-- **`DE-0108`-Safe Path-Constrained Sub-Main Threshold A Closure (`Track 40A`):** -/
theorem path_nonzero_q_deep_ladder_budget_closes_threshold_a {W₀ : ℕ}
    (hbud : PathNonZeroQDeepLadderBudget W₀) :
    ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
      (∀ L : ℕ, 1 ≤ L → cellTV (a_lad W₀ L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
      (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
      (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
        let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ))) := by
  rcases hbud with ⟨L₀, hL₀⟩
  let Kc := K_lad W₀
  have hKc_pos : 0 < Kc := by dsimp [Kc]; unfold K_lad; omega
  refine exp_band_closes_of_tilted_dp_exp_decay hKc_pos (a_lad W₀)
    (fun L hL => by unfold a_lad; split_ifs with hlt <;> [exact absurd hlt (not_lt.mpr hL); rfl])
    (max L₀ (30000000 * (W₀ + 6))) fun L hL ξ hξ hdist => ?_
  have hL0' : L₀ ≤ L := le_trans (le_max_left _ _) hL
  have hL_big : 30000000 * (W₀ + 6) ≤ L := le_trans (le_max_right _ _) hL
  have hdist_half : circDist L ξ < 2 ^ (L / 2) := by
    have hle : L / (4 * Kc) ≤ L / 2 := Nat.div_le_div_left (by dsimp [Kc]; unfold K_lad; omega) (by decide)
    exact lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) hle)
  have hlog3 : Nat.log 3 (circDist L ξ) ≤ L / 48 := by
    by_cases hcd0 : circDist L ξ = 0
    · simp [hcd0]
    · have h2 : circDist L ξ < 2 ^ (L / (4 * Kc)) := hdist
      have hlog2 : Nat.log 2 (circDist L ξ) ≤ L / (4 * Kc) := by
        by_contra hgt
        have hp2 : 2 ^ (L / (4 * Kc)) ≤ circDist L ξ :=
          (Nat.pow_le_pow_right (by decide) (by omega : L / (4 * Kc) ≤ Nat.log 2 (circDist L ξ))).trans
            (Nat.pow_log_le_self 2 hcd0)
        omega
      have h32 : 2 ^ (Nat.log 3 (circDist L ξ)) ≤ circDist L ξ :=
        (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (Nat.pow_log_le_self 3 hcd0)
      have hkc_big : 48 ≤ 4 * Kc := by dsimp [Kc]; unfold K_lad; omega
      exact (Nat.le_log_of_pow_le (by decide : 1 < 2) h32).trans (hlog2.trans (Nat.div_le_div_left hkc_big (by decide)))
  have hR_ge : 8 * (L / Kc + 2) ≤ L / 6 := by
    have hKc_ge : 26000000 ≤ Kc := by dsimp [Kc]; unfold K_lad; omega
    have hdiv_le : L / Kc ≤ L / 26000000 := Nat.div_le_div_left hKc_ge (by decide)
    omega
  exact pnzq_tilted_dp_of_greedy hKc_pos hR_ge ξ fun ω h3R =>
    pnzq_greedy_from_tel ξ hξ hdist_half hlog3 le_rfl (by omega)
      (by dsimp [Kc]; unfold K_lad; exact le_rfl) hL_big ω (hL₀ L hL0' ξ hξ hdist ω) h3R

/-! ## 2. Logarithmic-Cutoff `W_log` & Super-Polynomial `2^{-c L / log L}` Bridge 1 -/

/-- Logarithmic `3`-adic valuation cutoff `W_log L = 2 * Nat.log 3 L + 1`. -/
def W_log (L : ℕ) : ℕ := 2 * Nat.log 3 L + 1

/-- Sub-exponential decay constant `K_subexp = 200000000`. -/
def K_subexp : ℕ := 200000000

/-- Super-polynomial low-pass bandwidth `R_subexp L = 2 ^ (L / (4 * K_subexp * (Nat.log 2 L + 1)))`. -/
def R_subexp (L : ℕ) : ℕ := 2 ^ (L / (4 * K_subexp * (Nat.log 2 L + 1)))

/-- **Logarithmic-Cutoff Path-Constrained Budget (`Track 40A`, `W_log L = 2 log₃ L + 1`):** -/
def LogCutoffNonZeroQDeepLadderBudget : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_subexp L →
    ∀ ω : Fin (L / 6) → Fin 4, pathDeepLadderGainNZ L ξ (W_log L) (L / 6) ω ≤ L / 12

/-- **Logarithmic-Cutoff Whole-Triangle Budget (`Track 40A`, `W_log L = 2 log₃ L + 1`):** -/
def LogCutoffTriangleNonZeroQBudget : Prop :=
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_subexp L →
    totalDeepLadderWidthNZ L ξ (W_log L) (L / 6) ≤ L / 12

lemma log_cutoff_triangle_implies_path_budget (htri : LogCutoffTriangleNonZeroQBudget) :
    LogCutoffNonZeroQDeepLadderBudget := by
  rcases htri with ⟨L₀, hL₀⟩
  refine ⟨max L₀ 1, fun L hL ξ hξ hdist ω => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hdist_half : circDist L ξ < 2 ^ (L / 2) := by
    have hle : L / (4 * K_subexp * (Nat.log 2 L + 1)) ≤ L / 2 :=
      Nat.div_le_div_left (by unfold K_subexp; omega) (by decide)
    exact lt_of_lt_of_le hdist (Nat.pow_le_pow_right (by decide) hle)
  exact (pathA_nonzero_q_path_telescoping (W₀ := W_log L) ξ hξ hdist_half le_rfl ω).2.trans
    (hL₀ L (le_trans (le_max_left _ _) hL) ξ hξ hdist)

private lemma pnzq_cube_le_pow2 : ∀ k : ℕ, 11 ≤ k → (k + 1) ^ 3 ≤ 2 ^ k
  | 0, h => by omega
  | k + 1, h => by
      rcases eq_or_lt_of_le h with h11 | hgt
      · obtain rfl : k = 10 := by omega
        decide
      · have ih := pnzq_cube_le_pow2 k (by omega)
        have hstep : (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := by
          have hk11 : 11 ≤ k := by omega
          have hpow1 : (k + 2) ^ 3 = k * k * k + 6 * k ^ 2 + 12 * k + 8 := by ring
          have hpow2 : 2 * (k + 1) ^ 3 = 2 * (k * k * k) + 6 * k ^ 2 + 6 * k + 2 := by ring
          have hk2 : 6 * k + 6 ≤ k * k * k := by nlinarith only [hk11]
          linarith only [hpow1, hpow2, hk2]
        calc (k + 2) ^ 3 ≤ 2 * (k + 1) ^ 3 := hstep
          _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (k + 1) := by rw [pow_succ']

private lemma pnzq_poly2_le_pow2 (C : ℕ) : ∀ k : ℕ, max 11 C ≤ k → C * (k + 1) ^ 2 ≤ 2 ^ k :=
  fun k hk => by
    have hC_le : C ≤ k + 1 := by omega
    calc C * (k + 1) ^ 2 ≤ (k + 1) * (k + 1) ^ 2 := Nat.mul_le_mul_right _ hC_le
      _ = (k + 1) ^ 3 := by ring
      _ ≤ 2 ^ k := pnzq_cube_le_pow2 k (le_trans (le_max_left _ _) hk)

private lemma pnzq_exists_pow2_dominates (C : ℕ) :
    ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → C * (Nat.log 2 L + 1) ^ 2 ≤ L := by
  let k₀ := max 11 C
  refine ⟨2 ^ k₀, le_trans (by decide : 64 ≤ 2 ^ 11) (Nat.pow_le_pow_right (by decide) (le_max_left 11 C)),
    fun L hL => ?_⟩
  have h2k_pos : 0 < 2 ^ k₀ := pow_pos (by decide) k₀
  have hL_ne : L ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le h2k_pos hL)
  have hk_ge : k₀ ≤ Nat.log 2 L := (Nat.le_log_iff_pow_le (by decide) hL_ne).mpr hL
  exact (pnzq_poly2_le_pow2 C (Nat.log 2 L) hk_ge).trans (Nat.pow_log_le_self 2 hL_ne)

private lemma pnzq_pow_lt_r_subexp (N : ℕ) :
    ∃ L_N : ℕ, 64 ≤ L_N ∧ ∀ L : ℕ, L_N ≤ L → L ^ N < R_subexp L := by
  let C := (N + 1) * 4 * K_subexp
  obtain ⟨L₀, h64, hdom⟩ := pnzq_exists_pow2_dominates C
  refine ⟨L₀, h64, fun L hL => ?_⟩
  have hD_pos : 0 < 4 * K_subexp * (Nat.log 2 L + 1) := by unfold K_subexp; omega
  have hdiv : (N + 1) * (Nat.log 2 L + 1) ≤ L / (4 * K_subexp * (Nat.log 2 L + 1)) := by
    refine (Nat.le_div_iff_mul_le hD_pos).mpr ?_
    calc ((N + 1) * (Nat.log 2 L + 1)) * (4 * K_subexp * (Nat.log 2 L + 1))
        = C * (Nat.log 2 L + 1) ^ 2 := by dsimp [C]; ring
      _ ≤ L := hdom L hL
  have hL_lt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide) L
  have hpow_le : L ^ N < (2 ^ (Nat.log 2 L + 1)) ^ (N + 1) := by
    calc L ^ N ≤ L ^ (N + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ N)
      _ < (2 ^ (Nat.log 2 L + 1)) ^ (N + 1) := Nat.pow_lt_pow_left hL_lt (Nat.succ_ne_zero N)
  rw [← pow_mul, mul_comm (Nat.log 2 L + 1) (N + 1)] at hpow_le
  unfold R_subexp
  exact lt_of_lt_of_le hpow_le (Nat.pow_le_pow_right (by decide) hdiv)

private lemma pnzq_swap3Avg_poly_of_subexp {L₀ : ℕ}
    (hdp : ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_subexp L →
      tiltedTransferDP L ξ ≤ (2 : ℝ) ^ (-((L : ℝ) / ((K_subexp * (Nat.log 2 L + 1) : ℕ) : ℝ)))) :
    ∀ N : ℕ, ∃ L_N : ℕ, 64 ≤ L_N ∧ ∀ L : ℕ, L_N ≤ L →
      L ^ N < R_subexp L ∧
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ N → swap3Avg L ξ ≤ 1 / (L : ℝ) ^ N := by
  obtain ⟨c₀, hc₀_pos, hspitzer⟩ := spitzer_ballot_k_inv_three_halves_lower_bound
  intro N
  obtain ⟨L_r, _, hLr⟩ := pnzq_pow_lt_r_subexp N
  obtain ⟨L_d, _, hdom⟩ := pnzq_exists_pow2_dominates ((N + 3) * K_subexp)
  let L₁ := max (max L₀ L_r) (max L_d (Nat.ceil (1 / c₀) + 64))
  refine ⟨L₁, le_trans (by omega) (le_trans (le_max_right _ _) (le_max_right _ _)), fun L hL => ?_⟩
  have hL_r : L_r ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hL)
  have hL_0 : L₀ ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hL)
  have hL_d : L_d ≤ L := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
  have hL_c0 : Nat.ceil (1 / c₀) + 64 ≤ L := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
  have hL_pos : 1 ≤ L := by omega
  have hN3_le : (N + 3) * (Nat.log 2 L + 1) * (K_subexp * (Nat.log 2 L + 1)) ≤ L := by
    have hlin : (N + 3) * (Nat.log 2 L + 1) * (K_subexp * (Nat.log 2 L + 1)) =
        ((N + 3) * K_subexp) * (Nat.log 2 L + 1) ^ 2 := by ring
    exact hlin ▸ hdom L hL_d
  have hdiv_rpow : ((N + 3 : ℕ) : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤
      (L : ℝ) / ((K_subexp * (Nat.log 2 L + 1) : ℕ) : ℝ) := by
    have hden_pos : (0 : ℝ) < ((K_subexp * (Nat.log 2 L + 1) : ℕ) : ℝ) := by unfold K_subexp; positivity
    rw [le_div_iff₀ hden_pos]
    exact_mod_cast hN3_le
  refine ⟨hLr L hL_r, fun ξ hξ hdist => ?_⟩
  have hdp_L := hdp L hL_0 ξ hξ (lt_trans hdist (hLr L hL_r))
  have hL_lt : (L : ℝ) ≤ (2 : ℝ) ^ ((Nat.log 2 L + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide) L).le
  have hLN3 : (L : ℝ) ^ (N + 3) ≤ (2 : ℝ) ^ (((N + 3 : ℕ) : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ)) := by
    have h2 : ((2 : ℝ) ^ ((Nat.log 2 L + 1 : ℕ) : ℝ)) ^ (N + 3) =
        (2 : ℝ) ^ (((N + 3 : ℕ) : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]; ring_nf
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hL_lt (N + 3)).trans_eq h2
  have hdp_inv : tiltedTransferDP L ξ ≤ 1 / (L : ℝ) ^ (N + 3) := by
    have h2_le : (2 : ℝ) ^ (-((L : ℝ) / ((K_subexp * (Nat.log 2 L + 1) : ℕ) : ℝ))) ≤
        (2 : ℝ) ^ (-(((N + 3 : ℕ) : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hmul1 : (L : ℝ) ^ (N + 3) * (2 : ℝ) ^ (-(((N + 3 : ℕ) : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ))) ≤ 1 := by
      calc (L : ℝ) ^ (N + 3) * (2 : ℝ) ^ (-(((N + 3 : ℕ) : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ)))
          ≤ (2 : ℝ) ^ (((N + 3 : ℕ) : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ)) *
              (2 : ℝ) ^ (-(((N + 3 : ℕ) : ℝ) * ((Nat.log 2 L + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_right hLN3 (by positivity)
        _ = 1 := by rw [← Real.rpow_add (by norm_num)]; simp
    exact hdp_L.trans (h2_le.trans ((le_div_iff₀' (by positivity : (0 : ℝ) < (L : ℝ) ^ (N + 3))).mpr hmul1))
  have hsp := hspitzer L hL_pos
  have h2H_pos : 0 < (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) := by positivity
  have hB_pos : 0 < ((SwapHypercubeCore.ballotWords L).card : ℝ) := lt_of_lt_of_le (by positivity) hsp
  have hdp_swap : swap3TransferDP L ξ ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (1 / (L : ℝ) ^ (N + 3)) :=
    (swap3TransferDP_le_two_pow_binEntropy_mul_tilted hL_pos ξ).trans (mul_le_mul_of_nonneg_left hdp_inv h2H_pos.le)
  have hlow_inv : (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ ≤
      ((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ))) := by
    rw [inv_eq_one_div, div_le_div_iff₀ hB_pos (by positivity)]
    rw [div_le_iff₀ (show (0 : ℝ) < (L : ℝ) * Real.sqrt (L : ℝ) by positivity)] at hsp
    linarith only [hsp]
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hsq_le : (L : ℝ) * Real.sqrt (L : ℝ) ≤ (L : ℝ) ^ 2 := by
    have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
    nlinarith only [Real.sqrt_nonneg (L : ℝ), Real.mul_self_sqrt hLr_pos.le, h1L]
  have hc0L : 1 / c₀ ≤ (L : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (1 / c₀) ≤ L))
  calc swap3Avg L ξ = swap3TransferDP L ξ * (((SwapHypercubeCore.ballotWords L).card : ℝ))⁻¹ := by
        rw [swap3Avg_eq_transfer_dp, div_eq_mul_inv]
    _ ≤ ((2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * (1 / (L : ℝ) ^ (N + 3))) *
          (((L : ℝ) * Real.sqrt (L : ℝ)) / (c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)))) :=
        mul_le_mul hdp_swap hlow_inv (inv_nonneg.mpr hB_pos.le) (by positivity)
    _ = ((L : ℝ) * Real.sqrt (L : ℝ) / c₀) * (1 / (L : ℝ) ^ (N + 3)) := by field_simp [hc₀_pos.ne', h2H_pos.ne']
    _ ≤ ((L : ℝ) ^ 2 * (L : ℝ)) * (1 / (L : ℝ) ^ (N + 3)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [div_eq_mul_inv, mul_comm _ c₀⁻¹]
        calc c₀⁻¹ * ((L : ℝ) * Real.sqrt (L : ℝ)) = (1 / c₀) * ((L : ℝ) * Real.sqrt (L : ℝ)) := by rw [one_div]
          _ ≤ (L : ℝ) * (L : ℝ) ^ 2 := mul_le_mul hc0L hsq_le (by positivity) (by positivity)
          _ = (L : ℝ) ^ 2 * (L : ℝ) := by ring
    _ = 1 / (L : ℝ) ^ N := by field_simp [hLr_pos.ne']; ring

private lemma pnzq_three_pow_mul_bound {m L : ℕ} (_hm : 1 ≤ m) (hL : 64 ≤ L) :
    L ^ m ≤ 3 ^ (m * (Nat.log 2 L + 1)) ∧ 3 ^ (m * (Nat.log 2 L + 1)) ≤ 3 ^ m * L ^ (2 * m) := by
  obtain ⟨_, h1, h2⟩ := a_poly_bounds hL
  have ha_eq : a_poly L = Nat.log 2 L + 1 := by unfold a_poly; simp [show ¬ (L < 32) by omega]
  rw [ha_eq] at h1 h2
  have hp1 : L ^ m ≤ (3 ^ (Nat.log 2 L + 1)) ^ m := Nat.pow_le_pow_left h1.le m
  have hp2 : (3 ^ (Nat.log 2 L + 1)) ^ m ≤ (3 * L ^ 2) ^ m := Nat.pow_le_pow_left h2 m
  rw [← pow_mul, mul_comm (Nat.log 2 L + 1) m] at hp1 hp2
  rw [mul_pow, ← pow_mul] at hp2
  exact ⟨hp1, hp2⟩

private lemma pnzq_cellTV_super_step {M L a : ℕ} (hM1 : 1 ≤ M) (hL : 64 * 3 ^ (M + 1) ≤ L)
    (hRN : L ^ (7 * M + 10) ≤ 2 ^ L) (ha1 : 1 ≤ a) (hL_3a : L ≤ 3 ^ a)
    (h3a_ub : 3 ^ a ≤ 3 ^ (M + 1) * L ^ (2 * M + 2))
    (havg : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ (6 * M + 9) →
      swap3Avg L ξ ≤ 1 / (L : ℝ) ^ (7 * M + 10)) :
    cellTV a L (ballotProbH 1 1 L) ≤ 6 * (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by
  have hL64 : 64 ≤ L := le_trans (by
    calc 64 = 64 * 1 := (mul_one 64).symm
      _ ≤ 64 * 3 ^ (M + 1) := Nat.mul_le_mul_left 64 (Nat.one_le_pow _ 3 (by decide))) hL
  have hL_pos : 1 ≤ L := by omega
  have hL_pow_pos : ∀ k, 0 < L ^ k := fun k => pow_pos hL_pos k
  let K_exp := 3 * M + 4
  let R := L ^ (6 * M + 9)
  let H := 2 ^ L / L ^ K_exp
  have hLK_le_2L : L ^ K_exp ≤ 2 ^ L :=
    (Nat.pow_le_pow_right hL_pos (by dsimp [K_exp]; omega)).trans hRN
  have hR_le_2L : R ≤ 2 ^ L :=
    (Nat.pow_le_pow_right hL_pos (by omega : 6 * M + 9 ≤ 7 * M + 10)).trans hRN
  have hH1 : 1 ≤ H := (Nat.le_div_iff_mul_le (hL_pow_pos K_exp)).mpr (by simpa using hLK_le_2L)
  have hR2 : 2 ≤ R := le_trans (by decide : 2 ≤ 64) (le_trans hL64 (Nat.le_self_pow (by omega) L))
  have hH_le_box : H * L ^ K_exp ≤ 2 ^ L := Nat.div_mul_le_self _ _
  have h2L_le_2H : 2 ^ L ≤ 2 * H * L ^ K_exp := by
    have hm := Nat.div_add_mod (2 ^ L) (L ^ K_exp)
    have hmod := Nat.mod_lt (2 ^ L) (hL_pow_pos K_exp)
    rw [mul_comm (L ^ K_exp) _] at hm
    have hlt : 2 ^ L ≤ (H + 1) * L ^ K_exp := by
      change H * L ^ K_exp + 2 ^ L % L ^ K_exp = 2 ^ L at hm; nlinarith only [hm, hmod]
    calc 2 ^ L ≤ (H + 1) * L ^ K_exp := hlt
      _ ≤ (2 * H) * L ^ K_exp := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * H * L ^ K_exp := by ring
  have hH_div64 : H ≤ 2 ^ L / 64 := Nat.div_le_div_left
    (le_trans (by norm_num : 64 ≤ 64 ^ 4) (le_trans (Nat.pow_le_pow_left hL64 4)
      (Nat.pow_le_pow_right hL_pos (by dsimp [K_exp]; omega)))) (by decide)
  have hdiv_3a : (2 ^ L + 3 ^ a - 1) / 3 ^ a ≤ 2 ^ L / 64 + 1 := by
    have h3a_64 : 64 ≤ 3 ^ a := le_trans hL64 hL_3a
    exact le_trans (div_add_sub_one_div_le (2 ^ L) (3 ^ a) (by omega))
      (Nat.add_le_add_right (Nat.div_le_div_left h3a_64 (by omega)) 1)
  have hHL : H + (2 ^ L + 3 ^ a - 1) / 3 ^ a + 1 ≤ 2 ^ L := by
    have hL4_le_LK : L ^ 4 ≤ L ^ K_exp := Nat.pow_le_pow_right hL_pos (by dsimp [K_exp]; omega)
    have h256 : 256 ≤ 2 ^ L := le_trans (by norm_num : 256 ≤ 64 ^ 4)
      (le_trans (Nat.pow_le_pow_left hL64 4) (hL4_le_LK.trans hLK_le_2L))
    omega
  have hcell := ballot_cellTV_le_swap3Avg ha1 hH1 hR2 hR_le_2L hHL (sum_ballotLiftIndH_one_pos L)
    (1 / (L : ℝ) ^ (7 * M + 10)) (by positivity) havg
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  have hLr_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
  have h3aR : (3 ^ a : ℝ) ≤ (3 : ℝ) ^ (M + 1) * (L : ℝ) ^ (2 * M + 2) := by exact_mod_cast h3a_ub
  have hdiv_pow : (L : ℝ) ^ (2 * M + 2) / (L : ℝ) ^ (3 * M + 4) ≤ 1 / (L : ℝ) ^ M := by
    have heq : (L : ℝ) ^ (3 * M + 4) = (L : ℝ) ^ (2 * M + 2) * (L : ℝ) ^ (M + 2) := by
      rw [← pow_add, show 2 * M + 2 + (M + 2) = 3 * M + 4 by omega]
    rw [heq, div_mul_eq_div_div, div_self (by positivity), one_div, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hLr_ge1 (by omega))
  have ht1 : ((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) ≤ (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by
    have hH_div : (H : ℝ) / (2 ^ L : ℝ) ≤ 1 / (L : ℝ) ^ (3 * M + 4) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (H : ℝ) * (L : ℝ) ^ (3 * M + 4) ≤ (2 : ℝ) ^ L := by exact_mod_cast hH_le_box
        _ = 1 * (2 : ℝ) ^ L := (one_mul _).symm
    calc ((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) = (3 ^ a : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) := by ring
      _ ≤ ((3 : ℝ) ^ (M + 1) * (L : ℝ) ^ (2 * M + 2)) * (1 / (L : ℝ) ^ (3 * M + 4)) :=
          mul_le_mul h3aR hH_div (by positivity) (by positivity)
      _ = (3 : ℝ) ^ (M + 1) * ((L : ℝ) ^ (2 * M + 2) / (L : ℝ) ^ (3 * M + 4)) := by ring
      _ ≤ (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by
          rw [← mul_one_div ((3 : ℝ) ^ (M + 1))]
          exact mul_le_mul_of_nonneg_left hdiv_pow (by positivity)
  have ht2 : ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ)) ≤ (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by
    have h1 : (1 : ℝ) / (2 ^ L : ℝ) ≤ 1 / (L : ℝ) ^ (3 * M + 4) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hLK_le_2L)
    have hhalf_le : (3 ^ a : ℝ) / 2 ≤ (3 ^ a : ℝ) := by linarith only [show (0 : ℝ) ≤ (3 ^ a : ℝ) by positivity]
    calc ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ)) ≤ (3 ^ a : ℝ) * (1 / (L : ℝ) ^ (3 * M + 4)) :=
          mul_le_mul hhalf_le h1 (by positivity) (by positivity)
      _ ≤ ((3 : ℝ) ^ (M + 1) * (L : ℝ) ^ (2 * M + 2)) * (1 / (L : ℝ) ^ (3 * M + 4)) :=
          mul_le_mul_of_nonneg_right h3aR (by positivity)
      _ = (3 : ℝ) ^ (M + 1) * ((L : ℝ) ^ (2 * M + 2) / (L : ℝ) ^ (3 * M + 4)) := by ring
      _ ≤ (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by
          rw [← mul_one_div ((3 : ℝ) ^ (M + 1))]
          exact mul_le_mul_of_nonneg_left hdiv_pow (by positivity)
  have ht3 : ((3 ^ a : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) ≤ (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by
    have h2L_HR : (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)) ≤ 2 / (L : ℝ) ^ (3 * M + 5) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (2 : ℝ) ^ L ≤ 2 * (H : ℝ) * (L : ℝ) ^ (3 * M + 4) := by exact_mod_cast h2L_le_2H
      have hR_eq : (R : ℝ) = (L : ℝ) ^ (3 * M + 4) * (L : ℝ) ^ (3 * M + 5) := by
        dsimp [R]; push_cast; rw [← pow_add, show 3 * M + 4 + (3 * M + 5) = 6 * M + 9 by omega]
      rw [hR_eq]
      calc (2 : ℝ) ^ L * (L : ℝ) ^ (3 * M + 5)
          ≤ (2 * (H : ℝ) * (L : ℝ) ^ (3 * M + 4)) * (L : ℝ) ^ (3 * M + 5) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 2 * ((H : ℝ) * ((L : ℝ) ^ (3 * M + 4) * (L : ℝ) ^ (3 * M + 5))) := by ring
    have hdiv2 : (L : ℝ) ^ (2 * M + 2) / (L : ℝ) ^ (3 * M + 5) ≤ 1 / (L : ℝ) ^ M := by
      have heq : (L : ℝ) ^ (3 * M + 5) = (L : ℝ) ^ (2 * M + 2) * (L : ℝ) ^ (M + 3) := by
        rw [← pow_add, show 2 * M + 2 + (M + 3) = 3 * M + 5 by omega]
      rw [heq, div_mul_eq_div_div, div_self (by positivity), one_div, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hLr_ge1 (by omega))
    calc ((3 ^ a : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)))
        ≤ (((3 : ℝ) ^ (M + 1) * (L : ℝ) ^ (2 * M + 2)) / 2) * (2 / (L : ℝ) ^ (3 * M + 5)) :=
          mul_le_mul (by linarith) h2L_HR (by positivity) (by positivity)
      _ = (3 : ℝ) ^ (M + 1) * ((L : ℝ) ^ (2 * M + 2) / (L : ℝ) ^ (3 * M + 5)) := by ring
      _ ≤ (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by
          rw [← mul_one_div ((3 : ℝ) ^ (M + 1))]
          exact mul_le_mul_of_nonneg_left hdiv2 (by positivity)
  have ht4_fac : 1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) ≤ 2 := by
    have hH2 : (H : ℝ) + 1 ≤ 2 * (H : ℝ) := by exact_mod_cast (by omega : H + 1 ≤ 2 * H)
    have hH_L : (H : ℝ) * (L : ℝ) ^ (3 * M + 4) ≤ (2 : ℝ) ^ L := by exact_mod_cast hH_le_box
    have h2_3M : 2 * (3 : ℝ) ^ (M + 1) ≤ (L : ℝ) := by
      have h1 : 2 * 3 ^ (M + 1) ≤ 64 * 3 ^ (M + 1) := by omega
      exact_mod_cast h1.trans hL
    have hL_pow_M : 2 * (3 : ℝ) ^ (M + 1) ≤ (L : ℝ) ^ (M + 2) :=
      h2_3M.trans (by
        calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
          _ ≤ (L : ℝ) ^ (M + 2) := pow_le_pow_right₀ hLr_ge1 (by omega))
    have hnum_le : (3 ^ a : ℝ) * ((H : ℝ) + 1) ≤ (2 ^ L : ℝ) := by
      calc (3 ^ a : ℝ) * ((H : ℝ) + 1) ≤ ((3 : ℝ) ^ (M + 1) * (L : ℝ) ^ (2 * M + 2)) * (2 * (H : ℝ)) :=
            mul_le_mul h3aR hH2 (by positivity) (by positivity)
        _ = (2 * (3 : ℝ) ^ (M + 1)) * ((L : ℝ) ^ (2 * M + 2) * (H : ℝ)) := by ring
        _ ≤ (L : ℝ) ^ (M + 2) * ((L : ℝ) ^ (2 * M + 2) * (H : ℝ)) :=
            mul_le_mul_of_nonneg_right hL_pow_M (by positivity)
        _ = (H : ℝ) * ((L : ℝ) ^ (2 * M + 2) * (L : ℝ) ^ (M + 2)) := by ring
        _ = (H : ℝ) * (L : ℝ) ^ (3 * M + 4) := by
            rw [← pow_add, show 2 * M + 2 + (M + 2) = 3 * M + 4 by omega]
        _ ≤ (2 ^ L : ℝ) := hH_L
    linarith [(div_le_one (by positivity : (0 : ℝ) < (2 ^ L : ℝ))).mpr hnum_le]
  have ht4 : (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * (1 / (L : ℝ) ^ (7 * M + 10)) ≤
      2 * (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by
    have hR1 : (R : ℝ) * (1 / (L : ℝ) ^ (7 * M + 10)) = 1 / (L : ℝ) ^ (M + 1) := by
      dsimp [R]; push_cast
      have h7 : (L : ℝ) ^ (7 * M + 10) = (L : ℝ) ^ (6 * M + 9) * (L : ℝ) ^ (M + 1) := by
        rw [← pow_add, show 6 * M + 9 + (M + 1) = 7 * M + 10 by omega]
      rw [h7, mul_one_div]; field_simp [hLr_pos.ne']
    have h1L_M : 1 / (L : ℝ) ^ (M + 1) ≤ (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by
      have h13 : (1 : ℝ) ≤ (3 : ℝ) ^ (M + 1) := by exact_mod_cast Nat.one_le_pow (M + 1) 3 (by decide)
      calc 1 / (L : ℝ) ^ (M + 1) ≤ 1 / (L : ℝ) ^ M :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hLr_ge1 (Nat.le_succ M))
        _ ≤ (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := div_le_div_of_nonneg_right h13 (by positivity)
    calc (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * (1 / (L : ℝ) ^ (7 * M + 10))
        = (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * ((R : ℝ) * (1 / (L : ℝ) ^ (7 * M + 10))) := by ring
      _ ≤ 2 * (1 / (L : ℝ) ^ (M + 1)) := by rw [hR1]; exact mul_le_mul_of_nonneg_right ht4_fac (by positivity)
      _ ≤ 2 * ((3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M) := mul_le_mul_of_nonneg_left h1L_M (by norm_num)
      _ = 2 * (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by ring
  have hsplit : ((3 ^ a : ℝ) / 2) *
        (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) =
      ((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) +
        ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ)) +
        ((3 ^ a : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) := by ring
  rw [hsplit] at hcell
  have hsum6 : (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M + (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M +
      (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M + 2 * (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M ≤
      6 * (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by
    have hnn3 : (0 : ℝ) ≤ (3 : ℝ) ^ (M + 1) := by positivity
    have hnum : (3 : ℝ) ^ (M + 1) + (3 : ℝ) ^ (M + 1) + (3 : ℝ) ^ (M + 1) + 2 * (3 : ℝ) ^ (M + 1) ≤
        6 * (3 : ℝ) ^ (M + 1) := by linarith only [hnn3]
    rw [← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  linarith only [hcell, ht1, ht2, ht3, ht4, hsum6]

private lemma pnzq_wrap_poly_tail {A M L_cut : ℕ} {C_tail C_A : ℝ} (hMA : A ≤ M) (hCA : 0 < C_A)
    (htail_le : C_tail ≤ C_A) (g : ℕ → ℝ) (hg_nn : ∀ L : ℕ, 2 ≤ L → 0 ≤ g L)
    (htail_g : ∀ L : ℕ, L_cut ≤ L → g L ≤ C_tail / (L : ℝ) ^ M)
    (hpref_le : ∑ L ∈ Finset.Ico 2 L_cut, (L : ℝ) ^ M * g L ≤ C_A) :
    ∀ L : ℕ, 2 ≤ L → g L ≤ C_A * (L : ℝ) ^ (-(A : ℝ)) := by
  intro L hL
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLr_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hpow_neg : (L : ℝ) ^ (-(M : ℝ)) ≤ (L : ℝ) ^ (-(A : ℝ)) := by
    rw [Real.rpow_neg hLr_pos.le, Real.rpow_neg hLr_pos.le, Real.rpow_natCast, Real.rpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hLr_ge1 hMA)
  have hg_M : g L ≤ C_A / (L : ℝ) ^ M := by
    by_cases hcut : L_cut ≤ L
    · exact (htail_g L hcut).trans (div_le_div_of_nonneg_right htail_le (by positivity))
    · have hsingle : (L : ℝ) ^ M * g L ≤ ∑ j ∈ Finset.Ico 2 L_cut, (j : ℝ) ^ M * g j :=
        Finset.single_le_sum (fun j hj => mul_nonneg (by positivity) (hg_nn j (Finset.mem_Ico.mp hj).1))
          (Finset.mem_Ico.mpr ⟨hL, Nat.lt_of_not_ge hcut⟩)
      exact (le_div_iff₀ (by positivity : (0 : ℝ) < (L : ℝ) ^ M)).mpr
        (by rw [mul_comm]; exact hsingle.trans hpref_le)
  calc g L ≤ C_A / (L : ℝ) ^ M := hg_M
    _ = C_A * (L : ℝ) ^ (-(M : ℝ)) := by rw [Real.rpow_neg hLr_pos.le, Real.rpow_natCast, div_eq_mul_inv]
    _ ≤ C_A * (L : ℝ) ^ (-(A : ℝ)) := mul_le_mul_of_nonneg_left hpow_neg hCA.le

private lemma pnzq_log_cutoff_subexp_dp (hbud : LogCutoffNonZeroQDeepLadderBudget) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_subexp L →
      tiltedTransferDP L ξ ≤ (2 : ℝ) ^ (-((L : ℝ) / ((K_subexp * (Nat.log 2 L + 1) : ℕ) : ℝ))) := by
  rcases hbud with ⟨L₀, hL₀⟩
  obtain ⟨L_dom, hLdom64, hdom⟩ := pnzq_exists_pow2_dominates (210000000 * 7)
  refine ⟨max L₀ L_dom, fun L hL ξ hξ hdist => ?_⟩
  have hL_d : L_dom ≤ L := le_trans (le_max_right _ _) hL
  have hL1 : 1 ≤ L := le_trans (by omega : 1 ≤ 64) (hLdom64.trans hL_d)
  let M_w := 7 * (Nat.log 2 L + 1)
  let Kc := K_subexp * (Nat.log 2 L + 1)
  have hL_big : 30000000 * M_w ≤ L := by
    have h1 : 30000000 * M_w ≤ 210000000 * 7 * (Nat.log 2 L + 1) ^ 2 := by
      dsimp [M_w]; nlinarith only [Nat.le_add_left 1 (Nat.log 2 L)]
    exact h1.trans (hdom L hL_d)
  have hW_le : W_log L + 6 ≤ M_w := by
    have h32 : 2 ^ Nat.log 3 L ≤ L := (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (Nat.pow_log_le_self 3 (by omega))
    have hlog32 : Nat.log 3 L ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide : 1 < 2) h32
    unfold W_log; dsimp [M_w]; omega
  have hdist_eq : 4 * K_subexp * (Nat.log 2 L + 1) = 4 * Kc := by dsimp [Kc]; ring
  have hdist_half : circDist L ξ < 2 ^ (L / 2) := by
    have hle : L / (4 * Kc) ≤ L / 2 := Nat.div_le_div_left (by dsimp [Kc]; unfold K_subexp; omega) (by decide)
    have hpow : R_subexp L ≤ 2 ^ (L / 2) := by
      unfold R_subexp; rw [hdist_eq]; exact Nat.pow_le_pow_right (by decide) hle
    exact lt_of_lt_of_le hdist hpow
  have hlog3 : Nat.log 3 (circDist L ξ) ≤ L / 48 := by
    by_cases hcd0 : circDist L ξ = 0
    · simp [hcd0]
    · have h2 : circDist L ξ < 2 ^ (L / (4 * Kc)) := by unfold R_subexp at hdist; rw [hdist_eq] at hdist; exact hdist
      have hlog2 : Nat.log 2 (circDist L ξ) ≤ L / (4 * Kc) := by
        by_contra hgt
        have hp2 : 2 ^ (L / (4 * Kc)) ≤ circDist L ξ :=
          (Nat.pow_le_pow_right (by decide) (by omega : L / (4 * Kc) ≤ Nat.log 2 (circDist L ξ))).trans
            (Nat.pow_log_le_self 2 hcd0)
        omega
      have h32 : 2 ^ (Nat.log 3 (circDist L ξ)) ≤ circDist L ξ :=
        (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans (Nat.pow_log_le_self 3 hcd0)
      have hkc48 : 48 ≤ 4 * Kc := by dsimp [Kc]; unfold K_subexp; omega
      exact (Nat.le_log_of_pow_le (by decide : 1 < 2) h32).trans (hlog2.trans (Nat.div_le_div_left hkc48 (by decide)))
  have hR_ge : 8 * (L / Kc + 2) ≤ L / 6 := by
    have hkc26 : 26000000 ≤ Kc := by dsimp [Kc]; unfold K_subexp; omega
    have hdiv_le : L / Kc ≤ L / 26000000 := Nat.div_le_div_left hkc26 (by decide)
    omega
  have hKc_ge : 26000000 * M_w ≤ Kc := by dsimp [M_w, Kc]; unfold K_subexp; omega
  have hgr := pnzq_tilted_dp_of_greedy (by dsimp [Kc]; unfold K_subexp; omega) hR_ge ξ fun ω h3R =>
    pnzq_greedy_from_tel ξ hξ hdist_half hlog3 hW_le (by dsimp [M_w]; omega) hKc_ge hL_big ω
      (hL₀ L (le_trans (le_max_left _ _) hL) ξ hξ hdist ω) h3R
  have hexp_eq : -(1 / (Kc : ℝ) * (L : ℝ)) = -((L : ℝ) / ((K_subexp * (Nat.log 2 L + 1) : ℕ) : ℝ)) := by
    dsimp [Kc]; ring
  exact hexp_eq ▸ hgr

lemma swap3Avg_poly_band_closes_super_A_cellTV_and_w1
    (hpoly_avg : ∀ N : ℕ, ∃ L_N : ℕ, 64 ≤ L_N ∧ ∀ L : ℕ, L_N ≤ L →
      L ^ N ≤ 2 ^ L ∧
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ N → swap3Avg L ξ ≤ 1 / (L : ℝ) ^ N) :
    ∀ A : ℕ, ∃ C_A : ℝ, 0 < C_A ∧
      (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ))) ∧
      (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ))) := by
  intro A
  let M := max 1 A
  have hM1 : 1 ≤ M := le_max_left 1 A
  have hMA : A ≤ M := le_max_right 1 A
  let N := 7 * M + 10
  obtain ⟨L_N, _, hLN⟩ := hpoly_avg N
  let L_cut := max L_N (64 * 3 ^ (M + 1))
  let C_tail : ℝ := 9 * (3 : ℝ) ^ (M + 1)
  let C_pref_cell : ℝ := ∑ L ∈ Finset.Ico 2 L_cut, (L : ℝ) ^ M * cellTV (a_poly L) L (ballotProbH 1 1 L)
  let C_pref_w1 : ℝ := ∑ L ∈ Finset.Ico 2 L_cut, (L : ℝ) ^ M * w1Dist L (ballotProbH 1 1 L)
  let C_A : ℝ := max C_tail (max C_pref_cell C_pref_w1) + 1
  have hCA_pos : 0 < C_A := by positivity
  have htail : ∀ L : ℕ, L_cut ≤ L →
      cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_tail / (L : ℝ) ^ M ∧
      w1Dist L (ballotProbH 1 1 L) ≤ C_tail / (L : ℝ) ^ M := by
    intro L hL
    have hL_N : L_N ≤ L := le_trans (le_max_left _ _) hL
    have hL_3M : 64 * 3 ^ (M + 1) ≤ L := le_trans (le_max_right _ _) hL
    have hL64 : 64 ≤ L := le_trans (by
      calc 64 = 64 * 1 := (mul_one 64).symm
        _ ≤ 64 * 3 ^ (M + 1) := Nat.mul_le_mul_left 64 (Nat.one_le_pow _ 3 (by decide))) hL_3M
    have hL_pos : 1 ≤ L := by omega
    have hRN : L ^ (7 * M + 10) ≤ 2 ^ L := (hLN L hL_N).1
    have havg_R : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ (6 * M + 9) →
        swap3Avg L ξ ≤ 1 / (L : ℝ) ^ (7 * M + 10) := fun ξ hne hd =>
      (hLN L hL_N).2 ξ hne (lt_of_lt_of_le hd (Nat.pow_le_pow_right hL_pos (by omega)))
    obtain ⟨ha1_p, hL3a_p, h3a_p⟩ := a_poly_bounds hL64
    have h_p3 : 3 ^ 1 ≤ 3 ^ (M + 1) := Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ M + 1)
    have h_pL : L ^ 2 ≤ L ^ (2 * M + 2) := Nat.pow_le_pow_right hL_pos (by omega : 2 ≤ 2 * M + 2)
    have h3a_p' : 3 ^ a_poly L ≤ 3 ^ (M + 1) * L ^ (2 * M + 2) :=
      h3a_p.trans (by simpa using Nat.mul_le_mul h_p3 h_pL)
    have hcell_p := pnzq_cellTV_super_step hM1 hL_3M hRN ha1_p hL3a_p.le h3a_p' havg_R
    let a_w := (M + 1) * (Nat.log 2 L + 1)
    have ha_w1 : 1 ≤ a_w := Nat.mul_pos (by omega) (Nat.succ_pos _)
    obtain ⟨hL_3aw, h3aw_ub⟩ := pnzq_three_pow_mul_bound (by omega : 1 ≤ M + 1) hL64
    have hL_aw' : L ≤ 3 ^ a_w := (Nat.le_self_pow (by omega : M + 1 ≠ 0) L).trans hL_3aw
    have h3aw_ub' : 3 ^ a_w ≤ 3 ^ (M + 1) * L ^ (2 * M + 2) := by
      simpa [a_w, show 2 * (M + 1) = 2 * M + 2 by ring] using h3aw_ub
    have hcell_w := pnzq_cellTV_super_step hM1 hL_3M hRN ha_w1 hL_aw' h3aw_ub' havg_R
    have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
    have hw1_1 := w1Dist_le_cell_mesh_add_w1CellDist a_w L hwL
    have hw1_2 := w1CellDist_le_cellTV (a := a_w) hwL
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hLr_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_pos
    have h2_3aw : 2 / (3 ^ a_w : ℝ) ≤ 2 * (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by
      have hLM : (L : ℝ) ^ M ≤ (3 ^ a_w : ℝ) := by
        exact_mod_cast (Nat.pow_le_pow_right hL_pos (by omega : M ≤ M + 1)).trans hL_3aw
      calc 2 / (3 ^ a_w : ℝ) ≤ 2 / (L : ℝ) ^ M := div_le_div_of_nonneg_left (by norm_num) (by positivity) hLM
        _ ≤ 2 * (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M :=
            div_le_div_of_nonneg_right (by
              have h31 : (1 : ℝ) ≤ (3 : ℝ) ^ (M + 1) := by exact_mod_cast Nat.one_le_pow (M + 1) 3 (by decide)
              linarith) (by positivity)
    have h3aw_2L : (3 ^ a_w : ℝ) / (2 ^ L : ℝ) ≤ (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by
      have h3aR : (3 ^ a_w : ℝ) ≤ (3 : ℝ) ^ (M + 1) * (L : ℝ) ^ (2 * M + 2) := by exact_mod_cast h3aw_ub'
      have hL3M_2L : L ^ (3 * M + 4) ≤ 2 ^ L :=
        (Nat.pow_le_pow_right hL_pos (by omega : 3 * M + 4 ≤ 7 * M + 10)).trans hRN
      have heq : (L : ℝ) ^ (3 * M + 4) = (L : ℝ) ^ (2 * M + 2) * (L : ℝ) ^ (M + 2) := by
        rw [← pow_add, show 2 * M + 2 + (M + 2) = 3 * M + 4 by omega]
      have hdpow : (L : ℝ) ^ (2 * M + 2) / (L : ℝ) ^ (3 * M + 4) ≤ 1 / (L : ℝ) ^ M := by
        rw [heq, div_mul_eq_div_div, div_self (by positivity), one_div, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hLr_ge1 (by omega))
      calc (3 ^ a_w : ℝ) / (2 ^ L : ℝ)
          ≤ ((3 : ℝ) ^ (M + 1) * (L : ℝ) ^ (2 * M + 2)) / (L : ℝ) ^ (3 * M + 4) :=
            div_le_div₀ (by positivity) h3aR (by positivity) (by exact_mod_cast hL3M_2L)
        _ = (3 : ℝ) ^ (M + 1) * ((L : ℝ) ^ (2 * M + 2) / (L : ℝ) ^ (3 * M + 4)) := by ring
        _ ≤ (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M := by
            rw [← mul_one_div ((3 : ℝ) ^ (M + 1))]
            exact mul_le_mul_of_nonneg_left hdpow (by positivity)
    refine ⟨hcell_p.trans (div_le_div_of_nonneg_right
        (by dsimp [C_tail]; linarith only [show (0 : ℝ) ≤ (3 : ℝ) ^ (M + 1) by positivity]) (by positivity)), ?_⟩
    have htwo_le : (6 : ℝ) * (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M +
        2 * (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M +
        (3 : ℝ) ^ (M + 1) / (L : ℝ) ^ M = C_tail / (L : ℝ) ^ M := by
      dsimp [C_tail]; ring
    linarith only [hw1_1, hw1_2, hcell_w, h2_3aw, h3aw_2L, htwo_le]
  refine ⟨C_A, hCA_pos, ?_, ?_⟩
  · exact pnzq_wrap_poly_tail hMA hCA_pos (by dsimp [C_A]; linarith [le_max_left C_tail (max C_pref_cell C_pref_w1)])
      (fun L => cellTV (a_poly L) L (ballotProbH 1 1 L)) (fun L _ => cellTV_nonneg _ _ _)
      (fun L hL => (htail L hL).1)
      (by dsimp [C_A]; linarith [le_max_left C_pref_cell C_pref_w1, le_max_right C_tail (max C_pref_cell C_pref_w1)])
  · exact pnzq_wrap_poly_tail hMA hCA_pos (by dsimp [C_A]; linarith [le_max_left C_tail (max C_pref_cell C_pref_w1)])
      (fun L => w1Dist L (ballotProbH 1 1 L)) (fun L _ => w1Dist_nonneg L _)
      (fun L hL => (htail L hL).2)
      (by dsimp [C_A]; linarith [le_max_right C_pref_cell C_pref_w1, le_max_right C_tail (max C_pref_cell C_pref_w1)])

/-- **Logarithmic-Cutoff Super-Polynomial Bridge 1 Closure (`Track 40A`, `W_log = 2 log₃ L + 1`):**
Unconditionally derives from `LogCutoffNonZeroQDeepLadderBudget`:
1. Sub-exponential Fourier contraction `2^(-L / (K_subexp * (Nat.log 2 L + 1)))` across `circDist L ξ < R_subexp L`;
2. Arbitrary-degree super-polynomial decay `O(L^(-A))` (`∀ A : ℕ`) for BOTH `cellTV (a_poly L)` and `w1Dist`;
3. Unconditional-form Post-Meander `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` shell sparsity. -/
theorem log_cutoff_nonzero_q_budget_closes_superpoly_bridge1
    (hbud : LogCutoffNonZeroQDeepLadderBudget) :
    (∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_subexp L →
      tiltedTransferDP L ξ ≤ (2 : ℝ) ^ (-((L : ℝ) / ((K_subexp * (Nat.log 2 L + 1) : ℕ) : ℝ)))) ∧
    (∀ A : ℕ, ∃ C_A : ℝ, 0 < C_A ∧
      (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ))) ∧
      (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ)))) ∧
    (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotLiftIndH 1 1 (K + M) x ≤
        (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
          (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  obtain ⟨L_sub, hdp⟩ := pnzq_log_cutoff_subexp_dp hbud
  have hpoly_avg := pnzq_swap3Avg_poly_of_subexp hdp
  have hsuper_A := swap3Avg_poly_band_closes_super_A_cellTV_and_w1 fun N => by
    obtain ⟨L_N, h64, hLN⟩ := hpoly_avg N
    refine ⟨L_N, h64, fun L hL => ⟨(le_of_lt (hLN L hL).1).trans ?_, (hLN L hL).2⟩⟩
    unfold R_subexp
    exact Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  refine ⟨⟨L_sub, hdp⟩, hsuper_A, ?_⟩
  obtain ⟨L_9, _, hL9⟩ := hpoly_avg 9
  rcases poly_band_closes_of_swap3Avg_inv_nine (by norm_num) (max L_9 1) (fun L hL ξ hξ hdist =>
    (hL9 L (le_trans (le_max_left _ _) hL)).2 ξ hξ (lt_of_lt_of_le hdist
      (Nat.pow_le_pow_right (le_trans (le_max_right _ _) hL) (by decide : 8 ≤ 9)))) with
    ⟨_, _, _, _, hspitz⟩
  exact hspitz

end CollatzAnalytic.PathConstrainedNonZeroQBridge1Core

-- APAF Bioinformatics | PathConstrainedNonZeroQBridge1Core.lean | Approved | 2026-12-13

