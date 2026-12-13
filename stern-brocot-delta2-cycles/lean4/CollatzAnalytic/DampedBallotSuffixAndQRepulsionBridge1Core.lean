/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DampedBallotSuffixBridge1Base

/-!
# Parametric `L^(-(1 + 5δ))` Bridge 1 Closure, Same-Slice `q`-Repulsion, & `(log L)^(-γ)` Rate (`Track 46A` Part 2)

Builds on `DampedBallotSuffixBridge1Base`:

1. **`a_poly_eps`, `PolyBandSliceMassDecay`, & `poly_band_slice_mass_decay_closes_bridge1`:**
   Collapses Campaign 45's `O(L^(-4))` (`circDist < L^2`) requirement down to arbitrarily small
   polynomial excess `tiltedSliceMass L ξ (L / 6) ≤ C / L^(1 + 5δ)` on `circDist L ξ < L^(4δ)`
   (`0 < δ ≤ 1 / 2`), closing `swap3Avg`, `cellTV (a_poly_eps δ L)`, `w1Dist`, and Post-Meander
   `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` shell sparsity.
2. **`same_slice_q_repulsion_and_strip_domination`:**
   Proves unconditionally that on any slice `r < L / 6`, two depth-`≥ T` states `a₁ < a₂ ≤ 3 * r`
   either lie on the exact same `q`-ladder (`s₁ = 3^(a₂ - a₁) * s₂`) or satisfy `80 * 2^T ≤ 3^(a₂ - a₁)`.
3. **`unconditional_poly_band_explicit_inv_log_decay`:**
   Extracts an explicit quantitative decay rate `tiltedTransferDP L ξ ≤ C / (Real.log L)^γ`
   (`γ > 0`) unconditionally across every polynomial band `0 < circDist L ξ < L^D`.
-/

namespace CollatzAnalytic.DampedBallotSuffixAndQRepulsionBridge1Core

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic CollatzAnalytic.BilinearCarryConvolutionEnergy CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore
open CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore
open CollatzAnalytic.LadderLockPathAndZ3DualityBase CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore
open CollatzAnalytic.PathConstrainedNonZeroQBase CollatzAnalytic.PathConstrainedNonZeroQBridge1Core
open CollatzAnalytic.CramerBinomialFourthMomentEscapeBase CollatzAnalytic.DiffusiveGamblersRuinBridge1Core
open CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase CollatzAnalytic.DualClockAlmostLinearBridge1Core
open CollatzAnalytic.DeterministicThreeFreeExhaustionBase CollatzAnalytic.ABCBridge1ReductionCore
open CollatzAnalytic.LadderRepulsionAntiReentryAndTinyGapABCCore CollatzAnalytic.GeometricBlockUnconditionalBridge1Core
open CollatzAnalytic.DampedBallotSuffixBridge1Base

/-! ## 1. Parametric `a_δ(L)` Bridge 1 Threshold Collapse (`L^(-4) → L^(-(1 + 5δ))`) -/

/-- Parametric depth function `a_δ(L) = max 1 (Nat.log 3 (Nat.floor (L ^ δ)))`. -/
noncomputable def a_poly_eps (δ : ℝ) (L : ℕ) : ℕ :=
  max 1 (Nat.log 3 (Nat.floor ((L : ℝ) ^ δ)))

/-- Arbitrarily small polynomial excess decay on `tiltedSliceMass`:
`tiltedSliceMass L ξ (L / 6) ≤ C / L^(1 + 5δ)` for `0 < (circDist L ξ : ℝ) < L^(4δ)`. -/
def PolyBandSliceMassDecay (δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 →
    ((circDist L ξ : ℝ)) < (L : ℝ) ^ (4 * δ) →
      tiltedSliceMass L ξ (L / 6) ≤ C / (L : ℝ) ^ (1 + 5 * δ)

private lemma pbsmd_combine_bounds {δ C_avg ε : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hε_nn : 0 ≤ ε) {L a R Q H : ℕ} (hL64 : 64 ≤ L) (hQpos : 0 < Q) (hRpos : 0 < R)
    (hH1 : 1 ≤ H) (h4_le_Ldel : (4 : ℝ) ≤ (L : ℝ) ^ δ)
    (h3a_le : (3 ^ a : ℝ) ≤ (L : ℝ) ^ δ)
    (hLdel_le_3a : (L : ℝ) ^ δ ≤ 3 * (3 ^ a : ℝ))
    (hQ_le : (Q : ℝ) ≤ (L : ℝ) ^ (2 * δ))
    (hL2d_Q : (L : ℝ) ^ (2 * δ) ≤ 2 * (Q : ℝ))
    (hL4_R : (L : ℝ) ^ (4 * δ) ≤ 2 * (R : ℝ))
    (hHQ_mul : H * Q ≤ 2 ^ L) (h2L_HQ : 2 ^ L ≤ 2 * H * Q)
    (hRe : (R : ℝ) * ε ≤ C_avg * (L : ℝ) ^ (-δ))
    (hcell : cellTV a L (ballotProbH 1 1 L) ≤
      ((3 ^ a : ℝ) / 2) *
          (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) +
        (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε) :
    2 / (3 ^ a : ℝ) + cellTV a L (ballotProbH 1 1 L) + (3 ^ a : ℝ) / (2 ^ L : ℝ) ≤
      (20 + 2 * C_avg) * (L : ℝ) ^ (-δ) := by
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLr1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have hL8 : L ^ 8 ≤ 2 ^ L := pow_eight_le_two_pow_of_ge64 L hL64
  have hL2_nat : L ^ 2 ≤ 2 ^ L := le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 8)) hL8
  have hneg_del : (L : ℝ) ^ (-δ) = ((L : ℝ) ^ δ)⁻¹ := Real.rpow_neg hLr_pos.le δ
  have hLd_pos : 0 < (L : ℝ) ^ δ := Real.rpow_pos_of_pos hLr_pos δ
  have hL2d_pos : 0 < (L : ℝ) ^ (2 * δ) := Real.rpow_pos_of_pos hLr_pos (2 * δ)
  have hL2d_eq : (L : ℝ) ^ (2 * δ) = (L : ℝ) ^ δ * (L : ℝ) ^ δ := by rw [← Real.rpow_add hLr_pos]; congr 1; ring
  have hL4d_eq : (L : ℝ) ^ (4 * δ) = (L : ℝ) ^ (2 * δ) * (L : ℝ) ^ (2 * δ) := by
    rw [← Real.rpow_add hLr_pos]; congr 1; ring
  have ht1 : 2 / (3 ^ a : ℝ) ≤ 6 * (L : ℝ) ^ (-δ) := by
    rw [hneg_del, div_le_iff₀ (by positivity)]
    have hdiv : 1 / 3 ≤ (3 ^ a : ℝ) / (L : ℝ) ^ δ := (div_le_div_iff₀ (by norm_num) hLd_pos).mpr (by linarith)
    calc (2 : ℝ) = 6 * (1 / 3) := by ring
      _ ≤ 6 * ((3 ^ a : ℝ) / (L : ℝ) ^ δ) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
      _ = 6 * ((L : ℝ) ^ δ)⁻¹ * (3 ^ a : ℝ) := by ring
  have hLdel_le_2L : (L : ℝ) ^ (2 * δ) ≤ (2 : ℝ) ^ L :=
    (Real.rpow_le_rpow_of_exponent_le hLr1 (by linarith : 2 * δ ≤ 2)).trans (by exact_mod_cast hL2_nat)
  have ht2 : (3 ^ a : ℝ) / (2 ^ L : ℝ) ≤ (L : ℝ) ^ (-δ) := by
    rw [hneg_del]
    calc (3 ^ a : ℝ) / (2 ^ L : ℝ) ≤ (L : ℝ) ^ δ / (L : ℝ) ^ (2 * δ) :=
          div_le_div₀ hLd_pos.le h3a_le hL2d_pos hLdel_le_2L
      _ = ((L : ℝ) ^ δ)⁻¹ := by rw [hL2d_eq]; field_simp [hLd_pos.ne']
  have ht3a : ((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) ≤ 2 * (L : ℝ) ^ (-δ) := by
    have hH_div : (H : ℝ) / (2 ^ L : ℝ) ≤ 2 / (L : ℝ) ^ (2 * δ) := by
      have hHQ_r : (H : ℝ) * (Q : ℝ) ≤ (2 ^ L : ℝ) := by exact_mod_cast hHQ_mul
      have h1 : (H : ℝ) / (2 ^ L : ℝ) ≤ 1 / (Q : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast hQpos)]; linarith
      have h2 : 1 / (Q : ℝ) ≤ 2 / (L : ℝ) ^ (2 * δ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast hQpos) hL2d_pos]; linarith
      exact h1.trans h2
    calc ((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) = (3 ^ a : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) := by ring
      _ ≤ (L : ℝ) ^ δ * (2 / (L : ℝ) ^ (2 * δ)) := mul_le_mul h3a_le hH_div (by positivity) hLd_pos.le
      _ = 2 * ((L : ℝ) ^ δ)⁻¹ := by rw [hL2d_eq]; field_simp [hLd_pos.ne']
      _ = 2 * (L : ℝ) ^ (-δ) := by rw [hneg_del]
  have ht3b : ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ)) ≤ (L : ℝ) ^ (-δ) := by
    calc ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ)) = (1 / 2 : ℝ) * ((3 ^ a : ℝ) / (2 ^ L : ℝ)) := by ring
      _ ≤ 1 * (L : ℝ) ^ (-δ) := mul_le_mul (by norm_num) ht2 (by positivity) (by norm_num)
      _ = (L : ℝ) ^ (-δ) := one_mul _
  have ht3c : ((3 ^ a : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) ≤ 2 * (L : ℝ) ^ (-δ) := by
    have hdiv : (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)) ≤ 4 / (L : ℝ) ^ (2 * δ) := by
      have h2HR : (2 ^ L : ℝ) ≤ 2 * (H : ℝ) * (Q : ℝ) := by exact_mod_cast h2L_HQ
      have h1 : (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)) ≤ 2 * (Q : ℝ) / (R : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast Nat.mul_pos hH1 hRpos) (by exact_mod_cast hRpos)]
        nlinarith only [h2HR, show (0 : ℝ) < (H : ℝ) by exact_mod_cast hH1]
      have h2 : 2 * (Q : ℝ) / (R : ℝ) ≤ 4 / (L : ℝ) ^ (2 * δ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast hRpos) hL2d_pos]
        have : (Q : ℝ) * (L : ℝ) ^ (2 * δ) ≤ (L : ℝ) ^ (4 * δ) := by
          rw [hL4d_eq]; exact mul_le_mul_of_nonneg_right hQ_le hL2d_pos.le
        linarith only [this, hL4_R]
      exact h1.trans h2
    calc ((3 ^ a : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ)))
        ≤ ((L : ℝ) ^ δ / 2) * (4 / (L : ℝ) ^ (2 * δ)) :=
          mul_le_mul (by linarith only [h3a_le]) hdiv (by positivity) (by positivity)
      _ = 2 * ((L : ℝ) ^ δ)⁻¹ := by rw [hL2d_eq]; field_simp [hLd_pos.ne']; ring
      _ = 2 * (L : ℝ) ^ (-δ) := by rw [hneg_del]
  have ht4 : (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε ≤
      2 * C_avg * (L : ℝ) ^ (-δ) := by
    have hfac : 1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) ≤ 2 := by
      have hadd : (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ) =
          (3 ^ a : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) + (3 ^ a : ℝ) / (2 ^ L : ℝ) := by ring
      have hpart1 : (3 ^ a : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) ≤ 2 * (L : ℝ) ^ (-δ) := by
        have := ht3a; linarith only [this, show ((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) =
          (3 ^ a : ℝ) * ((H : ℝ) / (2 ^ L : ℝ)) by ring]
      have hinv4 : (L : ℝ) ^ (-δ) ≤ 1 / 4 := by
        rw [hneg_del, inv_eq_one_div, div_le_div_iff₀ hLd_pos (by norm_num)]; linarith only [h4_le_Ldel]
      linarith only [hadd, hpart1, ht2, hinv4]
    calc (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε
        ≤ 2 * ((R : ℝ) * ε) := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hfac (mul_nonneg (Nat.cast_nonneg R) hε_nn)
      _ ≤ 2 * (C_avg * (L : ℝ) ^ (-δ)) := mul_le_mul_of_nonneg_left hRe (by norm_num)
      _ = 2 * C_avg * (L : ℝ) ^ (-δ) := by ring
  have hLd_inv_nn : 0 ≤ (L : ℝ) ^ (-δ) := by positivity
  calc 2 / (3 ^ a : ℝ) + cellTV a L (ballotProbH 1 1 L) + (3 ^ a : ℝ) / (2 ^ L : ℝ)
      ≤ 2 / (3 ^ a : ℝ) +
          (((3 ^ a : ℝ) / 2) *
              (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) +
            (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε) +
          (3 ^ a : ℝ) / (2 ^ L : ℝ) := by gcongr
    _ = 2 / (3 ^ a : ℝ) +
          (((3 ^ a : ℝ) / 2) * (2 * (H : ℝ) / (2 ^ L : ℝ)) +
            ((3 ^ a : ℝ) / 2) * (1 / (2 ^ L : ℝ)) +
            ((3 ^ a : ℝ) / 2) * ((2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) +
            (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε) +
          (3 ^ a : ℝ) / (2 ^ L : ℝ) := by ring
    _ ≤ 6 * (L : ℝ) ^ (-δ) +
          (2 * (L : ℝ) ^ (-δ) + (L : ℝ) ^ (-δ) + 2 * (L : ℝ) ^ (-δ) + 2 * C_avg * (L : ℝ) ^ (-δ)) +
          (L : ℝ) ^ (-δ) := by gcongr
    _ ≤ (20 + 2 * C_avg) * (L : ℝ) ^ (-δ) := by linarith only [hLd_inv_nn]

private lemma pbsmd_grid_bounds {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    {L a : ℕ} (hL64 : 64 ≤ L) (ha1 : 1 ≤ a) (h4d : (4 : ℝ) ^ (1 / δ) ≤ (L : ℝ)) :
    ∃ R Q H : ℕ, 0 < Q ∧ 2 ≤ R ∧ R ≤ 2 ^ L ∧ 1 ≤ H ∧
      (R : ℝ) ≤ (L : ℝ) ^ (4 * δ) ∧ (L : ℝ) ^ (4 * δ) ≤ 2 * (R : ℝ) ∧
      (Q : ℝ) ≤ (L : ℝ) ^ (2 * δ) ∧ (L : ℝ) ^ (2 * δ) ≤ 2 * (Q : ℝ) ∧
      H * Q ≤ 2 ^ L ∧ 2 ^ L ≤ 2 * H * Q ∧
      H + (2 ^ L + 3 ^ a - 1) / 3 ^ a + 1 ≤ 2 ^ L := by
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hLr1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  have h4_le_Ldel : (4 : ℝ) ≤ (L : ℝ) ^ δ := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
      _ ≤ (L : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) h4d hδ_pos.le
  have hdel_sq : (16 : ℝ) ≤ (L : ℝ) ^ (2 * δ) := by
    have h2d : (L : ℝ) ^ (2 * δ) = ((L : ℝ) ^ δ) ^ 2 := by
      rw [← Real.rpow_natCast ((L : ℝ) ^ δ) 2, ← Real.rpow_mul hLr_pos.le]; congr 1; ring
    rw [h2d]; nlinarith
  have hdel_4 : (256 : ℝ) ≤ (L : ℝ) ^ (4 * δ) := by
    have h4d' : (L : ℝ) ^ (4 * δ) = ((L : ℝ) ^ (2 * δ)) ^ 2 := by
      rw [← Real.rpow_natCast ((L : ℝ) ^ (2 * δ)) 2, ← Real.rpow_mul hLr_pos.le]; congr 1; ring
    rw [h4d']; nlinarith
  let R := Nat.floor ((L : ℝ) ^ (4 * δ))
  have hR_256 : 256 ≤ R := Nat.le_floor (by exact le_trans (by norm_num) hdel_4)
  have hR_le : (R : ℝ) ≤ (L : ℝ) ^ (4 * δ) := Nat.floor_le (by positivity)
  have hL4_R : (L : ℝ) ^ (4 * δ) ≤ 2 * (R : ℝ) := by
    have h1 : (L : ℝ) ^ (4 * δ) < (R : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (by omega : 1 ≤ R)
    linarith
  have hL2_rpow : (L : ℝ) ^ (2 : ℝ) = ((L ^ 2 : ℕ) : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; push_cast; rfl
  have hL2_le : (L : ℝ) ^ (4 * δ) ≤ ((L ^ 2 : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hLr1 (by linarith : 4 * δ ≤ (2 : ℝ))).trans_eq hL2_rpow
  have hL8 : L ^ 8 ≤ 2 ^ L := pow_eight_le_two_pow_of_ge64 L hL64
  have hL2_nat : L ^ 2 ≤ 2 ^ L := le_trans (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 8)) hL8
  have hL2_2L_r : ((L ^ 2 : ℕ) : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := by exact_mod_cast hL2_nat
  have hRL_2L : R ≤ 2 ^ L := by
    have hRr : (R : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) := hR_le.trans (hL2_le.trans hL2_2L_r)
    exact_mod_cast hRr
  let Q := Nat.floor ((L : ℝ) ^ (2 * δ))
  have hQ16 : 16 ≤ Q := Nat.le_floor (by exact le_trans (by norm_num) hdel_sq)
  have hQ_le : (Q : ℝ) ≤ (L : ℝ) ^ (2 * δ) := Nat.floor_le (by positivity)
  have hL2d_Q : (L : ℝ) ^ (2 * δ) ≤ 2 * (Q : ℝ) := by
    have h1 : (L : ℝ) ^ (2 * δ) < (Q : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast (by omega : 1 ≤ Q)
    linarith
  let H := 2 ^ L / Q
  have hHQ_mul : H * Q ≤ 2 ^ L := Nat.div_mul_le_self _ _
  have hH1 : 1 ≤ H := (Nat.le_div_iff_mul_le (by omega)).mpr (by
    have hQL2 : (Q : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ) :=
      (hQ_le.trans (Real.rpow_le_rpow_of_exponent_le hLr1 (by linarith : 2 * δ ≤ (2 : ℝ)))).trans_eq hL2_rpow
    rw [one_mul]; exact le_trans (by exact_mod_cast hQL2 : Q ≤ L ^ 2) hL2_nat)
  have h2L_HQ : 2 ^ L ≤ 2 * H * Q := by
    have hdiv : 2 ^ L < (H + 1) * Q := by rw [mul_comm]; exact Nat.lt_mul_div_succ (2 ^ L) (by omega)
    have hH2 : H + 1 ≤ 2 * H := by omega
    exact le_trans hdiv.le (Nat.mul_le_mul_right Q hH2)
  have hHL : H + (2 ^ L + 3 ^ a - 1) / 3 ^ a + 1 ≤ 2 ^ L := by
    have hH16 : H ≤ 2 ^ L / 16 := Nat.div_le_div_left hQ16 (by decide)
    have h3a3 : 3 ≤ 3 ^ a := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) ha1)
    have hdiv3 : (2 ^ L + 3 ^ a - 1) / 3 ^ a ≤ 2 ^ L / 3 + 1 :=
      le_trans (div_add_sub_one_div_le (2 ^ L) (3 ^ a) (by positivity))
        (Nat.add_le_add_right (Nat.div_le_div_left h3a3 (by decide)) 1)
    have h2L100 : 100 ≤ 2 ^ L := le_trans (by norm_num : 100 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega : 7 ≤ L))
    have hdiv_add_aux : ∀ n : ℕ, 100 ≤ n → n / 16 + (n / 3 + 1) + 1 ≤ n := fun n hn => by omega
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add hH16 hdiv3) 1) (hdiv_add_aux (2 ^ L) h2L100)
  exact ⟨R, Q, H, by omega, by omega, hRL_2L, hH1, hR_le, hL4_R, hQ_le, hL2d_Q, hHQ_mul, h2L_HQ, hHL⟩

private lemma pbsmd_tail_core {δ C_avg : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hCavg_pos : 0 < C_avg) {L a : ℕ} (hL64 : 64 ≤ L) (ha1 : 1 ≤ a)
    (h4d : (4 : ℝ) ^ (1 / δ) ≤ (L : ℝ))
    (h3a_le : (3 ^ a : ℝ) ≤ (L : ℝ) ^ δ)
    (hLdel_le_3a : (L : ℝ) ^ δ ≤ 3 * (3 ^ a : ℝ))
    (havg : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → (circDist L ξ : ℝ) < (L : ℝ) ^ (4 * δ) →
      swap3Avg L ξ ≤ C_avg * (L : ℝ) ^ (-(5 * δ))) :
    2 / (3 ^ a : ℝ) + cellTV a L (ballotProbH 1 1 L) + (3 ^ a : ℝ) / (2 ^ L : ℝ) ≤
      (20 + 2 * C_avg) * (L : ℝ) ^ (-δ) := by
  have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h4_le_Ldel : (4 : ℝ) ≤ (L : ℝ) ^ δ := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
      _ ≤ (L : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) h4d hδ_pos.le
  obtain ⟨R, Q, H, hQpos, hR2, hRL_2L, hH1, hR_le, hL4_R, hQ_le, hL2d_Q, hHQ_mul, h2L_HQ, hHL⟩ :=
    pbsmd_grid_bounds hδ_pos hδ_half hL64 ha1 h4d
  let ε := C_avg * (L : ℝ) ^ (-(5 * δ))
  have havg_R : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R → swap3Avg L ξ ≤ ε := fun ξ hξ hdR =>
    havg ξ hξ ((by exact_mod_cast hdR : (circDist L ξ : ℝ) < (R : ℝ)).trans_le hR_le)
  have hcell := ballot_cellTV_le_swap3Avg ha1 hH1 hR2 hRL_2L hHL
    (sum_ballotLiftIndH_one_pos L) ε (by positivity) havg_R
  have hL4d_pos : 0 < (L : ℝ) ^ (4 * δ) := Real.rpow_pos_of_pos hLr_pos (4 * δ)
  have hL5d_eq : (L : ℝ) ^ (-(5 * δ)) = ((L : ℝ) ^ (4 * δ))⁻¹ * (L : ℝ) ^ (-δ) := by
    calc (L : ℝ) ^ (-(5 * δ)) = (L : ℝ) ^ (-(4 * δ) + (-δ)) := by congr 1; ring
      _ = (L : ℝ) ^ (-(4 * δ)) * (L : ℝ) ^ (-δ) := Real.rpow_add hLr_pos _ _
      _ = ((L : ℝ) ^ (4 * δ))⁻¹ * (L : ℝ) ^ (-δ) := by rw [Real.rpow_neg hLr_pos.le]
  have hRe : (R : ℝ) * ε ≤ C_avg * (L : ℝ) ^ (-δ) := by
    dsimp [ε]
    calc (R : ℝ) * (C_avg * (L : ℝ) ^ (-(5 * δ)))
        ≤ (L : ℝ) ^ (4 * δ) * (C_avg * (((L : ℝ) ^ (4 * δ))⁻¹ * (L : ℝ) ^ (-δ))) := by
          rw [← hL5d_eq]; exact mul_le_mul_of_nonneg_right hR_le (by positivity)
      _ = C_avg * (L : ℝ) ^ (-δ) := by field_simp [hL4d_pos.ne']
  exact pbsmd_combine_bounds hδ_pos hδ_half (by positivity) hL64 hQpos (by omega : 0 < R)
    hH1 h4_le_Ldel h3a_le hLdel_le_3a hQ_le hL2d_Q hL4_R hHQ_mul h2L_HQ hRe hcell

lemma pbsmd_tail_bound {δ C_avg : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hCavg_pos : 0 < C_avg) {L : ℕ} (hL64 : 64 ≤ L)
    (h4d : (4 : ℝ) ^ (1 / δ) ≤ (L : ℝ))
    (havg : ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → (circDist L ξ : ℝ) < (L : ℝ) ^ (4 * δ) →
      swap3Avg L ξ ≤ C_avg * (L : ℝ) ^ (-(5 * δ))) :
    2 / (3 ^ a_poly_eps δ L : ℝ) + cellTV (a_poly_eps δ L) L (ballotProbH 1 1 L) +
        (3 ^ a_poly_eps δ L : ℝ) / (2 ^ L : ℝ) ≤
      (20 + 2 * C_avg) * (L : ℝ) ^ (-δ) := by
  have h4_le_Ldel : (4 : ℝ) ≤ (L : ℝ) ^ δ := by
    calc (4 : ℝ) = ((4 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
      _ ≤ (L : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) h4d hδ_pos.le
  let a := a_poly_eps δ L
  have hLdel_3 : 3 ≤ Nat.floor ((L : ℝ) ^ δ) := Nat.le_floor (by norm_num; linarith)
  have hlog3_1 : 1 ≤ Nat.log 3 (Nat.floor ((L : ℝ) ^ δ)) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have ha_eq : a = Nat.log 3 (Nat.floor ((L : ℝ) ^ δ)) := by unfold a a_poly_eps; omega
  have ha1 : 1 ≤ a := by rw [ha_eq]; exact hlog3_1
  have h3a_le : (3 ^ a : ℝ) ≤ (L : ℝ) ^ δ := by
    have hnat : 3 ^ a ≤ Nat.floor ((L : ℝ) ^ δ) := by rw [ha_eq]; exact Nat.pow_log_le_self 3 (by omega)
    exact (by exact_mod_cast hnat : (3 ^ a : ℝ) ≤ (Nat.floor ((L : ℝ) ^ δ) : ℝ)).trans
      (Nat.floor_le (by positivity))
  have hLdel_le_3a : (L : ℝ) ^ δ ≤ 3 * (3 ^ a : ℝ) := by
    have hlt : Nat.floor ((L : ℝ) ^ δ) < 3 ^ (a + 1) := by
      rw [ha_eq]; exact Nat.lt_pow_succ_log_self (by decide) _
    have hr : (L : ℝ) ^ δ < (Nat.floor ((L : ℝ) ^ δ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hr2 : ((Nat.floor ((L : ℝ) ^ δ) : ℝ) + 1) ≤ 3 * (3 ^ a : ℝ) := by
      exact_mod_cast (by rwa [pow_succ, mul_comm] at hlt : Nat.floor ((L : ℝ) ^ δ) + 1 ≤ 3 * 3 ^ a)
    linarith only [hr, hr2]
  exact pbsmd_tail_core hδ_pos hδ_half hCavg_pos hL64 ha1 h4d h3a_le hLdel_le_3a havg

/-- **Parametric Bridge 1 Threshold Collapse (`Track 46A`):** -/
theorem poly_band_slice_mass_decay_closes_bridge1 {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hdec : PolyBandSliceMassDecay δ) :
    (∃ C_avg : ℝ, 0 < C_avg ∧ ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → (circDist L ξ : ℝ) < (L : ℝ) ^ (4 * δ) →
        swap3Avg L ξ ≤ C_avg * (L : ℝ) ^ (-(5 * δ))) ∧
    (∃ C_tv : ℝ, 0 < C_tv ∧ ∀ L : ℕ, 2 ≤ L →
      cellTV (a_poly_eps δ L) L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-δ) ∧
      w1Dist L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-δ)) ∧
    (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
      let M : ℕ := Nat.floor ((δ / 4) * Real.logb 2 (K : ℝ))
      ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
        ballotLiftIndH 1 1 (K + M) x ≤
        (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
          (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))) := by
  rcases hdec with ⟨C, hC_pos, L₁, hL1⟩
  obtain ⟨C_lin, hClin_pos, hlin⟩ := swap3Avg_le_linear_mul_tiltedSliceMass
  let C_avg := C_lin * C
  have hCavg_pos : 0 < C_avg := mul_pos hClin_pos hC_pos
  let L_thr := Nat.ceil ((4 : ℝ) ^ (1 / δ)) + 64
  let L_cut := max (max 64 L₁) L_thr
  have havg : ∀ L : ℕ, L_cut ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 →
      (circDist L ξ : ℝ) < (L : ℝ) ^ (4 * δ) → swap3Avg L ξ ≤ C_avg * (L : ℝ) ^ (-(5 * δ)) :=
    fun L hL ξ hξ hdist => by
      have hL64 : 64 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
      have hL1' : L₁ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
      have hsl := hL1 L hL1' ξ hξ hdist
      have hsw := hlin hL64 ξ
      have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have hmul := mul_le_mul_of_nonneg_left hsl (mul_nonneg hClin_pos.le hLr_pos.le)
      have hrpow_id : (L : ℝ) * (C / (L : ℝ) ^ (1 + 5 * δ)) = C * (L : ℝ) ^ (-(5 * δ)) := by
        rw [Real.rpow_add hLr_pos, Real.rpow_one, Real.rpow_neg hLr_pos.le]
        have hne1 : (L : ℝ) ^ (5 * δ) ≠ 0 := (Real.rpow_pos_of_pos hLr_pos _).ne'
        field_simp [hLr_pos.ne', hne1]
      calc swap3Avg L ξ ≤ C_lin * (L : ℝ) * tiltedSliceMass L ξ (L / 6) := hsw
        _ ≤ C_lin * (L : ℝ) * (C / (L : ℝ) ^ (1 + 5 * δ)) := hmul
        _ = C_lin * ((L : ℝ) * (C / (L : ℝ) ^ (1 + 5 * δ))) := by ring
        _ = C_avg * (L : ℝ) ^ (-(5 * δ)) := by rw [hrpow_id]; dsimp [C_avg]; ring
  let term : ℕ → ℝ := fun L =>
    2 / (3 ^ a_poly_eps δ L : ℝ) + cellTV (a_poly_eps δ L) L (ballotProbH 1 1 L) +
      (3 ^ a_poly_eps δ L : ℝ) / (2 ^ L : ℝ)
  let C_pref : ℝ := ∑ L ∈ Finset.Ico 2 L_cut, (L : ℝ) ^ δ * term L
  let C_tail : ℝ := 20 + 2 * C_avg
  let C_tv : ℝ := max C_tail C_pref + 1
  have hCtv_pos : 0 < C_tv := by
    have hpref_nn : 0 ≤ C_pref := Finset.sum_nonneg fun L _ =>
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity))
    dsimp [C_tv]; linarith [le_max_right C_tail C_pref, hpref_nn]
  have hterm_all : ∀ L : ℕ, 2 ≤ L → term L ≤ C_tv * (L : ℝ) ^ (-δ) := fun L hL => by
    have hLr_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
    have hLdel_pos : 0 < (L : ℝ) ^ δ := Real.rpow_pos_of_pos hLr_pos δ
    have hneg_del : (L : ℝ) ^ (-δ) = 1 / (L : ℝ) ^ δ := by rw [Real.rpow_neg hLr_pos.le, one_div]
    by_cases hcut : L_cut ≤ L
    · have hL64 : 64 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcut
      have h4d : (4 : ℝ) ^ (1 / δ) ≤ (L : ℝ) :=
        Nat.ceil_le.mp (le_trans (Nat.le_add_right _ 64) (le_trans (le_max_right _ _) hcut))
      have htb := pbsmd_tail_bound hδ_pos hδ_half hCavg_pos hL64 h4d (havg L hcut)
      exact htb.trans (mul_le_mul_of_nonneg_right
        (by dsimp [C_tv, C_tail]; linarith [le_max_left C_tail C_pref]) (by positivity))
    · have hnn : ∀ i ∈ Finset.Ico 2 L_cut, 0 ≤ (i : ℝ) ^ δ * term i := fun i _ =>
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (add_nonneg (add_nonneg (by positivity) (cellTV_nonneg _ _ _)) (by positivity))
      have hle : (L : ℝ) ^ δ * term L ≤ C_pref :=
        Finset.single_le_sum hnn (Finset.mem_Ico.mpr ⟨hL, Nat.lt_of_not_le hcut⟩)
      have ht : term L ≤ C_pref * (L : ℝ) ^ (-δ) := by
        rw [hneg_del, mul_one_div, le_div_iff₀ hLdel_pos]; linarith only [hle]
      have hC : C_pref ≤ C_tv := by dsimp [C_tv]; linarith [le_max_right C_tail C_pref]
      exact ht.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  have hcell_w1 : ∀ L : ℕ, 2 ≤ L →
      cellTV (a_poly_eps δ L) L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-δ) ∧
      w1Dist L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-δ) := fun L hL => by
    have ht := hterm_all L hL
    have hwL := ballotProbH_isProbWeight (sum_ballotLiftIndH_one_pos L)
    have h1 := w1Dist_le_cell_mesh_add_w1CellDist (a_poly_eps δ L) L hwL
    have h2 := w1CellDist_le_cellTV (a := a_poly_eps δ L) hwL
    have hnn1 : 0 ≤ 2 / (3 ^ a_poly_eps δ L : ℝ) := by positivity
    have hnn2 : 0 ≤ (3 ^ a_poly_eps δ L : ℝ) / (2 ^ L : ℝ) := by positivity
    dsimp [term] at ht
    exact ⟨by linarith only [ht, hnn1, hnn2], by linarith only [ht, h1, h2]⟩
  have hpost := (m_step_prepending_cell_transport_and_log_depth_reduction).2.2.1
    C_tv δ (a_poly_eps δ) hCtv_pos hδ_pos hterm_all
  exact ⟨⟨C_avg, hCavg_pos, L_cut, le_trans (le_max_left _ _) (le_max_left _ _), havg⟩,
    ⟨C_tv, hCtv_pos, hcell_w1⟩, hpost⟩

/-! ## 2. Unconditional Same-Slice `q`-Repulsion & Explicit `(log L)^(-γ)` Rate -/

/-- **Unconditional Same-Slice `q`-Repulsion & Strip Domination (`Track 46A`):** -/
theorem same_slice_q_repulsion_and_strip_domination {L r : ℕ} (_hr6 : r < L / 6)
    (ξ : ZMod (2 ^ L)) (_hξ : ξ ≠ 0) (_hdist : circDist L ξ < 2 ^ (L / 2 - 1)) :
    let M := L - 3 * r
    let s := fun a => srem M (proj3Residue L ξ r a)
    (∀ a₁ a₂ T : ℕ, a₁ < a₂ → a₂ ≤ 3 * r →
      160 * (2 : ℤ) ^ T * |s a₁| ≤ (2 : ℤ) ^ M →
      160 * (2 : ℤ) ^ T * |s a₂| ≤ (2 : ℤ) ^ M →
      s a₁ = (3 : ℤ) ^ (a₂ - a₁) * s a₂ ∨ 80 * (2 : ℤ) ^ T ≤ (3 : ℤ) ^ (a₂ - a₁)) ∧
    (∀ a₀ W T : ℕ, a₀ + W ≤ 3 * r → (3 : ℤ) ^ W < 80 * (2 : ℤ) ^ T →
      ∀ a₁ a₂ : ℕ, a₀ ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ a₀ + W →
        160 * (2 : ℤ) ^ T * |s a₁| ≤ (2 : ℤ) ^ M →
        160 * (2 : ℤ) ^ T * |s a₂| ≤ (2 : ℤ) ^ M →
        s a₁ = (3 : ℤ) ^ (a₂ - a₁) * s a₂) := by
  intro M s
  have hML : M ≤ L := Nat.sub_le L (3 * r)
  have hproj_eq : ∀ a : ℕ, s a = dualLadderSrem L M (a + 1) hML ξ := fun a => by
    dsimp [s, dualLadderSrem, proj3Residue]
    congr 1
    let f := ZMod.castHom (pow_dvd_pow 2 hML) (ZMod (2 ^ M))
    change f (ξ * (inv3ZMod L) ^ (a + 1)) = f ξ * (inv3ZMod M) ^ (a + 1)
    rw [map_mul, map_pow, threeStep_castHom_inv3 hML]
  have hpair : ∀ a₁ a₂ T : ℕ, a₁ < a₂ → a₂ ≤ 3 * r →
      160 * (2 : ℤ) ^ T * |s a₁| ≤ (2 : ℤ) ^ M →
      160 * (2 : ℤ) ^ T * |s a₂| ≤ (2 : ℤ) ^ M →
      s a₁ = (3 : ℤ) ^ (a₂ - a₁) * s a₂ ∨ 80 * (2 : ℤ) ^ T ≤ (3 : ℤ) ^ (a₂ - a₁) := by
    intro a₁ a₂ T h12 ha2 hs1 hs2
    by_cases heq : s a₁ = (3 : ℤ) ^ (a₂ - a₁) * s a₂
    · exact Or.inl heq
    · right
      have hrep := (three_free_ladder_pairwise_repulsion hML (show a₁ + 1 < a₂ + 1 by omega) ξ).1
      rw [← hproj_eq a₁, ← hproj_eq a₂, show (a₂ + 1) - (a₁ + 1) = a₂ - a₁ by omega] at hrep
      rcases hrep with ⟨k, hk⟩
      have hk0 : k ≠ 0 := fun hz => heq (by rw [hz, mul_zero] at hk; exact (eq_of_sub_eq_zero hk).symm)
      have h2M_pos : (0 : ℤ) < (2 : ℤ) ^ M := by positivity
      have hlow : (2 : ℤ) ^ M ≤ |(3 : ℤ) ^ (a₂ - a₁) * s a₂ - s a₁| := by
        rw [hk, abs_mul, abs_of_pos h2M_pos]
        exact le_mul_of_one_le_right h2M_pos.le (Int.one_le_abs hk0)
      have htri : |(3 : ℤ) ^ (a₂ - a₁) * s a₂ - s a₁| ≤ (3 : ℤ) ^ (a₂ - a₁) * |s a₂| + |s a₁| := by
        have h1 := abs_sub ((3 : ℤ) ^ (a₂ - a₁) * s a₂) (s a₁)
        rwa [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (3 : ℤ) ^ (a₂ - a₁))] at h1
      have h2T_pos : (0 : ℤ) ≤ 160 * (2 : ℤ) ^ T := by positivity
      have hmul := mul_le_mul_of_nonneg_left (hlow.trans htri) h2T_pos
      have h3p : 1 ≤ (3 : ℤ) ^ (a₂ - a₁) := by exact_mod_cast Nat.one_le_pow (a₂ - a₁) 3 (by decide)
      have hrhs : 160 * (2 : ℤ) ^ T * ((3 : ℤ) ^ (a₂ - a₁) * |s a₂| + |s a₁|) ≤
          ((3 : ℤ) ^ (a₂ - a₁) + 1) * (2 : ℤ) ^ M := by
        calc 160 * (2 : ℤ) ^ T * ((3 : ℤ) ^ (a₂ - a₁) * |s a₂| + |s a₁|)
            = (3 : ℤ) ^ (a₂ - a₁) * (160 * (2 : ℤ) ^ T * |s a₂|) + 160 * (2 : ℤ) ^ T * |s a₁| := by ring
          _ ≤ (3 : ℤ) ^ (a₂ - a₁) * (2 : ℤ) ^ M + (2 : ℤ) ^ M :=
              add_le_add (mul_le_mul_of_nonneg_left hs2 (by positivity)) hs1
          _ = ((3 : ℤ) ^ (a₂ - a₁) + 1) * (2 : ℤ) ^ M := by ring
      have h160_mul : (160 * (2 : ℤ) ^ T) * (2 : ℤ) ^ M ≤ ((3 : ℤ) ^ (a₂ - a₁) + 1) * (2 : ℤ) ^ M :=
        hmul.trans hrhs
      have h160 : 160 * (2 : ℤ) ^ T ≤ (3 : ℤ) ^ (a₂ - a₁) + 1 :=
        le_of_mul_le_mul_right h160_mul h2M_pos
      linarith only [h160, h3p]
  refine ⟨hpair, fun a₀ W T haW hW a₁ a₂ ha1 h12 ha2 hs1 hs2 => ?_⟩
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · simp
  · rcases hpair a₁ a₂ T hlt (by omega) hs1 hs2 with heq | hrep
    · exact heq
    · exfalso
      have h3le : (3 : ℤ) ^ (a₂ - a₁) ≤ (3 : ℤ) ^ W := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 1 ≤ 3) (by omega : a₂ - a₁ ≤ W)
      linarith only [hW, hrep, h3le]

private lemma dbsq_sixteen_sq_le_two_pow : ∀ t : ℕ, 13 ≤ t → 16 * (t + 2) ^ 2 ≤ 2 ^ t
  | 13, _ => by decide
  | t + 1, ht => by
      by_cases ht13 : t < 13
      · have : t = 12 := by omega
        subst this; decide
      · have ih := dbsq_sixteen_sq_le_two_pow t (by omega)
        have hstep : 16 * (t + 1 + 2) ^ 2 ≤ 2 * (16 * (t + 2) ^ 2) := by
          have ht12 : 12 ≤ t := by omega
          nlinarith only [ht12]
        calc 16 * (t + 1 + 2) ^ 2 ≤ 2 * (16 * (t + 2) ^ 2) := hstep
          _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih
          _ = 2 ^ (t + 1) := by rw [pow_succ]; ring

private lemma uel_q_pow_le {q : ℝ} (hq_pos : 0 < q) (hq_lt1 : q < 1) {L k : ℕ}
    (hk1 : 1 ≤ k) (hL2 : 2 ≤ L) (hL_bd : L < 2 ^ (2 ^ (2 * k + 5))) :
    q ^ k ≤ (1 / q) / (Real.log (L : ℝ)) ^ (-Real.log q / (4 * Real.log 2)) := by
  let γ : ℝ := -Real.log q / (4 * Real.log 2)
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_pos : 0 < γ := by dsimp [γ]; exact div_pos (neg_pos.mpr hlogq_neg) (by positivity)
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hk_eq : (Real.log (L : ℝ)) ^ γ = Real.exp (γ * Real.log (Real.log (L : ℝ))) := by
    rw [Real.rpow_def_of_pos hlogL_pos, mul_comm]
  have h6_exp : q ^ k = Real.exp ((k : ℝ) * Real.log q) := by
    rw [← Real.rpow_natCast q k, Real.rpow_def_of_pos hq_pos, mul_comm]
  have hlog2_le : Real.log (Real.log 2) ≤ 0 :=
    Real.log_nonpos hlog2_pos.le (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hlog_L : Real.log (L : ℝ) < (2 : ℝ) ^ (2 * k + 5) * Real.log 2 := by
    have hl := Real.log_lt_log (by exact_mod_cast (by omega : 0 < L))
      (by exact_mod_cast hL_bd : (L : ℝ) < (2 : ℝ) ^ (2 ^ (2 * k + 5)))
    rw [Real.log_pow] at hl
    simpa using hl
  have h2 : Real.log (Real.log (L : ℝ)) ≤ (2 * (k : ℝ) + 5) * Real.log 2 := by
    have hll := Real.log_lt_log hlogL_pos hlog_L
    rw [Real.log_mul (by positivity) hlog2_pos.ne', Real.log_pow] at hll
    push_cast at hll
    linarith only [hll, hlog2_le]
  have hmul_gam : γ * Real.log (Real.log (L : ℝ)) ≤ -((k : ℝ) * Real.log q) - Real.log q := by
    have h1 : γ * (4 * Real.log 2) = -Real.log q := by dsimp [γ]; field_simp [hlog2_pos.ne']
    have hgam_le : γ * Real.log (Real.log (L : ℝ)) ≤ γ * ((2 * (k : ℝ) + 5) * Real.log 2) :=
      mul_le_mul_of_nonneg_left h2 hγ_pos.le
    have h4_ge : 2 * (k : ℝ) + 5 ≤ 4 * (k : ℝ) + 4 := by
      have : 2 * k + 5 ≤ 4 * k + 4 := by omega
      exact_mod_cast this
    have hk_r : γ * ((2 * (k : ℝ) + 5) * Real.log 2) ≤ (4 * (k : ℝ) + 4) * (γ * Real.log 2) := by
      nlinarith [mul_pos hγ_pos hlog2_pos]
    have hsub : (4 * (k : ℝ) + 4) * (γ * Real.log 2) = -((k : ℝ) * Real.log q) - Real.log q := by
      calc (4 * (k : ℝ) + 4) * (γ * Real.log 2) = ((k : ℝ) + 1) * (γ * (4 * Real.log 2)) := by ring
        _ = ((k : ℝ) + 1) * (-Real.log q) := by rw [h1]
        _ = -((k : ℝ) * Real.log q) - Real.log q := by ring
    linarith only [hgam_le, hk_r, hsub]
  rw [h6_exp, le_div_iff₀ (Real.rpow_pos_of_pos hlogL_pos _), hk_eq, ← Real.exp_add]
  have harg : (k : ℝ) * Real.log q + γ * Real.log (Real.log (L : ℝ)) ≤ -Real.log q := by linarith only [hmul_gam]
  have hq_inv : Real.exp (-Real.log q) = 1 / q := by rw [Real.exp_neg, Real.exp_log hq_pos, one_div]
  exact (Real.exp_le_exp.mpr harg).trans_eq hq_inv

/-- **Explicit Unconditional Quantitative Decay `tiltedTransferDP ≤ C / (log L)^γ` (`Track 46A`):** -/
theorem unconditional_poly_band_explicit_inv_log_decay :
    let γ : ℝ := -Real.log (1 - 1 / 4860000 : ℝ) / (4 * Real.log 2)
    0 < γ ∧ ∀ D : ℕ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D →
        tiltedTransferDP L ξ ≤ C / (Real.log (L : ℝ)) ^ γ := by
  let q : ℝ := 1 - 1 / 4860000
  let γ : ℝ := -Real.log q / (4 * Real.log 2)
  have hq_pos : 0 < q := by dsimp [q]; norm_num
  have hq_lt1 : q < 1 := by dsimp [q]; norm_num
  have hlogq_neg : Real.log q < 0 := Real.log_neg hq_pos hq_lt1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ_pos : 0 < γ := by dsimp [γ]; exact div_pos (neg_pos.mpr hlogq_neg) (by positivity)
  refine ⟨hγ_pos, fun D hD => ?_⟩
  let C : ℝ := 2 / q + 2
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let L₀ : ℕ := 2 ^ (100000 * (D + 2))
  have h64 : 64 ≤ L₀ := le_trans (by decide : 64 ≤ 2 ^ 6)
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨C, hC_pos, L₀, h64, fun L hL ξ hξ hdist => ?_⟩
  have hL64 : 64 ≤ L := h64.trans hL
  have hLne : L ≠ 0 := by omega
  let m₂ := Nat.log 2 L
  let M_L := m₂ + 1
  have hm2_ge : 100000 * (D + 2) ≤ m₂ := (Nat.le_log_iff_pow_le (by decide) hLne).mpr hL
  have hm2_ge13 : 13 ≤ Nat.log 2 m₂ := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  let s₂ := Nat.sqrt m₂
  have hs2_500 : 500 ≤ s₂ := Nat.le_sqrt.mpr (by omega)
  let k : ℕ := Nat.log 2 s₂
  let P : ℕ := 2 ^ k
  have hk_ge5 : 5 ≤ k := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
  have hP_le_s2 : P ≤ s₂ := Nat.pow_log_le_self 2 (by omega)
  have hs2_lt_2P : s₂ < 2 * P := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s₂
    dsimp [P]; rwa [pow_succ'] at this
  have hm2_lt_9P2 : m₂ < 9 * P ^ 2 := by
    have hm_lt : m₂ < (s₂ + 1) ^ 2 := by dsimp [s₂]; rw [sq]; exact Nat.lt_succ_sqrt m₂
    have hs1 : s₂ + 1 ≤ 3 * P := by omega
    calc m₂ < (s₂ + 1) ^ 2 := hm_lt
      _ ≤ (3 * P) ^ 2 := Nat.pow_le_pow_left hs1 2
      _ = 9 * P ^ 2 := by ring
  have hL_bd : L < 2 ^ (2 ^ (2 * k + 5)) := by
    have hL1 : L < 2 ^ M_L := Nat.lt_pow_succ_log_self (by decide) L
    have hp2 : P ^ 2 = 2 ^ (2 * k) := by dsimp [P]; rw [← pow_mul, mul_comm]
    have hpow2 : 2 ^ (2 * k + 5) = 32 * 2 ^ (2 * k) := by rw [pow_add]; ring
    have hML_bd : M_L ≤ 2 ^ (2 * k + 5) := by dsimp [M_L]; omega
    exact lt_of_lt_of_le hL1 (Nat.pow_le_pow_right (by decide) hML_bd)
  have hq_pow : q ^ k ≤ (1 / q) / (Real.log (L : ℝ)) ^ γ :=
    uel_q_pow_le hq_pos hq_lt1 (by omega : 1 ≤ k) (by omega : 2 ≤ L) hL_bd
  let b := Nat.log 2 M_L + 1
  have hML_lt_2b : M_L < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) M_L
  have hb_le : b ≤ Nat.log 2 m₂ + 2 := by
    have hML_le_2m : M_L ≤ 2 * m₂ := by dsimp [M_L]; omega
    have hlog_mono : Nat.log 2 M_L ≤ Nat.log 2 (2 * m₂) := Nat.log_mono_right hML_le_2m
    have hlog_2m : Nat.log 2 (2 * m₂) = Nat.log 2 m₂ + 1 := by
      have hm0 : m₂ ≠ 0 := by omega
      rw [Nat.mul_comm, Nat.log_mul_base (by decide) hm0]
    omega
  have h16b2 : 16 * b ^ 2 ≤ m₂ := by
    calc 16 * b ^ 2 ≤ 16 * (Nat.log 2 m₂ + 2) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hb_le 2)
      _ ≤ 2 ^ Nat.log 2 m₂ := dbsq_sixteen_sq_le_two_pow (Nat.log 2 m₂) hm2_ge13
      _ ≤ m₂ := Nat.pow_log_le_self 2 (by omega)
  have h4b_le_s2 : 4 * b ≤ s₂ := Nat.le_sqrt.mpr (by calc (4 * b) * (4 * b) = 16 * b ^ 2 := by ring
    _ ≤ m₂ := h16b2)
  have h2P4b_le_m2 : (2 * P + 4) * b ≤ m₂ := by
    have h2P4_le : 2 * P + 4 ≤ 4 * s₂ := by omega
    calc (2 * P + 4) * b ≤ (4 * s₂) * b := Nat.mul_le_mul_right b h2P4_le
      _ = s₂ * (4 * b) := by ring
      _ ≤ s₂ * s₂ := Nat.mul_le_mul_left s₂ h4b_le_s2
      _ ≤ m₂ := Nat.sqrt_le m₂
  have hPow2P4 : M_L ^ (2 * P + 4) ≤ L := by
    calc M_L ^ (2 * P + 4) ≤ (2 ^ b) ^ (2 * P + 4) := Nat.pow_le_pow_left hML_lt_2b.le _
      _ = 2 ^ (b * (2 * P + 4)) := by rw [← pow_mul]
      _ = 2 ^ ((2 * P + 4) * b) := by rw [Nat.mul_comm]
      _ ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by decide) h2P4b_le_m2
      _ ≤ L := Nat.pow_log_le_self 2 hLne
  let r₀ := max 2 (2 * D * M_L)
  have hr0_ge2 : 2 ≤ r₀ := le_max_left _ _
  have h2000_r0 : 2000 * r₀ ≤ M_L ^ 2 := by
    have hD_le : 48000 * (D + 2) ≤ M_L := by dsimp [M_L]; omega
    have hM1 : 1 ≤ M_L := by dsimp [M_L]; omega
    have hr0_ub : 2000 * r₀ ≤ 48000 * (D + 2) * M_L := by
      have h20 : 2000 * 2 ≤ 48000 * (D + 2) * M_L := by nlinarith only [hD, hM1]
      have h21 : 2000 * (2 * D * M_L) ≤ 48000 * (D + 2) * M_L := by nlinarith only [hD, hM1]
      rcases le_total 2 (2 * D * M_L) with hle | hle
      · rw [show r₀ = 2 * D * M_L by exact max_eq_right hle]; exact h21
      · rw [show r₀ = 2 by exact max_eq_left hle]; exact h20
    rw [sq]; exact hr0_ub.trans (Nat.mul_le_mul_right M_L hD_le)
  have hquad_le : quadR r₀ k ≤ L / 6 := by
    have hpow := two_thousand_mul_quadR_le hr0_ge2 k
    have hpow2 : (2000 * r₀) ^ P ≤ M_L ^ (2 * P) := by
      calc (2000 * r₀) ^ P ≤ (M_L ^ 2) ^ P := Nat.pow_le_pow_left h2000_r0 P
        _ = M_L ^ (2 * P) := by rw [← pow_mul]
    have h12_4 : 12000 ≤ M_L ^ 4 := by
      have h64_M : 64 ≤ M_L := by dsimp [M_L]; omega
      calc 12000 ≤ 64 ^ 4 := by decide
        _ ≤ M_L ^ 4 := Nat.pow_le_pow_left h64_M 4
    have h12_L : 12000 * quadR r₀ k ≤ L := calc
      12000 * quadR r₀ k = 6 * (2000 * quadR r₀ k) := by ring
      _ ≤ 6 * ((2000 * r₀) ^ P) := Nat.mul_le_mul_left 6 hpow
      _ ≤ 6 * M_L ^ (2 * P) := Nat.mul_le_mul_left 6 hpow2
      _ ≤ 12000 * M_L ^ (2 * P) := by omega
      _ ≤ M_L ^ 4 * M_L ^ (2 * P) := Nat.mul_le_mul_right _ h12_4
      _ = M_L ^ (2 * P + 4) := by rw [← pow_add, Nat.add_comm]
      _ ≤ L := hPow2P4
    omega
  have hLD_half : L ^ D < 2 ^ (L / 2 - 1) := by
    have hlt2 : L < 2 ^ M_L := Nat.lt_pow_succ_log_self (by decide) L
    have hpowD : L ^ D < (2 ^ M_L) ^ D := Nat.pow_lt_pow_left hlt2 (by omega)
    rw [← pow_mul] at hpowD
    have hD_le : D ≤ M_L := by dsimp [M_L]; omega
    have h4D : M_L * D ≤ M_L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left M_L hD_le
    have hM4 : M_L ^ 4 ≤ L := by
      have h4_le : 4 ≤ 2 * P + 4 := by omega
      exact (Nat.pow_le_pow_right (by dsimp [M_L]; omega) h4_le).trans hPow2P4
    have h16m : 16 * M_L ^ 2 ≤ M_L ^ 4 := by
      have hM2 : 16 ≤ M_L ^ 2 := by
        have : 4 ≤ M_L := by dsimp [M_L]; omega
        calc 16 = 4 * 4 := by decide
          _ ≤ M_L * M_L := Nat.mul_le_mul this this
          _ = M_L ^ 2 := (sq M_L).symm
      calc 16 * M_L ^ 2 ≤ M_L ^ 2 * M_L ^ 2 := Nat.mul_le_mul_right _ hM2
        _ = M_L ^ 4 := by ring
    exact lt_of_lt_of_le hpowD (Nat.pow_le_pow_right (by decide) (by omega))
  have hdist_half : circDist L ξ < 2 ^ (L / 2 - 1) := hdist.trans hLD_half
  let R := L / 6
  have hr0_le_R : r₀ ≤ R := le_trans (quadR_mono r₀ k) hquad_le
  have hR3 : 3 * R ≤ L := by dsimp [R]; omega
  have hdp_le : tiltedTransferDP L ξ ≤ tailPathSum L ξ R 0 0 (fun _ => 1) :=
    (tiltedTransferDP_le_sliceMass ξ hR3).trans_eq (tiltedSliceMass_eq_tailPathSum L ξ R)
  have hsplit_r0 : tailPathSum L ξ R 0 0 (fun _ => 1) =
      tailPathSum L ξ r₀ 0 0 (fun ω₁ => tailPathSum L ξ (R - r₀) r₀ (pathA 0 ω₁ r₀) (fun _ => 1)) := by
    have h1 := tailPathSum_split L ξ r₀ (R - r₀) 0 0
    rwa [show r₀ + (R - r₀) = R by omega, Nat.zero_add] at h1
  have hsplit_pt : ∀ ω₁ : Fin r₀ → Fin 4,
      tailPathSum L ξ (R - r₀) r₀ (pathA 0 ω₁ r₀) (fun _ => 1) ≤
        (if 2 * pathA 0 ω₁ r₀ < 3 * r₀ then 1 else 0) + q ^ k := fun ω₁ => by
    have ha1_le : pathA 0 ω₁ r₀ ≤ 3 * r₀ := by
      have := pathA_le_add_three_mul 0 ω₁ r₀ le_rfl; omega
    by_cases hlt : 2 * pathA 0 ω₁ r₀ < 3 * r₀
    · simp only [hlt, ↓reduceIte]
      have hle1 := tailPathSum_le_one_of_le L ξ (R - r₀) r₀ (pathA 0 ω₁ r₀) ha1_le
      linarith only [hle1, pow_nonneg hq_pos.le k]
    · simp only [hlt, ↓reduceIte, zero_add]
      have hlog_b : Nat.log 3 (circDist L ξ) < pathA 0 ω₁ r₀ := by
        have hlt2 : L < 2 ^ M_L := Nat.lt_pow_succ_log_self (by decide) L
        have hpow_cd : circDist L ξ < (2 ^ M_L) ^ D := hdist.trans (Nat.pow_lt_pow_left hlt2 (by omega))
        rw [← pow_mul] at hpow_cd
        have h23 : 2 ^ (D * M_L) ≤ 3 ^ (D * M_L) := Nat.pow_le_pow_left (by decide) _
        have hcd_3 : circDist L ξ < 3 ^ (D * M_L) := by rw [mul_comm] at hpow_cd; exact hpow_cd.trans_le h23
        have hcd_pos : circDist L ξ ≠ 0 := Nat.ne_of_gt (abc_circDist_pos ξ hξ)
        have hlog3 : Nat.log 3 (circDist L ξ) < D * M_L := (Nat.log_lt_iff_lt_pow (by decide) hcd_pos).mpr hcd_3
        have hr0_ge_2DM : 2 * (D * M_L) ≤ r₀ := by rw [← mul_assoc]; exact le_max_right _ _
        have hp_ge : 3 * r₀ ≤ 2 * pathA 0 ω₁ r₀ := Nat.le_of_not_lt hlt
        omega
      have hk_len : quadR r₀ k - r₀ ≤ R - r₀ := Nat.sub_le_sub_right hquad_le r₀
      have htr := tailPathSum_truncate hk_len ξ ha1_le
      have hmblk := unconditional_quadR_multi_block_pow ξ hξ hdist_half k r₀ (pathA 0 ω₁ r₀)
        hquad_le ha1_le hlog_b
      exact htr.trans hmblk
  have h1 := tailPathSum_le_of_le L ξ r₀ 0 0 _ _ hsplit_pt
  rw [tailPathSum_add] at h1
  have htail_eq : tailPathSum L ξ r₀ 0 0 (fun _ => q ^ k) =
      q ^ k * tailPathSum L ξ r₀ 0 0 (fun _ => 1) := by
    simpa [mul_one] using tailPathSum_const_mul L ξ (q ^ k) r₀ 0 0 (fun _ => 1)
  rw [htail_eq] at h1
  have hr0_one : tailPathSum L ξ r₀ 0 0 (fun _ => 1) ≤ 1 := tailPathSum_le_one_of_le L ξ r₀ 0 0 (by omega)
  have hterm2 : q ^ k * tailPathSum L ξ r₀ 0 0 (fun _ => 1) ≤ q ^ k :=
    (mul_le_mul_of_nonneg_left hr0_one (pow_nonneg hq_pos.le k)).trans_eq (mul_one _)
  have h91_le_qk : (91 / 100 : ℝ) ^ r₀ ≤ q ^ k := by
    have hr0_k : k ≤ r₀ := by
      have hk_le_s2 : k ≤ s₂ := le_trans (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 2))) hP_le_s2
      have hs2_le_m2 : s₂ ≤ m₂ := le_trans (Nat.le_mul_self s₂) (Nat.sqrt_le m₂)
      have hm2_le_r0 : M_L ≤ r₀ :=
        le_trans (Nat.le_mul_of_pos_left M_L (by omega : 0 < 2 * D)) (le_max_right _ _)
      dsimp [M_L] at hm2_le_r0
      omega
    have h91_pow : (91 / 100 : ℝ) ^ r₀ ≤ (91 / 100 : ℝ) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hr0_k
    exact h91_pow.trans (pow_le_pow_left₀ (by norm_num) (by dsimp [q]; norm_num) k)
  have hcher : tailPathSum L ξ r₀ 0 0 (fun ω₁ => if 2 * pathA 0 ω₁ r₀ < 3 * r₀ then 1 else 0) ≤ q ^ k :=
    (cramer_left_tail_chernoff_91_100 L r₀ ξ).trans h91_le_qk
  have hsum_R : tailPathSum L ξ R 0 0 (fun _ => 1) ≤ 2 * q ^ k := by
    rw [hsplit_r0]; linarith only [h1, hterm2, hcher]
  have h2qk : 2 * q ^ k ≤ C / (Real.log (L : ℝ)) ^ γ := by
    have hlog_pos : 0 < (Real.log (L : ℝ)) ^ γ :=
      Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < L))) _
    have hle : 2 * (1 / q) ≤ C := by dsimp [C]; linarith
    calc 2 * q ^ k ≤ 2 * ((1 / q) / (Real.log (L : ℝ)) ^ γ) := mul_le_mul_of_nonneg_left hq_pow (by norm_num)
      _ = (2 * (1 / q)) / (Real.log (L : ℝ)) ^ γ := by ring
      _ ≤ C / (Real.log (L : ℝ)) ^ γ := div_le_div_of_nonneg_right hle hlog_pos.le
  exact (hdp_le.trans hsum_R).trans h2qk

end CollatzAnalytic.DampedBallotSuffixAndQRepulsionBridge1Core

-- APAF Bioinformatics | DampedBallotSuffixAndQRepulsionBridge1Core.lean | Approved | 2026-12-13
