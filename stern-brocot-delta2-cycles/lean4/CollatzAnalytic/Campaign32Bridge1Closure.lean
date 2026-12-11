/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.SpitzerBallotLowerBoundCore
import CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
import CollatzAnalytic.DeterministicCrossingCore
import CollatzAnalytic.DeterministicCrossingAndCorridorPinchCore
import CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
import CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore

/-!
# Campaign 32 Public Bridge 1 Closure, Deterministic Crossing, & Paired Tree Reductions

Unifies the Campaign 32 Lean 4 formalisations into three kernel-audited principal declarations:

1. **`campaign32_doob_cramer_meander_contraction_and_ballot_lower_bound`:**
   Identifies `ballotWords` with `ballotWordCount`, proves the zero-Stirling `K^(-3/2)` Spitzer
   ballot lower bound, establishes Cramér-tilted `1`-step row non-expansion (`≤ 1`) and
   cushioned bulk contraction (`≤ 749 / 750`), bounds unweighted `swap3TransferDP` by
   `2 ^ (H₂(p₀) L) * tiltedTransferDP`, caps the width-`6` `N = 90000` Binomial strip mass at
   `≤ 1 / 6`, and proves the unconditional `30003`-slice supermartingale contraction up to the
   stubborn mass defect `(1 / 101250) * tiltedStubbornMass`.
2. **`campaign32_deterministic_crossing_ridout_pinch_and_kappa9_corridor`:**
   Proves the same-slice `27 ∣ s` `a₁ + 6 ≤ a₂` inter-block gap, `b ≤ 2` no-`q`-jump lock,
   `b = 3` annulus exit, universal Class C `≤ 1 - 1 / 101250` `3`-step Cramér contraction,
   Class S `8 * 3^b` potential shrinkage, sublinear single-run Ridout 1957 pinch (`RidoutTwoThreePinchHypothesis`),
   and unconditional `κ = 9` pure-power corridor cap via `TwoLogWuPadeKappa9`.
3. **`campaign32_ridout_conditional_bridge1_closure_and_paired_reductions`:**
   Under `RidoutStubbornPathBudget` (`R_fn L = L ^ 8` and `R_bridge1 L`), closes `cellTV -> 0`,
   `w1Dist -> 0`, Post-Meander `O(K^(-3/2 - η) · 2^(H₂(log₃ 2) K))`, and Sub-Main Threshold A
   (`O(2^((H₂(log₃ 2) - δ₀) K))`), alongside the paired backward-tree density reductions
   (`HasPositiveBackwardTreeDensity ∧ AlmostAllBoundedOrbits → Tier3C_NoUnboundedOrbits` and
   minimal backward preimages `m_a % 3 ≠ 2`).
-/

namespace CollatzAnalytic.Campaign32Bridge1Closure

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SpitzerBallotCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingAndCorridorPinchCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore

/-- **Campaign 32 Principal Declaration 1:**
Zero-Stirling `K^(-3/2)` Spitzer ballot lower bound, Cramér-tilted Doob transfer contraction,
width-`6` `N = 90000` Binomial strip thinning (`≤ 1 / 6`), and unconditional `30003`-slice
supermartingale contraction up to `tiltedStubbornMass`. -/
theorem campaign32_doob_cramer_meander_contraction_and_ballot_lower_bound :
    (∀ L : ℕ, (ballotWords L).card = ballotWordCount L) ∧
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ L : ℕ, 1 ≤ L →
      c₀ * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) / ((L : ℝ) * Real.sqrt (L : ℝ)) ≤
        ((ballotWords L).card : ℝ)) ∧
    (∀ (L S : ℕ) (ξ : ZMod (2 ^ L)) (r a : ℕ),
      ∑ a' ∈ Finset.range S, tiltedStepMat L ξ r a a' ≤ 1) ∧
    (∀ {L r a S : ℕ}, 3 * r < L → IsMeanderCushionedInterior r a → ∀ (ξ : ZMod (2 ^ L)),
      (¬ ((3 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a)) ∨
        (2 : ℤ) ^ (L - 3 * r) < 20 * |srem (L - 3 * r) (proj3Residue L ξ r a)|) →
      ∑ a' ∈ Finset.range S, tiltedStepMat L ξ r a a' ≤ (749 / 750 : ℝ)) ∧
    (∀ {L : ℕ}, 1 ≤ L → ∀ (ξ : ZMod (2 ^ L)),
      swap3TransferDP L ξ ≤ (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) * tiltedTransferDP L ξ) ∧
    (∀ (S : Finset ℕ), S.card ≤ 6 →
      ∑ j ∈ S, (Nat.choose 90000 j : ℝ) * cramerP0 ^ j * cramerQ0 ^ (90000 - j) ≤ 1 / 6) ∧
    (∀ {L r₀ : ℕ} (ξ : ZMod (2 ^ L)), 3 * (r₀ + 30003) ≤ L →
      tiltedSliceMass L ξ (r₀ + 30003) ≤
        (1 - 1 / 121500 : ℝ) * tiltedSliceMass L ξ r₀ +
          (1 / 101250 : ℝ) * tiltedStubbornMass L ξ (r₀ + 30000)) :=
  ⟨ballotWords_card_eq_ballotWordCount,
   spitzer_ballot_k_inv_three_halves_lower_bound,
   tiltedStepMat_row_sum_le_one,
   fun hrL hcush ξ hgood => tiltedStepMat_cushioned_le_749_div_750 hrL hcush ξ hgood,
   fun hL ξ => swap3TransferDP_le_two_pow_binEntropy_mul_tilted hL ξ,
   width6_strip_binom_90000_le_one_sixth,
   fun ξ hr => tilted_superstep_30003_contraction_add_stubborn ξ hr⟩

/-- **Campaign 32 Principal Declaration 2:**
Deterministic inter-block `a₁ + 6 ≤ a₂` separation, `b ≤ 2` no-`q`-jump invariant, `b = 3` outer
annulus exit, Class C `3`-step Cramér contraction (`≤ 1 - 1 / 101250`), Class S `8 * 3^b`
corridor potential decay, Ridout 1957 single-run pinch, and unconditional `κ = 9` pure-power
corridor bound. -/
theorem campaign32_deterministic_crossing_ridout_pinch_and_kappa9_corridor :
    (∀ {L r a₁ a₂ : ℕ}, a₁ ≤ a₂ → ∀ (ξ : ZMod (2 ^ L)),
      20 * |srem (L - 3 * r) (proj3Residue L ξ r a₁)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      20 * |srem (L - 3 * r) (proj3Residue L ξ r a₂)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      srem (L - 3 * r) (proj3Residue L ξ r a₁) ≠
        (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂) →
      (27 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a₁) →
      a₁ + 6 ≤ a₂) ∧
    (∀ {L r a b : ℕ}, 3 * (r + 1) ≤ L → b ≤ 2 → ∀ (ξ : ZMod (2 ^ L)),
      20 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      20 * |srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + b))| ≤
        (2 : ℤ) ^ (L - 3 * (r + 1)) →
      (3 : ℤ) ^ b * srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + b)) =
        srem (L - 3 * r) (proj3Residue L ξ r a)) ∧
    (∀ {L r a : ℕ}, 3 * (r + 2) ≤ L → ∀ (ξ : ZMod (2 ^ L)),
      20 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      20 * |srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + 3))| ≤
        (2 : ℤ) ^ (L - 3 * (r + 1)) →
      27 * srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + 3)) ≠
        srem (L - 3 * r) (proj3Residue L ξ r a) →
      let M₁ := L - 3 * (r + 1)
      let M₂ := L - 3 * (r + 2)
      let s₁ := srem M₁ (proj3Residue L ξ (r + 1) (a + 3))
      let s₂ := srem M₂ (proj3Residue L ξ (r + 2) (a + 3))
      (2 : ℤ) ^ M₁ ≤ 45 * |s₁| ∧ s₂ = s₁ ∧ (2 : ℤ) ^ M₂ < 20 * |s₂|) ∧
    (∀ {L r a S : ℕ} (ξ : ZMod (2 ^ L)),
      3 * (r + 2) < L → a ≤ 3 * r → IsThreeStepCushioned r a → ¬ IsStubbornState L ξ r a →
      ∑ a₃ ∈ Finset.range S, tiltedThreeStepMat L ξ r a a₃ ≤ 1 - 1 / 101250) ∧
    (∀ {L r a b : ℕ} (ξ : ZMod (2 ^ L)), 3 * (r + 1) ≤ L → b ≤ 3 →
      IsStubbornState L ξ r a → srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 →
      let s₀ := srem (L - 3 * r) (proj3Residue L ξ r a)
      let s₁ := srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + b))
      (3 : ℤ) ^ b * s₁ = s₀ ∧ s₁ ≠ 0 ∧
        8 * (3 : ℝ) ^ b * corridorQ L (r + 1) s₁ = corridorQ L r s₀ ∧
        8 * corridorQ L (r + 1) s₁ ≤ corridorQ L r s₀) ∧
    (RidoutTwoThreePinchHypothesis → ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∃ C_ε : ℝ, 0 < C_ε ∧
        ∀ {L ξ r₀ k : ℕ} (a_fn : ℕ → ℕ) {q₀ : ℤ},
          3 * (r₀ + k) ≤ L → 1 ≤ ξ → a_fn 0 ≤ 3 * r₀ →
          (∀ i < k, a_fn (i + 1) - a_fn i ≤ 3 ∧ a_fn i ≤ a_fn (i + 1)) →
          (∀ i < k, IsStubbornState L (ξ : ZMod (2 ^ L)) (r₀ + i) (a_fn i)) →
          (∀ i ≤ k, srem (L - 3 * (r₀ + i)) (proj3Residue L (ξ : ZMod (2 ^ L)) (r₀ + i) (a_fn i)) ≠ 0) →
          (∀ i < k, srem (L - 3 * (r₀ + (i + 1))) (proj3Residue L (ξ : ZMod (2 ^ L)) (r₀ + (i + 1)) (a_fn (i + 1))) =
            srem (L - 3 * (r₀ + (i + 1))) (proj3Residue L (ξ : ZMod (2 ^ L)) (r₀ + (i + 1))
              (a_fn i + (a_fn (i + 1) - a_fn i)))) →
          q₀ ≠ 0 →
          (3 : ℤ) ^ (a_fn 0 + 1) * srem (L - 3 * r₀) (proj3Residue L (ξ : ZMod (2 ^ L)) r₀ (a_fn 0)) -
            (2 : ℤ) ^ (L - 3 * r₀) * q₀ = (ξ : ℤ) →
          160 * |srem (L - 3 * (r₀ + k)) (proj3Residue L (ξ : ZMod (2 ^ L)) (r₀ + k) (a_fn k))| ≤
            (2 : ℤ) ^ (L - 3 * (r₀ + k)) →
          (8 : ℝ) ^ k * 160 ≤
            ((2 * (ξ : ℝ) ^ 2 + 2 * (ξ : ℝ)) / C_ε) ^ 2 * (6 : ℝ) ^ (2 * ε * ((L + 1 : ℕ) : ℝ))) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ {L ξ r a v w : ℕ} {εs εq : ℤ},
        3 * r < L → 1 ≤ ξ → (εs = 1 ∨ εs = -1) → (εq = 1 ∨ εq = -1) →
        srem (L - 3 * r) (proj3Residue L (ξ : ZMod (2 ^ L)) r a) = εs * (3 : ℤ) ^ v →
        (3 : ℤ) ^ (a + 1) * srem (L - 3 * r) (proj3Residue L (ξ : ZMod (2 ^ L)) r a) -
          (2 : ℤ) ^ (L - 3 * r) * (εq * (2 : ℤ) ^ w) = (ξ : ℤ) →
        (2 : ℝ) ^ (L - 3 * r + w) ≤
          2 * ((ξ : ℝ) + 1) * C₉ * ((max (a + 1 + v) (L - 3 * r + w) : ℕ) : ℝ) ^ 9) :=
  ⟨fun ha ξ h1 h2 hdiff hdvd => same_slice_bad27_interblock_gap_ge_six ha ξ h1 h2 hdiff hdvd,
   fun hrL1 hb ξ h0 h1 => small_srem_no_qjump_of_le_two hrL1 hb ξ h0 h1,
   fun hrL2 ξ h0 h1 hjump => b3_qjump_forces_annulus_and_next_step_exit hrL2 ξ h0 h1 hjump,
   fun ξ hrL2 ha hcush hnstub => classC_three_step_cramer_contraction ξ hrL2 ha hcush hnstub,
   fun ξ hrL1 hb hstub hne0 => classS_potential_shrink_eight ξ hrL1 hb hstub hne0,
   fun hrid {_} hε hε1 => ridout_caps_single_stubborn_run_sublinear hrid hε hε1,
   kappa9_unconditional_pure_power_corridor_cap⟩

/-- **Campaign 32 Principal Declaration 3:**
Conditional Bridge 1 closure (`swap3Avg -> 0`, `cellTV -> 0`, `w1Dist -> 0`, Post-Meander
`O(K^(-3/2 - η) · 2^(H₂(log₃ 2) K))`, and Sub-Main Threshold A) under `RidoutStubbornPathBudget`,
plus paired backward-tree density reductions toward `Tier3C_NoUnboundedOrbits`. -/
theorem campaign32_ridout_conditional_bridge1_closure_and_paired_reductions :
    (∀ {R_fn : ℕ → ℕ}, RidoutStubbornPathBudget R_fn →
      ∃ C_avg : ℝ, 0 < C_avg ∧ ∃ L₁ : ℕ, 1 ≤ L₁ ∧
        ∀ L : ℕ, L₁ ≤ L →
          ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_fn L →
            swap3Avg L ξ ≤ C_avg * (2 : ℝ) ^ (-bridge1AvgDecayRate * (L : ℝ))) ∧
    (RidoutStubbornPathBudget (fun L => L ^ 8) →
      ∃ C_poly : ℝ, 0 < C_poly ∧
        (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
          let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
              (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) ∧
    (RidoutStubbornPathBudget R_bridge1 →
      ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
        (∀ L : ℕ, 1 ≤ L → cellTV (a_exp L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
          let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ)))) ∧
    (RidoutStubbornPathBudget R_bridge1 → RidoutStubbornPathBudget (fun L => L ^ 8)) ∧
    (HasPositiveBackwardTreeDensity → AlmostAllBoundedOrbits → Tier3C_NoUnboundedOrbits) ∧
    (∀ a : ℕ, 1 ≤ a →
      ∃ m_a : ℕ, 1 ≤ m_a ∧ m_a ≤ a ∧ m_a % 3 ≠ 2 ∧ ReachesSeed a m_a ∧
        (∀ n : ℕ, 1 ≤ n → ReachesSeed a n → m_a ≤ n)) :=
  ⟨fun hbud => swap3Avg_exponential_decay_of_stubborn_budget hbud,
   ridout_poly_band_closes_cellTV_w1_and_post_meander,
   ridout_exp_band_closes_threshold_a,
   ridout_bridge1_implies_poly_band,
   positive_backward_density_excludes_unbounded_under_almost_all,
   backward_preimage_attains_bounded_minimum⟩

end CollatzAnalytic.Campaign32Bridge1Closure

-- APAF Bioinformatics | Campaign32Bridge1Closure.lean | Approved | 2026-12-11
