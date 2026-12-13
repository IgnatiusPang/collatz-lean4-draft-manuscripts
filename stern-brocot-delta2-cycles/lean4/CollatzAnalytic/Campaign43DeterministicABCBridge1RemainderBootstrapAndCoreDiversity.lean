/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DeterministicThreeFreeExhaustionBase
import CollatzAnalytic.ABCBridge1ReductionCore
import CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
import CollatzAnalytic.MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore

/-!
# Campaign 43: Deterministic `abc` Bridge 1, Remainder Bootstrap, & All-`D_W` Core Diversity

Principal synthesis module assembling the three unconditional Campaign 43 advances across Bridge 1,
Tier 3C, and Tier 3A:

1. **`campaign43_deterministic_three_free_and_abc_bridge1` (`Track 43A`):**
   Eliminates random Chernoff/Doob single-point failure via deterministic `3B`-step `{2, 3}`-free
   exhaustion (`48x` sharper `1 / 101250` block contraction), shows `StandardABCConjecture` forces
   uniform polynomial-band `tiltedTransferDP L ξ → 0`, proves `RSTSharpABCConjecture → SubLogEffectiveABCConjecture`,
   and closes all of `Bridge 1` (`SubLogLinearThreeFreeFloor`, polynomial `swap3Avg`, `cellTV`,
   `w1Dist`, and Post-Meander `K^(-3/2 - η)`) under `SubLogEffectiveABCConjecture`.
2. **`campaign43_live_tree_refutation_and_remainder_bootstrap` (`Track 43B`):**
   Discharges `DE-0109` (`¬ UniformLowerLogDensityEveryLiveTree`) via pairwise disjoint
   `fourPowLiveRoot (3*j + 2)` trees, supplies its non-vacuous Tao (2019) cofinite side-branch
   union vanishing replacement, and bootstraps real `3x - 1` remainder theory with `1 < R_N`,
   `2^(a_N) < 3 R_N - 1` (`3x` sharper), monotone `B_N ↑ α`, and `∑ (2^(a_t) - 2) / (R_t - 1) = +∞`.
3. **`campaign43_three_adic_valley_lte_and_all_dw_core_diversity_finiteness` (`Track 43C`):**
   Establishes exact `p = 3` Lifting the Exponent (LTE) valley parity & drop divisibility on every
   scale-matched primitive `3x + c` cycle, proves forward quadratic valley caps and a multi-valley
   `{2, 3}`-free core-cancelling arc pinch, closes unconditional finiteness (`x_v ≤ X_DW`,
   `V.card ≤ X_DW`, `m ≤ M_DW`) for ALL bounded core diversities `D_W ≥ 1`, and witnesses the `F2`
   (`3x + 5`) `D_W = 2` cycle `[23, 37, 29]`.
-/

namespace CollatzAnalytic.Campaign43DeterministicABCBridge1RemainderBootstrapAndCoreDiversity

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.Swap3DualValuationTrigBound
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
open CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore CollatzAnalytic.LadderLockPathAndZ3DualityBase
open CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore CollatzAnalytic.PathConstrainedNonZeroQBase
open CollatzAnalytic.PathConstrainedNonZeroQBridge1Core CollatzAnalytic.CramerBinomialFourthMomentEscapeBase
open CollatzAnalytic.DiffusiveGamblersRuinBridge1Core
open CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase
open CollatzAnalytic.DualClockAlmostLinearBridge1Core
open CollatzAnalytic.DeterministicThreeFreeExhaustionBase
open CollatzAnalytic.ABCBridge1ReductionCore
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.MultiTreeHighFloorSeriesAndHarmonicBarrierCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore
open CollatzAnalytic.MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore

/-- **Campaign 43 Principal Theorem 1 (`Track 43A` Bridge 1 Synthesis):**
Unifies deterministic `3B`-exhaustion (`1 / 101250` contraction) with classical `abc` Bridge 1
reductions (`StandardABCConjecture → tiltedTransferDP → 0`, `RSTSharpABCConjecture →
SubLogEffectiveABCConjecture →` full `SubLogLinearThreeFreeFloor`, `swap3Avg`, `cellTV`, `w1Dist`,
and Post-Meander `K^(-3/2 - η)`). -/
theorem campaign43_deterministic_three_free_and_abc_bridge1 :
    (∀ {L B r a : ℕ} (ξ : ZMod (2 ^ L)),
      ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) → r + B + 3 ≤ L / 6 →
      (IsStubbornState L ξ r a →
        (2 : ℤ) ^ (L - 3 * r) <
          160 * (2 : ℤ) ^ (3 * B) * |threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))|) →
      ∀ ω : Fin (B + 3) → Fin 4, 1 ≤ greedyNSCount L ξ (B + 3) r a ω) ∧
    (∀ {L B r a : ℕ} (ξ : ZMod (2 ^ L)),
      ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) → r + B + 3 ≤ L / 6 → a ≤ 3 * r →
      (IsStubbornState L ξ r a →
        (2 : ℤ) ^ (L - 3 * r) <
          160 * (2 : ℤ) ^ (3 * B) * |threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))|) →
      tailPathSum L ξ (B + 3) r a (fun _ => 1) ≤ 1 - 1 / 101250) ∧
    (StandardABCConjecture →
      ∀ D : ℕ, ∀ δ : ℝ, 0 < δ → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D → tiltedTransferDP L ξ ≤ δ) ∧
    (RSTSharpABCConjecture → SubLogEffectiveABCConjecture) ∧
    (SubLogEffectiveABCConjecture →
      SubLogLinearThreeFreeFloor ∧
      (∀ D N : ℕ, ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D → swap3Avg L ξ ≤ 1 / (L : ℝ) ^ N) ∧
      (∀ A : ℕ, ∃ C_A : ℝ, 0 < C_A ∧
        (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ))) ∧
        (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ)))) ∧
      (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
            (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) :=
  ⟨fun ξ => deterministic_three_free_block_exit ξ,
   fun ξ => deterministic_three_free_block_contraction ξ,
   standard_abc_implies_polyband_tiltedTransferDP_tendsto_zero,
   rst_sharp_abc_implies_sublog_effective_abc,
   sublog_effective_abc_closes_full_bridge1⟩

/-- **Campaign 43 Principal Theorem 2 (`Track 43B` Tier 3C Synthesis):**
Combines unconditional `DE-0109` refutation of `UniformLowerLogDensityEveryLiveTree` with its
non-vacuous Tao (2019) cofinite live side-branch union vanishing theorem and the strengthened
`1 < R_N` remainder bootstrap, `2^(a_N) < 3 R_N - 1` step cap, monotone `B_N ↑ α` series, and
peak-excess divergence `∑ (2^(a_t) - 2) / (R_t - 1) = +∞`. -/
theorem campaign43_live_tree_refutation_and_remainder_bootstrap :
    (¬ UniformLowerLogDensityEveryLiveTree) ∧
    (TaoAlmostAllArbitrarilySmall → ∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∀ ε : ℝ, 0 < ε → ∃ u : ℕ → ℕ, IsNonperiodicSyracuseOrbit u ∧ ∃ F : Finset ℕ, ∃ X₀ : ℕ,
        ∀ X : ℕ, X₀ ≤ X →
          logHarmonicSum (fun n => ∃ t : ℕ, 1 ≤ t ∧ t ∉ F ∧ ReachesSeed (orbitLiveSideRoot u t) n) X ≤
            ε * Real.log (X : ℝ)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
      let α := syrArchimedeanLimit u hu
      let R := syrArchimedeanRemainder u hu
      let E : ℕ → ℝ := fun N => R N - 1
      let B : ℕ → ℝ := fun N => (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N
      (∀ N : ℕ, 1 + (2 / 3 : ℝ) ^ (padicValNat 2 (u N + 1)) ≤ R N) ∧
      (∀ N : ℕ, 1 < R N) ∧
      (∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N < 3 * R N - 1) ∧
      (∀ N : ℕ, B (N + 1) - B N = (2 : ℝ) ^ S N * ((2 : ℝ) ^ syrExp u hu N - 2) / (3 : ℝ) ^ (N + 1)) ∧
      (∀ N : ℕ, B N ≤ B (N + 1) ∧ B N < α) ∧
      (α = (u 0 : ℝ) + 1 + (1 / 3 : ℝ) * ∑' t : ℕ, (2 : ℝ) ^ S t * ((2 : ℝ) ^ syrExp u hu t - 2) / (3 : ℝ) ^ t) ∧
      (∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N * E (N + 1) = 3 * E N - ((2 : ℝ) ^ syrExp u hu N - 2)) ∧
      (∀ M : ℝ, ∃ N : ℕ, M ≤ ∑ t ∈ Finset.range N, ((2 : ℝ) ^ syrExp u hu t - 2) / E t)) :=
  ⟨not_uniform_lower_log_density_every_live_tree,
   fun htao _ hx0 hunb => tao_2019_forces_cofinite_sideBranch_union_log_density_vanishing htao hx0 hunb,
   fun hu _ hC hser => harmonic_convergent_remainder_bootstrap_and_peak_series hu hC hser⟩

/-- **Campaign 43 Principal Theorem 3 (`Track 43C` Tier 3A Synthesis):**
Synthesises exact `p = 3` LTE valley parity & drop bounds, pure integer forward quadratic valley
growth caps, the multi-valley `{2, 3}`-free core-cancelling arc pinch, unconditional effective
finiteness for EVERY core-diversity ceiling `D_W ≥ 1`, and the `F2` (`3x + 5`) `D_W = 2` contrast. -/
theorem campaign43_three_adic_valley_lte_and_all_dw_core_diversity_finiteness :
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a)
      (hgt : ∀ t : Fin m, c < x t) (hc3 : c % 3 ≠ 0),
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v) ∧
        (∀ v ∈ V,
          (3 ∣ u (nextV v) ↔ 2 ∣ d v) ∧
          (d v % 2 = 1 → padicValNat 3 (u (nextV v)) = 0) ∧
          (1 ≤ padicValNat 3 (u (nextV v)) →
            2 * 3 ^ (min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) - 1) ∣ d v ∧
            2 * 3 ^ (min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) - 1) ≤ d v))) ∧
    (∀ {x_v x_nv h d u : ℕ}, 1 ≤ d → 1 ≤ u →
      x_v + 1 = 2 ^ h * u → 2 ^ d * x_nv + 1 = 3 ^ h * u → x_nv + 1 ≤ (x_v + 1) ^ 2) ∧
    (∀ D_W : ℕ, 1 ≤ D_W → ∃ X_DW M_DW : ℕ, 1 ≤ X_DW ∧ 1 ≤ M_DW ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
        (_hgt : ∀ t : Fin m, 1 < x t),
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
          (Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
            ∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
              x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) ∧
          ((V.image (fun v => threeFreeNat (u v))).card ≤ D_W →
            (∀ v ∈ V, x v ≤ X_DW) ∧ V.card ≤ X_DW ∧ m ≤ M_DW)) ∧
    (IsPrimitiveAffineSyracuseCycle 5 3 ![23, 37, 29] ![1, 2, 2] ∧
      (∀ t : Fin 3, 5 < (![23, 37, 29] : Fin 3 → ℕ) t) ∧
      (cycleValleys (by decide : 1 ≤ 3) ![1, 2, 2]).card = 2 ∧
      (![23, 37, 29] : Fin 3 → ℕ) 0 + 5 = 2 ^ 2 * 7 ∧
      (![23, 37, 29] : Fin 3 → ℕ) 2 + 5 = 2 ^ 1 * 17 ∧
      threeFreeNat 7 = 7 ∧ threeFreeNat 17 = 17) :=
  ⟨fun x a hp hgt hc3 => exact_three_adic_valley_parity_and_lte_drop_bound x a hp hgt hc3,
   fun hd hu hx hstep => valley_next_add_one_le_sq hd hu hx hstep,
   all_r_bounded_sixFree_core_diversity_finiteness,
   f2_3x_plus_5_dw2_contrast_witness⟩

end CollatzAnalytic.Campaign43DeterministicABCBridge1RemainderBootstrapAndCoreDiversity

-- APAF Bioinformatics | Campaign43DeterministicABCBridge1RemainderBootstrapAndCoreDiversity.lean | Approved | 2026-12-13
