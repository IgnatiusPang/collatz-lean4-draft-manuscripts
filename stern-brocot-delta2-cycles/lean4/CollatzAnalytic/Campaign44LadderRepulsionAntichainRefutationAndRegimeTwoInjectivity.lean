/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LadderRepulsionAntiReentryAndTinyGapABCCore
import CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
import CollatzAnalytic.KirchhoffCriticalBetaOneAndValleyRemainderCore
import CollatzAnalytic.GlobalValleyTransitivityAndBudgetCore
import CollatzAnalytic.GlobalValleyBudgetCrashAndRegimeTwoCoreInjectivityCore

/-!
# Campaign 44: `{2, 3}`-Free Ladder Repulsion, Antichain Refutation, & Regime-2 Core Injectivity

Principal synthesis module exporting the three Campaign 44 advances across Bridge 1, Tier 3C, and
Tier 3A (`348..350`):

1. **`campaign44_ladder_repulsion_anti_reentry_and_tiny_gap_abc_bridge1` (`Track 44A`):**
   Combines pairwise `{2, 3}`-free ladder repulsion, global telescoping depth conservation and
   `≤ (2 * L) / D + 2` deep-ladder count caps, unconditional `1`-step (`da ≤ 3`) and `2`-step
   (`da ≤ 4`) exhausted-state anti-reentry locks, and the weakened `TwoThreeTinyGapSubLogABC`
   reduction closing full `Bridge 1` (`SubLogLinearThreeFreeFloor`, polynomial `swap3Avg`, `cellTV`,
   `w1Dist`, and Post-Meander `K^(-3/2 - η)` sparsity).
2. **`campaign44_antichain_power_refutation_beta_one_and_valley_remainder` (`Track 44B`):**
   Combines unconditional `DE-0110` refutation (`¬ PowerDecayLowerLogDensity β` for all `0 ≤ β ≤ 3 / 5`)
   via pairwise-disjoint `syrLevelFive` Syracuse antichains with the critical Kirchhoff `β = 1` +
   Tao (2019) harmonic-convergence force, `3^N / 2^(S_N) → +∞`, peak excess bounds, and the exact
   archimedean valley-to-valley remainder recurrence `2^(h - 1 + d) E_(N + h) = 3^h E_N - 2^(h - 1) (2^d - 2)`.
3. **`campaign44_valley_budget_crash_regime_two_injectivity_and_growing_dw` (`Track 44C`):**
   Synthesises canonical first-return `nextV` transitivity on `cycleValleys`, global `3`-adic drop
   budgets (`V.card + |V_{3∣u}| ≤ P - m`, weighted LTE sum `≤ P - m`, `P < 2 * m` at `c = 1`),
   Regime-2 `{2, 3}`-free core injectivity (`M_lo ≥ C₉ · V.card · (2P)^9 → D_W = V.card`),
   the linear-times-exponential cap `Nat.log 2 (x_max + 1) < A_grow * (D_W + 1) * 2^D_W`, and the
   certified `Foil F2` (`3x + 13`, `m = 15`) `D_W = 4 < 5` contrast witness.
-/

namespace CollatzAnalytic.Campaign44LadderRepulsionAntichainRefutationAndRegimeTwoInjectivity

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
open CollatzAnalytic.LadderRepulsionAntiReentryAndTinyGapABCCore
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.MultiTreeHighFloorSeriesAndHarmonicBarrierCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.KirchhoffCriticalBetaOneAndValleyRemainderCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore
open CollatzAnalytic.MultiValleyCoreDiversityFinitenessAndThreeAdicLTECore
open CollatzAnalytic.GlobalValleyTransitivityAndBudgetCore
open CollatzAnalytic.GlobalValleyBudgetCrashAndRegimeTwoCoreInjectivityCore

/-- **Campaign 44 Principal Theorem 1 (`Track 44A` Bridge 1 Synthesis):** -/
theorem campaign44_ladder_repulsion_anti_reentry_and_tiny_gap_abc_bridge1 :
    (∀ {L M K₁ K₂ : ℕ} (hML : M ≤ L) (_hK : K₁ < K₂) (ξ : ZMod (2 ^ L)),
      let u₁ := dualLadderSrem L M K₁ hML ξ
      let u₂ := dualLadderSrem L M K₂ hML ξ
      ((2 : ℤ) ^ M ∣ (3 : ℤ) ^ (K₂ - K₁) * u₂ - u₁) ∧
      (¬ ((3 : ℤ) ∣ u₁) →
        (3 : ℤ) ^ (K₂ - K₁) * u₂ ≠ u₁ ∧
        (2 : ℤ) ^ M ≤ (3 : ℤ) ^ (K₂ - K₁) * |u₂| + |u₁| ∧
        (4 * |u₁| ≤ (2 : ℤ) ^ M → 3 * (2 : ℤ) ^ M ≤ 4 * (3 : ℤ) ^ (K₂ - K₁) * |u₂|))) ∧
    (∀ {L M : ℕ} (hML : M ≤ L) (ξ : ZMod (2 ^ L)),
      (∀ {m : ℕ} (K : Fin (m + 1) → ℕ), StrictMono K → K ⟨m, Nat.lt_succ_self m⟩ ≤ L →
        (∀ i : Fin (m + 1), ¬ ((3 : ℤ) ∣ dualLadderSrem L M (K i) hML ξ) ∧
          dualLadderSrem L M (K i) hML ξ ≠ 0 ∧
          4 * |dualLadderSrem L M (K i) hML ξ| ≤ (2 : ℤ) ^ M) →
        ∑ i : Fin m, Real.log ((3 * (2 : ℝ) ^ M) / (4 * (|(dualLadderSrem L M (K i.succ) hML ξ)| : ℝ))) ≤
          (L : ℝ) * Real.log 3) ∧
      (∀ D : ℕ, 1 ≤ D →
        let S_D := (Finset.range (L + 1)).filter (fun K =>
          ¬ ((3 : ℤ) ∣ dualLadderSrem L M K hML ξ) ∧
          dualLadderSrem L M K hML ξ ≠ 0 ∧
          4 * (2 : ℤ) ^ D * |dualLadderSrem L M K hML ξ| ≤ (2 : ℤ) ^ M)
        ((S_D.card - 1 : ℕ) : ℝ) * ((D : ℝ) * Real.log 2) ≤ (L : ℝ) * Real.log 3 ∧
        S_D.card ≤ (2 * L) / D + 2)) ∧
    (∀ {L r a : ℕ} (ξ : ZMod (2 ^ L)),
      160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      ¬ ((3 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a)) →
      (3 * (r + 1) ≤ L → ∀ da : ℕ, da ≤ 3 →
        160 * |srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + da))| ≤
          (2 : ℤ) ^ (L - 3 * (r + 1)) →
        da = 0 ∧ padicValNat 3 (srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + da))).natAbs = 0 ∧
          srem (L - 3 * (r + 1)) (proj3Residue L ξ (r + 1) (a + da)) =
            srem (L - 3 * r) (proj3Residue L ξ r a) ∧
          ¬ IsStubbornState L ξ (r + 1) (a + da)) ∧
      (3 * (r + 2) ≤ L → ∀ da : ℕ, da ≤ 4 →
        160 * |srem (L - 3 * (r + 2)) (proj3Residue L ξ (r + 2) (a + da))| ≤
          (2 : ℤ) ^ (L - 3 * (r + 2)) →
        da = 0 ∧ padicValNat 3 (srem (L - 3 * (r + 2)) (proj3Residue L ξ (r + 2) (a + da))).natAbs = 0 ∧
          srem (L - 3 * (r + 2)) (proj3Residue L ξ (r + 2) (a + da)) =
            srem (L - 3 * r) (proj3Residue L ξ r a) ∧
          ¬ IsStubbornState L ξ (r + 2) (a + da))) ∧
    (SubLogEffectiveABCConjecture → TwoThreeTinyGapSubLogABC) ∧
    (TwoThreeTinyGapSubLogABC →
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
  ⟨fun hML hK ξ => three_free_ladder_pairwise_repulsion hML hK ξ,
   fun hML ξ => three_free_ladder_telescoping_depth_and_count_cap hML ξ,
   fun ξ hbox hndiv => exhausted_stubborn_one_step_and_two_step_anti_reentry_lock ξ hbox hndiv,
   sublog_effective_abc_implies_two_three_tiny_gap_abc,
   two_three_tiny_gap_abc_closes_full_bridge1⟩

/-- **Campaign 44 Principal Theorem 2 (`Track 44B` Tier 3C Synthesis):** -/
theorem campaign44_antichain_power_refutation_beta_one_and_valley_remainder :
    (PowerDecayLowerLogDensity 0 ↔ UniformLowerLogDensityEveryLiveTree) ∧
    (∀ {β₁ β₂ : ℝ}, 0 ≤ β₁ → β₁ ≤ β₂ →
      PowerDecayLowerLogDensity β₁ → PowerDecayLowerLogDensity β₂) ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 3 / 5 → ¬ PowerDecayLowerLogDensity β) ∧
    (TaoAlmostAllArbitrarilySmall → LinearInverseLowerLogDensityEveryLiveTree →
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ u : ℕ → ℕ, ∃ hu : IsNonperiodicSyracuseOrbit u, ∃ C : ℝ, 0 < C ∧
        (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
        let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
        let α := syrArchimedeanLimit u hu
        let R := syrArchimedeanRemainder u hu
        let E : ℕ → ℝ := fun N => R N - 1
        let B : ℕ → ℝ := fun N => (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N
        (∀ N : ℕ, 1 + (2 / 3 : ℝ) ^ (padicValNat 2 (u N + 1)) ≤ R N) ∧
        (∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N < 3 * R N - 1) ∧
        (∀ N : ℕ, B N ≤ B (N + 1) ∧ B N < α) ∧
        (∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ (3 : ℝ) ^ N / (2 : ℝ) ^ S N) ∧
        (∀ N : ℕ, 2 ≤ syrExp u hu N →
          ((2 : ℝ) ^ syrExp u hu N - 2) / 3 < E N ∧
          (2 / 3 : ℝ) < E N ∧ (5 / 3 : ℝ) < R N ∧
          (2 / 3 : ℝ) * ((2 : ℝ) ^ S N / (3 : ℝ) ^ N) < α - B N) ∧
        (∀ N : ℕ,
          let h := padicValNat 2 (u N + 1)
          let d := syrExp u hu (N + (h - 1))
          1 ≤ h ∧ (∀ j < h - 1, syrExp u hu (N + j) = 1) ∧ 2 ≤ d ∧
          (2 : ℝ) ^ (h - 1 + d) * E (N + h) = (3 : ℝ) ^ h * E N - (2 : ℝ) ^ (h - 1) * ((2 : ℝ) ^ d - 2) ∧
          (2 / 3 : ℝ) ^ h * ((2 : ℝ) ^ (d - 1) - 1) < E N)) :=
  ⟨power_decay_zero_iff_uniform,
   fun h0 hle hp => power_decay_mono h0 hle hp,
   not_power_decay_lower_log_density_le_three_fifths,
   fun htao hlin _ hx0 hunb =>
     tao_2019_plus_beta_one_closes_harmonic_and_valley_remainder_cascade htao hlin hx0 hunb⟩

/-- **Campaign 44 Principal Theorem 3 (`Track 44C` Tier 3A Synthesis):** -/
theorem campaign44_valley_budget_crash_regime_two_injectivity_and_growing_dw :
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) → c % 3 ≠ 0 →
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      let P := ∑ t : Fin m, a t
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        V.Nonempty ∧
        (∀ v₁ ∈ V, ∀ v₂ ∈ V, ∃ k : ℕ, k < V.card ∧ nextV^[k] v₁ = v₂) ∧
        (∀ v₀ ∈ V, Set.InjOn (fun k => nextV^[k] v₀) (Finset.range V.card)) ∧
        (∑ v ∈ V, h v = m) ∧
        (∑ v ∈ V, d v = P - m) ∧
        (V.card + (V.filter (fun v => 3 ∣ u v)).card ≤ P - m) ∧
        (∑ v ∈ V, (if 3 ∣ u (nextV v) then
          2 * 3 ^ (min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) - 1) else 1) ≤ P - m) ∧
        (∀ v ∈ V, 3 ∣ u (nextV v) →
          min (padicValNat 3 (u (nextV v))) (h v + padicValNat 3 (u v)) ≤ Nat.log 3 (P - m) + 1) ∧
        (c = 1 → P < 2 * m) ∧
        (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v)) ∧
    (∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
      (∀ t : Fin m, 1 < x t) →
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      let P := ∑ t : Fin m, a t
      let C₉ := linear_form_two_log_kappa9_unconditional.choose
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) ∧
        (∀ M_lo : ℕ, (∀ t : Fin m, M_lo ≤ x t) → 2 * V.card ≤ M_lo →
          ((∃ v₁ ∈ V, ∃ v₂ ∈ V, v₁ ≠ v₂ ∧ threeFreeNat (u v₁) = threeFreeNat (u v₂)) →
            (M_lo : ℝ) < C₉ * (V.card : ℝ) * (2 * (P : ℝ)) ^ 9) ∧
          (C₉ * (V.card : ℝ) * (2 * (P : ℝ)) ^ 9 ≤ (M_lo : ℝ) →
            Set.InjOn (fun v => threeFreeNat (u v)) (V : Set (Fin m)) ∧
            (V.image (fun v => threeFreeNat (u v))).card = V.card))) ∧
    (∃ A_grow : ℕ, 1 ≤ A_grow ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
        (_hgt : ∀ t : Fin m, 1 < x t),
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
          (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
            x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) ∧
          let D_W := (V.image (fun v => threeFreeNat (u v))).card
          ∀ x_max : ℕ, (∃ t₀ : Fin m, x t₀ = x_max ∧ ∀ t : Fin m, x t ≤ x_max) →
            Nat.log 2 (x_max + 1) < A_grow * (D_W + 1) * 2 ^ D_W) ∧
    (∃ (x a : Fin 15 → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 13 15 x a),
      (∀ t : Fin 15, 13 < x t) ∧
      (cycleValleys hp.2.2.2.1 a).card = 5 ∧
      ∃ h d u : Fin 15 → ℕ, ∃ nextV : Fin 15 → Fin 15,
        (∀ v ∈ cycleValleys hp.2.2.2.1 a, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + 13 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 13 = 3 ^ h v * u v) ∧
        ((cycleValleys hp.2.2.2.1 a).image (fun v => threeFreeNat (u v))).card = 4 ∧
        ((cycleValleys hp.2.2.2.1 a).image (fun v => threeFreeNat (u v))).card <
          (cycleValleys hp.2.2.2.1 a).card) := by
  refine ⟨fun x a hp hgt hc3 => ?_, fun x a hp hgt => ?_,
    growing_core_diversity_effective_finiteness, f2_3x_plus_13_dw_lt_v_contrast_witness⟩
  · intro hm V P
    rcases global_three_adic_valley_budget_and_crash_law x a hp hgt hc3 with
      ⟨h, d, u, nextV, hbij, hneV, hsum_h, hsum_d, hpar, hlte, hcrash, hc1, hcoup⟩
    have htrans := gvbc_nextV_transitive_and_distinct x a hp hgt h d u nextV hbij hneV hcoup
    exact ⟨h, d, u, nextV, hbij, hneV, htrans.1, htrans.2.1,
      hsum_h, hsum_d, hpar, hlte, hcrash, hc1, hcoup⟩
  · exact repeated_sixFree_core_forces_poly_xmin_and_regime_two_injectivity x a hp hgt

end CollatzAnalytic.Campaign44LadderRepulsionAntichainRefutationAndRegimeTwoInjectivity

/- APAF Bioinformatics | Campaign44LadderRepulsionAntichainRefutationAndRegimeTwoInjectivity.lean | Approved | 2026-12-13 -/
