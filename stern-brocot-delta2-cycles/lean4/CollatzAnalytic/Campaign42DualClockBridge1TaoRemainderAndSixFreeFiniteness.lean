/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DualClockAlmostLinearBridge1Core
import CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
import CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore

/-!
# Campaign 42 Facade: Dual-Clock Almost-Linear Bridge 1, Tao Remainder, & All-`r` `{2, 3}`-Free Finiteness

Exports the three audited principal Campaign 42 declarations (`342..344` in
`KernelVerification/Part2.lean`):

- `342`: `campaign42_dual_clock_almost_linear_bridge1`
- `343`: `campaign42_tao_floor_equivalence_and_archimedean_remainder`
- `344`: `campaign42_valley_core_coupling_and_all_r_sixfree_finiteness`
-/

namespace CollatzAnalytic.Campaign42DualClockBridge1TaoRemainderAndSixFreeFiniteness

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
open CollatzAnalytic.PathConstrainedNonZeroQBridge1Core
open CollatzAnalytic.CramerBinomialFourthMomentEscapeBase
open CollatzAnalytic.DiffusiveGamblersRuinBridge1Core
open CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase
open CollatzAnalytic.DualClockAlmostLinearBridge1Core
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.HighFloorUnboundedPigeonholePackingCore
open CollatzAnalytic.MultiTreeHighFloorSeriesAndHarmonicBarrierCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ModSixHarmonicLogSteinerAndRisingExcursionCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
open CollatzAnalytic.UniversalRCircuitCascadeAndLogValleyGrowthCore
open CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore
open CollatzAnalytic.ValleyCoreCouplingAndAllRSixFreeFinitenessCore

/-- **Campaign 42 Principal Declaration `342` (`Track 42A`, Dual-Clock Almost-Linear Bridge 1):**
Packages:
1. One-sided Cramér lower escape (`cramer_one_sided_lower_escape_one_48th`: `≤ 47/48` for `B = 32*T^2 + 1`);
2. Single-point `B`-step stubborn `3`-adic cap and one-sided strip (`stubborn_b_step_one_sided_lower_strip_and_v3_cap`);
3. Single-point dual-clock block contraction (`dual_clock_single_point_block_contraction`: `≤ 1 - 1/4860000`);
4. Multi-block exponential power decay (`dual_clock_multi_block_contraction_pow`);
5. Almost-linear `L / (log L)^2` `{2, 3}`-free Bridge 1 closure (`almost_linear_three_free_floor_closes_superpoly_bridge1`). -/
theorem campaign42_dual_clock_almost_linear_bridge1 :
    (∀ T : ℕ, let B := 32 * T ^ 2 + 1
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin B → Fin 4 => -((T : ℝ)) ≤ cramerCenteredWalk B ω),
        cramerPathProb B ω ≤ 47 / 48) ∧
    (∀ {L B r₀ a₀ T : ℕ} (ξ : ZMod (2 ^ L)), ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) → r₀ + B ≤ L / 6 →
      ∀ ω : Fin B → Fin 4,
        (∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r₀ + t) (pathA a₀ ω t)) →
        (∑ i : Fin B, (ω i).1 ≤ padicValNat 3 (srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)).natAbs) ∧
        (((2 : ℤ) ^ (L - 3 * r₀) ≤ 160 * (2 : ℤ) ^ T * |srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)|) →
          -((T : ℝ)) ≤ cramerCenteredWalk B ω)) ∧
    (∀ {L r a T : ℕ} (ξ : ZMod (2 ^ L)), ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) →
      r + (32 * T ^ 2 + 1) + 3 ≤ L / 6 → a ≤ 3 * r →
      (IsStubbornState L ξ r a →
        (2 : ℤ) ^ (L - 3 * r) ≤
          160 * (2 : ℤ) ^ T * (3 : ℤ) ^ ((3 * (32 * T ^ 2 + 1) + 1) / 2) *
            |threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a))|) →
      tailPathSum L ξ (32 * T ^ 2 + 1 + 3) r a (fun _ => 1) ≤ 1 - 1 / 4860000) ∧
    (∀ {L T : ℕ} (ξ : ZMod (2 ^ L)), ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) →
      (∀ r' a' : ℕ, L / 12 ≤ r' → r' < L / 6 → a' ≤ 3 * r' →
        Nat.log 3 (circDist L ξ) < a' → IsStubbornState L ξ r' a' →
        (2 : ℤ) ^ (L - 3 * r') ≤
          160 * (2 : ℤ) ^ T * (3 : ℤ) ^ ((3 * (32 * T ^ 2 + 1) + 1) / 2) *
            |threeFreePart (srem (L - 3 * r') (proj3Residue L ξ r' a'))|) →
      ∀ k r a : ℕ, L / 12 ≤ r → r + k * (32 * T ^ 2 + 1 + 3) ≤ L / 6 → a ≤ 3 * r →
        Nat.log 3 (circDist L ξ) < a →
        tailPathSum L ξ (k * (32 * T ^ 2 + 1 + 3)) r a (fun _ => 1) ≤ (1 - 1 / 4860000 : ℝ) ^ k) ∧
    (AlmostLinearPolyBandThreeFreeFloor →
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
  ⟨cramer_one_sided_lower_escape_one_48th,
   fun ξ hξ hdist hRB ω hall => stubborn_b_step_one_sided_lower_strip_and_v3_cap ξ hξ hdist hRB ω hall,
   fun ξ hξ hdist hRB ha hfl => dual_clock_single_point_block_contraction ξ hξ hdist hRB ha hfl,
   fun ξ hξ hdist hfl k r a hr1 hr2 ha hlog =>
     dual_clock_multi_block_contraction_pow ξ hξ hdist hfl k r a hr1 hr2 ha hlog,
   almost_linear_three_free_floor_closes_superpoly_bridge1⟩

/-- **Campaign 42 Principal Declaration `343` (`Track 42B`, Tao Equivalence & Real `3x - 1` Remainder):**
Packages:
1. `tao_almost_all_iff_floor_log_density_vanishes`;
2. `unbounded_orbit_forces_cofinite_disjoint_trees_above_every_floor`;
3. `tao_2019_plus_uniform_live_tree_log_density_closes_tier3c`;
4. `syracuse_affine_sum_identity`;
5. `harmonic_convergence_forces_archimedean_limit_and_real_3x_minus_1_remainder`. -/
theorem campaign42_tao_floor_equivalence_and_archimedean_remainder :
    (TaoAlmostAllArbitrarilySmall ↔ TaoLogDensityZeroAboveFloor) ∧
    (∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ → ∀ M : ℕ,
      ∃ u : ℕ → ℕ,
        IsNonperiodicSyracuseOrbit u ∧
        (∀ t s : ℕ, 2 * M + 2 < iterShortcut s (u t)) ∧
        ∃ F_M : Finset ℕ, F_M.card ≤ M ∧
          ∀ t : ℕ, 1 ≤ t → t ∉ F_M →
            let w := orbitLiveSideRoot u t
            1 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧
            ∀ n : ℕ, ReachesSeed w n → CollatzMinBound M n) ∧
    (TaoAlmostAllArbitrarilySmall → UniformLowerLogDensityEveryLiveTree →
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → ¬ UnboundedOrbit x₀) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
      (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t) * (u N : ℝ) / (3 : ℝ) ^ N =
        (u 0 : ℝ) + (1 / 3 : ℝ) * ∑ t ∈ Finset.range N,
          (2 : ℝ) ^ (∑ i ∈ Finset.range t, syrExp u hu i) / (3 : ℝ) ^ t) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
      let K_carry : ℝ := Real.exp ((1 / (u 0 : ℝ) + C) / 3)
      let α := syrArchimedeanLimit u hu
      let R := syrArchimedeanRemainder u hu
      (u 0 : ℝ) < α ∧ α ≤ K_carry * (u 0 : ℝ) ∧
      (∀ N : ℕ, R N = (1 / 3 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) *
          ∑' k : ℕ, (2 : ℝ) ^ S (N + k) / (3 : ℝ) ^ (N + k)) ∧
      (∀ N : ℕ, (1 / 3 : ℝ) < R N) ∧
      (∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N * R (N + 1) = 3 * R N - 1) ∧
      (∀ N : ℕ, (2 : ℝ) ^ syrExp u hu N < 9 * R N - 3) ∧
      (∀ N : ℕ, R N < 1 →
        Int.floor (α * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N)) = (u N : ℤ) ∧ syrExp u hu N ≤ 2) ∧
      (∀ B : ℝ, ∃ N : ℕ, B ≤ ∑ t ∈ Finset.range N, (1 : ℝ) / R t)) :=
  ⟨tao_almost_all_iff_floor_log_density_vanishes,
   fun hx0 hunb M => unbounded_orbit_forces_cofinite_disjoint_trees_above_every_floor hx0 hunb M,
   fun htao hunif {_x₀} hx0 => tao_2019_plus_uniform_live_tree_log_density_closes_tier3c htao hunif hx0,
   fun hu N => syracuse_affine_sum_identity hu N,
   fun {_u} hu {_C} hC hser => harmonic_convergence_forces_archimedean_limit_and_real_3x_minus_1_remainder hu hC hser⟩

/-- **Campaign 42 Principal Declaration `344` (`Track 42C`, Valley-Core Coupling & All-`r` Finiteness):**
Packages:
1. `exact_valley_to_valley_coupling_and_dual_harmonic_pinch`;
2. `rising_same_sixFree_valley_core_wu_cap`;
3. `all_r_same_sixFree_core_and_3smooth_valley_finiteness`;
4. `constant_cofactor_mod4_order2_rigidity_and_foil_contrast`. -/
theorem campaign42_valley_core_coupling_and_all_r_sixfree_finiteness :
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a)
      (hgt : ∀ t : Fin m, c < x t),
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      let P := ∑ t : Fin m, a t
      let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        V.Nonempty ∧ (∑ v ∈ V, h v = m) ∧ (∑ v ∈ V, (h v + d v) = P) ∧
        (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v ∧
          c ≤ 3 ^ h v * u v ∧ 2 ^ d v * x (nextV v) = 3 ^ h v * u v - c ∧
          2 ^ (d v + h (nextV v)) * u (nextV v) = 3 ^ h v * u v + c * (2 ^ d v - 1) ∧
          padicValNat 2 (3 ^ h v * u v + c * (2 ^ d v - 1)) = d v + h (nextV v)) ∧
        ((2 : ℝ) ^ P / (3 : ℝ) ^ m =
          ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)))) ∧
        ((c : ℝ) / 2 * ∑ v ∈ V, ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)) < δ) ∧
        (δ < (c : ℝ) * ∑ v ∈ V, ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)))) ∧
    (∃ X_Wu : ℕ, 1 ≤ X_Wu ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
        (hgt : ∀ t : Fin m, 1 < x t),
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∀ (h d u : Fin m → ℕ) (nextV : Fin m → Fin m),
          Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) →
          (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
            x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) →
          ∀ v ∈ V, threeFreeNat (u v) = threeFreeNat (u (nextV v)) → x v ≤ x (nextV v) →
            x (nextV v) ≤ X_Wu) ∧
    (∃ X_Wu M_Wu : ℕ, 1 ≤ X_Wu ∧ 1 ≤ M_Wu ∧
      ∀ {m W : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
        (_hgt : ∀ t : Fin m, 1 < x t),
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
          (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
            x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) ∧
          ((∀ v ∈ V, threeFreeNat (u v) = W) →
            (∀ v ∈ V, x v ≤ X_Wu) ∧ V.card ≤ X_Wu ∧ m ≤ M_Wu)) ∧
    ((∀ {m U : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
      (_hgt : ∀ t : Fin m, 1 < x t), 3 ≤ U →
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      ∀ h d u : Fin m → ℕ, ∀ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) →
        (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) →
        (∀ v ∈ V, u v = U) →
        ∀ v ∈ V, U ∣ 2 ^ d v - 1 ∧ 2 ≤ d v ∧
          (U % 4 = 1 → h v % 2 = 0) ∧ (U % 4 = 3 → h v % 2 = 1)) ∧
     ((∃ x a : Fin 2 → ℕ, x = ![5, 7] ∧ a = ![1, 2] ∧
        (∀ t : Fin 2, 1 < x t ∧ x t % 2 = 1 ∧ 1 ≤ a t ∧
          2 ^ (a t) * x ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ = 3 * x t - 1) ∧
        x 0 - 1 = 2 ^ 2 * 1) ∧
      (IsPrimitiveAffineSyracuseCycle 5 3 ![19, 31, 49] ![1, 1, 3] ∧
        (cycleValleys (by decide : 1 ≤ 3) ![1, 1, 3]).card = 1 ∧
        (![19, 31, 49] : Fin 3 → ℕ) 0 + 5 = 2 ^ 3 * 3 ∧
        threeFreeNat 3 = 1))) :=
  ⟨exact_valley_to_valley_coupling_and_dual_harmonic_pinch,
   rising_same_sixFree_valley_core_wu_cap,
   all_r_same_sixFree_core_and_3smooth_valley_finiteness,
   constant_cofactor_mod4_order2_rigidity_and_foil_contrast⟩

end CollatzAnalytic.Campaign42DualClockBridge1TaoRemainderAndSixFreeFiniteness

-- APAF Bioinformatics | Campaign42DualClockBridge1TaoRemainderAndSixFreeFiniteness.lean | Approved | 2026-12-13
