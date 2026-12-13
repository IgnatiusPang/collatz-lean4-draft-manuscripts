/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DiffusiveGamblersRuinBridge1Core
import CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
import CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore

/-!
# Campaign 41 Facade: Diffusive Bridge 1 (`√L/log L`), Log-Density Carry Lock, & Dual `r`-Valley Extinction

Exports the three audited principal Campaign 41 declarations (`339..341` in
`KernelVerification/Part2.lean`):

- `339`: `campaign41_diffusive_gamblers_ruin_superpoly_bridge1`
- `340`: `campaign41_log_density_tree_packing_and_syracuse_carry_lock`
- `341`: `campaign41_exact_dual_r_valley_pinch_and_mersenne_extinction`
-/

namespace CollatzAnalytic.Campaign41DiffusiveBridge1LogDensityCarryLockAndDualRValley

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
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.HighFloorUnboundedPigeonholePackingCore
open CollatzAnalytic.MultiTreeHighFloorSeriesAndHarmonicBarrierCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ModSixHarmonicLogSteinerAndRisingExcursionCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
open CollatzAnalytic.UniversalRCircuitCascadeAndLogValleyGrowthCore
open CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore

/-- **Campaign 41 Principal Declaration `339` (`Track 41A`, Diffusive Gambler's Ruin Bridge 1):**
Packages:
1. Paley–Zygmund binomial escape (`cramer_centered_binomial_escape_one_twelfth`: `≥ 1/12` escape);
2. Iterated `B`-step stubborn ladder product and height strip (`stubborn_b_step_ladder_product_and_strip`);
3. Unconditional `1 - 1 / 1215000` block contraction (`diffusive_block_contraction_le_one_sub_inv_1215000`);
4. Multi-block exponential power decay (`diffusive_multi_block_contraction_pow`);
5. Super-polynomial polynomial-band Bridge 1 closure (`subsqrt_poly_band_depth_closes_superpoly_bridge1`:
   `swap3Avg = O_D(L^(-N))`, `cellTV (a_poly L) = O(L^(-A))`, `w1Dist = O(L^(-A))`, and Post-Meander
   `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` shell sparsity from `SubSqrtPolyBandCorridorDepth`). -/
theorem campaign41_diffusive_gamblers_ruin_superpoly_bridge1 :
    (∀ T : ℕ, let B := 2 * T ^ 2 + 1
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin B → Fin 4 => |cramerCenteredWalk B ω| ≤ (T : ℝ)),
        cramerPathProb B ω ≤ 11 / 12) ∧
    (∀ {L B r₀ a₀ T : ℕ} (ξ : ZMod (2 ^ L)), ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) → r₀ + B ≤ L / 6 →
      ∀ ω : Fin B → Fin 4,
        (∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r₀ + t) (pathA a₀ ω t)) →
        ((2 : ℤ) ^ (L - 3 * r₀) ≤ 160 * (2 : ℤ) ^ T * |srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)|) →
        ((2 : ℤ) ^ (L - 3 * (r₀ + B)) ≤
          160 * (2 : ℤ) ^ T * |srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B))|) →
        (3 : ℤ) ^ (∑ i : Fin B, (ω i).1) *
            srem (L - 3 * (r₀ + B)) (proj3Residue L ξ (r₀ + B) (pathA a₀ ω B)) =
          srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀) ∧
        |cramerCenteredWalk B ω| ≤ (T : ℝ)) ∧
    (∀ {L r a T : ℕ} (ξ : ZMod (2 ^ L)), ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) →
      r + (2 * T ^ 2 + 1) + 3 ≤ L / 6 → a ≤ 3 * r → Nat.log 3 (circDist L ξ) < a →
      (∀ r' a' : ℕ, r ≤ r' → r' ≤ r + (2 * T ^ 2 + 1) → a ≤ a' → a' ≤ 3 * r' →
        IsStubbornState L ξ r' a' →
        (2 : ℤ) ^ (L - 3 * r') ≤ 160 * (2 : ℤ) ^ T * |srem (L - 3 * r') (proj3Residue L ξ r' a')|) →
      tailPathSum L ξ (2 * T ^ 2 + 1 + 3) r a (fun _ => 1) ≤ 1 - 1 / 1215000) ∧
    (∀ {L T : ℕ} (ξ : ZMod (2 ^ L)), ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) →
      (∀ r' a' : ℕ, L / 12 ≤ r' → r' < L / 6 → a' ≤ 3 * r' →
        Nat.log 3 (circDist L ξ) < a' → IsStubbornState L ξ r' a' →
        (2 : ℤ) ^ (L - 3 * r') ≤ 160 * (2 : ℤ) ^ T * |srem (L - 3 * r') (proj3Residue L ξ r' a')|) →
      ∀ k r a : ℕ, L / 12 ≤ r → r + k * (2 * T ^ 2 + 1 + 3) ≤ L / 6 → a ≤ 3 * r →
        Nat.log 3 (circDist L ξ) < a →
        tailPathSum L ξ (k * (2 * T ^ 2 + 1 + 3)) r a (fun _ => 1) ≤ (1 - 1 / 1215000 : ℝ) ^ k) ∧
    (∀ _hsub : SubSqrtPolyBandCorridorDepth,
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
  ⟨cramer_centered_binomial_escape_one_twelfth,
   fun ξ hξ hdist hRB ω hall h0 hB => stubborn_b_step_ladder_product_and_strip ξ hξ hdist hRB ω hall h0 hB,
   fun ξ hξ hdist hRB ha hlog hdepth =>
     diffusive_block_contraction_le_one_sub_inv_1215000 ξ hξ hdist hRB ha hlog hdepth,
   fun ξ hξ hdist hdepth k r a hr1 hr2 ha hlog =>
     diffusive_multi_block_contraction_pow ξ hξ hdist hdepth k r a hr1 hr2 ha hlog,
   subsqrt_poly_band_depth_closes_superpoly_bridge1⟩

/-- **Campaign 41 Principal Declaration `340` (`Track 41B`, Log-Density Packing & Carry-Product Lock):**
Packages:
1. `positive_log_density_and_zero_unbounded_log_density_closes_tier3c`;
2. `inverse_linear_log_density_forces_harmonic_convergence`;
3. `syracuse_exact_carry_product_identity`;
4. `harmonic_convergence_forces_syracuse_carry_lock_and_homogeneous_limit`;
5. `inverse_linear_log_density_implies_carry_lock`. -/
theorem campaign41_log_density_tree_packing_and_syracuse_carry_lock :
    (PositiveLogDensityEveryLiveTree → LogDensityZeroUnbounded →
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → ¬ UnboundedOrbit x₀) ∧
    (InverseLinearLogDensity → ∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ u : ℕ → ℕ,
        IsNonperiodicSyracuseOrbit u ∧ ¬ ReachesSeed 1 (u 0) ∧
        (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ 22 / c₀)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
      (u N : ℝ) =
        (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t)) *
          ∏ t ∈ Finset.range N, (1 + 1 / (3 * (u t : ℝ)))) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
      let K_carry : ℝ := Real.exp ((1 / (u 0 : ℝ) + C) / 3)
      1 ≤ K_carry ∧
      (∀ N : ℕ, ∏ t ∈ Finset.range N, (1 + 1 / (3 * (u t : ℝ))) ≤ K_carry) ∧
      (∀ N : ℕ, (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N) ≤ (u N : ℝ) ∧
        (u N : ℝ) ≤ K_carry * (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ S N)) ∧
      (∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ (3 : ℝ) ^ N / (2 : ℝ) ^ S N) ∧
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (2 : ℝ) ^ S t / (3 : ℝ) ^ t ≤ K_carry * (u 0 : ℝ) * C) ∧
      (∀ N : ℕ, 1 ≤ N →
        Real.logb 2 ((N : ℝ) / (K_carry * (u 0 : ℝ) * C)) ≤
          (1 / (N : ℝ)) * ∑ t ∈ Finset.Icc 1 N, ((t : ℝ) * Real.logb 2 3 - (S t : ℝ)))) ∧
    (InverseLinearLogDensity → ∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ u : ℕ → ℕ, ∃ hu : IsNonperiodicSyracuseOrbit u, ¬ ReachesSeed 1 (u 0) ∧
        ∃ K_carry C : ℝ, 1 ≤ K_carry ∧ 0 < C ∧
          (∀ N : ℕ, (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t)) ≤ (u N : ℝ) ∧
            (u N : ℝ) ≤ K_carry * (u 0 : ℝ) * ((3 : ℝ) ^ N / (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t))) ∧
          (∀ M : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → M ≤ (3 : ℝ) ^ N / (2 : ℝ) ^ (∑ t ∈ Finset.range N, syrExp u hu t)) ∧
          (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (2 : ℝ) ^ (∑ i ∈ Finset.range t, syrExp u hu i) / (3 : ℝ) ^ t ≤
            K_carry * (u 0 : ℝ) * C)) :=
  ⟨fun hpos hzero {_x₀} hx0 => positive_log_density_and_zero_unbounded_log_density_closes_tier3c hpos hzero hx0,
   fun hdens {_x₀} hx0 hunb => inverse_linear_log_density_forces_harmonic_convergence hdens hx0 hunb,
   fun hu N => syracuse_exact_carry_product_identity hu N,
   fun {_u} hu {_C} hC hser => harmonic_convergence_forces_syracuse_carry_lock_and_homogeneous_limit hu hC hser,
   fun hdens {_x₀} hx0 hunb => inverse_linear_log_density_implies_carry_lock hdens hx0 hunb⟩

/-- **Campaign 41 Principal Declaration `341` (`Track 41C`, Dual Simons–de Weger Pinch & Mersenne Extinction):**
Packages:
1. `exact_valley_two_adic_factorisation_and_peak_coupling`;
2. `exact_dual_r_valley_product_and_two_sided_pinch`;
3. `collatz_all_r_pure_mersenne_valley_extinction_and_f1_contrast`. -/
theorem campaign41_exact_dual_r_valley_pinch_and_mersenne_extinction :
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) →
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      let r := V.card
      let P := ∑ t : Fin m, a t
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        V.Nonempty ∧
        (∑ v ∈ V, h v = m) ∧ (∑ v ∈ V, (h v + d v) = P) ∧
        (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          padicValNat 2 (x v + c) = h v ∧ x v + c = 2 ^ h v * u v ∧
          2 ^ d v * x (nextV v) + c = 3 ^ h v * u v ∧
          2 ^ (h v + d v) * x (nextV v) + c * 2 ^ h v = 3 ^ h v * (x v + c)) ∧
        (∏ v ∈ V, (x v + c) = 2 ^ m * ∏ v ∈ V, u v) ∧ (2 ^ m ≤ ∏ v ∈ V, (x v + c)) ∧
        (∃ v_max ∈ V, (∀ v ∈ V, x v ≤ x v_max) ∧
          (m : ℝ) ≤ (r : ℝ) * Real.logb 2 ((x v_max + c : ℕ) : ℝ))) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) →
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      let r := V.card
      let P := ∑ t : Fin m, a t
      let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        ((2 : ℝ) ^ P / (3 : ℝ) ^ m =
          ∏ v ∈ V, (1 + (c : ℝ) * (1 - (2 / 3 : ℝ) ^ h v) / (x v : ℝ))) ∧
        ((2 : ℝ) ^ P / (3 : ℝ) ^ m =
          ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)))) ∧
        ((c : ℝ) / 4 * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) < δ) ∧
        (δ < (c : ℝ) * ∑ v ∈ V, (1 : ℝ) / (x v : ℝ)) ∧
        (∃ v_min : Fin m, v_min ∈ V ∧ (∀ t : Fin m, x v_min ≤ x t) ∧
          (c : ℝ) / (4 * δ) < (x v_min : ℝ) ∧ (x v_min : ℝ) < (c : ℝ) * (r : ℝ) / δ)) ∧
    ((∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
        (_hgt : ∀ t : Fin m, 1 < x t),
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
          (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
            x v + 1 = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + 1 = 3 ^ h v * u v) ∧
          ∃ v ∈ V, 3 ≤ u v) ∧
      (∃ x a : Fin 2 → ℕ, x = ![5, 7] ∧ a = ![1, 2] ∧
        (∀ t : Fin 2, 1 < x t ∧ x t % 2 = 1 ∧ 1 ≤ a t ∧
          2 ^ (a t) * x ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ = 3 * x t - 1) ∧
        x 0 - 1 = 2 ^ 2 * 1)) :=
  ⟨fun x a hp hgt => exact_valley_two_adic_factorisation_and_peak_coupling x a hp hgt,
   fun x a hp hgt => exact_dual_r_valley_product_and_two_sided_pinch x a hp hgt,
   collatz_all_r_pure_mersenne_valley_extinction_and_f1_contrast⟩

end CollatzAnalytic.Campaign41DiffusiveBridge1LogDensityCarryLockAndDualRValley

-- APAF Bioinformatics | Campaign41DiffusiveBridge1LogDensityCarryLockAndDualRValley.lean | Approved | 2026-12-13
