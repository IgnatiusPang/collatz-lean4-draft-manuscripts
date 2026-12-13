/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.GeometricBlockUnconditionalBridge1Core
import CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
import CollatzAnalytic.CriticalBetaOneSeriesAndPeakExcessCore
import CollatzAnalytic.ValleyLTEResonanceAndCompressedProductCore

/-!
# Campaign 45: Quadratic-Block Bridge 1, Boundary Antichain (`DE-0111`), & Valley `3`-Adic LTE

Principal synthesis module exporting the three Campaign 45 advances across Bridge 1, Tier 3C, and
Tier 3A (`351..353`):

1. **`campaign45_unconditional_quadratic_bridge1_barrier_and_l4_reduction` (`Track 45A`):**
   Pairs unconditional `q ≠ 0` depth bounds and quadratic-block diffusive contraction
   (`B(r) = 32 * (6r + 2)^2 + 1`, contraction `1 - 1 / 4860000`) to yield unconditional uniform
   polynomial-band `tiltedTransferDP L ξ → 0`, certifies the unconditional `3^(L/2)` stubborn-box
   barrier, and sharpens polynomial-band Bridge 1 closure to `PolyBandTiltedFourthDecay` (`L^(-4)`).
2. **`campaign45_boundary_antichain_de0111_and_beta_one_ratio_series` (`Track 45B`):**
   Constructs canonical external live children `extLiveChild M x ∈ (M, 64 * M]` forming a
   forward-invariant boundary antichain, transfers bounded Krasikov `k = 9` (`α = 81 / 100`) to
   unconditionally refute `PowerDecayLowerLogDensity β` for all `0 ≤ β < 81 / 100` (`DE-0111`), and
   upgrades critical `β = 1` harmonic convergence to summable `∑ 2^(S_t) / 3^t`, infinitely often
   superlinear `3^N / 2^(S_N)` surplus, and the exact convergent peak-excess series `HasSum ... (E N)`.
3. **`campaign45_valley_lte_resonance_compressed_product_and_foil_separation` (`Track 45C`):**
   Formalises `3`-adic Lifting The Exponent `v₃(2^d - 1) = 1 + v₃(d / 2)` for even `d ≥ 1`, exact
   valley-to-valley transition equations with `3`-adic resonance dichotomy, the exact compressed
   product identity `∏ (1 + c * (2^(d v) - 1) / (3^(h v) * u v)) = 2^P / 3^m` with `c = 1` Wu-Baker
   bound `(x_min : ℝ) ≤ C₉ * |V| * P^9`, and certified `F1` (`3x - 1`) and `F2` (`3x + 5`, `3x + 13`)
   foil separation witnesses.
-/

namespace CollatzAnalytic.Campaign45GeometricBridge1BoundaryAntichainAndValleyLTE

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.Swap3DualValuationTrigBound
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
open CollatzAnalytic.CramerBinomialFourthMomentEscapeBase
open CollatzAnalytic.OneSidedCramerEscapeAndDualClockBase
open CollatzAnalytic.DualClockAlmostLinearBridge1Core
open CollatzAnalytic.DeterministicThreeFreeExhaustionBase CollatzAnalytic.ABCBridge1ReductionCore
open CollatzAnalytic.LadderRepulsionAntiReentryAndTinyGapABCCore
open CollatzAnalytic.GeometricBlockUnconditionalBridge1Core
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
open CollatzAnalytic.CriticalBetaOneSeriesAndPeakExcessCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyLTEResonanceAndCompressedProductCore

/-- **Campaign 45 Principal Theorem 1 (`Track 45A` Bridge 1 Synthesis):** -/
theorem campaign45_unconditional_quadratic_bridge1_barrier_and_l4_reduction :
    (∀ {L r a : ℕ}, r < L / 6 → a ≤ 3 * r → ∀ (ξ : ZMod (2 ^ L)),
      ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2 - 1) → Nat.log 3 (circDist L ξ) < a →
      IsStubbornState L ξ r a →
      (2 : ℤ) ^ (L - 3 * r) ≤ 160 * (2 : ℤ) ^ (6 * r + 2) *
        |srem (L - 3 * r) (proj3Residue L ξ r a)|) ∧
    (∀ {L r a : ℕ} (ξ : ZMod (2 ^ L)),
      ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2 - 1) → r + (32 * (6 * r + 2) ^ 2 + 1) + 3 ≤ L / 6 →
      a ≤ 3 * r → Nat.log 3 (circDist L ξ) < a →
      tailPathSum L ξ (32 * (6 * r + 2) ^ 2 + 4) r a (fun _ => 1) ≤ 1 - 1 / 4860000) ∧
    (∀ D : ℕ, 1 ≤ D → ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D → tiltedTransferDP L ξ ≤ ε) ∧
    (∀ {L : ℕ}, 60 ≤ L →
      let ξ_hi : ZMod (2 ^ L) := (3 : ZMod (2 ^ L)) ^ (L / 2)
      ξ_hi ≠ 0 ∧
      (∀ r a : ℕ, 3 * (r + 1) ≤ L → a + 5 ≤ L / 2 → IsThreeStepCushioned r a →
        160 * (3 : ℤ) ^ (L / 2 - (a + 1)) ≤ (2 : ℤ) ^ (L - 3 * r) →
        srem (L - 3 * r) (proj3Residue L ξ_hi r a) = (3 : ℤ) ^ (L / 2 - (a + 1)) ∧
        IsStubbornState L ξ_hi r a) ∧
      (∀ r : ℕ, r ≤ L / 6 → IsStubbornState L ξ_hi r (L / 2 - 5))) ∧
    (PolyBandTiltedFourthDecay →
      (∃ C_avg : ℝ, 0 < C_avg ∧ ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ 2 →
          swap3Avg L ξ ≤ C_avg * (L : ℝ) ^ (-(5 / 2 : ℝ))) ∧
      (∃ C_tv : ℝ, 0 < C_tv ∧ ∀ L : ℕ, 2 ≤ L →
        cellTV (a_half L) L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-(1 / 2 : ℝ)) ∧
        w1Dist L (ballotProbH 1 1 L) ≤ C_tv * (L : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor (((1 / 2 : ℝ) / 4) * Real.logb 2 (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
            (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) :=
  ⟨fun hr6 ha ξ hξ hdist hlog hst => unconditional_q_nonzero_depth_bound hr6 ha ξ hξ hdist hlog hst,
   fun ξ hξ hdist hRB ha hlog => unconditional_q_nonzero_quadratic_block_contraction ξ hξ hdist hRB ha hlog,
   unconditional_poly_band_tiltedTransferDP_tendsto_zero,
   fun hL => high_freq_three_pow_half_stubborn_barrier hL,
   poly_tail_four_closes_bridge1_post_meander⟩

/-- **Campaign 45 Principal Theorem 2 (`Track 45B` Tier 3C Synthesis):** -/
theorem campaign45_boundary_antichain_de0111_and_beta_one_ratio_series :
    (∀ (F : Finset ℕ), (∀ x ∈ F, 1 ≤ x ∧ x % 2 = 1) → (∀ x ∈ F, syrStepNat x ∈ F) →
      let M := max 5 (F.sup id)
      let F_live := F.filter (fun x => x % 3 ≠ 0)
      let B_ext := F_live.image (extLiveChild M)
      (∀ w ∈ B_ext, M < w ∧ w ≤ 64 * M ∧ 5 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0) ∧
      (F_live.card = B_ext.card) ∧
      (B_ext : Set ℕ).PairwiseDisjoint (fun w => {n : ℕ | ReachesSeed w n}) ∧
      ∀ β : ℝ, 0 ≤ β →
        (F_live.card : ℝ) / ((64 * M : ℕ) : ℝ) ^ β ≤ ∑ w ∈ B_ext, (1 : ℝ) / (w : ℝ) ^ β) ∧
    (∀ {α : ℝ}, 0 < α →
      (∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 5 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
        c * (M : ℝ) ^ α / ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤
          (((Finset.Icc 1 M).filter (fun n => n % 2 = 1 ∧ n % 3 ≠ 0 ∧ BoundedStayReachOne M n)).card : ℝ)) →
      ∀ β : ℝ, 0 ≤ β → β < α → ¬ PowerDecayLowerLogDensity β) ∧
    (∀ β : ℝ, 0 ≤ β → β < (81 : ℝ) / 100 → ¬ PowerDecayLowerLogDensity β) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
      let α := syrArchimedeanLimit u hu
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (2 : ℝ) ^ S t / (3 : ℝ) ^ t ≤ α * C) ∧
      (∀ N : ℕ, ∑ t ∈ Finset.range N, (2 : ℝ) ^ S t / (3 : ℝ) ^ t ≤ 1 + α * C) ∧
      Summable (fun t : ℕ => (2 : ℝ) ^ S t / (3 : ℝ) ^ t)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
      ∀ ε : ℝ, 0 < ε → ∀ M₀ : ℕ, ∃ N : ℕ, M₀ ≤ N ∧
        (N : ℝ) * ((2 : ℝ) ^ S N / (3 : ℝ) ^ N) < ε) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
      let R := syrArchimedeanRemainder u hu
      let E : ℕ → ℝ := fun N => R N - 1
      (∀ N₀ : ℕ, ∃ k : ℕ, N₀ ≤ k ∧ 2 ≤ syrExp u hu k) ∧
      (∀ N : ℕ, HasSum (fun k : ℕ =>
        (2 : ℝ) ^ (S (N + k) - S N) * ((2 : ℝ) ^ syrExp u hu (N + k) - 2) / (3 : ℝ) ^ (k + 1)) (E N))) :=
  ⟨forward_invariant_boundary_antichain,
   fun hα hbm => bounded_stay_reach_one_exponent_refutes_power_decay hα hbm,
   not_power_decay_lower_log_density_lt_81_100,
   (by intro u hu C hC hser; exact syr_exponential_ratio_summable_of_harmonic hu hC hser),
   (by intro u hu C hC hser; exact syr_superlinear_surplus_of_summable_ratio hu hC hser),
   (by intro u hu C hC hser; exact syr_exact_peak_excess_series hu hC hser)⟩

/-- **Campaign 45 Principal Theorem 3 (`Track 45C` Tier 3A Synthesis):** -/
theorem campaign45_valley_lte_resonance_compressed_product_and_foil_separation :
    (∀ {d : ℕ}, 1 ≤ d →
      (3 ∣ 2 ^ d - 1 ↔ Even d) ∧
      (∀ t : ℕ, 1 ≤ t → d = 2 * t → padicValNat 3 (2 ^ d - 1) = 1 + padicValNat 3 t)) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) →
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        V.Nonempty ∧
        (∀ v ∈ V,
          1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          2 ^ (d v + h (nextV v)) * u (nextV v) = 3 ^ h v * u v + c * (2 ^ d v - 1) ∧
          (¬ Even (d v) → u (nextV v) % 3 ≠ 0 ∧ padicValNat 3 (u (nextV v)) = 0) ∧
          (u (nextV v) % 3 = 0 →
            Even (d v) ∧
            min (h v + padicValNat 3 (u v)) (1 + padicValNat 3 (d v / 2)) ≤ padicValNat 3 (u (nextV v)) ∧
            (1 + padicValNat 3 (d v / 2) < h v + padicValNat 3 (u v) →
              padicValNat 3 (u (nextV v)) = 1 + padicValNat 3 (d v / 2)) ∧
            (h v + padicValNat 3 (u v) < 1 + padicValNat 3 (d v / 2) →
              padicValNat 3 (u (nextV v)) = h v + padicValNat 3 (u v))))) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) →
      let hm := hp.2.2.2.1
      let V : Finset (Fin m) := cycleValleys hm a
      let P := ∑ t : Fin m, a t
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        V.Nonempty ∧
        (∏ v ∈ V, (1 + ((c : ℝ) * ((2 : ℝ) ^ d v - 1)) / ((3 : ℝ) ^ h v * (u v : ℝ))) =
          (2 : ℝ) ^ P / (3 : ℝ) ^ m) ∧
        (c = 1 → ∀ x_min : ℕ, 1 ≤ x_min → (∀ t : Fin m, x_min ≤ x t) →
          (2 : ℝ) ^ P / (3 : ℝ) ^ m ≤ (1 + (1 : ℝ) / (x_min : ℝ)) ^ V.card ∧
          ∃ C₉ : ℝ, 0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
            (x_min : ℝ) ≤ C₉ * (V.card : ℝ) * (P : ℝ) ^ 9)) ∧
    ((∃ (x1 a1 : Fin 2 → ℕ), Function.Injective x1 ∧
        (∀ t : Fin 2, 2 ^ (a1 t) * x1 ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ = 3 * x1 t - 1) ∧
        (2 : ℝ) ^ (∑ t : Fin 2, a1 t) / (3 : ℝ) ^ 2 < 1) ∧
      (∃ (x5 a5 : Fin 3 → ℕ) (hp5 : IsPrimitiveAffineSyracuseCycle 5 3 x5 a5),
        (∀ t : Fin 3, 5 < x5 t) ∧
        (∀ t : Fin 3, 19 ≤ x5 t) ∧
        (cycleValleys hp5.2.2.2.1 a5).card = 1 ∧
        (1 + (1 : ℝ) / (19 : ℝ)) ^ 1 < (2 : ℝ) ^ (∑ t : Fin 3, a5 t) / (3 : ℝ) ^ 3) ∧
      (∃ (x13 a13 : Fin 15 → ℕ) (hp13 : IsPrimitiveAffineSyracuseCycle 13 15 x13 a13),
        (∀ t : Fin 15, 13 < x13 t) ∧
        (∀ t : Fin 15, 131 ≤ x13 t) ∧
        (cycleValleys hp13.2.2.2.1 a13).card = 5 ∧
        (1 + (1 : ℝ) / (131 : ℝ)) ^ 5 < (2 : ℝ) ^ (∑ t : Fin 15, a13 t) / (3 : ℝ) ^ 15)) :=
  ⟨fun hd => padicValNat_three_two_pow_sub_one hd,
   fun x a hp hgt => valley_transition_exact_equation_and_lte_resonance x a hp hgt,
   fun x a hp hgt => valley_compressed_product_identity_and_c1_baker_bound x a hp hgt,
   f1_and_f2_violate_c1_valley_compressed_bound⟩

end CollatzAnalytic.Campaign45GeometricBridge1BoundaryAntichainAndValleyLTE

-- APAF Bioinformatics | Campaign45GeometricBridge1BoundaryAntichainAndValleyLTE.lean | Approved | 2026-12-13
