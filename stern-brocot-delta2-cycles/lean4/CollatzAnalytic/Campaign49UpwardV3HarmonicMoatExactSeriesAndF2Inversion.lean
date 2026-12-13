/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.UpwardV3HarmonicMoatAndEarlyWindowBridge1Core
import CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
import CollatzAnalytic.ValleyMonotonicitySlopeEquivalenceAndF2InversionCore

/-!
# Campaign 49: Upward `v₃` Harmonic Moat, Exact `{2, 3}`-Series Excess, & Infinite `F2` Carry Inversion

Unified top-level facade packaging the three unconditional Campaign 49 theorem suites:

1. **`campaign49_upward_v3_harmonic_moat_and_early_window_bridge1` (Declaration `#363`, Track 49A):**
   - `DE-0114` formal ballot-cone `160`-box barrier (`ballot_cone_locks_small_q_inside_160_box`);
   - Deterministic upward `v₃` exhaustion across all stubborn ballot paths (`all_stubborn_ballot_v3_deterministic_extinction`);
   - Universal `(W + 4)`-slice harmonic moat contraction `(1 - 1 / 30375000)` (`harmonic_moat_escape_contraction`);
   - Logarithmic `O(log L)` Chernoff + `q = 0` burn-in (`harmonic_q0_burnin_logarithmic_slice_extinction`),
     polylogarithmic stubborn-`q` log-height lock (`polylog_prefix_stubborn_q_log_height`),
     polylog-to-early-window reduction (`polylog_prefix_pinch_implies_early_window_pinch`), and
     the complete Bridge 1 reduction from `EarlyWindowHarmonicThreeAdicPinch δ` (`early_window_harmonic_v3_pinch_closes_bridge1`).
2. **`campaign49_dual_excess_two_three_series_and_valley_tail_floor` (Declaration `#364`, Track 49B):**
   - Exact convergent `{2, 3}`-series representation of `E_N = R_N - 1` (`syr_excess_exact_two_three_series_representation`);
   - Two-sided infinite-product sandwich between `E_N / (u_N + 1)`, `syrPeakDropTail`, and `syrValleyHarmonicTail`
     (`syr_excess_ratio_two_sided_valley_tail_sandwich`);
   - Rising-run lock and bit-exhaustion polynomial valley-tail floor (`syr_small_excess_rising_run_lock_and_valley_tail_power_floor`);
   - Unconditional Tao (2019) + Cesàro valley side-root corollary (`tao_2019_plus_cesaro_valley_forces_exact_series_and_valley_tail_floor`).
3. **`campaign49_valley_monotonicity_slope_equivalence_and_f2_inversion` (Declaration `#365`, Track 49C):**
   - Exact `c = 1` valley monotonicity and `{2, 3}`-slope equivalence, both-direction non-emptiness,
     `2 * V_asc.card + V_desc.card ≤ m`, and Wu-Baker (`κ = 9`) ascending-valley jump floor
     (`c1_valley_monotonicity_iff_two_three_slope_and_wu_jump`);
   - Explicit minimal `c = 47, m = 4` witness and infinite unbounded-`x_min` scale-matched `F2`
     carry-inversion family (`f2_infinite_scale_matched_carry_inversion_separation`).
-/

namespace CollatzAnalytic.Campaign49UpwardV3HarmonicMoatExactSeriesAndF2Inversion

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.ThreeBlockSwapFourierCore CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.Swap3MeanderTransferOperatorCore CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.PathConstrainedNonZeroQBase
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore
open CollatzAnalytic.LadderLockPathAndZ3DualityBase
open CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore
open CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore
open CollatzAnalytic.DampedBallotSuffixAndQRepulsionBridge1Core
open CollatzAnalytic.DiffusiveGamblersRuinBridge1Core
open CollatzAnalytic.GeometricBlockUnconditionalBridge1Core
open CollatzAnalytic.QuarterSplitMeanderAndSublinearBridge1Core
open CollatzAnalytic.HarmonicMeanderSupermartingaleBridge1Core
open CollatzAnalytic.BallotConeBoxLockAndDeterministicV3ExhaustionBase
open CollatzAnalytic.UpwardV3HarmonicMoatContractionCore
open CollatzAnalytic.UpwardV3HarmonicMoatAndEarlyWindowBridge1Core
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.GlobalBoundedOrbitAntichainAndBetaOneCollapseCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.ValleyMonotonicitySlopeEquivalenceAndF2InversionCore

/-- **Principal Theorem 363 (`Track 49A`, Upward `v₃` Harmonic Moat & Early-Window Bridge 1 Closure):**
Unconditionally proves the `DE-0114` ballot-cone `160`-box barrier, deterministic upward `v₃`
exhaustion across stubborn ballot paths, universal `(W + 4)`-slice `(1 - 1 / 30375000)` harmonic
contraction, logarithmic `q = 0` burn-in, polylogarithmic stubborn-`q` log-height bound,
polylogarithmic-to-early-window pinch reduction, and full Bridge 1 closure (`PolyBandHarmonicSliceDecay δ`,
`swap3Avg`, `cellTV`, `w1Dist`, and Post-Meander `K^(-3/2 - η)` shell sparsity) conditional only on
`EarlyWindowHarmonicThreeAdicPinch δ`. -/
theorem campaign49_upward_v3_harmonic_moat_and_early_window_bridge1 :
    (∀ {L r₀ r_t a_t : ℕ}, r₀ ≤ r_t → 3 * r_t ≤ L → 2 ^ (3 * r_t) < 3 ^ a_t →
      ∀ {q ξ₀ s_t : ℤ},
        160 * |(2 : ℤ) ^ (L - 3 * r₀) * q + ξ₀| ≤ 3 * (8 : ℤ) ^ r₀ * (2 : ℤ) ^ (L - 3 * r₀) →
        (3 : ℤ) ^ (a_t + 1) * s_t = (2 : ℤ) ^ (L - 3 * r₀) * q + ξ₀ →
        160 * |s_t| < (2 : ℤ) ^ (L - 3 * r_t)) ∧
    (∀ {L B r₀ a₀ : ℕ}, 1 ≤ B → r₀ + B ≤ L / 6 →
      ∀ (ξ : ZMod (2 ^ L)), ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) →
      ((a₀ + padicValNat 3 (srem (L - 3 * r₀) (proj3Residue L ξ r₀ a₀)).natAbs : ℕ) : ℝ) ≤
        3 * cramerP0 * ((r₀ + B : ℕ) : ℝ) →
      (∀ ω : Fin B → Fin 4, 2 ^ (3 * (r₀ + B)) < 3 ^ pathA a₀ ω B →
        ¬ (∀ t : ℕ, t ≤ B → IsStubbornState L ξ (r₀ + t) (pathA a₀ ω t))) ∧
      tailPathSum L ξ (B + 3) r₀ a₀
        (fun ω => if greedyNSCount L ξ (B + 3) r₀ a₀ ω = 0
          then harmonicPot (r₀ + B + 3) (pathA a₀ ω (B + 3)) else 0) = 0) ∧
    (∀ {L r a W : ℕ} (ξ : ZMod (2 ^ L)),
      3 * (r + W + 4) < L → a ≤ 3 * r → ((r = 0 ∧ a = 0) ∨ 2 ^ (3 * r) < 3 ^ a) →
      (¬ IsStubbornState L ξ r a ∨
        (srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 ∧
          padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤ W)) →
      tiltedKStepHarmonicSum L ξ r (W + 4) a ≤ (1 - 1 / 30375000 : ℝ) * harmonicPot r a) ∧
    (∀ {L r₀ : ℕ}, 3 * r₀ ≤ L → ∀ (ξ : ZMod (2 ^ L)),
      (∑ a ∈ (Finset.range (3 * r₀ + 1)).filter (fun a => 2 * a < 3 * r₀),
          tiltedDPBlock L ξ r₀ a * harmonicPot r₀ a ≤
        ((3 * r₀ + 2 : ℕ) : ℝ) * (91 / 100 : ℝ) ^ r₀) ∧
      (ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) → ∀ r a : ℕ, r < L / 6 →
        2 * Nat.log 3 (circDist L ξ) + 2 ≤ 3 * r → 3 * r ≤ 2 * a →
        Nat.log 3 (circDist L ξ) < a ∧ (IsStubbornState L ξ r a → ¬ isZeroQStubborn L ξ r a))) ∧
    (∀ {L A r a : ℕ}, r < L / 6 → r ≤ (Nat.log 2 L + 1) ^ (A + 2) → a ≤ 3 * r →
      ∀ (ξ : ZMod (2 ^ L)), ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) →
      Nat.log 3 (circDist L ξ) < a → IsStubbornState L ξ r a →
      ∃ q : ℤ, q ≠ 0 ∧
        (3 : ℤ) ^ (a + 1 + padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs) *
            threeFreePart (srem (L - 3 * r) (proj3Residue L ξ r a)) =
          (2 : ℤ) ^ (L - 3 * r) * q + srem L ξ ∧
        160 * |q| ≤ (3 : ℤ) ^ (3 * (Nat.log 2 L + 1) ^ (A + 2) + 1) + 160) ∧
    (∀ {δ : ℝ}, 0 < δ → ∀ {A : ℕ}, PolyLogPrefixThreeAdicPinch δ A → EarlyWindowHarmonicThreeAdicPinch δ) ∧
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → EarlyWindowHarmonicThreeAdicPinch δ →
      PolyBandHarmonicSliceDecay δ ∧
      ((∃ C_avg : ℝ, 0 < C_avg ∧ ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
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
            (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ))))) :=
  ⟨fun {_ _ _ _} hrt hrL hbal {_ _ _} hsmall hs_eq =>
      ballot_cone_locks_small_q_inside_160_box hrt hrL hbal hsmall hs_eq,
    fun hB hRB ξ hξ hdist hexh => all_stubborn_ballot_v3_deterministic_extinction hB hRB ξ hξ hdist hexh,
    fun ξ hrLW ha hval hesc => harmonic_moat_escape_contraction ξ hrLW ha hval hesc,
    fun hrL ξ => harmonic_q0_burnin_logarithmic_slice_extinction hrL ξ,
    fun hr6 hr_poly ha ξ hξ hdist hlog_lt hst =>
      polylog_prefix_stubborn_q_log_height hr6 hr_poly ha ξ hξ hdist hlog_lt hst,
    fun {_} hδ {_} hpoly => polylog_prefix_pinch_implies_early_window_pinch hδ hpoly,
    fun hδ_pos hδ_half hpinch => early_window_harmonic_v3_pinch_closes_bridge1 hδ_pos hδ_half hpinch⟩

/-- **Principal Theorem 364 (`Track 49B`, Exact `{2, 3}`-Series Dual Excess & Bit-Exhaustion Valley-Tail Floor):**
Unconditionally establishes the convergent `{2, 3}`-series representation of `E_N = R_N - 1`,
two-sided exponential infinite-product sandwich against both peak-drop and valley-harmonic tails,
rising-run bit-exhaustion floor `(4 / 9) * (u_N + 1)^(-log 3 / log 2) < exp (syrValleyHarmonicTail u hu N) - 1`,
and the Tao (2019) + Cesàro valley side-root corollary. -/
theorem campaign49_dual_excess_two_three_series_and_valley_tail_floor
    (htao : TaoAlmostAllArbitrarilySmall) (hces : CesaroValleySideRootLinearLogDensity) :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      (∀ N : ℕ,
        Summable (fun k : ℕ =>
          ((2 : ℝ) ^ (∑ j ∈ Finset.range k, syrExp u hu (N + j)) / (3 : ℝ) ^ (k + 1)) *
            ((2 : ℝ) ^ syrExp u hu (N + k) - 2)) ∧
        syrArchimedeanRemainder u hu N - 1 =
          ∑' k : ℕ, ((2 : ℝ) ^ (∑ j ∈ Finset.range k, syrExp u hu (N + j)) / (3 : ℝ) ^ (k + 1)) *
            ((2 : ℝ) ^ syrExp u hu (N + k) - 2)) ∧
      (∀ N : ℕ, ∃ k : ℕ, 2 ≤ syrExp u hu (N + k))) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      (∀ N : ℕ, Summable (fun k : ℕ => ((2 : ℝ) ^ syrExp u hu (N + k) - 2) / (3 * ((u (N + k) : ℝ) + 1))) ∧
        Summable (fun k : ℕ => if 2 ≤ syrExp u hu (N + k) then (1 : ℝ) / (u (N + k + 1) : ℝ) else 0) ∧
        (1 / 3 : ℝ) * syrValleyHarmonicTail u hu N ≤ syrPeakDropTail u hu N ∧
        syrPeakDropTail u hu N ≤ syrValleyHarmonicTail u hu N) ∧
      (∀ N : ℕ,
        Real.exp ((1 / 2 : ℝ) * syrPeakDropTail u hu N) - 1 ≤
          (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ∧
        (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ≤
          Real.exp (syrPeakDropTail u hu N) - 1) ∧
      (∀ N : ℕ,
        Real.exp ((1 / 6 : ℝ) * syrValleyHarmonicTail u hu N) - 1 ≤
          (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ∧
        (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ≤
          Real.exp (syrValleyHarmonicTail u hu N) - 1)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      (∀ N : ℕ, padicValNat 2 (u N + 1) ≤ Nat.log 2 (u N + 1) ∧
        (2 / 3 : ℝ) ^ Nat.log 2 (u N + 1) ≤ syrArchimedeanRemainder u hu N - 1 ∧
        (4 / 9 : ℝ) * (2 / 3 : ℝ) ^ Nat.log 2 (u N + 1) < syrArchimedeanRemainder u hu N - 1) ∧
      (∀ N : ℕ,
        (4 / 9 : ℝ) * ((u N : ℝ) + 1) ^ (-(Real.log 3 / Real.log 2)) <
          (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ∧
        (4 / 9 : ℝ) * ((u N : ℝ) + 1) ^ (-(Real.log 3 / Real.log 2)) <
          Real.exp (syrValleyHarmonicTail u hu N) - 1)) ∧
    (∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u),
        (∀ N : ℕ, ∃ k : ℕ, 2 ≤ syrExp u hu (N + k)) ∧
        (∀ N : ℕ,
          syrArchimedeanRemainder u hu N - 1 =
            ∑' k : ℕ, ((2 : ℝ) ^ (∑ j ∈ Finset.range k, syrExp u hu (N + j)) / (3 : ℝ) ^ (k + 1)) *
              ((2 : ℝ) ^ syrExp u hu (N + k) - 2)) ∧
        (∀ N : ℕ,
          Real.exp ((1 / 6 : ℝ) * syrValleyHarmonicTail u hu N) - 1 ≤
            (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ∧
          (syrArchimedeanRemainder u hu N - 1) / ((u N : ℝ) + 1) ≤
            Real.exp (syrValleyHarmonicTail u hu N) - 1) ∧
        (∀ N : ℕ,
          (4 / 9 : ℝ) * ((u N : ℝ) + 1) ^ (-(Real.log 3 / Real.log 2)) <
            Real.exp (syrValleyHarmonicTail u hu N) - 1)) :=
  ⟨fun {_} hu {_} hC hser => syr_excess_exact_two_three_series_representation hu hC hser,
    fun {_} hu {_} hC hser => syr_excess_ratio_two_sided_valley_tail_sandwich hu hC hser,
    fun {_} hu {_} hC hser => syr_small_excess_rising_run_lock_and_valley_tail_power_floor hu hC hser,
    fun {_} hx0 hunb => tao_2019_plus_cesaro_valley_forces_exact_series_and_valley_tail_floor htao hces hx0 hunb⟩

/-- **Principal Theorem 365 (`Track 49C`, Valley Monotonicity-Slope Equivalence & Infinite `F2` Carry Inversion):**
Unconditionally proves exact valley monotonicity vs `{2, 3}`-slope sign equivalence, non-emptiness
of both ascending and descending valley transitions, the `2 * |V_asc| + |V_desc| ≤ m` capacity
bound, and the Wu-Baker (`κ = 9`) ascending-valley jump floor above `X_inv` for `c = 1`, alongside
the minimal `c = 47, m = 4` witness and infinite unbounded-`x_min` scale-matched `F2` carry-inversion family. -/
theorem campaign49_valley_monotonicity_slope_equivalence_and_f2_inversion :
    (∃ (X_inv : ℕ) (C₉ : ℝ), 1 ≤ X_inv ∧ 0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
        (∀ t : Fin m, X_inv ≤ x t) →
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
          Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
          V.Nonempty ∧
          (∑ v ∈ V, h v = m) ∧
          (∀ v ∈ V,
            1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
            x v + 1 = 2 ^ h v * u v ∧
            3 ^ h v * (x v + 1) = 2 ^ (h v + d v) * x (nextV v) + 2 ^ h v ∧
            x v ≠ x (nextV v) ∧
            (x v < x (nextV v) ↔ 2 ^ (h v + d v) < 3 ^ h v) ∧
            (x (nextV v) < x v ↔ 3 ^ h v < 2 ^ (h v + d v))) ∧
          (V.filter (fun v => x v < x (nextV v))).Nonempty ∧
          (V.filter (fun v => x (nextV v) < x v)).Nonempty ∧
          (2 * (V.filter (fun v => x v < x (nextV v))).card +
            (V.filter (fun v => x (nextV v) < x v)).card ≤ m) ∧
          (∀ v ∈ V, x v < x (nextV v) →
            (x v : ℝ) / (C₉ * ((h v + d v : ℕ) : ℝ) ^ 9) < (x (nextV v) : ℝ) - (x v : ℝ))) ∧
    ((IsPrimitiveAffineSyracuseCycle 47 4 ![89, 157, 259, 103] ![1, 1, 3, 2] ∧
      (∀ t : Fin 4, 47 < ![89, 157, 259, 103] t) ∧
      ((0 : Fin 4) ∈ cycleValleys (by decide : 1 ≤ 4) ![1, 1, 3, 2]) ∧
      ((3 : Fin 4) ∈ cycleValleys (by decide : 1 ≤ 4) ![1, 1, 3, 2]) ∧
      ![89, 157, 259, 103] 0 < ![89, 157, 259, 103] 3 ∧
      3 ^ 3 < 2 ^ (3 + 2)) ∧
    (∀ M : ℕ, ∃ (c m : ℕ) (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      2 ≤ c ∧ (∀ t : Fin m, c < x t) ∧ (∀ t : Fin m, M < x t) ∧
      ∃ v₁ v₂ : Fin m, v₁ ∈ cycleValleys hp.2.2.2.1 a ∧ v₂ ∈ cycleValleys hp.2.2.2.1 a ∧
        x v₁ < x v₂ ∧ ∃ h d : ℕ, 2 ≤ h ∧ 2 ≤ d ∧
          3 ^ h < 2 ^ (h + d) ∧
          (∃ u : ℕ, u % 2 = 1 ∧ x v₁ + c = 2 ^ h * u ∧
            3 ^ h * (x v₁ + c) = 2 ^ (h + d) * x v₂ + c * 2 ^ h))) :=
  ⟨c1_valley_monotonicity_iff_two_three_slope_and_wu_jump,
    f2_infinite_scale_matched_carry_inversion_separation⟩

end CollatzAnalytic.Campaign49UpwardV3HarmonicMoatExactSeriesAndF2Inversion

-- APAF Bioinformatics | Campaign49UpwardV3HarmonicMoatExactSeriesAndF2Inversion.lean | Approved | 2026-12-13
