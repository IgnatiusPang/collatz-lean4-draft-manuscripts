/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.UnconditionalQuasiPolyLogBridge1ClosureCore
import CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore
import CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore

/-!
# Campaign 50: Unconditional Quasi-Polylogarithmic Bridge 1, Record Horizon & Carry-Product

Unified top-level facade packaging the three Campaign 50 advances across Bridge 1, Tier 3C, and
Tier 3A (`#366..#368`):

1. **`campaign50_unconditional_three_adic_two_log_and_quasi_polylog_bridge1` (`#366`, Track 50A):**
   Unconditional `3`-adic two-logarithm linear-in-height bound (`C₃ * (log₃ max + 1) * (log₂ M + 2)^2`),
   `DE-0115` adaptive-offset horizon envelope, and 100% unconditional Bridge 1 closure (`swap3Avg`,
   `cellTV`, `w1Dist`, and Post-Meander shell sparsity) at rate `exp(-c * log L / log(log L))` with
   `a_quasi L → ∞` overtaking every `(log L)^A`.
2. **`campaign50_tail_record_wu_supercritical_horizon_and_first_peak_lock` (`#367`, Track 50B):**
   First-peak `v₂` lock and exact `2`-adic finite-difference valuation lock, exact three-logarithm
   valley-tail sandwich, unbounded divergence `u_N → +∞` with infinite strict tail-record valleys
   and Wu–Baker (`κ = 9`) supercritical ballot-cone horizon lock (`2^ΔS < 3^k`), and the
   Tao (2019) + Cesàro valley side-root corollary.
3. **`campaign50_valley_carry_product_dual_arc_and_f2_steiner_separation` (`#368`, Track 50C):**
   Exact `(h, u)`-eliminated next-valley carry-product identity, disjoint dual-arc (`P_up ∪ P_down = V`)
   return-arc inequality `3^(H_down) * (x v_max + c) < 2^(S_down) * (x v_min + c)`, `c = 1`
   multi-valley cyclic/dual-arc separation (`2 ≤ V.card` above `M₀`), minimal `c = 5, [19, 31, 49]`
   witness, and an unbounded-`x_min`, unbounded-`m` infinite `F2` `1`-valley Steiner circuit family.
-/

namespace CollatzAnalytic.Campaign50UnconditionalQuasiPolyLogBridge1RecordHorizonAndCarryProduct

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
open CollatzAnalytic.UnconditionalThreeAdicTwoLogLinearHeightCore
open CollatzAnalytic.AdaptiveMoatScheduleAndQuasiPolyLogBase
open CollatzAnalytic.UnconditionalQuasiPolyLogBridge1ClosureCore
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.GlobalBoundedOrbitAntichainAndBetaOneCollapseCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
open CollatzAnalytic.CyclicValleyTransitivityAndCarryProductBase
open CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore

/-- **Principal Theorem 366 (`Track 50A`, Unconditional `3`-Adic Two-Logarithm Bound & Quasi-Polylogarithmic Bridge 1):**
Unconditionally proves the linear-in-height `3`-adic two-logarithm theorem, the `DE-0115` adaptive
horizon growth envelope, and 100% unconditional Bridge 1 closure (`swap3Avg`, `cellTV`, `w1Dist`, and
Post-Meander `K^(-3/2) * exp(-η log K / log log K)` shell sparsity) with `a_quasi L → ∞` overtaking
every polylogarithmic power `(log L)^A`. -/
theorem campaign50_unconditional_three_adic_two_log_and_quasi_polylog_bridge1 :
    (∃ C₃ : ℕ, 1 ≤ C₃ ∧
      ∀ (q ξ_z : ℤ) (M : ℕ), q ≠ 0 → ξ_z ≠ 0 → 2 ≤ M → ξ_z.natAbs < 2 ^ M →
        padicValNat 3 ((2 : ℤ) ^ M * q + ξ_z).natAbs ≤
          C₃ * (Nat.log 3 (max q.natAbs ξ_z.natAbs) + 1) * (Nat.log 2 M + 2) ^ 2) ∧
    (∀ C₃ L r₀ k : ℕ, 1 ≤ C₃ → 4 ≤ L → 1 ≤ r₀ →
      let B := 6 * C₃ * (Nat.log 2 L + 2) ^ 2 + 4
      let W_fn := fun r => 6 * C₃ * r * (Nat.log 2 L + 2) ^ 2
      adaptOffset W_fn r₀ k ≤ (B + 1) ^ k * (r₀ + 1) ∧
      (∀ c r : ℕ, c * r ≤ adaptOffset (fun s => c * s) r 1)) ∧
    (∃ a_quasi : ℕ → ℕ, Tendsto a_quasi atTop atTop ∧
      (∀ A : ℕ, ∃ C_A : ℝ, 0 < C_A ∧ ∃ L_A : ℕ, ∀ L : ℕ, L_A ≤ L →
        (Real.log (L : ℝ)) ^ A ≤ C_A * (3 : ℝ) ^ (a_quasi L)) ∧
      ∃ c_tv C_tv : ℝ, 0 < c_tv ∧ 0 < C_tv ∧ ∃ L₀ : ℕ, 32 ≤ L₀ ∧
        (∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < 3 ^ (4 * a_quasi L) →
          swap3Avg L ξ ≤ C_tv * Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ∧
        (∀ L : ℕ, L₀ ≤ L →
          cellTV (a_quasi L) L (ballotProbH 1 1 L) ≤
            C_tv * Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ∧
        (∀ L : ℕ, L₀ ≤ L →
          w1Dist L (ballotProbH 1 1 L) ≤
            C_tv * Real.exp (-c_tv * Real.log (L : ℝ) / Real.log (Real.log (L : ℝ)))) ∧
        (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 32 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
          let M : ℕ := Nat.floor ((c_tv / (8 * Real.log 2)) * (Real.log (K : ℝ) / Real.log (Real.log (K : ℝ))))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            (C'' * Real.exp (-η * Real.log (K : ℝ) / Real.log (Real.log (K : ℝ))) /
              ((K : ℝ) * Real.sqrt (K : ℝ))) *
              (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) :=
  ⟨unconditional_three_adic_two_log_linear_height_bound,
    de0115_quadratic_vs_linear_adaptive_horizon,
    unconditional_quasi_polylog_bridge1_closure⟩

/-- **Principal Theorem 367 (`Track 50B`, First-Peak `v₂` Lock, Three-Logarithm Sandwich & Tail-Record Supercritical Horizon):**
Unconditionally proves the Syracuse first-peak `v₂` lock and `2`-adic finite-difference valuation lock,
the three-logarithm valley-tail sandwich, unbounded divergence with infinitely many strict tail-record
valleys and Wu–Baker (`κ = 9`) supercritical ballot-cone horizon lock (`2^ΔS < 3^k`), and the
Tao (2019) + Cesàro valley side-root corollary. -/
theorem campaign50_tail_record_wu_supercritical_horizon_and_first_peak_lock
    (htao : TaoAlmostAllArbitrarilySmall) (hces : CesaroValleySideRootLinearLogDensity) :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C)
      (hser : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C),
      ∀ N : ℕ,
        let v := padicValNat 2 (u N + 1)
        let r_N := Nat.find ((syr_excess_exact_two_three_series_representation hu hC hser).2 N)
        1 ≤ v ∧ r_N + 1 = v ∧
        2 ^ r_N * (u (N + r_N) + 1) = 3 ^ r_N * (u N + 1) ∧
        ∀ K : ℕ, v ≤ K →
          let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
          3 ^ K * (u N + 1) < 2 ^ ΔS * (u (N + K) + 1) ∧
          2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1) =
            ∑ j ∈ Finset.range K,
              3 ^ (K - 1 - j) * 2 ^ (∑ i ∈ Finset.range j, syrExp u hu (N + i)) *
                (2 ^ syrExp u hu (N + j) - 2) ∧
          ((2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1) : ℕ) : ℝ) <
            (3 : ℝ) ^ K * (syrArchimedeanRemainder u hu N - 1) ∧
          padicValNat 2 (2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1)) = v) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C),
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ N K : ℕ, padicValNat 2 (u N + 1) ≤ K →
        let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
        0 < (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
              Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ∧
        (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
              Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ≤
            syrValleyHarmonicTail u hu N) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C),
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∃ C₉ : ℝ, 0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
        Tendsto u atTop atTop ∧
        Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) ∧
        (∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧
          0 < syrValleyHarmonicTail u hu N ∧
          ∀ k : ℕ, 1 ≤ k →
            let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
            ((ΔS : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
            (3 ^ k < 2 ^ ΔS → 1 < C₉ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ 9))) ∧
    (∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C₉ : ℝ),
        0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
        Tendsto u atTop atTop ∧
        Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) ∧
        (∀ N K : ℕ, padicValNat 2 (u N + 1) ≤ K →
          let ΔS := ∑ j ∈ Finset.range K, syrExp u hu (N + j)
          padicValNat 2 (2 ^ ΔS * (u (N + K) + 1) - 3 ^ K * (u N + 1)) = padicValNat 2 (u N + 1) ∧
          0 < (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
                Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ∧
          (ΔS : ℝ) * Real.log 2 - (K : ℝ) * Real.log 3 +
                Real.log (((u (N + K) : ℝ) + 1) / ((u N : ℝ) + 1)) ≤
              syrValleyHarmonicTail u hu N) ∧
        (∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧
          0 < syrValleyHarmonicTail u hu N ∧
          ∀ k : ℕ, 1 ≤ k →
            let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
            (ΔS : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k)) :=
  ⟨fun {_} hu {_} hC hser => syr_first_peak_v2_lock_and_finite_diff_valuation hu hC hser,
    fun {_} hu {_} hC hser => syr_three_log_valley_tail_sandwich hu hC hser,
    fun {_} hu {_} hC hser => syr_tail_record_wu_baker_supercritical_horizon_lock hu hC hser,
    fun {_} hx0 hunb => tao_2019_plus_cesaro_valley_forces_tail_record_supercritical_horizon htao hces hx0 hunb⟩

/-- **Principal Theorem 368 (`Track 50C`, Valley Carry-Product, Disjoint Dual-Arc Inequality, & Infinite `F2` `1`-Circuits):**
Unconditionally proves the `(h, u)`-eliminated next-valley carry-product identity, the disjoint dual-arc
(`P_up ∪ P_down = V`) return-arc inequality `3^(H_down) * (x v_max + c) < 2^(S_down) * (x v_min + c)`,
`c = 1` multi-valley cyclic and dual-arc separation (`2 ≤ V.card` above `M₀`), the minimal `c = 5`
witness, and an unbounded-`x_min`, unbounded-`m` infinite `F2` `1`-valley Steiner circuit family. -/
theorem campaign50_valley_carry_product_dual_arc_and_f2_steiner_separation :
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) →
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      let P := ∑ t : Fin m, a t
      ∃ h d : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        (∀ v₁ ∈ V, ∀ v₂ ∈ V, ∃ j < V.card, (nextV^[j]) v₁ = v₂) ∧
        (∀ v ∈ V, 1 ≤ h v ∧ ∃ u₀ : ℕ, u₀ % 2 = 1 ∧ x v + c = 2 ^ h v * u₀) ∧
        (∑ v ∈ V, h v = m) ∧ (∑ v ∈ V, (h v + d v) = P) ∧
        ((2 : ℝ) ^ P / (3 : ℝ) ^ m =
          ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + (c : ℝ)))) ∧
        (2 ≤ V.card → ∃ P_up P_down : Finset (Fin m), ∃ v_min ∈ V, ∃ v_max ∈ V,
          Disjoint P_up P_down ∧ P_up ∪ P_down = V ∧ P_up.Nonempty ∧ P_down.Nonempty ∧
          (∀ v ∈ V, x v_min ≤ x v ∧ x v ≤ x v_max) ∧ x v_min < x v_max ∧
          let H_down := ∑ v ∈ P_down, h v
          let S_down := ∑ v ∈ P_down, (h v + d v)
          3 ^ H_down * (x v_max + c) < 2 ^ S_down * (x v_min + c) ∧
          Real.log (((x v_max : ℝ) + (c : ℝ)) / ((x v_min : ℝ) + (c : ℝ))) <
            (S_down : ℝ) * Real.log 2 - (H_down : ℝ) * Real.log 3)) ∧
    ((∃ (M₀ X_inv : ℕ) (C₉ : ℝ), 4 ≤ M₀ ∧ 1 ≤ X_inv ∧ 0 < C₉ ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
        (∀ t : Fin m, 1 < x t) → (M₀ ≤ m ∨ ∀ t : Fin m, X_inv ≤ x t) →
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        let P := ∑ t : Fin m, a t
        ∃ h d : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
          ∃ P_up P_down : Finset (Fin m), ∃ v_min ∈ V, ∃ v_max ∈ V,
            Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
            (∀ v₁ ∈ V, ∀ v₂ ∈ V, ∃ j < V.card, (nextV^[j]) v₁ = v₂) ∧
            2 ≤ V.card ∧ Disjoint P_up P_down ∧ P_up ∪ P_down = V ∧ P_up.Nonempty ∧ P_down.Nonempty ∧
            2 ≤ h v_min ∧ x v_min % 4 = 3 ∧
            (∀ t : Fin m, x v_min ≤ x t) ∧ (∀ v ∈ V, x v ≤ x v_max) ∧ x v_min < x v_max ∧
            ((x v_min : ℝ) ≤ C₉ * ((V.card : ℝ) * (P : ℝ) ^ 9)) ∧
            ((2 : ℝ) ^ P / (3 : ℝ) ^ m =
              ∏ v ∈ V, (1 + ((2 : ℝ) ^ d v - 1) / ((2 : ℝ) ^ d v * (x (nextV v) : ℝ) + 1))) ∧
            3 ^ (∑ v ∈ P_down, h v) * (x v_max + 1) < 2 ^ (∑ v ∈ P_down, (h v + d v)) * (x v_min + 1) ∧
            Real.log (((x v_max : ℝ) + 1) / ((x v_min : ℝ) + 1)) <
              ((∑ v ∈ P_down, (h v + d v) : ℕ) : ℝ) * Real.log 2 -
                ((∑ v ∈ P_down, h v : ℕ) : ℝ) * Real.log 3) ∧
    (IsPrimitiveAffineSyracuseCycle 5 3 ![19, 31, 49] ![1, 1, 3] ∧
      (∀ t : Fin 3, 5 < ![19, 31, 49] t) ∧
      (cycleValleys (by decide : 1 ≤ 3) ![1, 1, 3]).card = 1) ∧
    (∀ M : ℕ, ∃ (c m : ℕ) (x a : Fin m → ℕ),
      ∃ hp : IsPrimitiveAffineSyracuseCycle c m x a,
        2 ≤ c ∧ (∀ t : Fin m, c < x t) ∧ (∀ t : Fin m, M < x t) ∧ M < m ∧
        (cycleValleys hp.2.2.2.1 a).card = 1)) :=
  ⟨fun x a hp hgt => valley_carry_product_and_dual_arc_return_inequality x a hp hgt,
    valley_carry_product_dual_arc_and_f2_steiner_separation⟩

end CollatzAnalytic.Campaign50UnconditionalQuasiPolyLogBridge1RecordHorizonAndCarryProduct

-- APAF Bioinformatics | Campaign50UnconditionalQuasiPolyLogBridge1RecordHorizonAndCarryProduct.lean | Approved | 2026-12-13
