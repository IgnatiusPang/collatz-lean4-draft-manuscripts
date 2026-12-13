/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.IrrationalRaneyAndTimeReversedMeanderBase
import CollatzAnalytic.NegativeBallotWienerHopfBase
import CollatzAnalytic.QuarterSplitMeanderAndSublinearBridge1Core
import CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
import CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore

/-!
# Campaign 47: Quarter-Split Sublinear Bridge 1, Valley-Only Harmonic Dichotomy, and Two-Sided Valley Sandwich

Principal synthesis module exporting the three Campaign 47 advances across Bridge 1, Tier 3C, and
Tier 3A (`357..359`):

1. **`campaign47_quarter_split_sublinear_bridge1_and_cramer_barrier` (`Track 47A`):**
   Pure-`ℕ` irrational Raney cyclic shift bound (`2^(n+k) < 3^a`), `O(1 / √L)` damped Quarter-4
   ballot-column meander bound (`quarter4_damped_ballot_sum_le_inv_sqrt`), `O(√L)` sublinear
   `swap3Avg L ξ ≤ C_sub * √L * tiltedSliceMass L ξ (L / 6)` bound, weakened sublinear
   `PolyBandSublinearSliceMassDecay δ` (`O(L^(-1/2 - 5δ))`) closure of `cellTV`, `w1Dist`, and
   Post-Meander `K^(-3/2 - η)`, and the `DE-0112` full-horizon Cramér slope `3^(θ A)` barrier.
2. **`campaign47_valley_only_harmonic_equivalence_and_dichotomy` (`Track 47B`):**
   Exact multiplicative and `+1`-shifted valley product identities, unconditional four-way
   Archimedean boundedness / valley-only harmonic equivalence, the unconditional Syracuse
   valley-harmonic dichotomy (and seed-level periodic-vs-valley dichotomy), and full
   `β = 1` Archimedean cascade triggered by `ValleySideRootLinearLogDensity` alone.
3. **`campaign47_two_sided_valley_harmonic_and_super_ceiling_extinction` (`Track 47C`):**
   Unconditional two-sided `c = 1` valley-harmonic sandwich
   `(1 / 2) ∑_{v ∈ V} 1 / (x v + 1) ≤ P log 2 - m log 3 < ∑_{v ∈ V} 1 / x v` with uniform
   convergent repulsion `1 / (2 (P log 2 - m log 3)) ≤ x t + 1` across every cycle step `t`,
   one-step super-ceiling extinction `2^(a k) < x k`, and the low-core `3`-adic valuation cap
   `2^(h w) < C₉ * |V| * P^9 + 1` and `3^(h v) ≤ 2^(d v) * x (nextV v) + 1`.
-/

namespace CollatzAnalytic.Campaign47SublinearBridge1ValleyDichotomyAndTwoSidedHarmonic

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.DampedBallotSuffixBridge1Base
open CollatzAnalytic.DampedBallotSuffixAndQRepulsionBridge1Core
open CollatzAnalytic.IrrationalRaneyAndTimeReversedMeanderBase
open CollatzAnalytic.NegativeBallotWienerHopfBase
open CollatzAnalytic.QuarterSplitMeanderAndSublinearBridge1Core
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.GlobalBoundedOrbitAntichainAndBetaOneCollapseCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore

/-- **Principal Theorem 357 (`Track 47A`, Bridge 1 Quarter-Split Sublinear Closure & `DE-0112`):**
Combines the irrational Raney shift lower bound, the `O(1 / √L)` Quarter-4 damped meander bound,
the unconditional `O(√L)` sublinear `swap3Avg` bound, the `PolyBandSublinearSliceMassDecay δ`
Bridge 1 threshold collapse, and the `DE-0112` full-horizon `3^(θ A)` Cramér slope barrier. -/
theorem campaign47_quarter_split_sublinear_bridge1_and_cramer_barrier
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hdec : PolyBandSublinearSliceMassDecay δ) :
    (∀ {n : ℕ} (hn : 0 < n) (u : Fin n → Bool) (k : ℕ),
      2 ^ (n + k) < 3 ^ (Finset.univ.filter (fun i : Fin n => u i = true)).card →
      k + 1 ≤ (Finset.univ.filter (IsGoodRaneyShift hn u)).card) ∧
    (∃ C_q4 : ℝ, 0 < C_q4 ∧ ∀ {L : ℕ}, 64 ≤ L →
      let t₃ := 3 * (L / 4); let m := L - t₃
      ∑ a_L ∈ (Finset.range (L + 1)).filter (fun a => 2 ^ L < 3 ^ a),
        (cramerQ0 / cramerP0) ^ ((a_L : ℝ) - cramerP0 * (L : ℝ)) *
          ∑ u ∈ revBallotFilter t₃ m a_L, cramerWordWeight u ≤
        C_q4 / Real.sqrt (L : ℝ)) ∧
    (∃ C_sub : ℝ, 0 < C_sub ∧ ∀ {L : ℕ}, 64 ≤ L → ∀ ξ : ZMod (2 ^ L),
      swap3Avg L ξ ≤ C_sub * Real.sqrt (L : ℝ) * tiltedSliceMass L ξ (L / 6)) ∧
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
          (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) ∧
    (∀ {θ M : ℝ}, 0 < θ → 0 < M → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ A : ℕ,
      2 ^ L < 3 ^ A → M ≤ (3 : ℝ) ^ (θ * (A : ℝ))) := by
  refine ⟨fun hn u k hk => irrational_raney_shift_card_lower_bound hn u k hk,
    quarter4_damped_ballot_sum_le_inv_sqrt,
    swap3Avg_le_sqrt_mul_tiltedSliceMass,
    poly_band_sublinear_slice_mass_closes_bridge1 hδ_pos hδ_half hdec,
    fun hθ hM => full_horizon_cramer_slope_three_pow_barrier hθ hM⟩

/-- **Principal Theorem 358 (`Track 47B`, Tier 3C Valley-Only Harmonic Equivalence & Dichotomy):**
Packages the non-periodic valley product identities, the four-way Archimedean boundedness /
valley-harmonic equivalence, the unconditional valley-harmonic dichotomy (and seed corollary), and
the Tao 2019 + valley-side-root `β = 1` cascade. -/
theorem campaign47_valley_only_harmonic_equivalence_and_dichotomy
    (htao : TaoAlmostAllArbitrarilySmall) (hval : ValleySideRootLinearLogDensity) :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) (N : ℕ),
      ((2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (u N : ℝ) =
        (3 : ℝ) ^ N * (u 0 : ℝ) * ∏ k ∈ Finset.range N, (1 + 1 / (3 * (u k : ℝ)))) ∧
      ((2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * ((u N : ℝ) + 1) =
        (3 : ℝ) ^ N * ((u 0 : ℝ) + 1) *
          ∏ k ∈ (Finset.range N).filter (fun k => 2 ≤ syrExp u hu k),
            (1 + ((2 : ℝ) ^ syrExp u hu k - 2) / (3 * ((u k : ℝ) + 1))))) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u),
      ((∃ M : ℝ, 0 < M ∧ ∀ N : ℕ,
          (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (u N : ℝ) / (3 : ℝ) ^ N ≤ M) ↔
        (∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C)) ∧
      ((∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ↔
        (∃ C_V : ℝ, 0 < C_V ∧ ∀ N : ℕ,
          ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ) ≤ C_V)) ∧
      ((∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ↔
        (∃ C_P : ℝ, 0 < C_P ∧ ∀ N : ℕ,
          ∑ k ∈ Finset.range N, ((2 : ℝ) ^ syrExp u hu k - 2) / ((u k : ℝ) + 1) ≤ C_P))) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u),
      ((∃ C_V : ℝ, 0 < C_V ∧ ∀ N : ℕ,
          ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ) ≤ C_V) ∧
        Tendsto (fun N : ℕ => (3 : ℝ) ^ N / (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k)) atTop atTop ∧
        Tendsto (fun N : ℕ => (2 : ℝ) ^ (syrExp u hu N) / (u N : ℝ)) atTop (nhds 0)) ∨
      ((∀ M : ℝ, ∃ N : ℕ,
          M ≤ ∑ t ∈ (Finset.Icc 1 N).filter (isSyrValleyEntry u hu), (1 : ℝ) / (u t : ℝ)) ∧
        (∀ M : ℝ, ∃ N : ℕ,
          M ≤ (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k) * (u N : ℝ) / (3 : ℝ) ^ N))) ∧
    (∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C : ℝ), 0 < C ∧
        (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
        Tendsto (fun N : ℕ => (3 : ℝ) ^ N / (2 : ℝ) ^ (∑ k ∈ Finset.range N, syrExp u hu k)) atTop atTop ∧
        Tendsto (fun N : ℕ => (2 : ℝ) ^ (syrExp u hu N) / (u N : ℝ)) atTop (nhds 0)) :=
  ⟨fun hu N => syr_nonperiodic_valley_product_identity hu N,
    fun hu => syr_archimedean_bounded_four_way_equivalence hu,
    fun hu => syr_valley_harmonic_dichotomy hu,
    fun hx0 hunb => tao_2019_plus_valley_side_root_beta_one_forces_full_cascade htao hval hx0 hunb⟩

/-- **Principal Theorem 359 (`Track 47C`, Tier 3A Two-Sided Valley Sandwich & Super-Ceiling Extinction):**
Unconditionally combines on every primitive `c = 1` cycle (`∀ t, 1 < x t`) the two-sided
valley-harmonic sandwich with uniform convergent repulsion across every index `t`, one-step
super-ceiling extinction `2^(a k) < x k`, and the low-core `3`-adic valuation cap. -/
theorem campaign47_two_sided_valley_harmonic_and_super_ceiling_extinction {m : ℕ} (x a : Fin m → ℕ)
    (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (hgt : ∀ t : Fin m, 1 < x t) :
    let hm := hp.2.2.2.1
    let V : Finset (Fin m) := cycleValleys hm a
    let P := ∑ t : Fin m, a t
    (0 < (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ∧
      (1 / 2 : ℝ) * ∑ v ∈ V, (1 : ℝ) / ((x v : ℝ) + 1) ≤ (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ∧
      (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 < ∑ v ∈ V, (1 : ℝ) / (x v : ℝ) ∧
      ∀ t : Fin m, (1 : ℝ) / (2 * ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)) ≤ (x t : ℝ) + 1) ∧
    (∀ k : Fin m,
      2 ^ (a k) < x k ∧ ¬ (x k ≤ 2 ^ (a k)) ∧ (a k : ℝ) < Real.logb 2 (x k : ℝ)) ∧
    (∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m, ∃ C₉ : ℝ,
      0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
      (1 : ℝ) / (C₉ * (P : ℝ) ^ 9) ≤ (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ∧
      (∀ v ∈ V, 3 ^ (h v) ≤ 2 ^ (d v) * x (nextV v) + 1 ∧ 2 ^ (h v) ≤ x v + 1) ∧
      ∃ w ∈ V,
        (x w : ℝ) < C₉ * (V.card : ℝ) * (P : ℝ) ^ 9 ∧
        (1 : ℝ) / (2 * ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3)) ≤ (x w : ℝ) + 1 ∧
        (2 ^ (h w) : ℝ) < C₉ * (V.card : ℝ) * (P : ℝ) ^ 9 + 1) :=
  ⟨c1_two_sided_valley_harmonic_sandwich_and_convergent_repulsion x a hp hgt,
    unconditional_super_ceiling_one_step_extinction x a hp hgt,
    c1_low_core_unconditional_three_adic_valuation_cap x a hp hgt⟩

end CollatzAnalytic.Campaign47SublinearBridge1ValleyDichotomyAndTwoSidedHarmonic

-- APAF Bioinformatics | Campaign47SublinearBridge1ValleyDichotomyAndTwoSidedHarmonic.lean | Approved | 2026-12-13
