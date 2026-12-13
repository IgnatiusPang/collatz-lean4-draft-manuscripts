/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.NegativeRaneyAndPosBallotUpperBase
import CollatzAnalytic.PositiveBallotUpperAndShiftedSurvivalBase
import CollatzAnalytic.HarmonicMeanderSupermartingaleBridge1Core
import CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
import CollatzAnalytic.AscendingValleyModFourAndCarryInversionExtinctionCore

/-!
# Campaign 48: Positive Ballot Upper Bound, Doob Harmonic Meander Bridge 1, Dual Remainder Tail Persistence, & Carry-Inversion Extinction

Principal synthesis module exporting the three Campaign 48 advances across Bridge 1, Tier 3C, and
Tier 3A (`360..362`):

1. **`campaign48_pos_ballot_upper_and_harmonic_meander_bridge1` (`Track 48A`):**
   Unconditional negative irrational Raney cyclic shift bound (`3^a * 2^k < 2^n`), symmetric
   `O(1 / √K)` positive ballot upper bound (`posBallotMass K ≤ 16 / √K`), uniform `O(1 / √L)`
   transfer bound (`tiltedTransferDP L ξ ≤ 16 / √L`), shifted ballot harmonic survival ceiling,
   monotonic Doob harmonic slice supermartingale `harmonicSliceMass L ξ r ≤ 2`, universal
   `O(1)` non-stubborn horizon bound, zero-loss `O(1)` reduction
   `swap3Avg L ξ ≤ C_H * harmonicSliceMass L ξ R_star`, and `PolyBandHarmonicSliceDecay δ` closure
   of `cellTV`, `w1Dist`, and Post-Meander `K^(-3/2 - η)` shell sparsity.
2. **`campaign48_dual_remainder_tail_persistence_and_cesaro_valley` (`Track 48B`):**
   Exact dual scaled identity `2^(S_N) (u_N + R_N) = 3^N α(u)`, real `3x - 1` remainder lock
   (`1 < R_N`, `2^(a_N) R_(N+1) = 3 R_N - 1`), multiplicative tail envelope
   `1 + R_N / u_N ≤ exp (syrHarmonicTail u N / 3)` forcing `R_N / u_N → 0` and `u_N → +∞`,
   anti-super-exponential `(3 / 5)^m` tail persistence, and full dual-remainder cascade under Tao
   (2019) + weakened `CesaroValleySideRootLinearLogDensity`.
3. **`campaign48_ascending_valley_mod_four_and_carry_inversion_extinction` (`Track 48C`):**
   Odd-core-eliminated valley law `3^(h_v) (x_v + c) = 2^(h_v + d_v) x_(nextV v) + c · 2^(h_v)`,
   strict `h_v = 1` valley drop (`x_(nextV v) < x_v`), ascending `c = 1` valley `mod 4 = 3` and
   `d_v ≤ h_v` cap (including global cycle minimum `v_min`), and unconditional Wu–Baker (`κ = 9`)
   carry-inversion extinction (`2^(h_v + d_v) < 3^(h_v)`) above a universal `(m, P)`-independent
   threshold `X_inv ≥ 1`.
-/

namespace CollatzAnalytic.Campaign48HarmonicMeanderDualRemainderAndCarryExtinction

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.LowPassFourierCore CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore CollatzAnalytic.SwapHypercubeCellTransportContraction
open CollatzAnalytic.ThreeBlockSwapFourierCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.SpitzerBallotCore CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.DampedBallotSuffixAndQRepulsionBridge1Core
open CollatzAnalytic.IrrationalRaneyAndTimeReversedMeanderBase
open CollatzAnalytic.NegativeBallotWienerHopfBase
open CollatzAnalytic.QuarterSplitMeanderAndSublinearBridge1Core
open CollatzAnalytic.NegativeRaneyAndPosBallotUpperBase
open CollatzAnalytic.PositiveBallotUpperAndShiftedSurvivalBase
open CollatzAnalytic.HarmonicMeanderSupermartingaleBridge1Core
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.KirchhoffCriticalBetaOneAndValleyRemainderCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
open CollatzAnalytic.TwoSidedValleyHarmonicSandwichAndSuperCeilingExtinctionCore
open CollatzAnalytic.AscendingValleyModFourAndCarryInversionExtinctionCore

/-- **Principal Theorem 360 (`Track 48A`, Positive Ballot Upper Bound & Harmonic Meander Bridge 1):**
Packages the negative irrational Raney shift bound, symmetric `O(1 / √K)` positive ballot upper
bound, uniform `O(1 / √L)` transfer DP ceiling, shifted ballot harmonic survival bound,
monotonic Doob harmonic slice supermartingale and `O(1)` non-stubborn budget, zero-loss `O(1)`
`swap3Avg` reduction, and `PolyBandHarmonicSliceDecay δ` Bridge 1 closure. -/
theorem campaign48_pos_ballot_upper_and_harmonic_meander_bridge1
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hdec : PolyBandHarmonicSliceDecay δ) :
    (∀ {n : ℕ} (hn : 0 < n) (u : Fin n → Bool) (k : ℕ),
      3 ^ (Finset.univ.filter (fun i : Fin n => u i = true)).card * 2 ^ k < 2 ^ n →
      k + 1 ≤ (Finset.univ.filter (IsGoodNegRaneyShift hn u)).card) ∧
    (∀ {K : ℕ}, 1 ≤ K → posBallotMass K ≤ 16 / Real.sqrt (K : ℝ)) ∧
    (∀ {L : ℕ}, 1 ≤ L → ∀ ξ : ZMod (2 ^ L), tiltedTransferDP L ξ ≤ 16 / Real.sqrt (L : ℝ)) ∧
    (∀ t₀ a₀ N : ℕ, 1 ≤ N →
      shiftedBallotMass t₀ a₀ N ≤
        16384 * (max 0 ((a₀ : ℝ) - cramerP0 * (t₀ : ℝ)) + 2) / Real.sqrt (N : ℝ)) ∧
    (∀ (L : ℕ) (ξ : ZMod (2 ^ L)) (r : ℕ),
      0 ≤ harmonicSliceMass L ξ r ∧
      harmonicSliceMass L ξ (r + 1) ≤ harmonicSliceMass L ξ r ∧
      harmonicSliceMass L ξ r ≤ 2 ∧
      ∑ j ∈ Finset.range (L / 6 - 3), harmonicNonStubbornMass L ξ j ≤ 6 * 12150000) ∧
    (∃ C_H : ℝ, 0 < C_H ∧ ∀ {L R_star : ℕ}, 64 ≤ L → R_star ≤ L / 12 → ∀ ξ : ZMod (2 ^ L),
      swap3Avg L ξ ≤ C_H * harmonicSliceMass L ξ R_star) ∧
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
          (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) :=
  ⟨fun hn u k hk => irrational_neg_raney_shift_card_lower_bound hn u k hk,
    fun hK => posBallotMass_le_inv_sqrt hK,
    fun hL ξ => tiltedTransferDP_le_inv_sqrt hL ξ,
    fun t₀ a₀ N hN => shifted_ballot_harmonic_survival_le t₀ a₀ N hN,
    fun L ξ r => ⟨harmonicSliceMass_nonneg L ξ r, harmonicSliceMass_succ_le L ξ r,
      harmonicSliceMass_le_two L ξ r, horizon_harmonicNonStubbornMass_sum_le ξ⟩,
    swap3Avg_le_const_mul_harmonicSliceMass,
    poly_band_harmonic_slice_decay_closes_bridge1 hδ_pos hδ_half hdec⟩

/-- **Principal Theorem 361 (`Track 48B`, Dual `3x - 1` Remainder Envelope, Tail Persistence, & Cesàro Cascade):**
Packages the exact dual scaled identity, real `3x - 1` remainder lock, multiplicative tail
envelope forcing `R_N / u_N → 0` and `u_N → +∞`, anti-super-exponential `(3 / 5)^m` tail
persistence, `ValleySideRootLinearLogDensity → CesaroValleySideRootLinearLogDensity`, and the
Tao (2019) + Cesàro valley side-root dual-remainder cascade. -/
theorem campaign48_dual_remainder_tail_persistence_and_cesaro_valley
    (htao : TaoAlmostAllArbitrarilySmall) (hces : CesaroValleySideRootLinearLogDensity) :
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C),
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      let S : ℕ → ℕ := fun N => ∑ i ∈ Finset.range N, syrExp u hu i
      let α := syrArchimedeanLimit u hu
      let R := syrArchimedeanRemainder u hu
      (∀ N : ℕ, (2 : ℝ) ^ S N * ((u N : ℝ) + R N) = (3 : ℝ) ^ N * α) ∧
      (∀ N : ℕ, 1 < R N ∧ (2 : ℝ) ^ syrExp u hu N < 3 * R N - 1 ∧
        (2 : ℝ) ^ syrExp u hu N * R (N + 1) = 3 * R N - 1) ∧
      (∀ N : ℕ, 1 + R N / (u N : ℝ) ≤ Real.exp (syrHarmonicTail u N / 3)) ∧
      Tendsto (fun N : ℕ => R N / (u N : ℝ)) atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => (u N : ℝ)) atTop atTop) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ} (hC : 0 < C),
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∀ N m : ℕ,
        (3 / 5 : ℝ) ^ m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m) ∧
        (1 / 3 : ℝ) ^ m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m)) ∧
    (ValleySideRootLinearLogDensity → CesaroValleySideRootLinearLogDensity) ∧
    (∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C : ℝ), 0 < C ∧
        (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
        (∀ N : ℕ, (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) *
            ((u N : ℝ) + syrArchimedeanRemainder u hu N) =
          (3 : ℝ) ^ N * syrArchimedeanLimit u hu) ∧
        (∀ N : ℕ, 1 < syrArchimedeanRemainder u hu N) ∧
        (∀ N : ℕ, 1 + syrArchimedeanRemainder u hu N / (u N : ℝ) ≤
          Real.exp (syrHarmonicTail u N / 3)) ∧
        Tendsto (fun N : ℕ => syrArchimedeanRemainder u hu N / (u N : ℝ)) atTop (nhds 0) ∧
        (∀ N m : ℕ, (3 / 5 : ℝ) ^ m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m))) :=
  ⟨fun {u} hu {C} hC hser => syr_dual_remainder_infinite_product_envelope hu hC hser,
    fun {u} hu {C} hC hser N m => syr_harmonic_tail_anti_superexponential_persistence hu hC hser N m,
    valley_side_root_implies_cesaro_valley_side_root,
    fun hx0 hunb => tao_2019_plus_cesaro_valley_side_root_forces_dual_remainder_cascade htao hces hx0 hunb⟩

/-- **Principal Theorem 362 (`Track 48C`, Ascending Valley `mod 4` Lock & Wu–Baker Carry-Inversion Extinction):**
Unconditionally combines the scale-matched odd-core-eliminated valley law and strict `h_v = 1`
drop, the `c = 1` ascending-valley `mod 4 = 3` and `d_v ≤ h_v` cap (including `v_min`), and
Wu–Baker (`κ = 9`) carry-inversion extinction above a universal `(m, P)`-independent `X_inv`. -/
theorem campaign48_ascending_valley_mod_four_and_carry_inversion_extinction :
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) →
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        V.Nonempty ∧
        (∑ v ∈ V, h v = m) ∧
        (∑ v ∈ V, (h v + d v) = ∑ t : Fin m, a t) ∧
        (∀ v ∈ V,
          1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + c = 2 ^ h v * u v ∧
          3 ^ h v * (x v + c) = 2 ^ (h v + d v) * x (nextV v) + c * 2 ^ h v ∧
          (h v = 1 → x (nextV v) < x v) ∧
          (x v ≤ x (nextV v) → 2 ≤ h v ∧ 4 ∣ x v + c))) ∧
    (∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
      (∀ t : Fin m, 1 < x t) →
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        V.Nonempty ∧
        (∀ v ∈ V,
          1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + 1 = 2 ^ h v * u v ∧
          3 ^ h v * (x v + 1) = 2 ^ (h v + d v) * x (nextV v) + 2 ^ h v) ∧
        (∀ v ∈ V, x v ≤ x (nextV v) →
          2 ≤ h v ∧ x v % 4 = 3 ∧ 2 ^ (h v + d v - 1) < 3 ^ h v ∧ d v ≤ h v) ∧
        (∃ v_min ∈ V, (∀ t : Fin m, x v_min ≤ x t) ∧
          2 ≤ h v_min ∧ x v_min % 4 = 3 ∧ 2 ^ (h v_min + d v_min - 1) < 3 ^ h v_min ∧
          d v_min ≤ h v_min)) ∧
    ∃ X_inv : ℕ, 1 ≤ X_inv ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
        (∀ t : Fin m, 1 < x t) →
        let hm := hp.2.2.2.1
        let V := cycleValleys hm a
        ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
          Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
          V.Nonempty ∧
          (∀ v ∈ V,
            1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
            x v + 1 = 2 ^ h v * u v ∧
            3 ^ h v * (x v + 1) = 2 ^ (h v + d v) * x (nextV v) + 2 ^ h v) ∧
          (∀ v ∈ V, x v ≤ x (nextV v) →
            2 ≤ h v ∧ x v % 4 = 3 ∧ 2 ^ (h v + d v - 1) < 3 ^ h v ∧ d v ≤ h v) ∧
          (∀ v ∈ V, x v ≤ x (nextV v) → X_inv ≤ x v → 2 ^ (h v + d v) < 3 ^ h v) :=
  ⟨fun x a hp hgt => scale_matched_odd_core_eliminated_valley_law_and_single_step_drop x a hp hgt,
    fun x a hp hgt => c1_ascending_valley_mod_four_and_valuation_cap x a hp hgt,
    c1_ascending_valley_carry_inversion_extinction⟩

end CollatzAnalytic.Campaign48HarmonicMeanderDualRemainderAndCarryExtinction

-- APAF Bioinformatics | Campaign48HarmonicMeanderDualRemainderAndCarryExtinction.lean | Approved | 2026-12-13
