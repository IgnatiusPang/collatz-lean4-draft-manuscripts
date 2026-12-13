/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.DampedBallotSuffixBridge1Base
import CollatzAnalytic.DampedBallotSuffixAndQRepulsionBridge1Core
import CollatzAnalytic.GlobalBoundedOrbitAntichainAndBetaOneCollapseCore
import CollatzAnalytic.ValleyHarmonicLowCoreAndThreeAdicResonanceCore

/-!
# Campaign 46: Damped Ballot-Suffix Bridge 1, Global Bounded-Orbit Antichain & `β = 1` Collapse, and Universal `c = 1` Valley-Harmonic Core

Principal synthesis module exporting the three Campaign 46 advances across Bridge 1, Tier 3C, and
Tier 3A (`354..356`):

1. **`campaign46_damped_ballot_suffix_and_q_repulsion_bridge1` (`Track 46A`):**
   Exact damped Cramér endpoint factorisation `swap3TransferDP_eq_two_pow_binEntropy_mul_damped`,
   zero-Stirling Binomial peak bound `cramerBinomW N k ≤ 16 / Real.sqrt N`, linear-in-`L` damped
   `swap3Avg L ξ ≤ C_lin * L * tiltedSliceMass L ξ (L / 6)`, parametric `PolyBandSliceMassDecay δ`
   Bridge 1 threshold collapse (`cellTV`, `w1Dist`, and Post-Meander `K^(-3/2 - η)`), unconditional
   same-slice `q`-repulsion and strip domination, and explicit quantitative polynomial-band decay
   `tiltedTransferDP L ξ ≤ C / (Real.log L)^γ`.
2. **`campaign46_global_bounded_orbit_antichain_and_beta_one_collapse` (`Track 46B`):**
   Forward-invariant global bounded odd Syracuse antichain `globalBoundedOddSet M` containing
   `BoundedStayReachOne M` and transferring any exponent `α` (including `[81/100, 1)` under
   positive bounded-excursion density), exact `β = 1` relative excess collapse
   `(R_N - 1) / (u_N + 1) → 0` and `2^(a_N) / u_N → 0`, summable weighted peak-drop series
   `∑ (2^(a_t) - 2) / (u_t + 1) ≤ 3 α / (u₀ + 1)`, and 2-state Kirchhoff mean-operator spectral
   law (`kirchhoffMeanEig 1 = kirchhoffMeanEig 2 = 1`, `> 1` on `(0, 1) ∪ (2, ∞)`, `< 1` on `(1, 2)`).
3. **`campaign46_valley_harmonic_low_core_and_three_adic_resonance` (`Track 46C`):**
   Universal `c = 1` sharpened valley-harmonic defect & non-empty polynomial-height low-valley
   core `V_low` carrying strictly half the Wu-Baker defect (`x_min < 2 C₉ |V_low| P^9` and
   `2^(h w) ≤ 2 C₉ |V| P^9 + 1`, valid unconditionally in Regime II), certified `F2` harmonic
   violation (`3x + 5`, `3x + 13`), global `3`-adic resonance-free exponential peak-drop forcing
   `2 * 3^(v₃(u w) - 1) ∣ d v_*` and `≤ P - m`, and exact modular valley coupling
   `3^(h v) ∣ 2^(d v) * x (nextV v) + c`.
-/

namespace CollatzAnalytic.Campaign46DampedBridge1BoundedOrbitAndValleyHarmonic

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
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ExactDualRValleyIdentityAndMersenneExtinctionCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.DampedBallotSuffixBridge1Base
open CollatzAnalytic.DampedBallotSuffixAndQRepulsionBridge1Core
open CollatzAnalytic.GlobalBoundedOrbitAntichainAndBetaOneCollapseCore
open CollatzAnalytic.ValleyHarmonicLowCoreAndThreeAdicResonanceCore

/-- **Campaign 46 Principal Theorem 1 (`Track 46A` Bridge 1 Synthesis):** -/
theorem campaign46_damped_ballot_suffix_and_q_repulsion_bridge1 :
    (∀ {L : ℕ}, 1 ≤ L → ∀ ξ : ZMod (2 ^ L),
      swap3TransferDP L ξ =
        (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) *
          ∑ a ∈ (Finset.range (L + 1)).filter (fun a => 2 ^ L < 3 ^ a),
            (cramerQ0 / cramerP0) ^ ((a : ℝ) - cramerP0 * (L : ℝ)) *
              tiltedDPTail L ξ (L - 3 * (L / 3)) a) ∧
    (∀ {N : ℕ}, 1 ≤ N → ∀ k : ℕ, cramerBinomW N k ≤ 16 / Real.sqrt (N : ℝ)) ∧
    (∀ {L : ℕ}, 12 ≤ L → ∀ ξ : ZMod (2 ^ L),
      swap3TransferDP L ξ ≤
        (96 / Real.sqrt (L : ℝ)) * (2 : ℝ) ^ (binEntropy cramerP0 * (L : ℝ)) *
          tiltedSliceMass L ξ (L / 6)) ∧
    (∃ C_lin : ℝ, 0 < C_lin ∧ ∀ {L : ℕ}, 64 ≤ L → ∀ ξ : ZMod (2 ^ L),
      swap3Avg L ξ ≤ C_lin * (L : ℝ) * tiltedSliceMass L ξ (L / 6)) ∧
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 → PolyBandSliceMassDecay δ →
      (∃ C_avg : ℝ, 0 < C_avg ∧ ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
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
    (∀ {L r : ℕ}, r < L / 6 → ∀ (ξ : ZMod (2 ^ L)), ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2 - 1) →
      let M := L - 3 * r
      let s := fun a => srem M (proj3Residue L ξ r a)
      (∀ a₁ a₂ T : ℕ, a₁ < a₂ → a₂ ≤ 3 * r →
        160 * (2 : ℤ) ^ T * |s a₁| ≤ (2 : ℤ) ^ M →
        160 * (2 : ℤ) ^ T * |s a₂| ≤ (2 : ℤ) ^ M →
        s a₁ = (3 : ℤ) ^ (a₂ - a₁) * s a₂ ∨ 80 * (2 : ℤ) ^ T ≤ (3 : ℤ) ^ (a₂ - a₁)) ∧
      (∀ a₀ W T : ℕ, a₀ + W ≤ 3 * r → (3 : ℤ) ^ W < 80 * (2 : ℤ) ^ T →
        ∀ a₁ a₂ : ℕ, a₀ ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ a₀ + W →
          160 * (2 : ℤ) ^ T * |s a₁| ≤ (2 : ℤ) ^ M →
          160 * (2 : ℤ) ^ T * |s a₂| ≤ (2 : ℤ) ^ M →
          s a₁ = (3 : ℤ) ^ (a₂ - a₁) * s a₂)) ∧
    (let γ : ℝ := -Real.log (1 - 1 / 4860000 : ℝ) / (4 * Real.log 2);
      0 < γ ∧ ∀ D : ℕ, 1 ≤ D → ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, 64 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < L ^ D →
          tiltedTransferDP L ξ ≤ C / (Real.log (L : ℝ)) ^ γ) :=
  ⟨fun hL ξ => swap3TransferDP_eq_two_pow_binEntropy_mul_damped hL ξ,
   fun hN k => cramer_binom_peak_le_sixteen_div_sqrt hN (k := k),
   fun hL ξ => swap3TransferDP_le_damped_sqrt_sliceMass hL ξ,
   swap3Avg_le_linear_mul_tiltedSliceMass,
   fun h0 hh hd => poly_band_slice_mass_decay_closes_bridge1 h0 hh hd,
   fun hr6 ξ hξ hd => same_slice_q_repulsion_and_strip_domination hr6 ξ hξ hd,
   unconditional_poly_band_explicit_inv_log_decay⟩

/-- **Campaign 46 Principal Theorem 2 (`Track 46B` Tier 3C Synthesis):** -/
theorem campaign46_global_bounded_orbit_antichain_and_beta_one_collapse :
    (∀ {M x : ℕ}, x ∈ globalBoundedOddSet M → syrStepNat x ∈ globalBoundedOddSet M) ∧
    (∀ M : ℕ,
      (Finset.Icc 1 M).filter (fun n => n % 2 = 1 ∧ n % 3 ≠ 0 ∧ BoundedStayReachOne M n) ⊆
        globalBoundedOddSet M) ∧
    (∀ {α : ℝ}, 0 < α →
      (∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 5 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
        c * (M : ℝ) ^ α / ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ ((globalBoundedOddSet M).card : ℝ)) →
      ∀ β : ℝ, 0 ≤ β → β < α → ¬ PowerDecayLowerLogDensity β) ∧
    ((∀ α : ℝ, α < 1 → ∃ c : ℝ, 0 < c ∧ ∃ M₀ : ℕ, 5 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M →
        c * (M : ℝ) ^ α / ((Nat.log 2 M + 1 : ℕ) : ℝ) ≤ ((globalBoundedOddSet M).card : ℝ)) →
      ∀ β : ℝ, 0 ≤ β → β < 1 → ¬ PowerDecayLowerLogDensity β) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      let S : ℕ → ℕ := fun N => ∑ t ∈ Finset.range N, syrExp u hu t
      let α := syrArchimedeanLimit u hu
      let R := syrArchimedeanRemainder u hu
      let E : ℕ → ℝ := fun N => R N - 1
      let B : ℕ → ℝ := fun N => (2 : ℝ) ^ S N * ((u N : ℝ) + 1) / (3 : ℝ) ^ N
      (∀ N : ℕ, 0 < B N ∧ E N / ((u N : ℝ) + 1) = (α - B N) / B N ∧
        E N / ((u N : ℝ) + 1) ≤ (α - B N) / ((u 0 : ℝ) + 1)) ∧
      Filter.Tendsto (fun N : ℕ => E N / ((u N : ℝ) + 1)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun N : ℕ => (2 : ℝ) ^ syrExp u hu N / (u N : ℝ)) Filter.atTop (nhds 0)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      let α := syrArchimedeanLimit u hu
      let w : ℕ → ℝ := fun t => ((2 : ℝ) ^ syrExp u hu t - 2) / ((u t : ℝ) + 1)
      Summable w ∧ ∑' t : ℕ, w t ≤ 3 * α / ((u 0 : ℝ) + 1)) ∧
    ((∀ β : ℝ, β ≠ 0 → kirchhoffMeanEig β = (kirchhoffMeanRow1 β + kirchhoffMeanRow2 β) / 2) ∧
      kirchhoffMeanEig 1 = 1 ∧
      kirchhoffMeanEig 2 = 1 ∧
      (∀ β : ℝ, 0 < β → β < 1 → 1 < kirchhoffMeanEig β) ∧
      (∀ β : ℝ, 1 < β → β < 2 → kirchhoffMeanEig β < 1) ∧
      (∀ β : ℝ, 2 < β → 1 < kirchhoffMeanEig β)) :=
  ⟨fun hx => globalBoundedOddSet_forward_invariant hx,
   boundedStayReachOne_subset_globalBoundedOddSet,
   fun hα hgb => global_bounded_orbit_exponent_refutes_power_decay hα hgb,
   positive_bounded_excursion_density_refutes_all_sublinear_power_decay,
   fun {u} hu {C} hC hser => syr_relative_excess_and_peak_drop_tendsto_zero hu hC hser,
   fun {u} hu {C} hC hser => syr_weighted_peak_drop_series_summable hu hC hser,
   kirchhoff_mean_eig_eq_one_and_gt_one_sublinear⟩

/-- **Campaign 46 Principal Theorem 3 (`Track 46C` Tier 3A Synthesis):** -/
theorem campaign46_valley_harmonic_low_core_and_three_adic_resonance :
    (∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
      (∀ t : Fin m, 1 < x t) → ∀ x_min : ℕ, 1 ≤ x_min → (∀ t : Fin m, x_min ≤ x t) →
      let hm := hp.2.2.2.1
      let V : Finset (Fin m) := cycleValleys hm a
      let P := ∑ t : Fin m, a t
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m, ∃ C₉ : ℝ,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        V.Nonempty ∧ 0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
        (1 : ℝ) / (C₉ * (P : ℝ) ^ 9) ≤ (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ∧
        (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 <
          ∑ v ∈ V, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) ∧
        ∑ v ∈ V, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) ≤
          ∑ v ∈ V, (1 : ℝ) / ((2 ^ h v * u v - 1 : ℕ) : ℝ) ∧
        let V_low := V.filter (fun w => (x w : ℝ) < 2 * C₉ * (V.card : ℝ) * (P : ℝ) ^ 9)
        let V_pre := V.filter (fun v => nextV v ∈ V_low)
        V_low.Nonempty ∧ V_pre.card = V_low.card ∧
        (1 : ℝ) / (2 * C₉ * (P : ℝ) ^ 9) <
          ∑ v ∈ V_pre, (1 - (2 : ℝ) ^ (-(d v : ℤ))) / (x (nextV v) : ℝ) ∧
        (x_min : ℝ) < 2 * C₉ * (V_low.card : ℝ) * (P : ℝ) ^ 9 ∧
        (∀ w ∈ V_low, (2 ^ h w : ℝ) ≤ 2 * C₉ * (V.card : ℝ) * (P : ℝ) ^ 9 + 1)) ∧
    ((∃ (x5 a5 : Fin 3 → ℕ) (hp5 : IsPrimitiveAffineSyracuseCycle 5 3 x5 a5),
        (∀ t : Fin 3, 5 < x5 t) ∧ (∀ t : Fin 3, 19 ≤ x5 t) ∧
        (cycleValleys hp5.2.2.2.1 a5).card = 1 ∧
        (((cycleValleys hp5.2.2.2.1 a5).card : ℝ) / (19 : ℝ)) <
          ((∑ t : Fin 3, a5 t : ℕ) : ℝ) * Real.log 2 - (3 : ℝ) * Real.log 3) ∧
      (∃ (x13 a13 : Fin 15 → ℕ) (hp13 : IsPrimitiveAffineSyracuseCycle 13 15 x13 a13),
        (∀ t : Fin 15, 13 < x13 t) ∧ (∀ t : Fin 15, 131 ≤ x13 t) ∧
        (cycleValleys hp13.2.2.2.1 a13).card = 5 ∧
        (((cycleValleys hp13.2.2.2.1 a13).card : ℝ) / (131 : ℝ)) <
          ((∑ t : Fin 15, a13 t : ℕ) : ℝ) * Real.log 2 - (15 : ℝ) * Real.log 3)) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) →
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      let P := ∑ t : Fin m, a t
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        V.Nonempty ∧
        ((∀ v ∈ V, ¬ IsThreeAdicValleyResonance h d u v) →
          ∀ w ∈ V, 1 ≤ padicValNat 3 (u w) →
            ∃ v_star ∈ V, 2 * 3 ^ (padicValNat 3 (u w) - 1) ∣ d v_star ∧
              2 * 3 ^ (padicValNat 3 (u w) - 1) ≤ d v_star ∧
              d v_star ≤ P - m)) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) →
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      ∃ h d : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 3 ^ h v ∣ 2 ^ d v * x (nextV v) + c)) :=
  ⟨fun x a hp hgt xm hxm1 hxm => c1_valley_harmonic_defect_and_low_core_dominance x a hp hgt xm hxm1 hxm,
   f2_violates_sharp_c1_valley_harmonic_bound,
   fun x a hp hgt => resonance_free_cycle_forces_exponential_peak_drop x a hp hgt,
   fun x a hp hgt => valley_transition_three_pow_div_coupling x a hp hgt⟩

end CollatzAnalytic.Campaign46DampedBridge1BoundedOrbitAndValleyHarmonic

-- APAF Bioinformatics | Campaign46DampedBridge1BoundedOrbitAndValleyHarmonic.lean | Approved | 2026-12-13
