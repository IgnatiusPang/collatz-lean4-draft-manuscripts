import CollatzAnalytic.FejerSpectralMeasureAndAvgLowPassBase
import CollatzAnalytic.SuffixTwoAdicPeelingAndSubKorecExemptionCore
import CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
import CollatzAnalytic.AllSliceWuSpreadAndKappaOneZigZagCollapseCore
import CollatzAnalytic.ZeroCarryHighWordPointConvolutionCore
import CollatzAnalytic.TailRecordSideRootAntiStarvationCore

/-!
# Campaign 51 Facade: Fejér Frequency-Averaged Bridge 1 (`Track 51A`), All-Slice Tube-Matrix Zig-Zag Collapse (`Track 51B`), & Zero-Carry Bilinear Convolution + Tail-Record Side-Root Escape (`Track 51C`)

Exports the three machine-checked principal Campaign 51 declarations `#369..#371`
for end-to-end Lean 4 kernel auditing in `KernelVerification/Part2.lean`.
-/

namespace CollatzAnalytic.Campaign51FejerAvgTubeSpreadCollapseAndTailRecordEscape

open scoped BigOperators Classical
open Filter
open CollatzLean
open CollatzAnalytic.NoChristoffelCycles
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.TwoBucketPairCarryForcing
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.ThreeBlockSwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SharpEntropyValleyAndCarryModes
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.SpitzerBallotRenewalAndMeanderBound
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.FejerSpectralMeasureAndAvgLowPassBase
open CollatzAnalytic.SuffixTwoAdicPeelingAndSubKorecExemptionCore
open CollatzAnalytic.TubeTransferMatrixSubwordEntropyBase
open CollatzAnalytic.AllSliceWuSpreadAndKappaOneZigZagCollapseCore
open CollatzAnalytic.ZeroCarryHighWordPointConvolutionCore
open CollatzAnalytic.TailRecordSideRootAntiStarvationCore

/-- **Principal Declaration `#369` (`Track 51A`: Fejér Spectral Averaging, Suffix `2`-Adic Peeling, & Sub-Korec / Exponential Bridge 1):**
Packages:
1. Probability normalisation and `Q / 2^L` ceiling for the Fejér spectral law `muFejer L Q`,
2. Exact zero off-diagonal suffix `2`-adic peeling (`L²`-diagonal identity `(1/3)^|T|`),
3. Unconditional sub-Korec `O(K^(-3/2) 2^((H₂(log₃ 2) - δ') K))` strict-valley sparsity
   under `ExceptionalFrequencyDensityBudget`, and
4. Exponential `cellTV` and `w1Dist` closure under `ExceptionalMacroFreeFreqBudget`. -/
theorem campaign51_fejer_spectral_avg_suffix_peeling_and_sub_korec_bridge :
    (∀ {L Q : ℕ}, 1 ≤ Q → Q ≤ 2 ^ L →
      ∑ ξ : ZMod (2 ^ L), muFejer L Q ξ = 1 ∧
      ∀ ξ : ZMod (2 ^ L), muFejer L Q ξ ≤ (Q : ℝ) / (2 ^ L : ℝ)) ∧
    (∀ {K M : ℕ}, 1 ≤ K → 1 ≤ M → ∀ {w₀ : Fin (K + M) → Bool},
      w₀ ∈ canonBallotWords3 (K + M) →
      ∑ ξ : ZMod (2 ^ (K + M)),
        muFejer (K + M) (2 ^ K) ξ *
          ‖dftZMod (K + M) (subFiberProb3 (K + M) w₀ (suffixActiveTriples K M w₀)) ξ‖ ^ 2 =
        (1 / 3 : ℝ) ^ (suffixActiveTriples K M w₀).card) ∧
    (∀ {δ η C_E C_nr : ℝ}, ExceptionalFrequencyDensityBudget δ η C_E C_nr →
      ∃ δ' : ℝ, 0 < δ' ∧ ∃ K₁ : ℕ, 16 ≤ K₁ ∧ ∃ C_sub : ℝ, 0 < C_sub ∧
        ∀ K : ℕ, K₁ ≤ K →
          ((((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter
            (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ) ≤
            (C_sub / ((K : ℝ) * Real.sqrt (K : ℝ))) *
              (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ') * (K : ℝ))) ∧
    (∀ {η C_nr : ℝ} {K_band : ℕ}, ExceptionalMacroFreeFreqBudget η C_nr K_band →
      ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
        ∃ a_exp : ℕ → ℕ,
          (∀ L : ℕ, 1 ≤ L →
            cellTV (a_exp L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
          (∀ L : ℕ, 1 ≤ L →
            w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)))) :=
  ⟨fun hQ hQL => ⟨sum_muFejer_eq_one hQ hQL, fun ξ => muFejer_le_q_div_two_pow hQ hQL ξ⟩,
   fun {K M} hK hM {w₀} hw₀ => suffix_peeling_fejer_l2_diagonal_eq hK hM hw₀,
   fun hbud => sub_korec_strict_valley_sparsity_of_exceptional_freq_budget hbud,
   fun hbud => macroscopic_free_exceptional_budget_closes_exp_cellTV_and_w1 hbud⟩

/-- **Principal Declaration `#370` (`Track 51B`: Integer Tube-Matrix Entropy, Wu `3^{11/10}` All-Slice Spread Upgrade, & `κ = 1 + ε` `53/10` Flat Zig-Zag Collapse):**
Packages:
1. Verified `r = 64, 128` kernel tube-matrix `foldMax` certificates (`1451188224`, `2176782336`, `≤ 4096`),
2. Unconditional Wu `κ = 9` all-slice global spread upgrade from `3^{15/14}` past `3^{11/10} > 3.34`
   plus direct `65/41` (`W = 70, r = 128`) matrix rate exclusion, and
3. Conditional `κ = 1 + ε` (`Find 1`, `0 < ε ≤ 1 / 32`) all-slice spread exclusion past `9/2` (`19/12`)
   and `53/10` (`65/41`), eliminating `[9/8, 3/4]` flat zig-zags (`27/8`) across all slices. -/
theorem campaign51_tube_transfer_wu_spread_and_kappa_one_zigzag_collapse :
    ((iterTubeTree 28 7 12 64 (initTubeTree 28)).foldMax = 1451188224 ∧
      (iterTubeTree 100 24 41 64 (initTubeTree 100)).foldMax = 2176782336 ∧
      (iterTubeTree 70 24 41 128 (initTubeTree 70)).foldMax ≤ 4096) ∧
    (((3 : ℝ) ^ (15 / 14 : ℝ) < (334 / 100 : ℝ) ∧ (334 / 100 : ℝ) < (3 : ℝ) ^ (11 / 10 : ℝ)) ∧
      (∀ ρ : ℝ, ρ < (3 : ℝ) ^ (11 / 10 : ℝ) →
        ∃ S₀ : ℕ, ∀ (S x₀ x_low x_max : ℕ),
          S₀ ≤ S → 1 ≤ S → 3 ≤ x_low → iterShortcut S x₀ = x₀ →
          (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
          (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
          (x_max : ℝ) ≤ ρ * (x_low : ℝ) → False) ∧
      (∃ S₀ : ℕ, ∀ (S x₀ x_low x_max : ℕ),
        S₀ ≤ S → 1 ≤ S → 3 ≤ x_low → iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
        (x_max : ℝ) ≤ (3 : ℝ) ^ (15 / 14 : ℝ) * (x_low : ℝ) → False)) ∧
    (∀ ε C : ℝ, 0 < ε → ε ≤ 1 / 32 → HasTwoLogMeasure (1 + ε) C →
      (27 / 8 : ℝ) < (53 / 10 : ℝ) ∧
      (∃ S₀ : ℕ, ∀ (S x₀ x_low x_max : ℕ),
        S₀ ≤ S → 1 ≤ S → 3 ≤ x_low → iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
        (x_max : ℝ) ≤ (9 / 2 : ℝ) * (x_low : ℝ) → False) ∧
      (∃ S₀ : ℕ, ∀ (S x₀ x_low x_max : ℕ),
        S₀ ≤ S → 1 ≤ S → 3 ≤ x_low → iterShortcut S x₀ = x₀ →
        (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
        (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
        (x_max : ℝ) ≤ (53 / 10 : ℝ) * (x_low : ℝ) → False)) :=
  ⟨⟨tube_19_12_w28_r64_cert.1, tube_65_41_w100_r64_cert.1, tube_65_41_w70_r64_and_r128_cert.2⟩,
   unconditional_wu_kappa9_all_slice_spread_upgrade,
   fun ε C hε0 hε_hi hmeas => kappa_one_plus_eps_all_slice_53_10_zigzag_collapse ε C hε0 hε_hi hmeas⟩

/-- **Principal Declaration `#371` (`Track 51C`: Zero-Carry High-Word Point Convolution, `DE-0118` Minimax Barrier, & Tail-Record Side-Root Anti-Starvation):**
Packages:
1. Exact zero-carry high-word point convolution `U + 3^{-A₁} V == 1 (mod 2^M)`,
2. Full-period Korobov `<3> mod 2^M` character orthogonality (`= 0` for `M ≥ 4`) and `M = 3` sharpness (`= 2`),
3. `DE-0118` factorised Cauchy-Schwarz minimax ceiling `h / (2 - h) > 81 / 100`, and
4. Coupled `Wu κ = 9` supercritical horizon lock and `100%` post-record side-root anti-starvation
   (`syrStepNat w_t = u (t + 1) ≥ u N + 2`, escaping `fourPowLiveRoot` and bounded invariant sets). -/
theorem campaign51_zero_carry_point_conv_korobov_and_tail_record_anti_starvation :
    (∀ (K M : ℕ), 1 ≤ K → 1 ≤ M → ∀ w : ℕ → Bool,
      let y₀ : ℕ := (wordLift (K + M) w).val
      let A₁ : ℕ := onesTotal K w
      let α₁ : ℕ := (-((inv3ZMod (K + M)) ^ A₁ * (wordC K w : ZMod (2 ^ (K + M))))).val
      y₀ % 2 ^ K = α₁ % 2 ^ K ∧
      y₀ % 2 ^ K = (wordLift K w).val ∧
      ((y₀ / 2 ^ K : ℕ) : ZMod (2 ^ M)) =
        ((α₁ / 2 ^ K : ℕ) : ZMod (2 ^ M)) + (inv3ZMod M) ^ A₁ * wordLift M (shiftWord K w) ∧
      ((2 ^ K ≤ y₀ ∧ y₀ < 2 ^ (K + 1)) ↔
        ((α₁ / 2 ^ K : ℕ) : ZMod (2 ^ M)) + (inv3ZMod M) ^ A₁ * wordLift M (shiftWord K w) = 1)) ∧
    ((∀ (M : ℕ) (ξ : ZMod (2 ^ M)), 4 ≤ M → ξ.val % 2 = 1 →
        ∑ a ∈ Finset.range (2 ^ (M - 2)), eZMod M (ξ * (inv3ZMod M) ^ a) = 0) ∧
      (‖∑ a ∈ Finset.range 2, eZMod 3 ((1 : ZMod (2 ^ 3)) * (inv3ZMod 3) ^ a)‖ ^ 2 = 2)) ∧
    (let h := binEntropy (Real.log 2 / Real.log 3);
      (81 / 100 : ℝ) < h / (2 - h) ∧
      ∀ K M : ℝ, 0 < K → 0 ≤ M →
        (h / (2 - h)) * K ≤ max ((h / 2) * (K + M)) (h * (K + M) - M)) ∧
    (∀ {u : ℕ → ℕ} (hu : IsNonperiodicSyracuseOrbit u) {C : ℝ}, 0 < C →
      (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) →
      ∃ C₉ : ℝ, 0 < C₉ ∧ HasTwoLogMeasure 9 C₉ ∧
        Tendsto u atTop atTop ∧
        Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) ∧
        ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧
          0 < syrValleyHarmonicTail u hu N ∧
          (∀ k : ℕ, 1 ≤ k →
            let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
            ((ΔS : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
            (3 ^ k < 2 ^ ΔS → 1 < C₉ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ 9)) ∧
          (∀ t : ℕ, N ≤ t →
            let w_t := orbitLiveSideRoot u (t + 1)
            syrStepNat w_t = u (t + 1) ∧
            u N + 2 ≤ syrStepNat w_t ∧
            (∀ k : ℕ, 1 ≤ k → w_t ≠ fourPowLiveRoot k) ∧
            (∀ F : Set ℕ, (∀ x ∈ F, syrStepNat x ∈ F) → (∀ x ∈ F, x ≤ u N + 1) → w_t ∉ F)) ∧
          (∀ t₁ t₂ : ℕ, N ≤ t₁ → N ≤ t₂ → t₁ ≠ t₂ → ∀ n : ℕ,
            ¬ (ReachesSeed (orbitLiveSideRoot u (t₁ + 1)) n ∧
               ReachesSeed (orbitLiveSideRoot u (t₂ + 1)) n))) :=
  ⟨fun K M hK hM w => zero_carry_high_word_point_convolution K M hK hM w,
   korobov_three_pow_orthogonality_and_m3_sharpness,
   de0118_factorised_cauchy_schwarz_minimax_barrier,
   fun {u} hu {C} hC hser => tail_record_wu_horizon_and_side_root_anti_starvation_coupled hu hC hser⟩

end CollatzAnalytic.Campaign51FejerAvgTubeSpreadCollapseAndTailRecordEscape

-- APAF Bioinformatics | Campaign51FejerAvgTubeSpreadCollapseAndTailRecordEscape.lean | Approved | 2026-12-13
