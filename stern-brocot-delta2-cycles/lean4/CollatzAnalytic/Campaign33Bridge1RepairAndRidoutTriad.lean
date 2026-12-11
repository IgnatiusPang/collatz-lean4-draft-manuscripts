/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.StubbornBlockGapAndShortBlockBinomCore
import CollatzAnalytic.FractionalCheckpointBridge1ClosureCore
import CollatzAnalytic.RidoutProjectiveTriadAndLTEExtinctionCore

/-!
# Campaign 33: `DE-0102` Primitive-Root Diagnosis, Unconditional `+ 9` Gap & `1 / 126` Short-Block Caps, Fractional-Checkpoint Bridge 1 Closure, & Projective `{∞, 2, 3}` Roth-Ridout Equivalence

Public facade exporting Campaign 33's three principal machine-checked declarations (`318-320`):

1. **`campaign33_de0102_resonance_and_unconditional_short_block_binom_cap`:**
   Packages `DE-0102` (`three_pow_dvd_two_pow_odd_add_one` and
   `primitive_root_checkpoint_total_cushioned_stubborn_lock`), the exact `+ 9` stubborn inter-block
   gap (`same_slice_stubborn_interblock_gap_ge_nine`), the zero-Stirling `1 / 126` binomial mode cap
   (`binom_90000_le_one_div_126`), the tightened `6 / 125` strip bound, and the unconditional
   `30000`-slice short-block absorption theorems (`IsShortStubborn3 ≤ 441 / 1375 < 1 / 3`,
   `IsShortStubborn12 ≤ 99 / 125`).
2. **`campaign33_fractional_deep_checkpoint_bridge1_and_threshold_a_closure`:**
   Packages the `30003`-slice superstep with unconditional strip and `IsShortStubborn12` absorption
   (`tilted_superstep_30003_contraction_add_deepStubborn16`) together with polynomial-band and
   exponential-band Bridge 1 & **Sub-Main Threshold A** closures under the `DE-0102`-safe
   `FractionalDeepResonanceBudget ρ R_fn` (`ρ ∈ (0, 1]`).
3. **`campaign33_lte_unrestricted_q_extinction_and_ridout_projective_triad_iff`:**
   Packages unrestricted-`q` `2`-adic LTE pure-`3`-power extinction
   (`two_adic_lte_unrestricted_q_pure_three_pow_extinction`), the unconditional `κ = 9`
   equal-cofactor Ridout pinch (`equal_cofactor_ridout_pinch_kappa9_unconditional`), and the full
   `↔` equivalence `RidoutProjectiveTriadHypothesis ↔ RidoutTwoThreePinchHypothesis`.
-/

namespace CollatzAnalytic.Campaign33Bridge1RepairAndRidoutTriad

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore
open CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.DeterministicCrossingAndCorridorPinchCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.StubbornBlockGapAndShortBlockBinomCore
open CollatzAnalytic.FractionalCheckpointBridge1ClosureCore
open CollatzAnalytic.RidoutProjectiveTriadAndLTEExtinctionCore

/-- **Principal Declaration 318 (`DE-0102` Primitive-Root Lock, `+ 9` Inter-Block Gap, `1 / 126`
Binomial Mode Cap, & Unconditional Short-Block Absorption):**
formalises the `DE-0102` total cushioned lock at `ξ = 1`, proves the exact `a₁ + 9 ≤ a₂` distinct
`q`-line stubborn gap, improves the `90000`-step binomial mode cap from `1 / 36` to `1 / 126`,
tightens the boundary strip cap to `6 / 125`, and unconditionally caps `30000`-slice transitions
onto `IsShortStubborn3` (`≤ 441 / 1375 < 1 / 3`) and `IsShortStubborn12` (`≤ 99 / 125`). -/
theorem campaign33_de0102_resonance_and_unconditional_short_block_binom_cap :
    (∀ n k : ℕ, (3 : ℤ) ^ (n + 1) ∣ (2 : ℤ) ^ (3 ^ n * (2 * k + 1)) + 1) ∧
    (∀ {M₀ L : ℕ}, 3 ≤ M₀ → L = M₀ + 90000 → (3 : ℤ) ^ 90005 ∣ (2 : ℤ) ^ M₀ + 1 →
      ∀ a : ℕ, a ≤ 90000 → IsThreeStepCushioned 30000 a →
        IsStubbornState L (1 : ZMod (2 ^ L)) 30000 a) ∧
    (∀ {L r a₁ a₂ : ℕ}, a₁ ≤ a₂ → ∀ ξ : ZMod (2 ^ L),
      160 * |srem (L - 3 * r) (proj3Residue L ξ r a₁)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      160 * |srem (L - 3 * r) (proj3Residue L ξ r a₂)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      srem (L - 3 * r) (proj3Residue L ξ r a₁) ≠
        (3 : ℤ) ^ (a₂ - a₁) * srem (L - 3 * r) (proj3Residue L ξ r a₂) →
      (81 : ℤ) ∣ srem (L - 3 * r) (proj3Residue L ξ r a₁) → a₁ + 9 ≤ a₂) ∧
    (∀ j : ℕ, cramerBinomW 90000 j ≤ 1 / 126) ∧
    (∀ (L : ℕ) (ξ : ZMod (2 ^ L)) (r₀ a₀ : ℕ),
      ∑ a₁ ∈ (Finset.range (3 * (r₀ + 30000) + 1)).filter
        (fun a₁ => ¬ IsThreeStepCushioned (r₀ + 30000) a₁),
        tiltedNSliceMat L ξ r₀ 30000 a₀ a₁ ≤ 6 / 125) ∧
    (∀ {L r₀ a₀ : ℕ}, 3 * (r₀ + 30000) ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 →
      circDist L ξ < 2 ^ (L - 3 * (r₀ + 30000)) →
      ∑ a₁ ∈ (Finset.range (3 * (r₀ + 30000) + 1)).filter (IsShortStubborn3 L ξ (r₀ + 30000)),
        tiltedNSliceMat L ξ r₀ 30000 a₀ a₁ ≤ (441 / 1375 : ℝ)) ∧
    (∀ {L r₀ a₀ : ℕ}, 3 * (r₀ + 30000) ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 →
      circDist L ξ < 2 ^ (L - 3 * (r₀ + 30000)) →
      ∑ a₁ ∈ (Finset.range (3 * (r₀ + 30000) + 1)).filter (IsShortStubborn12 L ξ (r₀ + 30000)),
        tiltedNSliceMat L ξ r₀ 30000 a₀ a₁ ≤ (99 / 125 : ℝ)) :=
  ⟨three_pow_dvd_two_pow_odd_add_one,
   fun hM0 hL hdvd a ha hcush => primitive_root_checkpoint_total_cushioned_stubborn_lock hM0 hL hdvd a ha hcush,
   fun ha ξ h1 h2 hdiff hdvd81 => same_slice_stubborn_interblock_gap_ge_nine ha ξ h1 h2 hdiff hdvd81,
   binom_90000_le_one_div_126,
   tiltedNSliceMat_30000_strip_le_6_div_125,
   fun hr1 ξ hξ hdist => shortStubborn3_nslice_30000_le_441_div_1375 hr1 ξ hξ hdist,
   fun hr1 ξ hξ hdist => shortStubborn12_nslice_30000_le_99_div_125 hr1 ξ hξ hdist⟩

/-- **Principal Declaration 319 (`DE-0102`-Safe Fractional-Checkpoint Bridge 1 & Threshold A
Closure):**
absorbs the boundary strip and `IsShortStubborn12` unconditionally into the `30003`-slice superstep
and closes `cellTV -> 0`, `w1Dist -> 0`, Post-Meander `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` sparsity,
and **Sub-Main Threshold A** `O(2^((H₂(log₃ 2) - δ₀) K))` unconditionally in `ρ ∈ (0, 1]` under
`FractionalDeepResonanceBudget ρ R_fn`. -/
theorem campaign33_fractional_deep_checkpoint_bridge1_and_threshold_a_closure :
    (∀ {L r₀ : ℕ} (ξ : ZMod (2 ^ L)),
      3 * (r₀ + 30003) ≤ L → ξ ≠ 0 → circDist L ξ < 2 ^ (L - 3 * (r₀ + 30000)) →
      tiltedSliceMass L ξ (r₀ + 30003) ≤
        (1 - 2 / 1265625 : ℝ) * tiltedSliceMass L ξ r₀ +
          (1 / 101250 : ℝ) * tiltedDeepStubborn16Mass L ξ (r₀ + 30000)) ∧
    (∀ {ρ : ℝ}, FractionalDeepResonanceBudget ρ (fun L => L ^ 8) →
      ∃ C_poly : ℝ, 0 < C_poly ∧
        (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
          let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
              (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) ∧
    (∀ {ρ : ℝ}, FractionalDeepResonanceBudget ρ (R_frac ρ) →
      ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
        (∀ L : ℕ, 1 ≤ L → cellTV (a_exp_frac ρ L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
          let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ)))) :=
  ⟨fun ξ hr hξ hdist => tilted_superstep_30003_contraction_add_deepStubborn16 ξ hr hξ hdist,
   fun hbud => fractional_poly_band_closes_cellTV_w1_and_post_meander hbud,
   fun hbud => fractional_exp_band_closes_threshold_a hbud⟩

/-- **Principal Declaration 320 (Unrestricted-`q` `2`-Adic LTE Pure-`3`-Power Extinction, Equal-Cofactor
`κ = 9` Pinch, & Projective `{∞, 2, 3}` Roth-Ridout Equivalence):**
eliminates pure-`3`-power stubborn states unconditionally across all `{2, 3}`-unit frequencies
`|ξ| = 2^u * 3^d` and arbitrary cofactors `q₀ ≠ 0`, proves the unconditional `κ = 9` Ridout
inequality whenever `|m_s| = |m_q|`, and establishes `RidoutProjectiveTriadHypothesis ↔
RidoutTwoThreePinchHypothesis`. -/
theorem campaign33_lte_unrestricted_q_extinction_and_ridout_projective_triad_iff :
    (∀ {L r a v u d : ℕ} {εs q₀ : ℤ},
      3 * r < L → q₀ ≠ 0 → (εs = 1 ∨ εs = -1) →
      srem (L - 3 * r) (proj3Residue L ((2 ^ u * 3 ^ d : ℕ) : ZMod (2 ^ L)) r a) = εs * (3 : ℤ) ^ v →
      (3 : ℤ) ^ (a + 1) *
          srem (L - 3 * r) (proj3Residue L ((2 ^ u * 3 ^ d : ℕ) : ZMod (2 ^ L)) r a) -
        (2 : ℤ) ^ (L - 3 * r) * q₀ = ((2 ^ u * 3 ^ d : ℕ) : ℤ) →
      u = 0 ∧ 2 ^ (L - 3 * r) ≤ max (3 ^ d + 1) (4 * (a + 1 + v + 1))) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ (m_s m_q : ℤ), m_s ≠ 0 → m_s.natAbs = m_q.natAbs → ∀ (A B : ℕ), 1 ≤ A ∨ 1 ≤ B →
        (((|(3 : ℤ) ^ A * m_s - (2 : ℤ) ^ B * m_q| : ℤ) : ℝ) * (|m_s| * |m_q| : ℝ)) ≥
          (max ((3 : ℝ) ^ A * |(m_s : ℝ)|) ((2 : ℝ) ^ B * |(m_q : ℝ)|)) /
            (C₉ * ((max A B : ℕ) : ℝ) ^ 9)) ∧
    (RidoutProjectiveTriadHypothesis ↔ RidoutTwoThreePinchHypothesis) :=
  ⟨fun hrL hq0 hεs hs_eq hcong => two_adic_lte_unrestricted_q_pure_three_pow_extinction hrL hq0 hεs hs_eq hcong,
   equal_cofactor_ridout_pinch_kappa9_unconditional,
   ridout_projective_triad_iff_two_three_pinch⟩

end CollatzAnalytic.Campaign33Bridge1RepairAndRidoutTriad

-- APAF Bioinformatics | Campaign33Bridge1RepairAndRidoutTriad.lean | Approved | 2026-12-11
