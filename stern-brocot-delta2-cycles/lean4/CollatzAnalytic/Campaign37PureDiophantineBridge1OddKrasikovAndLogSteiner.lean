/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore
import CollatzAnalytic.OddSliceDyadicInversionAndMultigenKrasikovCore
import CollatzAnalytic.ModSixHarmonicLogSteinerAndRisingExcursionCore

/-!
# Campaign 37 Facade: Corridor Envelope Decay, Pure `{2, 3}` Bridge 1 Reduction, Odd-Slice Krasikov Amplification, & Mod-`6` Log Steiner

Exports the three kernel-audited Campaign 37 principal declarations (`327..329`):

1. **`campaign37_corridor_envelope_decay_and_pure_two_three_bridge1_reduction` (`Track 37A`):**
   Unifies the `160 * m_s^2 * corridorQ ≤ 2^(2 * M)` box-squared & cofactor cap, Legendre
   convergent lock (`corridorQ > (4 / 5) * circDist^2`), exact `64^(r₂ - r₁)` line-envelope
   decay, short-window two-line exponent gap, and the zero-Fourier pure `{2, 3}` reductions
   (`TwoThreeSubLogConvergentBound -> PostBurnInSubLogCorridorPinch` and
   `TwoThreeWindowedConvergentDensity -> FractionalBoundedCorridorBudget`).
2. **`campaign37_odd_slice_dyadic_inversion_and_multigen_krasikov_amplification` (`Track 37B`):**
   Unifies the exact odd-slice dyadic inversion identity `∑ k ≤ log₂ X, oddReachCount u (X / 2^k)`,
   generation growth ceilings `< 22^G * u` and `< 6^G * u`, `2^G` joint `k = 9` subtree
   bounds, and the explicit `183 / 100` (`> 9 / 5`) amplification for `u % 9 = 2`.
3. **`campaign37_mod6_harmonic_log_steiner_and_rising_run_excursion` (`Track 37C`):**
   Unifies sorted mod-`6` coprime-to-`3` spacing `y k ≥ y 0 + 3 * k - 1`, the logarithmic-in-`m`
   harmonic Steiner ceiling coupled with `κ = 9`, and the rising-step count & run excursion
   inequality `3^k * x_min + c * (3^k - 2^k) ≤ 2^k * x_max`.
-/

namespace CollatzAnalytic.Campaign37PureDiophantineBridge1OddKrasikovAndLogSteiner

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.ThreeStepBinomialCorridorCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore
open CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore
open CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.TriadicSyracuseSpineAndMultigenTreeCore
open CollatzAnalytic.OddSliceDyadicInversionAndMultigenKrasikovCore
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ModSixHarmonicLogSteinerAndRisingExcursionCore

/-- **Campaign 37 Principal Declaration 1 (`Track 37A` / `DE-0105` Bridge 1 Reduction):**
Box-squared cofactor cap & Legendre lock, `64^(-Δr)` line-envelope decay, short-window two-line
exponent gap, and zero-Fourier pure `{2, 3}` reductions for Bridge 1. -/
theorem campaign37_corridor_envelope_decay_and_pure_two_three_bridge1_reduction :
    (∀ {L r : ℕ} {s : ℤ}, s ≠ 0 → 160 * |s| ≤ (2 : ℤ) ^ (L - 3 * r) →
      let v := padicValNat 3 s.natAbs
      let m_s := cofactor3 s.natAbs
      1 ≤ m_s ∧ m_s % 3 ≠ 0 ∧ 3 ^ v * m_s = s.natAbs ∧
      corridorQ L r s = (2 : ℝ) ^ (L - 3 * r) * (s.natAbs : ℝ) / ((m_s : ℝ) ^ 2) ∧
      160 * (m_s : ℝ) ^ 2 * corridorQ L r s ≤ (2 : ℝ) ^ (2 * (L - 3 * r)) ∧
      (∀ K : ℕ, 20 * (8 : ℝ) ^ K < corridorQ L r s → 56 * 2 ^ ((3 * K) / 2) * m_s < 2 ^ (L - 3 * r)) ∧
      (∀ {a : ℕ} (_hrL : 3 * r ≤ L) (ξ : ZMod (2 ^ L)),
        ξ ≠ 0 → circDist L ξ ≤ 2 ^ (3 * r + 8) → 2 * circDist L ξ < 2 ^ (L - 3 * r) →
        IsThreeStepCushioned r a → s = srem (L - 3 * r) (proj3Residue L ξ r a) →
        ((4 : ℝ) / 5) * (circDist L ξ : ℝ) ^ 2 < corridorQ L r s →
        ∀ q₀ : ℤ, (3 : ℤ) ^ (a + 1) * s - (2 : ℤ) ^ (L - 3 * r) * q₀ = srem L ξ →
          1 ≤ q₀.natAbs ∧
          |(3 : ℤ) ^ (a + 1 + v) * (m_s : ℤ) - (2 : ℤ) ^ (L - 3 * r) * (q₀.natAbs : ℤ)| =
            (circDist L ξ : ℤ) ∧
          |((3 : ℝ) ^ (a + 1 + v)) / ((2 : ℝ) ^ (L - 3 * r)) - (q₀.natAbs : ℝ) / (m_s : ℝ)| <
            1 / (2 * (m_s : ℝ) ^ 2))) ∧
    ((∀ {L r a : ℕ} {s : ℤ}, s ≠ 0 → IsThreeStepCushioned r a →
        160 * |s| ≤ (2 : ℤ) ^ (L - 3 * r) →
        corridorQ L r s ≤ lineCorridorEnvelope L r (a + 1 + padicValNat 3 s.natAbs) (cofactor3 s.natAbs)) ∧
      (∀ {L r₁ r₂ A m_Z : ℕ}, r₁ ≤ r₂ → 3 * r₂ ≤ L →
        (64 : ℝ) ^ (r₂ - r₁) * lineCorridorEnvelope L r₂ A m_Z = lineCorridorEnvelope L r₁ A m_Z)) ∧
    (∀ {L r₁ r₂ a₁ a₂ K : ℕ}, r₁ ≤ r₂ → 3 * r₂ ≤ L → ∀ ξ : ZMod (2 ^ L),
      srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁) ≠ 0 →
      srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂) ≠ 0 →
      160 * |srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁)| ≤ (2 : ℤ) ^ (L - 3 * r₁) →
      160 * |srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂)| ≤ (2 : ℤ) ^ (L - 3 * r₂) →
      (3 : ℤ) ^ (a₁ + 1) * srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁) ≠
        (3 : ℤ) ^ (a₂ + 1) * srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂) →
      20 * (8 : ℝ) ^ K < corridorQ L r₁ (srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁)) →
      20 * (8 : ℝ) ^ K < corridorQ L r₂ (srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂)) →
      let s₁ := srem (L - 3 * r₁) (proj3Residue L ξ r₁ a₁)
      let s₂ := srem (L - 3 * r₂) (proj3Residue L ξ r₂ a₂)
      let A₁ := a₁ + 1 + padicValNat 3 s₁.natAbs
      let A₂ := a₂ + 1 + padicValNat 3 s₂.natAbs
      (A₁ ≤ A₂ → 56 * 2 ^ ((3 * K) / 2) < 8 ^ (r₂ - r₁) + 3 ^ (A₂ - A₁) ∧
        (8 ^ (r₂ - r₁) ≤ 28 * 2 ^ ((3 * K) / 2) → 28 * 2 ^ ((3 * K) / 2) < 3 ^ (A₂ - A₁))) ∧
      (A₂ < A₁ → 55 * 2 ^ ((3 * K) / 2) < 3 ^ (A₁ - A₂) * 8 ^ (r₂ - r₁))) ∧
    ((TwoThreeSubLogConvergentBound →
      PostBurnInSubLogCorridorPinch ∧
      ∃ C_poly : ℝ, 0 < C_poly ∧
        (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
          let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
              (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) ∧
    (∀ {ρ : ℝ} {K₀ : ℕ}, TwoThreeWindowedConvergentDensity ρ K₀ →
      FractionalBoundedCorridorBudget ρ K₀ (R_corridor ρ K₀) ∧
      ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
        (∀ L : ℕ, 1 ≤ L → cellTV (a_corridor ρ K₀ L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
          let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ))))) :=
  ⟨fun hs hbox => corridorQ_le_box_squared_and_cofactor_cap hs hbox,
   same_line_envelope_decay_sixty_four,
   fun hr12 hr2L ξ hs1 hs2 hb1 hb2 hdiff hq1 hq2 =>
     short_window_two_high_corridor_exponent_gap hr12 hr2L ξ hs1 hs2 hb1 hb2 hdiff hq1 hq2,
   pure_two_three_convergent_bounds_close_bridge1⟩

/-- **Campaign 37 Principal Declaration 2 (`Track 37B` / Odd-Slice Dyadic & Multi-Gen Krasikov Boost):**
Exact dyadic odd-slice decomposition `∑ k ≤ log₂ X, oddReachCount u (X / 2^k)`, growth ceilings
`< 22^G * u` and `< 6^G * u`, `2^G` disjoint `k = 9` bounds, and `> 9 / 5` boost for `u % 9 = 2`. -/
theorem campaign37_odd_slice_dyadic_inversion_and_multigen_krasikov_amplification :
    (∀ {u : ℕ}, u % 2 = 1 →
      (∀ X : ℕ, seedReachCount (ReachesSeed u) X =
        oddReachCount u X + seedReachCount (ReachesSeed u) (X / 2)) ∧
      (∀ X : ℕ, 1 ≤ X → seedReachCount (ReachesSeed u) X =
        ∑ k ∈ Finset.range (Nat.log 2 X + 1), oddReachCount u (X / 2 ^ k)) ∧
      (∀ X : ℕ, 1 ≤ u → u % 3 ≠ 0 → u ≤ X →
        ∃ k ≤ Nat.log 2 X,
          ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (u : ℝ) ^ ((81 : ℝ) / 100))) *
              (X : ℝ) ^ ((81 : ℝ) / 100) / ((Nat.log 2 X + 1 : ℕ) : ℝ) ≤
            (oddReachCount u (X / 2 ^ k) : ℝ))) ∧
    (∀ {u : ℕ}, 1 ≤ u → u % 2 = 1 → u % 3 ≠ 0 → (∀ t : ℕ, 1 ≤ t → iterShortcut t u ≠ u) →
      (∀ b : Bool, 3 * triadicLiveChild b u < 64 * u ∧ triadicLiveChild b u < 22 * u) ∧
      (∃ b_small : Bool, 3 * triadicLiveChild b_small u < 16 * u ∧ triadicLiveChild b_small u < 6 * u) ∧
      (∀ G : ℕ, 1 ≤ G →
        (∀ f : Fin G → Bool, multigenSyracuseNode u (List.ofFn f) < 22 ^ G * u) ∧
        (∃ f_min : Fin G → Bool, multigenSyracuseNode u (List.ofFn f_min) < 6 ^ G * u)) ∧
      (∀ G X : ℕ, 22 ^ G * u ≤ X → ∀ f : Fin G → Bool,
        ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 ^ G * u : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) *
            (X : ℝ) ^ ((81 : ℝ) / 100) ≤
          (seedReachCount (ReachesSeed (multigenSyracuseNode u (List.ofFn f))) X : ℝ)) ∧
      (u % 9 = 2 → ∀ X : ℕ, 3 * u ≤ X →
        ((183 : ℝ) / 100) *
          (((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * (u : ℝ) ^ ((81 : ℝ) / 100))) *
            (X : ℝ) ^ ((81 : ℝ) / 100)) ≤
          (seedReachCount (ReachesSeed u) X : ℝ))) :=
  ⟨fun hodd => seedReachCount_eq_oddReachCount_add_half_and_dyadic_sum hodd,
   fun hu hodd hu3 hnp => multigenSyracuseNode_growth_and_disjoint_k9_lower_bounds hu hodd hu3 hnp⟩

/-- **Campaign 37 Principal Declaration 3 (`Track 37C` / Mod-`6` Log Steiner & Rising Excursion):**
Sorted mod-`6` spacing `y k ≥ y 0 + 3 * k - 1`, logarithmic-in-`m` harmonic Steiner & `κ = 9`
bounds on primitive scale-matched cycles, and rising-run excursion `3^k x_min + c(3^k - 2^k) ≤ 2^k x_max`. -/
theorem campaign37_mod6_harmonic_log_steiner_and_rising_run_excursion :
    (∀ {m : ℕ} (y : Fin m → ℕ), StrictMono y → (∀ k : Fin m, y k % 2 = 1 ∧ y k % 3 ≠ 0) →
      (∀ k : Fin m, y ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.2⟩ + 2 * k.1 ≤ y k) ∧
      (∀ k : Fin m, 1 ≤ k.1 → y ⟨0, lt_of_le_of_lt (Nat.zero_le _) k.2⟩ + 3 * k.1 - 1 ≤ y k)) ∧
    ((∀ {c m : ℕ} (x a : Fin m → ℕ) (x_min : ℕ),
        IsPrimitiveAffineSyracuseCycle c m x a → (∀ t : Fin m, c < x t) →
        (∃ t₀ : Fin m, x t₀ = x_min) → (∀ t : Fin m, x_min ≤ x t) →
        5 ≤ x_min ∧
        let P := ∑ t : Fin m, a t
        let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
        δ ≤ (c : ℝ) / (3 * (x_min : ℝ)) +
          ((c : ℝ) / 9) * Real.log (((x_min : ℝ) + 3 * (m : ℝ) - 4) / ((x_min : ℝ) - 1))) ∧
      (∃ C₉ : ℝ, 0 < C₉ ∧
        ∀ {c m : ℕ} (x a : Fin m → ℕ) (x_min : ℕ),
          IsPrimitiveAffineSyracuseCycle c m x a → (∀ t : Fin m, c < x t) →
          (∃ t₀ : Fin m, x t₀ = x_min) → (∀ t : Fin m, x_min ≤ x t) →
          1 ≤ C₉ * (((∑ t : Fin m, a t : ℕ) : ℝ) ^ 9) *
            ((c : ℝ) / (3 * (x_min : ℝ)) +
              ((c : ℝ) / 9) * Real.log (((x_min : ℝ) + 3 * (m : ℝ) - 4) / ((x_min : ℝ) - 1))))) ∧
    (∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ) (x_min x_max : ℕ),
      1 ≤ c → (∀ t : Fin m, c < x t ∧ 1 ≤ a t) →
      (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) →
      (∀ t : Fin m, x_min ≤ x t ∧ x t ≤ x_max) →
      let P := ∑ t : Fin m, a t
      let R_ones := (Finset.univ.filter (fun t : Fin m => a t = 1)).card
      P < 2 * m ∧ 2 * m - P ≤ R_ones ∧ 1 ≤ R_ones ∧
      (∀ (t₀ : Fin m) (k : ℕ),
        (∀ j < k, a ⟨(t₀.1 + j) % m, Nat.mod_lt _ (by omega)⟩ = 1) →
        2 ^ k * x ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩ = 3 ^ k * x t₀ + c * (3 ^ k - 2 ^ k) ∧
        3 ^ k * x_min + c * (3 ^ k - 2 ^ k) ≤ 2 ^ k * x_max)) :=
  ⟨fun y hs ho => strictMono_odd_coprime3_mod6_spacing y hs ho,
   primitive_scale_matched_harmonic_log_steiner_and_kappa9,
   fun hm x a x_min x_max hc hxa hstep hbnds =>
     scale_matched_rising_step_count_and_run_excursion_bound hm x a x_min x_max hc hxa hstep hbnds⟩

end CollatzAnalytic.Campaign37PureDiophantineBridge1OddKrasikovAndLogSteiner

-- APAF Bioinformatics | Campaign37PureDiophantineBridge1OddKrasikovAndLogSteiner.lean | Approved | 2026-12-12
