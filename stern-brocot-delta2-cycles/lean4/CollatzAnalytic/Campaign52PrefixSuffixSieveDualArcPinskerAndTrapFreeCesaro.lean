/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.DisjointSubFiberFactorisationAndMomentBridgeBase
import CollatzAnalytic.PreResonanceStubbornFrequencySieveCore
import CollatzAnalytic.ArbitrarySpreadWeightLockAndBandSplitHarmonicBase
import CollatzAnalytic.DualArcTallExcursionPinskerCollapseCore
import CollatzAnalytic.AbelianSummationByPartsAndSubcriticalSaturationBase
import CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore

/-!
# Campaign 52 Facade: Prefix-Suffix Sieve (`Track 52A`), Arbitrary-Spread & Dual-Arc Pinsker (`Track 52B`), & Abelian SBP + Trap-Free Cesàro (`Track 52C`)

Exports the three machine-checked principal Campaign 52 declarations `#372..#374`
for end-to-end Lean 4 kernel auditing in `KernelVerification/Part2.lean`.
-/

namespace CollatzAnalytic.Campaign52PrefixSuffixSieveDualArcPinskerAndTrapFreeCesaro

open scoped BigOperators Classical
open Real Filter
open CollatzLean
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.LacunaryDichotomyAndPinskerDeficit
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.DualExcessTwoThreeSeriesAndValleyTailFloorCore
open CollatzAnalytic.TaoFloorEquivalenceAndArchimedeanRemainderCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.ThreeBlockSwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.SharpEntropyValleyAndCarryModes
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.LogDensityTreePackingAndCarryLockCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.SyracuseAntichainPowerDecayRefutationCore
open CollatzAnalytic.ForwardInvariantBoundaryAntichainCore
open CollatzAnalytic.LiveTreeUniformDensityRefutationAndRemainderBootstrapCore
open CollatzAnalytic.TailRecordWuSupercriticalHorizonAndFirstPeakLockCore
open CollatzAnalytic.TailRecordSideRootAntiStarvationCore
open CollatzAnalytic.ValleyOnlyHarmonicEquivalenceAndInfiniteProductCore
open CollatzAnalytic.DualRemainderInfiniteProductAndCesaroValleyCore
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ValleyCarryProductDualArcAndF2SteinerSeparationCore
open CollatzAnalytic.FejerSpectralMeasureAndAvgLowPassBase
open CollatzAnalytic.SuffixTwoAdicPeelingAndSubKorecExemptionCore
open CollatzAnalytic.DisjointSubFiberFactorisationAndMomentBridgeBase
open CollatzAnalytic.PreResonanceStubbornFrequencySieveCore
open CollatzAnalytic.ArbitrarySpreadWeightLockAndBandSplitHarmonicBase
open CollatzAnalytic.DualArcTallExcursionPinskerCollapseCore
open CollatzAnalytic.AbelianSummationByPartsAndSubcriticalSaturationBase
open CollatzAnalytic.UnconditionalTailRecordAndTrapFreeCesaroCascadeCore

/-- **Principal Declaration `#372` (`Track 52A`: Disjoint Sub-Fiber Factorisation, Fejér Fourth-Moment Sub-Korec Bridge, Pre-Resonance `5 R / 81` Frequency Sieve, & `HighBandExceptionalCellTVBudget`):**
Packages:
1. Multiplicative `‖dftZMod‖` factorisation across disjoint `3`-block subsets `T₁, T₂ ⊆ activeTripleSet`,
2. Exact prefix-damped suffix peeling Fejér `L²` bound `B_pref² * (1/3)^|suffix|`,
3. Fourth-moment `FejerL2Swap3MomentBudget (2 δ) (2 η) C_L2 → FejerMeanSwap3Budget δ η √C_L2 → sub-Korec O(K^(-3/2) 2^((H₂(log₃ 2) - δ') K))` sparsity,
4. Unconditional pre-resonance stubborn-state frequency density ceiling `≤ 5 R / 81` (`3^(a+5) ≤ 2 R`),
5. `DE-0121` terminal-suffix `(2^M_r < R)` zero-sum clustering lower bound (`≥ 98` at `R = 100`), and
6. Exponential `cellTV` / `w1Dist` closure from `HighBandExceptionalCellTVBudget`, paired with the `smoothBox` macroscopic `circDist = 1` boundary blowup falsifier. -/
theorem campaign52_disjoint_fiber_factorisation_pre_resonance_sieve_and_moment_bridge :
    (∀ {L : ℕ} {w₀ : Fin L → Bool}, w₀ ∈ canonBallotWords3 L →
      ∀ {T₁ T₂ : Finset (Fin (L / 3))},
        T₁ ⊆ activeTripleSet L w₀ → T₂ ⊆ activeTripleSet L w₀ → Disjoint T₁ T₂ →
        ∀ ξ : ZMod (2 ^ L),
          ‖dftZMod L (subFiberProb3 L w₀ (T₁ ∪ T₂)) ξ‖ =
            ‖dftZMod L (subFiberProb3 L w₀ T₁) ξ‖ * ‖dftZMod L (subFiberProb3 L w₀ T₂) ξ‖) ∧
    (∀ {K M : ℕ}, 1 ≤ K → 1 ≤ M → ∀ {w₀ : Fin (K + M) → Bool},
      w₀ ∈ canonBallotWords3 (K + M) → ∀ S : Finset (ZMod (2 ^ (K + M))),
      ∀ {B_pref : ℝ}, 0 ≤ B_pref →
        (∀ ξ ∈ S, ‖dftZMod (K + M) (subFiberProb3 (K + M) w₀ (prefixActiveTriples K M w₀)) ξ‖ ≤ B_pref) →
        ∑ ξ ∈ S, muFejer (K + M) (2 ^ K) ξ * ‖dftZMod (K + M) (fiberProb3 (K + M) w₀) ξ‖ ^ 2 ≤
          B_pref ^ 2 * (1 / 3 : ℝ) ^ (suffixActiveTriples K M w₀).card) ∧
    (∀ {δ η C_L2 : ℝ}, FejerL2Swap3MomentBudget (2 * δ) (2 * η) C_L2 →
      ∃ δ' : ℝ, 0 < δ' ∧ ∃ K₁ : ℕ, 16 ≤ K₁ ∧ ∃ C_sub : ℝ, 0 < C_sub ∧
        ∀ K : ℕ, K₁ ≤ K →
          ((((Finset.Ico (2 ^ K) (2 ^ (K + 1))).filter
            (fun y => IsStrictForeverValley y)).card : ℕ) : ℝ) ≤
            (C_sub / ((K : ℝ) * Real.sqrt (K : ℝ))) *
              (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ') * (K : ℝ))) ∧
    (∀ {L r a R : ℕ}, 3 * r ≤ L → 1 ≤ R → 2 * R ≤ 2 ^ L → R ≤ 2 ^ (L - 3 * r) →
      3 ^ (a + 5) ≤ 2 * R →
      (((Finset.univ.erase (0 : ZMod (2 ^ L))).filter
        (fun ξ => circDist L ξ < R ∧ IsStubbornState L ξ r a)).card : ℝ) ≤ 5 * (R : ℝ) / (3 : ℝ) ^ 4) ∧
    (98 ≤ (((Finset.Ioo (-(100 : ℤ)) (100 : ℤ)).erase 0).filter (fun ξ_z =>
      ∃ q ∈ Finset.Icc (-((3 ^ 9 / 160 + 1 : ℕ) : ℤ)) ((3 ^ 9 / 160 + 1 : ℕ) : ℤ),
        ((3 ^ 11 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 1 * q + ξ_z)).card) ∧
    (∀ {η C_E C_nr : ℝ} {K_band : ℕ}, HighBandExceptionalCellTVBudget η C_E C_nr K_band →
      ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
        ∃ a_hb : ℕ → ℕ,
          (∀ L : ℕ, 1 ≤ L → cellTV (a_hb L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
          (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ)))) ∧
    (∀ {a L H : ℕ}, 1 ≤ a → 1 ≤ H → H * 3 ^ (2 * a) ≤ 2 ^ L →
      (1 : ℝ) < (3 : ℝ) ^ (3 * a) / 4 ∧
        (3 : ℝ) ^ (3 * a) / 4 ≤ (3 ^ a : ℝ) * ((2 ^ L : ℝ) / (4 * (H : ℝ) * (1 : ℝ) ^ 2))) :=
  ⟨fun {_ _} hw₀ {_ _} hT₁ hT₂ hdisj ξ => disjoint_subFiberProb3_dft_norm_mul hw₀ hT₁ hT₂ hdisj ξ,
   fun {_ _} hK hM {_} hw₀ S {_} _hB hpref => prefix_damped_suffix_peeling_fejer_l2_le hK hM hw₀ S _hB hpref,
   fun {_ _ _} hL2 => sub_korec_strict_valley_sparsity_of_fejer_mean_budget (fejer_l2_moment_implies_fejer_mean_budget hL2),
   fun {_ _ _ _} hrL hR hRL hRsub hpre => pre_resonance_isStubbornState_freq_le hrL hR hRL hRsub hpre,
   (de0121_terminal_suffix_zero_sum_clustering (N := 3 ^ 11) (R := 100) (Q_max := 3 ^ 9 / 160 + 1)
     (by decide) (by omega)).2,
   fun {_ _ _ _} hbud => high_band_exceptional_budget_closes_exp_cellTV_and_w1 hbud,
   fun {_ _ _} ha hH hHub => smoothBox_macroscopic_d1_boundary_blowup ha hH hHub⟩

/-- **Principal Declaration `#373` (`Track 52B`: Arbitrary-Spread Weight Lock `c₁(M_sp) S^{1/H₂}`, Band-Split Valley Harmonic, & Dual-Arc Tall-Excursion Pinsker Collapse):**
Packages:
1. Unconditional all-slice superlinear weight lock `c₁(M_sp) S^{1/H₂(log₃ 2)} ≤ x_low` (and `S^{1.0526} ≤ x_low / c₁`) for **every** bounded spread `M_sp ≥ 2` (bypassing `DE-0120`),
2. Band-split valley-harmonic compression `x_min ≤ c · C_κ · (|V_low| + P / B) · P ^ κ`,
3. Under `HasTwoLogMeasure (1 + ε) C_κ`, power-many valleys `|V| ≥ c₂ P^{1/H₂ - 1 - ε}` on bounded-spread cycles,
4. Dual-arc balanced quadratic Pinsker deficit `(2 / log 2) Δ² / S` (via `H₂'(p₀) < 0`),
5. Exact scale-matched cycle dual-arc tall-excursion Pinsker deficit `(2 / log 2) (log_3((x_max + c)/(x_min + c)))^2 / P`, and
6. Unified arbitrary-spread vs tall-excursion Pinsker dichotomy covering all primitive `c = 1` multi-valley cycles. -/
theorem campaign52_arbitrary_spread_weight_lock_band_harmonic_and_dual_arc_pinsker :
    (∀ {M_sp : ℕ}, 2 ≤ M_sp → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (S x₀ x_low x_max : ℕ),
      1 ≤ S → 3 ≤ x_low → iterShortcut S x₀ = x₀ →
      (∀ p, 1 ≤ p → p < S → iterShortcut p x₀ ≠ x₀) →
      (∀ t < S, x_low ≤ iterShortcut t x₀ ∧ iterShortcut t x₀ ≤ x_max) →
      x_max ≤ M_sp * x_low →
      c₁ * (S : ℝ) ^ (1 / binEntropy (Real.log 2 / Real.log 3)) ≤ (x_low : ℝ) ∧
      c₁ * (S : ℝ) ^ (10526 / 10000 : ℝ) ≤ (x_low : ℝ)) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a)
      (_hgt : ∀ t : Fin m, c < x t) {κ C_κ : ℝ}, HasTwoLogMeasure κ C_κ →
      ∀ B : ℕ, 1 ≤ B →
        let hm := hp.2.2.2.1; let V := cycleValleys hm a; let P := ∑ t : Fin m, a t
        ∀ v_min ∈ V, (∀ v ∈ V, x v_min ≤ x v) →
          let V_low := V.filter (fun v => x v ≤ B * x v_min)
          (x v_min : ℝ) ≤ (c : ℝ) * C_κ * ((V_low.card : ℝ) + (P : ℝ) / (B : ℝ)) * (P : ℝ) ^ κ) ∧
    (∀ {M_sp : ℕ}, 2 ≤ M_sp → ∀ (ε C_κ : ℝ), 0 < ε →
      ε < 1 / binEntropy (Real.log 2 / Real.log 3) - 1 → HasTwoLogMeasure (1 + ε) C_κ →
      ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ P₀ : ℕ, 1 ≤ P₀ ∧
        ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a) (_hgt : ∀ t : Fin m, 1 < x t),
          let hm := hp.2.2.2.1; let V := cycleValleys hm a; let P := ∑ t : Fin m, a t
          ∀ v_min : Fin m, (∀ t : Fin m, x v_min ≤ x t) → (∀ t : Fin m, x t ≤ M_sp * x v_min) → P₀ ≤ P →
            c₂ * (P : ℝ) ^ (1 / binEntropy (Real.log 2 / Real.log 3) - 1 - ε) ≤ (V.card : ℝ)) ∧
    (∀ {S S₁ S₂ H H₁ H₂ : ℕ}, S = S₁ + S₂ → H = H₁ + H₂ → 1 ≤ S₁ → 1 ≤ S₂ → H₁ ≤ S₁ → H₂ ≤ S₂ →
      ∀ {δ Δ : ℝ}, 0 ≤ δ → δ ≤ (H : ℝ) - (Real.log 2 / Real.log 3) * (S : ℝ) →
        0 ≤ Δ → (Real.log 2 / Real.log 3) * (S₁ : ℝ) + Δ ≤ (H₁ : ℝ) →
        let p₀ := Real.log 2 / Real.log 3
        (S₁ : ℝ) * binEntropy ((H₁ : ℝ) / (S₁ : ℝ)) + (S₂ : ℝ) * binEntropy ((H₂ : ℝ) / (S₂ : ℝ)) ≤
          (S : ℝ) * binEntropy p₀ - (2 / Real.log 2) * (Δ ^ 2 / (S : ℝ))) ∧
    (∀ {M_sp : ℕ}, 2 ≤ M_sp → ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ {m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
        (∀ t : Fin m, 1 < x t) →
        let hm := hp.2.2.2.1; let V := cycleValleys hm a; let P := ∑ t : Fin m, a t
        let p₀ := Real.log 2 / Real.log 3
        let Δ_M := min (Real.log (M_sp : ℝ) / Real.log 3) ((1 - p₀) * (Real.log (M_sp : ℝ) / Real.log 2))
        ∀ v_min ∈ V, (∀ v ∈ V, x v_min ≤ x v) → 2 ≤ V.card →
        (c₁ * (P : ℝ) ^ (1 / binEntropy p₀) ≤ (x v_min : ℝ)) ∨
        (∃ S₁ S₂ H₁ H₂ : ℕ, S₁ + S₂ = P ∧ H₁ + H₂ = m ∧ 1 ≤ S₁ ∧ 1 ≤ S₂ ∧ H₁ ≤ S₁ ∧ H₂ ≤ S₂ ∧
          (S₁ : ℝ) * binEntropy ((H₁ : ℝ) / (S₁ : ℝ)) + (S₂ : ℝ) * binEntropy ((H₂ : ℝ) / (S₂ : ℝ)) ≤
            (P : ℝ) * binEntropy p₀ + ((m : ℝ) - p₀ * (P : ℝ)) * binEntropyDeriv p₀ -
              (2 / Real.log 2) * (Δ_M ^ 2 / (P : ℝ)))) :=
  ⟨fun {_} hM => all_slice_arbitrary_spread_superlinear_weight_lock hM,
   fun {_ _} x a hp hgt {_ _} hmeas B hB => band_split_valley_harmonic_xmin_bound x a hp hgt hmeas B hB,
   fun {_} hM ε C_κ hε hε_lt hmeas => kappa_one_plus_eps_arbitrary_spread_forces_power_valleys hM ε C_κ hε hε_lt hmeas,
   fun {_ _ _ _ _ _} hSe hHe hS1 hS2 hH1 hH2 {_ _} hδ0 hδle hΔ0 hΔsk =>
     dual_arc_balanced_quadratic_pinsker_deficit hSe hHe hS1 hS2 hH1 hH2 hδ0 hδle hΔ0 hΔsk,
   fun {_} hM => scale_matched_spread_pinsker_dichotomy hM⟩

/-- **Principal Declaration `#374` (`Track 52C`: Abelian Summation by Parts, `DE-0122` Subcritical Saturation, Unconditional Pre-Harmonic Tail-Record Escape, & Trap-Free Cesàro Cascade):**
Packages:
1. Exact Abelian summation by parts identity for `logHarmonicSum`,
2. Cesàro linear counting lower-bound transfer `c * log ((X + 1) / (X₀ + 1)) ≤ logHarmonicSum S X`,
3. `DE-0122` subcritical saturation `seedReachCount S n ≤ C n ^ α → logHarmonicSum S X ≤ C (2 + 1 / (1 - α))`,
4. Unconditional arbitrarily high strict tail records `u N_rec > B` and `∀ m > N_rec, u N_rec + 2 ≤ u m` purely from non-periodicity,
5. Pre-harmonic side-root anti-starvation (escaping `fourPowLiveRoot` and bounded forward-invariant traps),
6. Weakening `CesaroValleySideRootLinearLogDensity → PostRecordTrapFreeCesaroValleyLogDensity`, and
7. Coupled dual-remainder product + `Wu κ = 9` Baker horizon + post-record anti-starvation cascade under `TaoAlmostAllArbitrarilySmall + PostRecordTrapFreeCesaroValleyLogDensity`. -/
theorem campaign52_unconditional_tail_record_abelian_sbp_and_trap_free_cesaro_cascade :
    (∀ (S : ℕ → Prop) (X : ℕ), 1 ≤ X →
      logHarmonicSum S X = (seedReachCount S X : ℝ) / (X : ℝ) +
        ∑ n ∈ Finset.Icc 1 (X - 1), (seedReachCount S n : ℝ) * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))) ∧
    (∀ (S : ℕ → Prop) {c : ℝ}, 0 < c → ∀ {X₀ X : ℕ}, 1 ≤ X₀ → X₀ ≤ X →
      (∀ n ∈ Finset.Icc X₀ X, c * (n : ℝ) ≤ (seedReachCount S n : ℝ)) →
      c * Real.log (((X : ℝ) + 1) / ((X₀ : ℝ) + 1)) ≤ logHarmonicSum S X) ∧
    (∀ (S : ℕ → Prop) {α C : ℝ}, 0 < α → α < 1 → 0 < C →
      (∀ n : ℕ, 1 ≤ n → (seedReachCount S n : ℝ) ≤ C * (n : ℝ) ^ α) →
      ∀ X : ℕ, 1 ≤ X → logHarmonicSum S X ≤ C * (2 + 1 / (1 - α))) ∧
    (∀ {u : ℕ → ℕ} (_hu : IsNonperiodicSyracuseOrbit u) (N₀ B : ℕ),
      ∃ N_rec : ℕ, N₀ ≤ N_rec ∧ B < u N_rec ∧
        (∀ m : ℕ, N_rec < m → u N_rec + 2 ≤ u m) ∧
        (∀ t : ℕ, N_rec ≤ t →
          let w_t := orbitLiveSideRoot u (t + 1)
          syrStepNat w_t = u (t + 1) ∧ u N_rec + 2 ≤ syrStepNat w_t ∧
          (∀ k : ℕ, 1 ≤ k → w_t ≠ fourPowLiveRoot k) ∧
          (∀ F : Set ℕ, (∀ x ∈ F, syrStepNat x ∈ F) → (∀ x ∈ F, x ≤ u N_rec + 1) → w_t ∉ F)) ∧
        (∀ t₁ t₂ : ℕ, N_rec ≤ t₁ → N_rec ≤ t₂ → t₁ ≠ t₂ → ∀ n : ℕ,
          ¬ (ReachesSeed (orbitLiveSideRoot u (t₁ + 1)) n ∧
             ReachesSeed (orbitLiveSideRoot u (t₂ + 1)) n))) ∧
    (CesaroValleySideRootLinearLogDensity → PostRecordTrapFreeCesaroValleyLogDensity) ∧
    (TaoAlmostAllArbitrarilySmall → PostRecordTrapFreeCesaroValleyLogDensity →
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ (u : ℕ → ℕ) (hu : IsNonperiodicSyracuseOrbit u) (C C₉ : ℝ), 0 < C ∧ 0 < C₉ ∧
        HasTwoLogMeasure 9 C₉ ∧
        (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ C) ∧
        (∀ N : ℕ, (2 : ℝ) ^ (∑ i ∈ Finset.range N, syrExp u hu i) *
            ((u N : ℝ) + syrArchimedeanRemainder u hu N) =
          (3 : ℝ) ^ N * syrArchimedeanLimit u hu) ∧
        Tendsto (fun N : ℕ => syrArchimedeanRemainder u hu N / (u N : ℝ)) atTop (nhds 0) ∧
        (∀ N m : ℕ, (3 / 5 : ℝ) ^ m * syrHarmonicTail u N ≤ syrHarmonicTail u (N + m)) ∧
        Tendsto u atTop atTop ∧ Tendsto (syrValleyHarmonicTail u hu) atTop (nhds 0) ∧
        ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ (∀ M : ℕ, N < M → u N + 2 ≤ u M) ∧
          0 < syrValleyHarmonicTail u hu N ∧
          (∀ k : ℕ, 1 ≤ k →
            let ΔS := ∑ j ∈ Finset.range k, syrExp u hu (N + j)
            ((ΔS : ℝ) ^ 9 * (C₉ * syrValleyHarmonicTail u hu N) ≤ 1 → 2 ^ ΔS < 3 ^ k) ∧
            (3 ^ k < 2 ^ ΔS → 1 < C₉ * syrValleyHarmonicTail u hu N * (ΔS : ℝ) ^ 9)) ∧
          (∀ t : ℕ, N ≤ t →
            let w_t := orbitLiveSideRoot u (t + 1)
            syrStepNat w_t = u (t + 1) ∧ u N + 2 ≤ syrStepNat w_t ∧
            (∀ k : ℕ, 1 ≤ k → w_t ≠ fourPowLiveRoot k) ∧
            (∀ F : Set ℕ, (∀ x ∈ F, syrStepNat x ∈ F) → (∀ x ∈ F, x ≤ u N + 1) → w_t ∉ F))) :=
  ⟨fun S X hX => abelian_summation_by_parts_logHarmonic_eq S X hX,
   fun S {_} hc {_ _} hX0 hX hbd => cesaro_linear_counting_implies_logHarmonic_lower_bound S hc hX0 hX hbd,
   fun S {_ _} hα0 hα1 hC hub X hX => de0122_subcritical_abelian_sbp_saturation S hα0 hα1 hC hub X hX,
   fun {_} hu N₀ B => unconditional_pre_harmonic_side_root_anti_starvation hu N₀ B,
   cesaro_valley_implies_post_record_trap_free_cesaro,
   fun htao hpost {_} hx0 hunb => by
     rcases tao_2019_plus_trap_free_cesaro_drives_coupled_wu_horizon_and_escape htao hpost hx0 hunb with
       ⟨u, hu, C, C₉, hC, hC9, hmeas, hser, henv1, _, _, hlim, hpers, hutop, hvtend, hrec⟩
     exact ⟨u, hu, C, C₉, hC, hC9, hmeas, hser, henv1, hlim, hpers, hutop, hvtend,
       fun N₀ => by
         rcases hrec N₀ with ⟨N, hN, hrecN, hVpos, hhor, hanti, _⟩
         exact ⟨N, hN, hrecN, hVpos, hhor, hanti⟩⟩⟩

end CollatzAnalytic.Campaign52PrefixSuffixSieveDualArcPinskerAndTrapFreeCesaro

-- APAF Bioinformatics | Campaign52PrefixSuffixSieveDualArcPinskerAndTrapFreeCesaro.lean | Approved | 2026-12-14
