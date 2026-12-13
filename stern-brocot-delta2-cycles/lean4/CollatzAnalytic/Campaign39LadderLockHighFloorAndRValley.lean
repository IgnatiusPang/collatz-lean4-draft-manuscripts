/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore
import CollatzAnalytic.HighFloorUnboundedPigeonholePackingCore
import CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore

/-!
# Campaign 39 Facade: Ladder-Lock Bridge 1 Closure, High-Floor Unbounded Packing, & Exact `r`-Valley Finiteness

Exports the three audited principal Campaign 39 declarations (`333..335` in
`KernelVerification/Part2.lean`):

- `333`: `campaign39_ladder_lock_three_spaced_supermartingale_and_z3_duality_closure`
- `334`: `campaign39_high_floor_unbounded_pigeonhole_packing_and_tier3c_closure`
- `335`: `campaign39_exact_r_valley_product_identity_and_one_circuit_finiteness`
-/

namespace CollatzAnalytic.Campaign39LadderLockHighFloorAndRValley

open scoped BigOperators
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.BilinearCarryConvolutionEnergy
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.CycleWordFoundations CollatzAnalytic.ValuationShellCore CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.MultiStepMeanderConeContractionCore CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.SpitzerBallotLowerBoundCore CollatzAnalytic.DoobSuffixAndMeanderLowerBoundCore
open CollatzAnalytic.DeterministicCrossingCore CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.UniversalNonStubbornAndLyapunovBlockCore CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.AsymmetricCorridorDisjointnessAndBurnInCore
open CollatzAnalytic.CorridorEnvelopeDecayAndPureDiophantineCore
open CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.LadderLockPathAndZ3DualityBase
open CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore
open CollatzAnalytic.HighFloorUnboundedPigeonholePackingCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore

/-- **Campaign 39 Principal Declaration `333` (`Track 39A`):**
Packages unconditional ladder-lock (`stubborn_next_slice_exact_ladder_lock`), exact `ZMod`
`q`-duality and `q₀ = 0` burn-in elimination (`stubborn_q_duality_and_q0_burnin_cap`),
rational Chernoff (`(137/200)^3 * (283/100) < 91/100`), greedy `3`-spaced non-stubborn
supermartingale contraction (`greedy_three_spaced_supermartingale_le_one`), path-space ladder
telescoping (`pathA_ladder_lock_telescoping`), pure-arithmetic `TotalDeepLadderWidthBudget W₀`
closure of **Sub-Main Threshold A** (`total_deep_ladder_width_budget_closes_threshold_a`),
and continued-fraction `CFQualitySubLogPinch` closure of polynomial Bridge 1
(`cf_quality_sublog_pinch_closes_poly_bridge1`). -/
theorem campaign39_ladder_lock_three_spaced_supermartingale_and_z3_duality_closure :
    (∀ {L r a b : ℕ}, 3 * (r + 1) ≤ L → b ≤ 3 → ∀ ξ : ZMod (2 ^ L),
      IsStubbornState L ξ r a → srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 →
      let M₀ := L - 3 * r
      let M₁ := L - 3 * (r + 1)
      let s₀ := srem M₀ (proj3Residue L ξ r a)
      let s₁ := srem M₁ (proj3Residue L ξ (r + 1) (a + b))
      (3 : ℤ) ^ b * s₁ = s₀ ∧ s₁ ≠ 0 ∧ b ≤ padicValNat 3 s₀.natAbs ∧
      padicValNat 3 s₁.natAbs = padicValNat 3 s₀.natAbs - b ∧
      threeFreePart s₁ = threeFreePart s₀ ∧
      ladderKey L ξ (r + 1) (a + b) = ladderKey L ξ r a) ∧
    (∀ {L r a : ℕ}, 3 * r ≤ L → ∀ ξ : ZMod (2 ^ L),
      srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 →
      160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      let M := L - 3 * r
      let s := srem M (proj3Residue L ξ r a)
      let v := padicValNat 3 s.natAbs
      let u := threeFreePart s
      ∃! q : ℤ,
        (3 : ℤ) ^ (a + 1 + v) * u = (2 : ℤ) ^ M * q + srem L ξ ∧
        (q = 0 → (3 : ℤ) ^ (a + 1 + v) ≤ |srem L ξ|) ∧
        (q ≠ 0 → (3 : ℤ) ^ (a + 1 + v) ∣ (2 : ℤ) ^ M * q + srem L ξ ∧
          (|srem L ξ| < (2 : ℤ) ^ M → 160 * |q| ≤ (3 : ℤ) ^ (a + 1) + 160))) ∧
    (∀ (L R : ℕ) (ξ : ZMod (2 ^ L)),
      tailPathSum L ξ R 0 0 (fun ω => if 2 * pathA 0 ω R < 3 * R then 1 else 0) ≤
        ((91 : ℝ) / 100) ^ R) ∧
    (∀ (L : ℕ) (ξ : ZMod (2 ^ L)) (k r a : ℕ), 3 * (r + k) ≤ L → a ≤ 3 * r →
      tailPathSum L ξ k r a (fun ω => (1 - 1 / 101250 : ℝ) ^ (-(greedyNSCount L ξ k r a ω : ℤ))) ≤ 1) ∧
    (∀ {L W₀ R : ℕ} (ξ : ZMod (2 ^ L)), ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) → R ≤ L / 6 →
      ∀ ω : Fin R → Fin 4,
        pathA 0 ω R ≤ (W₀ + 6) * nsSlices L ξ R 0 0 ω + W₀ + 3 + totalDeepLadderWidth L ξ W₀ R) ∧
    (∀ {W₀ : ℕ}, TotalDeepLadderWidthBudget W₀ →
      ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
        (∀ L : ℕ, 1 ≤ L → cellTV (a_lad W₀ L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        ∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
          let M : ℕ := Nat.floor (min ((1 : ℝ) / 2) (γ_tv / 4) * (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ))) ∧
    (CFQualitySubLogPinch →
      PostBurnInSubLogThreeAdicValPinch ∧
      ∃ C_poly : ℝ, 0 < C_poly ∧
        (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
          let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
              (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) :=
  ⟨fun hL hb ξ => stubborn_next_slice_exact_ladder_lock hL hb ξ,
   fun hrL ξ => stubborn_q_duality_and_q0_burnin_cap hrL ξ,
   cramer_left_tail_chernoff_91_100,
   greedy_three_spaced_supermartingale_le_one,
   fun ξ => pathA_ladder_lock_telescoping ξ,
   total_deep_ladder_width_budget_closes_threshold_a,
   cf_quality_sublog_pinch_closes_poly_bridge1⟩

/-- **Campaign 39 Principal Declaration `334` (`Track 39B`):**
Packages pure-divergence odd Syracuse tail side-branch packing
(`unbounded_orbit_pure_divergence_sideBranch_packing`), pigeonhole existence of `K`
pairwise-disjoint backward-closed (`IsBackwardCollatzClosed`, zero boundary leak) high-floor
unbounded trees (`unbounded_orbit_high_floor_pigeonhole_tree_exists`), and explicit
`c_F * X^(81/100)` lower bounds pairing `highFloorUnboundedCount F X ≤ unboundedOrbitCount X`
with pure `o(X^(81/100))` closures of `Tier3C_NoUnboundedOrbits`. -/
theorem campaign39_high_floor_unbounded_pigeonhole_packing_and_tier3c_closure :
    (∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ → ∀ F : ℕ,
      ∃ u : ℕ → ℕ, IsNonperiodicSyracuseOrbit u ∧ (∀ t s : ℕ, F < iterShortcut s (u t)) ∧
        let w := orbitLiveSideRoot u
        (∀ t : ℕ, 1 ≤ t →
          1 ≤ w t ∧ w t % 2 = 1 ∧ w t % 3 ≠ 0 ∧ w t < 22 * u t ∧
          ReachesSeed (u t) (w t) ∧ UnboundedOrbit (w t) ∧
          (∀ d : ℕ, 1 ≤ d → F < iterShortcut d (w t)) ∧
          (∀ n : ℕ, ReachesSeed (w t) n → UnboundedOrbit n)) ∧
        (∀ t₁ t₂ : ℕ, 1 ≤ t₁ → 1 ≤ t₂ → t₁ ≠ t₂ →
          ∀ n : ℕ, ¬ (ReachesSeed (w t₁) n ∧ ReachesSeed (w t₂) n))) ∧
    (∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ → ∀ F K : ℕ, 1 ≤ K →
      ∃ roots : Finset ℕ, K ≤ roots.card ∧
        (∀ w ∈ roots, 1 ≤ w ∧ w % 2 = 1 ∧ w % 3 ≠ 0 ∧
          (∀ n : ℕ, ReachesSeed w n → UnboundedOrbit n ∧ ∀ s : ℕ, F ≤ iterShortcut s n)) ∧
        (∀ w₁ ∈ roots, ∀ w₂ ∈ roots, w₁ ≠ w₂ → ∀ n : ℕ, ¬ (ReachesSeed w₁ n ∧ ReachesSeed w₂ n))) ∧
    ((∀ x₀ F : ℕ, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ w : ℕ, ∃ c : ℝ, 1 ≤ w ∧ 0 < c ∧
        ∀ X : ℕ, w ≤ X →
          c * (X : ℝ) ^ ((81 : ℝ) / 100) ≤ (highFloorUnboundedCount F X : ℝ) ∧
          (highFloorUnboundedCount F X : ℝ) ≤ (unboundedOrbitCount X : ℝ)) ∧
    ((∃ F : ℕ, ∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (highFloorUnboundedCount F X : ℝ) < c * (X : ℝ) ^ ((81 : ℝ) / 100)) →
      Tier3C_NoUnboundedOrbits) ∧
    ((∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (unboundedOrbitCount X : ℝ) < c * (X : ℝ) ^ ((81 : ℝ) / 100)) →
      Tier3C_NoUnboundedOrbits)) :=
  ⟨fun hx0 hunb => unbounded_orbit_pure_divergence_sideBranch_packing hx0 hunb,
   fun hx0 hunb => unbounded_orbit_high_floor_pigeonhole_tree_exists hx0 hunb,
   high_floor_unbounded_pow81_lower_bound_and_tier3c_closure⟩

/-- **Campaign 39 Principal Declaration `335` (`Track 39C`):**
Packages upgraded exact `2^(k + 1) ∥ (x_{t₀} + c)` rising-run divisibility, exact `r`-valley
product/log identities pairing `2^m ≤ ∏ (x_v + c)` with the sharpened upper bound
`δ < ∑ (c / x_{next(v)}) * (1 - 2^(-d_v))`, unconditional effective finiteness (`m < M₀`)
for all `c = 1` scale-matched `1`-circuits, and the certified `Foil F2` witness `c = 5`. -/
theorem campaign39_exact_r_valley_product_identity_and_one_circuit_finiteness :
    (∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ), 1 ≤ c → c % 2 = 1 → (∀ t : Fin m, x t % 2 = 1) →
      (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ hm⟩ = 3 * x t + c) →
      ∀ (t₀ : Fin m) (k : ℕ), (∀ j < k, a ⟨(t₀.1 + j) % m, Nat.mod_lt _ hm⟩ = 1) →
      2 ≤ a ⟨(t₀.1 + k) % m, Nat.mod_lt _ hm⟩ →
      let h := k + 1
      let d := a ⟨(t₀.1 + k) % m, Nat.mod_lt _ hm⟩ - 1
      let u := (x t₀ + c) / 2 ^ h
      let t_peak : Fin m := ⟨(t₀.1 + k) % m, Nat.mod_lt _ hm⟩
      let t_next : Fin m := ⟨(t_peak.1 + 1) % m, Nat.mod_lt _ hm⟩
      2 ^ h ∣ (x t₀ + c) ∧ ¬ (2 ^ (h + 1) ∣ (x t₀ + c)) ∧
      1 ≤ u ∧ u % 2 = 1 ∧ 1 ≤ d ∧ x t₀ + c = 2 ^ h * u ∧ x t_peak + c = 2 * 3 ^ k * u ∧
      2 ^ d * x t_next + c = 3 ^ h * u ∧ 2 ^ d * (x t_next + c) = 3 ^ h * u + c * (2 ^ d - 1)) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) →
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      let P := ∑ t : Fin m, a t
      let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
      ∃ h d u : Fin m → ℕ, ∃ nextV : Fin m → Fin m,
        Set.BijOn nextV (V : Set (Fin m)) (V : Set (Fin m)) ∧
        (∑ v ∈ V, h v = m) ∧ (∑ v ∈ V, (h v + d v) = P) ∧
        (∀ v ∈ V, 1 ≤ h v ∧ 1 ≤ d v ∧ 1 ≤ u v ∧ u v % 2 = 1 ∧
          x v + c = 2 ^ h v * u v ∧ 2 ^ d v * x (nextV v) + c = 3 ^ h v * u v ∧
          2 ^ d v * (x (nextV v) + c) = 3 ^ h v * u v + c * (2 ^ d v - 1)) ∧
        2 ^ m ≤ ∏ v ∈ V, (x v + c) ∧
        ((2 : ℝ) ^ P * ∏ v ∈ V, ((x v + c : ℕ) : ℝ) =
          (3 : ℝ) ^ m * (∏ v ∈ V, ((x v + c : ℕ) : ℝ)) *
            ∏ v ∈ V, (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ)))) ∧
        δ = ∑ v ∈ V, Real.log (1 + (c : ℝ) * ((2 : ℝ) ^ d v - 1) / ((3 : ℝ) ^ h v * (u v : ℝ))) ∧
        δ < ∑ v ∈ V, ((c : ℝ) / (x (nextV v) : ℝ)) * (1 - (2 : ℝ) ^ (-(d v : ℤ)))) ∧
    ((∃ M₀ : ℕ, ∀ m : ℕ, (hm : 1 ≤ m) → ∀ x a : Fin m → ℕ,
      IsPrimitiveAffineSyracuseCycle 1 m x a → (∀ t : Fin m, 1 < x t) →
      (cycleValleys hm a).card = 1 → m < M₀) ∧
    (IsPrimitiveAffineSyracuseCycle 5 3 ![19, 31, 49] ![1, 1, 3] ∧
      (∀ t : Fin 3, 5 < ![19, 31, 49] t) ∧
      (cycleValleys (by decide : 1 ≤ 3) ![1, 1, 3]).card = 1)) :=
  ⟨fun hm x a hc hcodd hxodd hstep => rising_run_valley_two_pow_succ_divisibility hm x a hc hcodd hxodd hstep,
   fun x a hp => primitive_r_valley_exact_product_identity_and_two_pow_m_floor x a hp,
   collatz_one_circuit_effective_finiteness_and_f2_contrast⟩

end CollatzAnalytic.Campaign39LadderLockHighFloorAndRValley

-- APAF Bioinformatics | Campaign39LadderLockHighFloorAndRValley.lean | Approved | 2026-12-13
