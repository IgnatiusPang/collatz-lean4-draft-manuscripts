/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore
import CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
import CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore

/-!
# Campaign 38 Structural Facade: Topological Moat Bridge 1, Orbit Side-Branch Packing, & `r`-Valley Geometric Steiner

Re-exports and packages the three principal Campaign 38 theorem bundles (declarations `330-332`):

1. **`campaign38_topological_moat_three_adic_escape_and_deep_mass_bridge1`:**
   Next-slice `4`-state topological moat (`s ≠ 0`, `3 ∤ s`), Markov `≥ 2 / 5` Binomial escape,
   unconditional `3`-adic valuation contraction `1 - 1 / 253125` (`m_s`- and `corridorQ`-free),
   and `DE-0102/0104/0106`-safe polynomial and **Sub-Main Threshold A** Bridge 1 closures.
2. **`campaign38_orbit_sidebranch_disjointness_packing_and_sub81_collatz_closure`:**
   Explicit pairwise-disjoint live side-branch root `orbitLiveSideRoot u t < 22 * u t` along every
   non-periodic odd Syracuse orbit, global `o(X^(81/100))` Krasikov packing, low-orbit visit
   ceilings, and conditional full Collatz `ReachesSeed 1 n` closure.
3. **`campaign38_rising_run_two_adic_divisibility_and_r_valley_geometric_steiner`:**
   Rising-run `2`-adic valley divisibility `2^k ∣ x_{t₀} + c`, strict `r`-valley geometric-series
   Steiner resummation `δ < ∑ v ∈ V, c / x_v`, constant-in-`m` `1`-circuit bound `δ < c / x_min`,
   and mod-`6` `r`-valley harmonic ceiling paired with `TwoLogWuPadeKappa9`.
-/

namespace CollatzAnalytic.Campaign38MoatBridge1SideBranchPackingAndValleySteiner

open scoped BigOperators Classical
open Real
open CollatzLean
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCellTransportContraction
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.Swap3MeanderTransferOperatorCore
open CollatzAnalytic.Swap3DualValuationTrigBound
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.DeterministicCrossingCore
open CollatzAnalytic.CramerSupermartingaleAndStripThinningCore
open CollatzAnalytic.RidoutBridge1ClosureAndPairedDensityCore
open CollatzAnalytic.BidirectionalSubwordCollisionVise
open CollatzAnalytic.EffectiveCorridorBridge1ClosureCore
open CollatzAnalytic.TopologicalMoatAndThreeAdicEscapeCore
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.OrbitSideBranchDisjointnessAndPackingCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore

/-- **Campaign 38 (`Track 38A`):** `DE-0106` topological moat, unconditional `3`-adic valuation
escape contraction (`1 - 1 / 253125`), polynomial `PostBurnInSubLogThreeAdicValPinch` closure,
and mass-weighted `FractionalDeepThreeAdicMassBudget` **Sub-Main Threshold A** Bridge 1 closure. -/
theorem campaign38_topological_moat_three_adic_escape_and_deep_mass_bridge1 :
    (∀ {L r a : ℕ} (hrL1 : 3 * (r + 1) ≤ L) (ξ : ZMod (2 ^ L)),
      srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 →
      (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs % 3 ≠ 0 →
      160 * |srem (L - 3 * r) (proj3Residue L ξ r a)| ≤ (2 : ℤ) ^ (L - 3 * r) →
      ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
        let M₁ := L - 3 * (r + 1)
        let s' := srem M₁ (proj3Residue L ξ (r + 1) (a + j))
        (2 : ℤ) ^ M₁ < 160 * |s'| ∧ ¬ IsStubbornState L ξ (r + 1) (a + j)) ∧
    (∀ W gap : ℕ, gap ≤ W → binomTailBad (W + 1) gap ≤ 3 / 5) ∧
    (∀ {L r a W : ℕ} (ξ : ZMod (2 ^ L)),
      3 * (r + W + 3) < L → a ≤ 3 * r →
      (¬ IsStubbornState L ξ r a ∨
        (srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 ∧
         padicValNat 3 (srem (L - 3 * r) (proj3Residue L ξ r a)).natAbs ≤ W)) →
      tiltedKStepRowSum L ξ r (W + 4) a ≤ 1 - 1 / 253125) ∧
    (PostBurnInSubLogThreeAdicValPinch →
      ∃ C_poly : ℝ, 0 < C_poly ∧
        (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_poly * (L : ℝ) ^ (-(1 : ℝ))) ∧
        (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
          let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
              (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) ∧
    (∀ {ρ : ℝ} {W₀ : ℕ}, FractionalDeepThreeAdicMassBudget ρ W₀ →
      ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
        (∀ L : ℕ, 1 ≤ L → cellTV (a_moat ρ W₀ L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
          let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ)))) :=
  ⟨fun hrL1 ξ hne hndiv3 hbox => next_slice_four_state_topological_moat hrL1 ξ hne hndiv3 hbox,
    fun W gap hgap => binomial_tail_markov_two_fifths W gap hgap,
    fun ξ hrL ha hv => three_adic_valuation_moat_escape_contraction ξ hrL ha hv,
    moat_escape_closes_poly_and_deep_mass_closes_threshold_a.1,
    moat_escape_closes_poly_and_deep_mass_closes_threshold_a.2⟩

/-- **Campaign 38 (`Track 38B`):** Non-periodic orbit live side-branch tree disjointness,
global exceptional-set `k = 9` Krasikov packing, low-orbit visit ceiling, and conditional
`o(X^(81/100))` full Collatz `ReachesSeed 1 n` closure. -/
theorem campaign38_orbit_sidebranch_disjointness_packing_and_sub81_collatz_closure :
    (∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u →
      (∀ t : ℕ, 1 ≤ t →
        u t % 3 ≠ 0 ∧ (∀ s : ℕ, 1 ≤ s → iterShortcut s (u t) ≠ u t) ∧
        1 ≤ orbitLiveSideRoot u t ∧ orbitLiveSideRoot u t % 2 = 1 ∧
        orbitLiveSideRoot u t % 3 ≠ 0 ∧ orbitLiveSideRoot u t ≠ u (t - 1) ∧
        orbitLiveSideRoot u t < 22 * u t) ∧
      (∀ t₁ t₂ : ℕ, 1 ≤ t₁ → 1 ≤ t₂ → t₁ ≠ t₂ → ∀ n : ℕ,
        ¬ (ReachesSeed (orbitLiveSideRoot u t₁) n ∧ ReachesSeed (orbitLiveSideRoot u t₂) n)) ∧
      ((¬ ReachesSeed 1 (u 0)) → ∀ t : ℕ, 1 ≤ t → ∀ n : ℕ,
        ReachesSeed (orbitLiveSideRoot u t) n → ¬ ReachesSeed 1 n)) ∧
    ((∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u → ¬ ReachesSeed 1 (u 0) → ∀ N X : ℕ,
        ∑ t ∈ (Finset.Icc 1 N).filter (fun t => 22 * u t ≤ X),
          ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) *
            (X : ℝ) ^ ((81 : ℝ) / 100) ≤
          (exceptionalNonOneCount X : ℝ)) ∧
      (∀ {u : ℕ → ℕ}, IsNonperiodicSyracuseOrbit u → ¬ ReachesSeed 1 (u 0) → ∀ N U M : ℕ, 1 ≤ U → 1 ≤ M →
        ((((Finset.Icc 1 N).filter (fun t => u t ≤ U)).card : ℝ)) * (M : ℝ) ^ ((81 : ℝ) / 100) ≤
          (1000000 : ℝ) * (63673 : ℝ) * (exceptionalNonOneCount (22 * M * U) : ℝ)) ∧
      ((∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
          (exceptionalNonOneCount X : ℝ) ≤ ε * (X : ℝ) ^ ((81 : ℝ) / 100)) →
        ∀ n : ℕ, 1 ≤ n → ReachesSeed 1 n)) :=
  ⟨fun hu => nonperiodic_orbit_live_sideBranch_disjoint_trees hu,
    nonperiodic_orbit_krasikov_exceptional_packing_and_sub81_closure⟩

/-- **Campaign 38 (`Track 38C`):** Rising-run `2`-adic valley divisibility (`2^k ∣ x_{t₀} + c`),
strict `r`-valley geometric-series Steiner resummation (`δ < ∑ v ∈ V, c / x_v`), constant-in-`m`
`1`-circuit ceiling (`δ < c / x_min`), and mod-`6` `r`-valley harmonic bound paired with
`TwoLogWuPadeKappa9`. -/
theorem campaign38_rising_run_two_adic_divisibility_and_r_valley_geometric_steiner :
    (∀ {c m : ℕ} (hm : 1 ≤ m) (x a : Fin m → ℕ),
      (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + c) →
      ∀ (t₀ : Fin m) (k : ℕ),
        (∀ j < k, a ⟨(t₀.1 + j) % m, Nat.mod_lt _ (by omega)⟩ = 1) →
        2 ^ k * (x ⟨(t₀.1 + k) % m, Nat.mod_lt _ (by omega)⟩ + c) = 3 ^ k * (x t₀ + c) ∧
        2 ^ k ∣ x t₀ + c) ∧
    (∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ {c m : ℕ} (x a : Fin m → ℕ) (x_min : ℕ),
        (hp : IsPrimitiveAffineSyracuseCycle c m x a) → (∀ t : Fin m, c < x t) →
        (∃ t₀ : Fin m, x t₀ = x_min) → (∀ t : Fin m, x_min ≤ x t) →
        let hm1 := hp.2.2.2.1
        let V := cycleValleys hm1 a
        let r := V.card
        let P := ∑ t : Fin m, a t
        let δ : ℝ := (P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3
        1 ≤ r ∧ r ≤ m ∧ 5 ≤ x_min ∧
        δ < ∑ v ∈ V, (c : ℝ) / (x v : ℝ) ∧
        (r = 1 → δ < (c : ℝ) / (x_min : ℝ) ∧ 1 ≤ C₉ * (P : ℝ) ^ 9 * ((c : ℝ) / (x_min : ℝ))) ∧
        δ < (c : ℝ) / (x_min : ℝ) + ((c : ℝ) / 3) * Real.log (((x_min : ℝ) + 3 * (r : ℝ) - 4) / ((x_min : ℝ) - 1)) ∧
        1 ≤ C₉ * (P : ℝ) ^ 9 *
          ((c : ℝ) / (x_min : ℝ) + ((c : ℝ) / 3) * Real.log (((x_min : ℝ) + 3 * (r : ℝ) - 4) / ((x_min : ℝ) - 1)))) :=
  ⟨fun hm x a hstep t₀ k hones => rising_run_two_adic_valley_divisibility hm x a hstep t₀ k hones,
    primitive_scale_matched_r_valley_geometric_steiner_and_one_circuit⟩

end CollatzAnalytic.Campaign38MoatBridge1SideBranchPackingAndValleySteiner

-- APAF Bioinformatics | Campaign38MoatBridge1SideBranchPackingAndValleySteiner.lean | Approved | 2026-12-13