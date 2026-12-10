/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ThreeBlockSwapFourierCore
import CollatzAnalytic.ThreeBlockZeroSwapSparsityCore
import CollatzAnalytic.GeneralKConstantZBulkUniquenessCore
import CollatzAnalytic.AboveValleyFiberAmplificationCore
import CollatzAnalytic.AutonomousShortcutCycleSyracuseCore

/-!
# Campaign 29 Structural Bridges Across Tier 3C Density, Zero Outliers, & Tier 3A Cycles

Unifies the Campaign 29 formalisations (`Tracks 29A, 29B, 29C` and `Novel N18, N19, N20`):
1. **`campaign29_three_block_fourier_sparsity_and_general_k_constant_z` (`Track 29A` + `Novel N18`):**
   Exact `3^m` `3`-block fiber cardinality, pointwise DFT envelope `swap3Avg` coupled to zero-Parseval
   Fejér `cellTV`, `6`-band Lyapunov zero-swap sparsity `2 * 2^R * |zeroSwap3(3R)| ≤ 3 * 5^R`
   (exponent `log₂(5/2)/3 < 1/2`), and general-`k` bulk `m_C = 1` exclusion/uniqueness.
2. **`campaign29_above_valley_disjoint_fibers_and_coprime3_amplification` (`Track 29B` + `Novel N20`):**
   Disjoint global-minimum `AboveValleyReach` partition of unbounded orbits, `O(log X)` collapse for
   `3 ∣ y`, single coprime-to-`3` strict-valley `X^(81/100)` fiber forcing, and `Tier3C_NoUnboundedOrbits`
   reduction.
3. **`campaign29_autonomous_shortcut_cycle_packing_and_harmonic_vise` (`Track 29C` + `Novel N19`):**
   Autonomous `7 ≤ x_min` and Syracuse extraction from raw `iterShortcut` periodicity avoiding `1`,
   `c = 1` packing ceiling `2^P ≤ 3^m (1 + 3m/4)^(1/9)`, coupled `κ = 9` harmonic-cluster vise,
   paired with the `F2` (`c = 7`) packing violation witness.
-/

namespace CollatzAnalytic.Campaign29StructuralBridges

open scoped BigOperators Classical
open Real
open CollatzAnalytic
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.TwoSwapCutRotation
open CollatzAnalytic.ValuationShellCore
open CollatzAnalytic.LowPassFourierCore
open CollatzAnalytic.WassersteinIntervalCore
open CollatzAnalytic.PrependingCellTransportCore
open CollatzAnalytic.SwapHypercubeCore
open CollatzAnalytic.SwapGridConstantZCore
open CollatzAnalytic.FejerCellLowPassCore
open CollatzAnalytic.ThreeBlockSwapHypercubeCore
open CollatzAnalytic.ThreeBlockSwapFourierCore
open CollatzAnalytic.ThreeBlockZeroSwapSparsityCore
open CollatzAnalytic.GeneralKConstantZBulkUniquenessCore
open CollatzAnalytic.Tier3CNoSkippingValleyLadder
open CollatzAnalytic.SeedInvariantBackwardTree
open CollatzAnalytic.AboveValleyFiberAmplificationCore
open CollatzAnalytic.CycleDistinctnessPackingCore
open CollatzAnalytic.AutonomousShortcutCycleSyracuseCore

/-- **Campaign 29 Principal Declaration 1 (`Track 29A` + `Novel N18`):**
Unifies `3^m` `3`-block fiber cardinality, pointwise DFT envelope `swap3Avg`, zero-Parseval
Fejér `cellTV`, `6`-band Lyapunov zero-swap sparsity `2 * 2^R * |zeroSwap3(3R)| ≤ 3 * 5^R`,
and general-`k` constant-`Z` bulk `m_C = 1` exclusion/uniqueness. -/
theorem campaign29_three_block_fourier_sparsity_and_general_k_constant_z :
    (∀ (L : ℕ) {w₀ : Fin L → Bool}, w₀ ∈ canonBallotWords3 L →
      (fiberFinset3 L w₀).card = 3 ^ (activeTripleSet L w₀).card) ∧
    (∀ (L : ℕ), 0 < (∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y) →
      ∀ ξ : ZMod (2 ^ L), ‖dftZMod L (ballotProbH 1 1 L) ξ‖ ≤ swap3Avg L ξ) ∧
    (∀ {a L H R : ℕ}, 1 ≤ a → 1 ≤ H → 2 ≤ R → R ≤ 2 ^ L →
      H + (2 ^ L + 3 ^ a - 1) / 3 ^ a + 1 ≤ 2 ^ L →
      0 < (∑ y : ZMod (2 ^ L), ballotLiftIndH 1 1 L y) →
      ∀ (ε : ℝ), 0 ≤ ε →
      (∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R → swap3Avg L ξ ≤ ε) →
      cellTV a L (ballotProbH 1 1 L) ≤
        ((3 ^ a : ℝ) / 2) *
          (2 * (H : ℝ) / (2 ^ L : ℝ) + 1 / (2 ^ L : ℝ) + (2 ^ L : ℝ) / ((H : ℝ) * (R : ℝ))) +
        (1 + (3 ^ a : ℝ) * ((H : ℝ) + 1) / (2 ^ L : ℝ)) * (R : ℝ) * ε) ∧
    ((∀ R : ℕ, 2 * 2 ^ R * (zeroSwapBallotWords3 (3 * R)).card ≤ 3 * 5 ^ R) ∧ 5 ^ 2 < 2 ^ 5) ∧
    (∀ {L k r a : ℕ}, ¬ (3 ^ a ∣ k) → zGrid L k r a ≠ -(k : ℤ)) ∧
    (∀ {L w u r a : ℕ}, IsBadGridPoint L (2 ^ w * 3 ^ u) r a → u < a → a ≤ 2 * r →
      4 * L < 2 ^ (L - 2 * r) → ∀ v : ℕ, |zGrid L (2 ^ w * 3 ^ u) r a| ≠ (3 : ℤ) ^ v) ∧
    (∀ {L k r₁ a₁ r₂ a₂ v₁ v₂ : ℕ},
      IsBadGridPoint L k r₁ a₁ → IsBadGridPoint L k r₂ a₂ →
      a₁ ≤ 2 * r₁ → a₂ ≤ 2 * r₂ →
      4 * L < 2 ^ (L - 2 * r₁) → 4 * L < 2 ^ (L - 2 * r₂) →
      |zGrid L k r₁ a₁| = (3 : ℤ) ^ v₁ → |zGrid L k r₂ a₂| = (3 : ℤ) ^ v₂ →
      v₁ = v₂ ∧ zGrid L k r₁ a₁ = zGrid L k r₂ a₂) :=
  ⟨fun L {w₀} hw₀ => @fiberFinset3_card L w₀ hw₀,
   fun _L hpos ξ => norm_dftZMod_ballotProbH_le_swap3Avg hpos ξ,
   fun ha hH1 hR hRL hHL hpos ε hε hcos => ballot_cellTV_le_swap3Avg ha hH1 hR hRL hHL hpos ε hε hcos,
   ⟨card_zeroSwapBallotWords3_lyapunov_bound, five_sq_lt_two_pow_five⟩,
   fun hndvd => zGrid_ne_neg_k_of_not_three_pow_dvd hndvd,
   fun hbad ha_lo ha_hi hbulk v => smooth_k_bulk_mC_ge_two hbad ha_lo ha_hi hbulk v,
   fun hb₁ hb₂ ha₁ ha₂ hb₁' hb₂' hz₁ hz₂ =>
     general_k_bulk_pure_three_pow_unique hb₁ hb₂ ha₁ ha₂ hb₁' hb₂' hz₁ hz₂⟩

/-- **Campaign 29 Principal Declaration 2 (`Track 29B` + `Novel N20`):**
Unifies disjoint `AboveValleyReach` fibers, unique unbounded-orbit containment, `O(log X)` collapse
for `3 ∣ y`, single coprime-to-`3` strict-valley `X^(81/100)` fiber forcing, and `Tier3C_NoUnboundedOrbits`
reduction. -/
theorem campaign29_above_valley_disjoint_fibers_and_coprime3_amplification :
    (∀ {y₁ y₂ : ℕ}, IsStrictForeverValley y₁ → IsStrictForeverValley y₂ → y₁ ≠ y₂ →
      ∀ n : ℕ, ¬ (AboveValleyReach y₁ n ∧ AboveValleyReach y₂ n)) ∧
    (∀ {n : ℕ}, 1 ≤ n → UnboundedOrbit n →
      ∃! y : ℕ, IsUnboundedStrictValley y ∧ AboveValleyReach y n) ∧
    (∀ {y X : ℕ}, 1 ≤ y → y % 3 = 0 →
      ((Finset.Icc 1 X).filter (AboveValleyReach y)).card ≤ Nat.log 2 X + 1) ∧
    (∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ ystar : ℕ, 7 ≤ ystar ∧ (ystar % 12 = 7 ∨ ystar % 12 = 11) ∧ IsUnboundedStrictValley ystar ∧
        ∃ cstar : ℝ, 0 < cstar ∧ ∀ X₀ : ℕ, ∃ X : ℕ, X₀ ≤ X ∧
          cstar * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ)) ≤
            (((Finset.Icc 1 X).filter (AboveValleyReach ystar)).card : ℝ)) ∧
    ((∀ y : ℕ, 7 ≤ y → y % 3 ≠ 0 → IsUnboundedStrictValley y →
      ∀ c : ℝ, 0 < c → ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (((Finset.Icc 1 X).filter (AboveValleyReach y)).card : ℝ) <
          c * (X : ℝ) ^ ((81 : ℝ) / (100 : ℝ))) →
      Tier3C_NoUnboundedOrbits) :=
  ⟨fun hv₁ hv₂ hne n => aboveValleyReach_disjoint_of_ne hv₁ hv₂ hne n,
   fun hn hunb => unboundedOrbit_mem_unique_aboveValleyReach hn hunb,
   fun hy hdiv3 => card_aboveValleyReach_div3_le_log hy hdiv3,
   fun hx₀ hunb => unboundedOrbit_forces_coprime3_strict_valley_and_pow81_fiber hx₀ hunb,
   fun hfib => tier3c_of_aboveValleyReach_o_pow81 hfib⟩

/-- **Campaign 29 Principal Declaration 3 (`Track 29C` + `Novel N19`):**
Unifies the autonomous shortcut-cycle Syracuse extraction, `c = 1` packing ceiling, and `κ = 9`
harmonic-cluster vise with the `F2` (`c = 7`, `x = {5, 11}`) refutation witness. -/
theorem campaign29_autonomous_shortcut_cycle_packing_and_harmonic_vise :
    (∃ C₉ : ℝ, 0 < C₉ ∧ ∀ {x₀ S : ℕ}, 1 ≤ x₀ → 1 ≤ S →
      iterShortcut S x₀ = x₀ → (∀ t : ℕ, iterShortcut t x₀ ≠ 1) →
      ∃ (x_min P m : ℕ) (_hm : 2 ≤ m) (x a : Fin m → ℕ),
        7 ≤ x_min ∧ m < P ∧ P ≤ S ∧
        Function.Injective x ∧ (∑ t : Fin m, a t) = P ∧
        (∀ t : Fin m, x t % 2 = 1 ∧ x t % 3 ≠ 0 ∧ x_min ≤ x t) ∧
        (∀ t : Fin m, 2 ^ (a t) * x ⟨(t.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 3 * x t + 1) ∧
        ((P : ℝ) * Real.log 2 - (m : ℝ) * Real.log 3 ≤
          (1 / 9 : ℝ) * Real.log (1 + 3 * (m : ℝ) / ((x_min : ℝ) - 3))) ∧
        ((2 : ℝ) ^ P ≤ (3 : ℝ) ^ m * (1 + 3 * (m : ℝ) / 4) ^ ((1 : ℝ) / 9)) ∧
        (3 / (C₉ * (P : ℝ) ^ (9 : ℕ)) ≤ ∑ t : Fin m, (1 / (x t : ℝ))) ∧
        ((x_min : ℝ) - 3 ≤ (C₉ / 3) * (m : ℝ) * (P : ℝ) ^ (9 : ℕ)) ∧
        (3 / (2 * C₉ * (P : ℝ) ^ (9 : ℕ)) ≤
          ∑ t ∈ Finset.univ.filter (fun t : Fin m =>
            (x t : ℝ) ≤ (2 * C₉ / 3) * (m : ℝ) * (P : ℝ) ^ (9 : ℕ)), (1 / (x t : ℝ)))) ∧
    (let x : Fin 2 → ℕ := ![5, 11]
     let a : Fin 2 → ℕ := ![1, 3]
     (∀ t : Fin 2, 2 ^ (a t) * x ⟨(t.1 + 1) % 2, Nat.mod_lt _ (by decide)⟩ = 3 * x t + 7) ∧
       (7 ∣ (2 ^ (∑ t : Fin 2, a t) - 3 ^ 2)) ∧
       ((3 : ℝ) ^ 2 * (1 + 3 * (2 : ℝ) / 2) ^ ((1 : ℝ) / 9) < (2 : ℝ) ^ (∑ t : Fin 2, a t))) :=
  ⟨autonomous_shortcut_cycle_packing_and_harmonic_cluster_vise, foil_f2_c7_violates_c1_packing⟩

end CollatzAnalytic.Campaign29StructuralBridges

-- APAF Bioinformatics | Campaign29StructuralBridges.lean | Approved | 2026-12-10
