/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.PathConstrainedNonZeroQBridge1Core
import CollatzAnalytic.MultiTreeHighFloorSeriesAndHarmonicBarrierCore
import CollatzAnalytic.UniversalRCircuitCascadeAndLogValleyGrowthCore

/-!
# Campaign 40 Facade: Path-Constrained Bridge 1, Multi-Tree `Big-O` & `H-B1`, and Universal `r`-Circuit Finiteness

Exports the three audited principal Campaign 40 declarations (`336..338` in
`KernelVerification/Part2.lean`):

- `336`: `campaign40_path_constrained_nonzero_q_bridge1_closure`
- `337`: `campaign40_multitree_high_floor_series_and_harmonic_barrier`
- `338`: `campaign40_universal_r_circuit_finiteness_and_log_valley_growth`
-/

namespace CollatzAnalytic.Campaign40PathBridge1MultiTreeSeriesAndAllRCircuits

open scoped BigOperators Classical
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
open CollatzAnalytic.HighFloorUnboundedPigeonholePackingCore
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.AffineTrappingBasinAndScaleMatchedCyclesCore
open CollatzAnalytic.SyracuseSpineKirchhoffAndAffineSteinerCore
open CollatzAnalytic.ModSixHarmonicLogSteinerAndRisingExcursionCore
open CollatzAnalytic.ValleyGeometricSteinerAndTwoAdicDivCore
open CollatzAnalytic.ExactRValleyProductIdentityAndOneCircuitFinitenessCore
open CollatzAnalytic.LadderLockPathAndZ3DualityBase
open CollatzAnalytic.LadderLockSupermartingaleAndZ3DualityCore
open CollatzAnalytic.PathConstrainedNonZeroQBase
open CollatzAnalytic.PathConstrainedNonZeroQBridge1Core
open CollatzAnalytic.MultiTreeHighFloorSeriesAndHarmonicBarrierCore
open CollatzAnalytic.UniversalRCircuitCascadeAndLogValleyGrowthCore

/-- **Campaign 40 Principal Declaration `336` (`Track 40A`, `DE-0108`-Safe Bridge 1):**
Packages:
1. Bidirectional `q = 0` stubborn-ladder invariance (`q0_stubborn_invariant_along_ladder`);
2. Unconditional `q = 0` prefix extinction bounded by `Nat.log 3 (circDist L ξ)`
   (`q0_stubborn_prefix_unconditional_log3_cap`, retiring `r_burn` and `DE-0104(1)`);
3. Path-constrained `q ≠ 0` telescoping (`pathA_nonzero_q_path_telescoping`) separating `pathDeepLadderGainNZ`
   from `totalDeepLadderWidthNZ`;
4. Fixed-`W₀` `PathNonZeroQDeepLadderBudget` closure of Exponential Sub-Main Threshold A
   (`path_nonzero_q_deep_ladder_budget_closes_threshold_a`);
5. Logarithmic-cutoff `W_log L = 2 * Nat.log 3 L + 1` closure (`LogCutoffTriangleNonZeroQBudget` ->
   `LogCutoffNonZeroQDeepLadderBudget` -> `2^(-L / (K_subexp * (Nat.log 2 L + 1)))` contraction,
   `O(L^(-A))` decay for BOTH `cellTV (a_poly L)` and `w1Dist` across all `A : ℕ`, and Post-Meander
   `K^(-3/2 - η) · 2^(H₂(log₃ 2) K)` shell sparsity). -/
theorem campaign40_path_constrained_nonzero_q_bridge1_closure :
    (∀ {L r a b : ℕ}, 3 * (r + 1) ≤ L → b ≤ 3 → ∀ ξ : ZMod (2 ^ L),
      IsStubbornState L ξ r a → srem (L - 3 * r) (proj3Residue L ξ r a) ≠ 0 →
      IsStubbornState L ξ (r + 1) (a + b) →
      (isZeroQStubborn L ξ (r + 1) (a + b) ↔ isZeroQStubborn L ξ r a)) ∧
    (∀ {L R : ℕ} (ξ : ZMod (2 ^ L)), ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) → R ≤ L / 6 →
      ∀ ω : Fin R → Fin 4,
        let S_q0 := (Finset.range R).filter (fun j =>
          j < R ∧ IsStubbornState L ξ j (pathA 0 ω j) ∧
          j + 1 < R ∧ IsStubbornState L ξ (j + 1) (pathA 0 ω (j + 1)) ∧
          isZeroQStubborn L ξ j (pathA 0 ω j))
        ∑ j ∈ S_q0, (pathA 0 ω (j + 1) - pathA 0 ω j) ≤ Nat.log 3 (circDist L ξ)) ∧
    (∀ {L W₀ R : ℕ} (ξ : ZMod (2 ^ L)), ξ ≠ 0 → circDist L ξ < 2 ^ (L / 2) → R ≤ L / 6 →
      ∀ ω : Fin R → Fin 4,
        pathA 0 ω R ≤
          (W₀ + 6) * nsSlices L ξ R 0 0 ω + W₀ + 3 + Nat.log 3 (circDist L ξ) +
            pathDeepLadderGainNZ L ξ W₀ R ω ∧
        pathDeepLadderGainNZ L ξ W₀ R ω ≤ totalDeepLadderWidthNZ L ξ W₀ R) ∧
    (∀ {W₀ : ℕ}, PathNonZeroQDeepLadderBudget W₀ →
      ∃ γ_tv C_exp : ℝ, 0 < γ_tv ∧ 0 < C_exp ∧
        (∀ L : ℕ, 1 ≤ L → cellTV (a_lad W₀ L) L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∀ L : ℕ, 1 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_exp * (2 : ℝ) ^ (-γ_tv * (L : ℝ))) ∧
        (∃ δ₀ C' : ℝ, 0 < δ₀ ∧ 0 < C' ∧ ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K →
          let M : ℕ := Nat.floor ((min (1 / 2 : ℝ) (γ_tv / 4)) * (K : ℝ))
          ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
            ballotLiftIndH 1 1 (K + M) x ≤
            C' * (2 : ℝ) ^ ((binEntropy (Real.log 2 / Real.log 3) - δ₀) * (K : ℝ)))) ∧
    (∀ (_htri : LogCutoffTriangleNonZeroQBudget), LogCutoffNonZeroQDeepLadderBudget) ∧
    (∀ (_hbud : LogCutoffNonZeroQDeepLadderBudget),
      (∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ξ : ZMod (2 ^ L), ξ ≠ 0 → circDist L ξ < R_subexp L →
        tiltedTransferDP L ξ ≤ (2 : ℝ) ^ (-((L : ℝ) / ((K_subexp * (Nat.log 2 L + 1) : ℕ) : ℝ)))) ∧
      (∀ A : ℕ, ∃ C_A : ℝ, 0 < C_A ∧
        (∀ L : ℕ, 2 ≤ L → cellTV (a_poly L) L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ))) ∧
        (∀ L : ℕ, 2 ≤ L → w1Dist L (ballotProbH 1 1 L) ≤ C_A * (L : ℝ) ^ (-(A : ℝ)))) ∧
      (∃ η C'' : ℝ, 0 < η ∧ 0 < C'' ∧ ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ K : ℕ, K₀ ≤ K →
        let M : ℕ := Nat.floor (((1 : ℝ) / 4) * Real.logb 2 (K : ℝ))
        ∑ x ∈ Finset.univ.filter (fun x : ZMod (2 ^ (K + M)) => 2 ^ K ≤ x.val ∧ x.val < 2 ^ (K + 1)),
          ballotLiftIndH 1 1 (K + M) x ≤
          (C'' / (((K : ℝ) * Real.sqrt (K : ℝ)) * (K : ℝ) ^ η)) *
            (2 : ℝ) ^ (binEntropy (Real.log 2 / Real.log 3) * (K : ℝ)))) :=
  ⟨fun hrL1 hb ξ hst0 hne hst1 => q0_stubborn_invariant_along_ladder hrL1 hb ξ hst0 hne hst1,
   fun ξ hξ hdist hR ω => q0_stubborn_prefix_unconditional_log3_cap ξ hξ hdist hR ω,
   fun ξ hξ hdist hR ω => pathA_nonzero_q_path_telescoping ξ hξ hdist hR ω,
   fun hbud => path_nonzero_q_deep_ladder_budget_closes_threshold_a hbud,
   fun htri => log_cutoff_triangle_implies_path_budget htri,
   fun hbud => log_cutoff_nonzero_q_budget_closes_superpoly_bridge1 hbud⟩

/-- **Campaign 40 Principal Declaration `337` (`Track 40B`, Multi-Tree `Big-O` & `H-B1` Harmonic Barrier):**
Packages:
1. Simultaneous multi-tree `k = 9` Krasikov packing along pure-divergence live side branches
   (`high_floor_unbounded_multi_tree_series_packing`, skipping at most `F - 1` steps in `[1, N]`);
2. Weakening `o(X^(81/100))` to `O(X^(81/100))` high-floor count upper bounds to force uniform
   `∑_{t ∈ goodHighFloorSet} u_t^(-81/100) ≤ C_ser` convergence and unconditionally eliminate slow
   divergence `u_t ≤ B * t^(100/81)` (`bigO_high_floor_pow81_forces_series_convergence_and_kills_slow_divergence`);
3. Unconditional derivation from `InverseLinearTreeDensity` (`H-B1_inv`: `≥ c₀ / w`) alone (with
   zero `H-B2` or upper-count hypothesis) that `∑_{t ≤ N} 1 / u_t ≤ 22 / c₀`, killing `u_t = O(t)`
   and bounding dyadic-shell visits (`inverse_linear_tree_density_forces_unbounded_harmonic_convergence`). -/
theorem campaign40_multitree_high_floor_series_and_harmonic_barrier :
    (∀ {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ → ∀ F : ℕ,
      ∃ u : ℕ → ℕ,
        IsNonperiodicSyracuseOrbit u ∧ ¬ ReachesSeed 1 (u 0) ∧ (∀ t : ℕ, 1 ≤ t → F ≤ u t) ∧
        (∀ N : ℕ, N ≤ (goodHighFloorSet u F N).card + (F - 1)) ∧
        (∀ N t : ℕ, t ∈ goodHighFloorSet u F N → ∀ n : ℕ, ReachesSeed (orbitLiveSideRoot u t) n →
          UnboundedOrbit n ∧ ∀ s : ℕ, F ≤ iterShortcut s n) ∧
        (∀ N X : ℕ,
          ∑ t ∈ (goodHighFloorSet u F N).filter (fun t => 22 * u t ≤ X),
            ((1 : ℝ) / ((1000000 : ℝ) * (63673 : ℝ) * ((22 * u t : ℕ) : ℝ) ^ ((81 : ℝ) / 100))) *
              (X : ℝ) ^ ((81 : ℝ) / 100) ≤
            (highFloorUnboundedCount F X : ℝ))) ∧
    (∀ (_hbigO : ∃ F : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
        (highFloorUnboundedCount F X : ℝ) ≤ C * (X : ℝ) ^ ((81 : ℝ) / 100)),
      ∃ F : ℕ, ∃ C_ser : ℝ, 0 < C_ser ∧ ∀ x₀ : ℕ, 1 ≤ x₀ → UnboundedOrbit x₀ →
        ∃ u : ℕ → ℕ,
          IsNonperiodicSyracuseOrbit u ∧ ¬ ReachesSeed 1 (u 0) ∧ (∀ t : ℕ, 1 ≤ t → F ≤ u t) ∧
          (∀ N : ℕ, ∑ t ∈ goodHighFloorSet u F N, ((u t : ℝ) ^ (-((81 : ℝ) / 100))) ≤ C_ser) ∧
          ¬ ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, 1 ≤ t → (u t : ℝ) ≤ B * (t : ℝ) ^ ((100 : ℝ) / 81)) ∧
    (∀ (_hdens : InverseLinearTreeDensity) {x₀ : ℕ}, 1 ≤ x₀ → UnboundedOrbit x₀ →
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ u : ℕ → ℕ,
        IsNonperiodicSyracuseOrbit u ∧ ¬ ReachesSeed 1 (u 0) ∧
        (∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, (1 : ℝ) / (u t : ℝ) ≤ 22 / c₀) ∧
        (¬ ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, 1 ≤ t → (u t : ℝ) ≤ B * (t : ℝ)) ∧
        (∀ N K : ℕ, (((Finset.Icc 1 N).filter (fun t => u t < 2 ^ (K + 1))).card : ℝ) ≤
          (22 / c₀) * (2 : ℝ) ^ (K + 1))) :=
  ⟨fun hx0 hunb F => high_floor_unbounded_multi_tree_series_packing hx0 hunb F,
   fun hbigO => bigO_high_floor_pow81_forces_series_convergence_and_kills_slow_divergence hbigO,
   fun hdens {_x₀} hx0 hunb => inverse_linear_tree_density_forces_unbounded_harmonic_convergence hdens hx0 hunb⟩

/-- **Campaign 40 Principal Declaration `338` (`Track 40C`, Universal `r`-Circuit Finiteness & `log m` Growth):**
Packages:
1. `min_elem_mem_cycleValleys`: every global minimum `t_min` of a scale-matched primitive affine
   cycle is a local valley (`a_{prev(t_min)} ≥ 2`);
2. `scale_matched_valley_cascade_step_and_eight_fifths`: cyclic enumeration from `v_min` yields
   `1 ≤ r ≤ P - m`, `r < m`, step jumps `2^(h_j) * (x_{v_{j+1}} + c) < 3^(h_j) * (x_{v_j} + c)`,
   `(x_{v_{j+1}} + c)^5 < (x_{v_j} + c)^8`, and `m ≤ (5 / 3) * ((8 / 5)^r - 1) * log₂(x_min + c)`;
3. `collatz_all_r_circuits_effective_finiteness`: unconditional effective finiteness (`∀ r ≥ 1,
   ∃ M₀, m < M₀`) for ALL primitive scale-matched Collatz `r`-circuits;
4. `collatz_nontrivial_cycle_valley_count_log_growth`: unconditional `Ω(log m)` valley-count lower
   bound and divergence `r → ∞` as `m → ∞`, paired with `Foil F2` (`c = 5`) `r = 1` and `r = 2`
   counterexamples. -/
theorem campaign40_universal_r_circuit_finiteness_and_log_valley_growth :
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a),
      (∀ t : Fin m, c < x t) → ∀ t_min : Fin m, (∀ t : Fin m, x t_min ≤ x t) →
      t_min ∈ cycleValleys hp.2.2.2.1 a) ∧
    (∀ {c m : ℕ} (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle c m x a)
      (_hgt : ∀ t : Fin m, c < x t),
      let hm := hp.2.2.2.1
      let V := cycleValleys hm a
      let r := V.card
      let P := ∑ t : Fin m, a t
      ∃ v_min : Fin m, ∃ v : ℕ → Fin m, ∃ h : ℕ → ℕ,
        v 0 = v_min ∧ v_min ∈ V ∧ (∀ t : Fin m, x v_min ≤ x t) ∧
        1 ≤ r ∧ r ≤ P - m ∧ r < m ∧
        (∀ j : ℕ, j < r →
          v j ∈ V ∧ 1 ≤ h j ∧ 2 ^ (h j) ≤ x (v j) + c ∧
          2 ^ (h j) * (x (v (j + 1)) + c) < 3 ^ (h j) * (x (v j) + c) ∧
          (x (v (j + 1)) + c) ^ 5 < (x (v j) + c) ^ 8) ∧
        (∀ j : ℕ, j ≤ r →
          Real.logb 2 ((x (v j) + c : ℕ) : ℝ) ≤ (8 / 5 : ℝ) ^ j * Real.logb 2 ((x v_min + c : ℕ) : ℝ)) ∧
        (m : ℝ) ≤ ((5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ r - 1)) * Real.logb 2 ((x v_min + c : ℕ) : ℝ)) ∧
    (∀ r : ℕ, 1 ≤ r → ∃ M₀ : ℕ, ∀ (m : ℕ) (x a : Fin m → ℕ)
      (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
      (∀ t : Fin m, 1 < x t) → (cycleValleys hp.2.2.2.1 a).card = r → m < M₀) ∧
    ((∃ C_log : ℝ, 0 < C_log ∧
        (∀ (m : ℕ) (x a : Fin m → ℕ) (hp : IsPrimitiveAffineSyracuseCycle 1 m x a)
          (_hgt : ∀ t : Fin m, 1 < x t) (x_min : ℕ),
          (∃ t₀ : Fin m, x t₀ = x_min) → (∀ t : Fin m, x_min ≤ x t) →
          let r := (cycleValleys hp.2.2.2.1 a).card
          (1 : ℝ) + (3 / 5 : ℝ) * (m : ℝ) / Real.logb 2 ((x_min + 1 : ℕ) : ℝ) ≤ (8 / 5 : ℝ) ^ r ∧
          (m : ℝ) ≤ ((5 / 3 : ℝ) * ((8 / 5 : ℝ) ^ r - 1)) * Real.logb 2 (C_log * (m : ℝ) ^ 10 + 2)) ∧
        (∀ R₀ : ℕ, ∃ M₀ : ℕ, ∀ (m : ℕ) (x a : Fin m → ℕ)
          (hp : IsPrimitiveAffineSyracuseCycle 1 m x a),
          (∀ t : Fin m, 1 < x t) → M₀ ≤ m → R₀ < (cycleValleys hp.2.2.2.1 a).card)) ∧
      (∃ hp₁ : IsPrimitiveAffineSyracuseCycle 5 3 ![19, 31, 49] ![1, 1, 3],
        (∀ t : Fin 3, 5 < ![19, 31, 49] t) ∧ (cycleValleys hp₁.2.2.2.1 ![1, 1, 3]).card = 1) ∧
      (∃ hp₂ : IsPrimitiveAffineSyracuseCycle 5 3 ![23, 37, 29] ![1, 2, 2],
        (∀ t : Fin 3, 5 < ![23, 37, 29] t) ∧ (cycleValleys hp₂.2.2.2.1 ![1, 2, 2]).card = 2)) :=
  ⟨fun x a hp hgt t_min hmin => min_elem_mem_cycleValleys x a hp hgt t_min hmin,
   fun x a hp hgt => scale_matched_valley_cascade_step_and_eight_fifths x a hp hgt,
   collatz_all_r_circuits_effective_finiteness,
   collatz_nontrivial_cycle_valley_count_log_growth⟩

end CollatzAnalytic.Campaign40PathBridge1MultiTreeSeriesAndAllRCircuits

-- APAF Bioinformatics | Campaign40PathBridge1MultiTreeSeriesAndAllRCircuits.lean | Approved | 2026-12-13
