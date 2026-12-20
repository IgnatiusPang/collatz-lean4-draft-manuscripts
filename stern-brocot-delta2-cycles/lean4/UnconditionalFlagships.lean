/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ChristoffelClosedFormModD
import CollatzAnalytic.LorenzBraidKnotRigidity
import CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
import CollatzAnalytic.AdjacentSwapEffectiveFiniteness
import CollatzAnalytic.RunTranspositionEffectiveFiniteness
import CollatzAnalytic.PadicTwoLogUnconditional
import CollatzAnalytic.TwoLogWuPadeKappa9
import CollatzAnalytic.Kappa9CycleAndValleyUpgrades
import CollatzAnalytic.LinearDefectPolyBoxExclusion
import CollatzAnalytic.LinearHorizonBallotDisjointnessCore
import CollatzAnalytic.PuncturedShellLagariasUnificationCore
import CollatzAnalytic.LinearHorizonSubShellExtinctionCore
import CollatzAnalytic.TranscendentalCarryActiveFloorCore
import CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore
import CollatzAnalytic.GarnerTerrasStoppingTimeCore
import CollatzAnalytic.RationalGhostShellAccumulationCore
import CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore
import CollatzAnalytic.RationalGhostTopologicalDensityCore
import CollatzAnalytic.DiophantineBallotExitDropAndPolylogTotalStoppingCore
import CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore
import CollatzAnalytic.GlidePeakExcursionPinchAndPolynomialOrbitCapCore
import CollatzAnalytic.BackwardPreimageHalfBitAndThreeAdicPhaseLockCore
import CollatzAnalytic.StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore
import CollatzAnalytic.BackwardPreimageHalfFibonacciFloorAndBipartiteBasinCore
import CollatzAnalytic.DivergenceUpwardExitFrequentShellCore
import CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore
import CollatzAnalytic.ShellShiftNearCriticalBandAndBohrPhaseRigidityCore
import CollatzAnalytic.MultiCutTowerAndBoundedZeroRunGhostEvacuationCore
import CollatzAnalytic.OddQuotientRunPairAndExponentialHorizonUpwardExitCore
import CollatzAnalytic.ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore
import CollatzAnalytic.EvenStepBallotSwapTrapezoidSupermartingaleCore
import CollatzAnalytic.CarryQuotientUnwrapAndEffectiveTwoLogCore
import CollatzAnalytic.VertexLoudSupermartingaleAndAllFreqThinningCore
import CollatzAnalytic.TwoStepVerticalSupermartingaleAndLeftModeCore
import CollatzAnalytic.AllFrequencyThreeRegimeSupermartingaleCore
import CollatzAnalytic.TwinGeometricMeanAndJensenDiagonalBarrierCore
import CollatzAnalytic.CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore
import CollatzAnalytic.TransferOperatorCosetAMGMAndSpikeBarrierCore
import CollatzAnalytic.MellinConductorShellAndTopShellBarrierCore
import CollatzAnalytic.PositiveOffsetCycleExitAndResidueDictionaryCore
import CollatzAnalytic.L4TwinParallelogramAndSingleSliceMellinCore
import CollatzAnalytic.AperiodicReductionAndArbitraryKTelescopingCore
import CollatzAnalytic.MultiRunAdelicProductSubspaceCeilingAndMitmCore
import CollatzAnalytic.SubspaceNonDegeneracyAndSuperlogZeroRunCore
import CollatzAnalytic.ActualOrbitSchlickeweiAndKrasikovBarrierCore
import CollatzAnalytic.PascalRayGreensAndWeightedMellinBarrierCore
import CollatzAnalytic.RidoutWeylEquidistributionAndDeltaZeroClearanceCore
import CollatzAnalytic.ActualBallotTreeWeylEquidistributionCore
import CollatzAnalytic.SubexponentialAndLinearDeltaBallotTreeGapCore
import CollatzAnalytic.HalfBandwidthLinearDeltaBallotVanishingCore
import CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore
import CollatzAnalytic.UnconditionalLinearDeltaBallotAndRunPairCore
import CollatzAnalytic.UnconditionalAdelicDualityAndHighRayBallotCore
import CollatzAnalytic.UnconditionalFullDimensionAdelicPerturbedRayCore
import CollatzAnalytic.UnconditionalUniversalGapAndExponentialDensityOneCore
import CollatzAnalytic.UnconditionalZeroDimSpectrumAndBallotExcursionCore
import CollatzAnalytic.UnconditionalTiltedBallotZeroExceptionAndBiDirRunPairCore
import CollatzAnalytic.UnconditionalRealMellinWrapAndCrossAdelicEquidistCore
import CollatzAnalytic.UnconditionalOddProfiniteAndFutureParityEquidistCore
import CollatzAnalytic.UnconditionalZ3ProfiniteOutputAndReflectionBarrierCore
import CollatzAnalytic.UnconditionalTreeExcisionLaplaceMalliavinAndSubshiftCore
import CollatzSynthesis.UnconditionalNaturalDensityOne

/-!
# Standalone Unconditional Collatz & Diophantine Flagship Theorems (`UnconditionalFlagships`)

Compact reviewer entrypoint collecting headline unconditional theorems across a strictly bounded
transitive dependency cone (`308` files out of `690`, `44.6%` of the codebase, omitting all
conditional Tier 3A `W = 113` / Bohr scaffolding), grouped into four reviewer tiers:

## Group I. Foundational Diophantine, Sturmian, Braid, & Natural-Density-One Flagships
1. **Christoffel Congruence Mod `D` (`7`-file cone):** `christoffelC_closed_form_monomial_mod_cycleDen`.
2. **Birman-Williams Lorenz Braid Unknot Theorem (`8`-file cone):** `unknot_unique_torus_braid_collatz_cycle`.
3. **Sub-Unit Shortcut Orbit Power Summability (`7`-file cone):**
   `binaryEntropy_log3_two_lt_nineteen_twentieths`, `nonperiodic_shortcut_orbit_rpow_summable`, and
   `nonperiodic_shortcut_orbit_nineteen_twentieths_summable`.
4. **Perturbed Sturmian Effective Finiteness (`22`-file cone):**
   `adjacent_swap_christoffel_effective_finiteness` and
   `one_run_transposition_sturmian_effective_finiteness`.
5. **Unconditional `p`-Adic Prime Growth (`35`-file cone):**
   `unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop`.
6. **Wu `κ = 9` Two-Logarithm Form & Shortcut Cycle Cap (`82`-file cone):**
   `linear_form_two_log_kappa9_unconditional` and `shortcut_cycle_kappa9_polynomial_min_bound`.
7. **Linear Sturmian Defect Polynomial-Box Exclusion (`72`-file cone):**
   `parametric_linear_sturmian_defect_poly_box_finiteness`.
8. **Natural-Density-One Orbit Minimums (`65`-file cone):**
   `tao_remark_1_16_unconditional_natural_density_one`.

## Group II. Wall-1 Structural Reductions & Two-Prime / Mirror Reciprocity (Publishable Core)
9. **Linear-Horizon `21 * B` Ballot-Cone Modular Disjointness Reduction (`63`-file cone, `#562`):**
   `unconditional_linear_horizon_ballot_disjointness_reduction`.
10. **Zero-Wrap Two-Prime Reciprocity, Linear Carry Sandwich, & Dual `3`-Adic Reduction (`63`-file cone, `#564`):**
    `zero_wrap_two_prime_reciprocity_and_strict_ballot_carry_sandwich`.
11. **Infinite-Horizon `3x - 1` Ballot Cone & Punctured-Shell `[1, 32)` Unification (`65`-file cone, `#565`):**
    `foil_minus_infinite_ballot_cone_and_lagarias_punctured_shell_unification`.
12. **Mirror-Shell `2`-Adic Reciprocity, `3`-Adic Band Localisation, & Top-Shell Obstruction (`69`-file cone, `#568`):**
    `mirror_shell_reciprocity_three_adic_band_and_top_shell_obstruction`.
13. **Frequent-Shell Top-Sixth Upward-Exit Divergence Split (`69`-file cone, `#579`):**
    `divergence_upward_exit_top_sixth_and_frequent_shell_reduction`.

## Group III. Unconditional Power-Saving Density, Stopping-Time, & Carry-Active Bounds
14. **Linear-Horizon `21 * B` Sub-Shell Capacity Extinction & `O(N^(19/20))` Power Saving (`64`-file cone, `#566`):**
    `linear_horizon_twentyone_subshell_extinction_and_power_saving`.
15. **Sign-Asymmetric Transcendental Carry-Active Floor & Foil Cycle Separation (`69`-file cone, `#567`):**
    `sign_asymmetric_transcendental_carryActive_floor_and_foil_cycle_separation`.
16. **Garner-Terras-Lagarias Power-Saving Stopping Time & Sign Duality (`70`-file cone, `#569`):**
    `garner_terras_stopping_time_power_saving_and_sign_duality`.
17. **Korec Horizon Power-Saving Exponent Drop & Phase Transition (`69`-file cone, `#571`):**
    `korec_power_saving_exponent_drop_and_phase_transition`.

## Group IV. `2`-Adic Ghost Geography, Valuation/Fiber/Bohr Rigidity, & Wall-1 Upgrade Corollaries
18. **`2`-Adic Rational Ghost Interior Shell Accumulation & Target Evacuation (`70`-file cone, `#570`):**
    `rational_ghost_interior_shell_accumulation_and_target_evacuation`.
19. **`[0, 1]` Topological Density & Linear-Weight Ghost Evacuation (`72`-file cone, `#572`):**
    `rational_ghost_topological_density_and_linear_weight_evacuation`.
20. **Diophantine Ballot-Exit Pinch & Polylogarithmic Total Stopping Time (`74`-file cone, `#573`):**
    `diophantine_ballot_exit_pinch_and_polylog_total_stopping`.
21. **Shifted `+1` Even-Defect Valuation Lock & Sub-Critical Shell Gap (`73`-file cone, `#574`):**
    `shifted_even_defect_valuation_lock_and_subcritical_shell_gap`.
22. **Glide Peak-Excursion Pinch & Global Polynomial Orbit Cap (`75`-file cone, `#575`):**
    `glide_peak_excursion_pinch_and_polynomial_orbit_cap`.
23. **Backward-Preimage Half-Bit Cap & Three-Adic Phase Lock (`74`-file cone, `#576`):**
    `backward_preimage_half_bit_cap_and_three_adic_phase_lock`.
24. **Strict-Ballot `3`-Adic Fiber Collapse & Equal-Weight Collision Pinch (`76`-file cone, `#577`):**
    `strict_ballot_three_adic_fiber_collapse_and_collision_pinch`.
25. **Backward-Preimage Half-Fibonacci Floor, Bipartite `1`-Basin Duality, & Wall-1 Absorption (`77`-file cone, `#578`):**
    `backward_preimage_half_fibonacci_floor_and_bipartite_basin`.
26. **Sub-Horizon Supercritical Ghost Evacuation & Offset-Scale Dominance (`74`-file cone, `#580`):**
    `supercritical_subhorizon_ghost_evacuation_and_offset_dominance`.
27. **Translated-Shell Shift Identity, Near-Critical `16/25` Pruning, & Negative-Power Bohr Phase Rigidity (`70`-file cone, `#581`):**
    `shell_shift_near_critical_band_and_bohr_phase_rigidity`.
28. **Multi-Cut `2`-Adic / `3`-Adic Prefix Tower & Bounded Zero-Run Ghost Evacuation (`75`-file cone, `#582`):**
    `multi_cut_tower_and_bounded_zero_run_ghost_evacuation`.
29. **Odd-Quotient Run-Pair Recurrence, Universal Single-Shell Step Ceiling, Exponential-Horizon Upward Exit, & Two-Block `3`-Adic Bohr-Grid Injectivity (`77`-file cone, `#583`):**
    `odd_quotient_run_pair_exponential_upward_exit_and_two_block_convolution`.
30. **Three-Block Zero-Wrap Bohr Buffer, Injective `(q, r)` Lifting, `2D`-Lattice Quiet-Slab Collinearity, & Universal Linear-in-`B` Zero-Run Evacuation (`81`-file cone, `#584`):**
    `three_block_bohr_zero_wrap_lifting_slab_collinearity_and_linear_zero_run_evacuation`.
31. **Even-Step Ballot Swap-Hypercube, Two-Window Trapezoid Transfer, Zero-`sqrt(B)` Conditioned Bridge Supermartingale, & Collinearity Ray Multiplicity (`84`-file cone, `#585`):**
    `even_step_ballot_swap_trapezoid_conditioned_supermartingale_and_thinning_bridge`.
32. **Carry-Quotient Unwrapping, Linear `Z / 2^k Z` Subset-Sum Collision Reduction, Ballot Survival Monotonicity, & Effective Iterated `3`-Adic Two-Log Divergence (`86`-file cone, `#586`):**
    `carry_quotient_unwrap_linear_collision_ballot_monotonicity_and_effective_two_log_core`.
33. **Universal Farey-Lifting All-Frequency Quiet-Slab Lock, Exact Ballot DP Log-Concavity, & Concrete Vertex-Loud Supermartingale (`89`-file cone, `#587`):**
    `farey_lifting_log_concavity_vertex_loud_and_all_freq_thinning_core`.
34. **2D Vertical Recurrence, Base-`3` Zero-Block Expansion (`DE-0212` `k`-Independence Bypass), 2-Step Vertical Supermartingale, & Left-of-Mode Log-Concave Corridor Closure (`92`-file cone, `#588`):**
    `vertical_recurrence_base3_zero_block_two_step_and_corridor_closure_core`.
35. **Complete `100%`-Frequency 3-Regime 2D Partition, Near-`1/2` Parity Collapse, Exact `4^L` Zero-Block Equality, Small-`γ` `K(s, j)` Conservation Law, `2 x 2` Lattice Collinearity, & Self-or-Child 2-Step Supermartingale (`95`-file cone, `#589`):**
    `all_frequency_three_regime_k_invariant_and_lattice_collinearity_core`.
36. **Exact 2D Carry-Digit Transducer, `4`-State `Z_half` Propagation, Terminal `Z_V` Exclusion, Pythagorean Twin Pairing & Coupled Cross-Correlation Supermartingale, Unified Odd-Frequency Collinearity, Gap-`G` `K`-Persistence, & Single-Path Jensen Diagonal Lower Bound (`98`-file cone, `#590`):**
    `transducer_pythagorean_twin_gap_k_and_jensen_barrier_core`.
37. **Exact `2^m`-Coset Cyclotomic Contraction & `Z_4` Collapse, `4^t` Zero-Carry Tower, `L`-Bit Fixed-Popcount `wordC` Injectivity, `2`-Step Complex Diamond Supermartingale, & Unsigned `|cos|` Cauchy-Schwarz Barrier (`101`-file cone, `#591`):**
    `coset_cyclotomic_complex_diamond_and_abs_cos_barrier_core`.
38. **Exact `1`-Step `2`-Adic Fourier Transfer Operator & Odd-Shell `L^2` Energy, Prefix-Rigid `wordC mod 2^(L - v)` & Zero-Loss `v = 1` Injectivity, `2^(L - v)`-Coset AM-GM Contraction, & Global `L^4` / `r = 3^m` Archimedean Unwrapping Spike Barrier (`104`-file cone, `#592`):**
    `transfer_operator_coset_amgm_and_spike_barrier_core`.
39. **Multiplicative Dirichlet-Character / Mellin Conductor-Shell Diagonalisation, LTE Coset Equivalence & `Q_{B, L}` / `V_B` Conservation, Low-Conductor Annihilation & Unconditional `91.82%` / `93.18%` Bit-Clearance, & Top-Shell Mellin-CS / Dyadic-Clone Spike Barrier (`106`-file cone, `#593`):**
    `mellin_conductor_shell_and_top_shell_barrier_core`.
40. **Positive-Offset Cycle Ballot-Exit, `Foil 1d` Coupling, & `3x + c` Multiplicative Residue Dictionary (`76`-file cone, `#594`, `Side A` non-closure framing):**
    `positive_offset_cycle_ballot_exit_and_residue_dictionary_core`.
41. **Phase-Twisted `L^4` Twin-Parallelogram, Discrete-DFT Single-Hamming-Slice `L^4`, Exact Binomial Mellin Convolution, & Unconditional `96.32%` / `96.37%` Bit-Clearance (`108`-file cone, `#595`, Baby Problem B `Side A`):**
    `l4_twin_parallelogram_and_single_slice_mellin_clearance_core`.
42. **Pascal-Triangle Negative-Binomial Ray Green's Function, Mod-`3` Sibling Diff, & Zero-Wrap Weighted Mellin Eigenvalue Barrier (`108`-file cone, `#600`, `Side A` exact ray/trichotomy identities & `Side B` polynomial-only barrier; explicitly non-closure of the post-`#599` cliff face):**
    `pascal_ray_greens_function_and_weighted_mellin_barrier_core`.
43. **Coherent `D = 2` Pascal Physical Supermartingale, `h = 4` Quiet-Chain Forcing & `86.4%` Sibling Ejection, Ridout `100.000%` `δ = 0` Clearance, & Weyl Equidistribution (`112`-file cone, `#601`, `Side A` conditional at `δ = 0`; explicitly non-closure of linear `δ = 0.06` & Collatz):**
    `pascal_supermartingale_ridout_delta_zero_clearance_and_weyl_equidistribution_core`.
44. **Actual Strict-Ballot Tree Weyl Equidistribution, Adaptive `h = 7` Forcing, & Pure-Free Fork Annihilation (`116`-file cone, `#602`, `Side A` conditional Ridout `δ = 0` directly on `C_L` & `0`-axiom tree-branching laws; explicitly non-closure of linear `δ = 0.06` & Collatz):**
    `actual_strict_ballot_tree_weyl_equidistribution_and_fork_annihilation_core`.
45. **Zero-Dimension Full-Dual-Group Exponential & Super-Polynomial Decay, High-`p` Odd-Shell Moment Collapse, Discrete Optional-Stopping Martingale Barrier, Exact Two-Sided `|C_L|` Order, Uniform Excursion Tightness, & Pruned Boundary-Slice `mod 3`/`mod 9` Rigidity (`142`-file / `75,749`-line cone, `#610`, `Side A` unconditional; explicitly non-closure of permanent boundary spikes `3^{m_0 - O(1)}`, `#595`'s linear `δ = 0.06` `L^2` ceiling `96.693%`, & Collatz):**
    `unconditional_zero_dim_spectrum_and_ballot_excursion_core`.
46. **Real-Mellin Exact Wrap Law, Positivity Dirac Kill, Translation-Variance Poisson-Floor Barrier, & Unconditional Joint `ℝ/ℤ × ℤ/3^k ℤ` Equidistribution (`131`-file / `68,360`-line cone, `#612`, `Side A`/`Side B` unconditional; explicitly non-closure of `#595`'s linear `δ = 0.06` `L^2` ceiling `96.693%`, `DE-0271`, Regime-B `h_min = 2` linear-arity chains, & Collatz):**
    `unconditional_real_mellin_wrap_and_cross_adelic_equidist_core`.
47. **Odd-Profinite Rational-Ray Clearance, Joint `ℝ/ℤ × ℤ/qℤ` Equidistribution, & Post-Horizon Future-Parity Equidistribution (`140`-file / `73,379`-line cone, `#613`, `Side A` unconditional; explicitly non-closure of `#595`'s linear `δ = 0.06` `L^2` ceiling `96.693%`, `DE-0272`, Regime-B `h_min = 2` linear-arity chains, & Collatz):**
    `unconditional_odd_profinite_and_future_parity_equidist_core`.
48. **Growing-Codimension & Growing-Modulus Equidistribution, Full `z3Output` Coprime-to-`3` Profinite Equidistribution, & Origin-Anchored Re/Im Reflection Barrier (`146`-file / `77,426`-line cone, `#614`, `Side A`/`Side B` unconditional; explicitly non-closure of `#595`'s linear `δ = 0.06` `L^2` ceiling `96.693%`, `DE-0273`, Regime-B `h_min = 2` linear-arity chains, & Collatz):**
    `unconditional_z3_profinite_output_and_reflection_barrier_core`.
49. **Prefix-Subtree Excision & Arbitrary-Signed-Real `50/50` Parseval Equipartition, One-Sided Tree Laplace & `t = B` Bilinear Split, All-Shell Malliavin Parity-Wave & Complete Dyadic-Shell Parseval Partition, & `00`-Free Supercritical Regime-B Subshift Decay (`139`-file / `73,490`-line cone, `#615`, `Side A`/`Side B` unconditional; explicitly non-closure of `#595`'s linear `δ = 0.06` `L^2` ceiling `96.693%`, `#612`'s Poisson variance floor, `DE-0274`, Regime-B `h_min = 2` on `000`-free/general `C_L^{aper}`, & Collatz):**
    `unconditional_tree_excision_laplace_malliavin_and_subshift_core`.
-/

namespace UnconditionalFlagships

open scoped BigOperators
open CollatzAnalytic.CycleWordFoundations
open CollatzAnalytic.ChristoffelClosedFormModD
open CollatzAnalytic.LorenzBraidKnotRigidity
open CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
open CollatzAnalytic.AdjacentSwapEffectiveFiniteness
open CollatzAnalytic.RunTranspositionEffectiveFiniteness
open CollatzAnalytic.PadicTwoLogUnconditional
open CollatzAnalytic.TwoLogWuPadeKappa9
open CollatzAnalytic.Kappa9CycleAndValleyUpgrades
open CollatzAnalytic.LinearDefectPolyBoxExclusion
open CollatzAnalytic.LinearHorizonBallotDisjointnessCore
open CollatzAnalytic.PuncturedShellLagariasUnificationCore
open CollatzAnalytic.LinearHorizonSubShellExtinctionCore
open CollatzAnalytic.TranscendentalCarryActiveFloorCore
open CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore
open CollatzAnalytic.GarnerTerrasStoppingTimeCore
open CollatzAnalytic.RationalGhostShellAccumulationCore
open CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore
open CollatzAnalytic.RationalGhostTopologicalDensityCore
open CollatzAnalytic.DiophantineBallotExitDropAndPolylogTotalStoppingCore
open CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore
open CollatzAnalytic.GlidePeakExcursionPinchAndPolynomialOrbitCapCore
open CollatzAnalytic.BackwardPreimageHalfBitAndThreeAdicPhaseLockCore
open CollatzAnalytic.StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore
open CollatzAnalytic.BackwardPreimageHalfFibonacciFloorAndBipartiteBasinCore
open CollatzAnalytic.DivergenceUpwardExitFrequentShellCore
open CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore
open CollatzAnalytic.ShellShiftNearCriticalBandAndBohrPhaseRigidityCore
open CollatzAnalytic.MultiCutTowerAndBoundedZeroRunGhostEvacuationCore
open CollatzAnalytic.OddQuotientRunPairAndExponentialHorizonUpwardExitCore
open CollatzAnalytic.ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore
open CollatzAnalytic.EvenStepBallotSwapTrapezoidSupermartingaleCore
open CollatzAnalytic.CarryQuotientUnwrapAndEffectiveTwoLogCore
open CollatzAnalytic.VertexLoudSupermartingaleAndAllFreqThinningCore
open CollatzAnalytic.TwoStepVerticalSupermartingaleAndLeftModeCore
open CollatzAnalytic.AllFrequencyThreeRegimeSupermartingaleCore
open CollatzAnalytic.TwinGeometricMeanAndJensenDiagonalBarrierCore
open CollatzAnalytic.CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore
open CollatzAnalytic.TransferOperatorCosetAMGMAndSpikeBarrierCore
open CollatzAnalytic.MellinConductorShellAndTopShellBarrierCore
open CollatzAnalytic.PositiveOffsetCycleExitAndResidueDictionaryCore
open CollatzAnalytic.L4TwinParallelogramAndSingleSliceMellinCore
open CollatzSynthesis

export CollatzAnalytic.ChristoffelClosedFormModD (christoffelC_closed_form_monomial_mod_cycleDen)
export CollatzAnalytic.LorenzBraidKnotRigidity (unknot_unique_torus_braid_collatz_cycle)
export CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
  (binaryEntropy_log3_two_lt_nineteen_twentieths nonperiodic_shortcut_orbit_rpow_summable)
export CollatzAnalytic.AdjacentSwapEffectiveFiniteness (adjacent_swap_christoffel_effective_finiteness)
export CollatzAnalytic.PadicTwoLogUnconditional (unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop)
export CollatzAnalytic.TwoLogWuPadeKappa9 (linear_form_two_log_kappa9_unconditional)
export CollatzAnalytic.LinearDefectPolyBoxExclusion (parametric_linear_sturmian_defect_poly_box_finiteness)
export CollatzAnalytic.LinearHorizonBallotDisjointnessCore
  (unconditional_linear_horizon_ballot_disjointness_reduction
    zero_wrap_two_prime_reciprocity_and_strict_ballot_carry_sandwich)
export CollatzAnalytic.PuncturedShellLagariasUnificationCore
  (foil_minus_infinite_ballot_cone_and_lagarias_punctured_shell_unification)
export CollatzAnalytic.LinearHorizonSubShellExtinctionCore
  (linear_horizon_twentyone_subshell_extinction_and_power_saving)
export CollatzAnalytic.TranscendentalCarryActiveFloorCore
  (sign_asymmetric_transcendental_carryActive_floor_and_foil_cycle_separation)
export CollatzAnalytic.MirrorShellReciprocityAndTopObstructionCore
  (mirror_shell_reciprocity_three_adic_band_and_top_shell_obstruction)
export CollatzAnalytic.GarnerTerrasStoppingTimeCore
  (garner_terras_stopping_time_power_saving_and_sign_duality)
export CollatzAnalytic.RationalGhostShellAccumulationCore
  (rational_ghost_interior_shell_accumulation_and_target_evacuation)
export CollatzAnalytic.KorecPowerSavingAndPhaseTransitionCore
  (korec_power_saving_exponent_drop_and_phase_transition)
export CollatzAnalytic.RationalGhostTopologicalDensityCore
  (rational_ghost_topological_density_and_linear_weight_evacuation)
export CollatzAnalytic.DiophantineBallotExitDropAndPolylogTotalStoppingCore
  (diophantine_ballot_exit_pinch_and_polylog_total_stopping)
export CollatzAnalytic.ShiftedEvenDefectValuationAndSubcriticalShellGapCore
  (shifted_even_defect_valuation_lock_and_subcritical_shell_gap)
export CollatzAnalytic.GlidePeakExcursionPinchAndPolynomialOrbitCapCore
  (glide_peak_excursion_pinch_and_polynomial_orbit_cap)
export CollatzAnalytic.BackwardPreimageHalfBitAndThreeAdicPhaseLockCore
  (backward_preimage_half_bit_cap_and_three_adic_phase_lock)
export CollatzAnalytic.StrictBallotThreeAdicFiberCollapseAndCollisionPinchCore
  (strict_ballot_three_adic_fiber_collapse_and_collision_pinch)
export CollatzAnalytic.BackwardPreimageHalfFibonacciFloorAndBipartiteBasinCore
  (backward_preimage_half_fibonacci_floor_and_bipartite_basin)
export CollatzAnalytic.DivergenceUpwardExitFrequentShellCore
  (divergence_upward_exit_top_sixth_and_frequent_shell_reduction)
export CollatzAnalytic.SupercriticalSubhorizonGhostEvacuationAndOffsetDominanceCore
  (supercritical_subhorizon_ghost_evacuation_and_offset_dominance)
export CollatzAnalytic.ShellShiftNearCriticalBandAndBohrPhaseRigidityCore
  (shell_shift_near_critical_band_and_bohr_phase_rigidity)
export CollatzAnalytic.MultiCutTowerAndBoundedZeroRunGhostEvacuationCore
  (multi_cut_tower_and_bounded_zero_run_ghost_evacuation)
export CollatzAnalytic.OddQuotientRunPairAndExponentialHorizonUpwardExitCore
  (odd_quotient_run_pair_exponential_upward_exit_and_two_block_convolution)
export CollatzAnalytic.ThreeBlockBohrZeroWrapLiftingAndLinearZeroRunCore
  (three_block_bohr_zero_wrap_lifting_slab_collinearity_and_linear_zero_run_evacuation)
export CollatzAnalytic.EvenStepBallotSwapTrapezoidSupermartingaleCore
  (even_step_ballot_swap_trapezoid_conditioned_supermartingale_and_thinning_bridge)
export CollatzAnalytic.CarryQuotientUnwrapAndEffectiveTwoLogCore
  (carry_quotient_unwrap_linear_collision_ballot_monotonicity_and_effective_two_log_core)
export CollatzAnalytic.VertexLoudSupermartingaleAndAllFreqThinningCore
  (farey_lifting_log_concavity_vertex_loud_and_all_freq_thinning_core)
export CollatzAnalytic.TwoStepVerticalSupermartingaleAndLeftModeCore
  (vertical_recurrence_base3_zero_block_two_step_and_corridor_closure_core)
export CollatzAnalytic.AllFrequencyThreeRegimeSupermartingaleCore
  (all_frequency_three_regime_k_invariant_and_lattice_collinearity_core)
export CollatzAnalytic.TwinGeometricMeanAndJensenDiagonalBarrierCore
  (transducer_pythagorean_twin_gap_k_and_jensen_barrier_core)
export CollatzAnalytic.CosetGeometricMeanComplexDiamondAndAbsCosBarrierCore
  (coset_cyclotomic_complex_diamond_and_abs_cos_barrier_core)
export CollatzAnalytic.TransferOperatorCosetAMGMAndSpikeBarrierCore
  (transfer_operator_coset_amgm_and_spike_barrier_core)
export CollatzAnalytic.MellinConductorShellAndTopShellBarrierCore
  (mellin_conductor_shell_and_top_shell_barrier_core)
export CollatzAnalytic.PositiveOffsetCycleExitAndResidueDictionaryCore
  (positive_offset_cycle_ballot_exit_and_residue_dictionary_core)
export CollatzAnalytic.L4TwinParallelogramAndSingleSliceMellinCore
  (l4_twin_parallelogram_and_single_slice_mellin_clearance_core)
export CollatzAnalytic.AperiodicReductionAndArbitraryKTelescopingCore
  (aperiodic_ballot_reduction_and_arbitrary_k_telescoping_core)
export CollatzAnalytic.MultiRunAdelicProductSubspaceCeilingAndMitmCore
  (multirun_adelic_subspace_ceiling_and_mitm_core)
export CollatzAnalytic.SubspaceNonDegeneracyAndSuperlogZeroRunCore
  (two_adic_peeling_subspace_nondegeneracy_and_superlog_zero_run_core)
export CollatzAnalytic.ActualOrbitSchlickeweiAndKrasikovBarrierCore
  (actual_orbit_schlickewei_superlog_zero_runs_and_krasikov_barrier_core)
export CollatzAnalytic.PascalRayGreensAndWeightedMellinBarrierCore
  (pascal_ray_greens_function_and_weighted_mellin_barrier_core)
export CollatzAnalytic.RidoutWeylEquidistributionAndDeltaZeroClearanceCore
  (pascal_supermartingale_ridout_delta_zero_clearance_and_weyl_equidistribution_core)
export CollatzAnalytic.ActualBallotTreeWeylEquidistributionCore
  (actual_strict_ballot_tree_weyl_equidistribution_and_fork_annihilation_core)
export CollatzAnalytic.SubexponentialAndLinearDeltaBallotTreeGapCore
  (actual_ballot_tree_subexponential_uniform_vanishing_and_linear_delta_spectral_gap_core)
export CollatzAnalytic.HalfBandwidthLinearDeltaBallotVanishingCore
  (actual_ballot_tree_half_bandwidth_uniform_vanishing_and_interval_peeling_core)
export CollatzAnalytic.UnconditionalTwoAdicTwoLogAndBallotEquidistributionCore
  (unconditional_two_adic_two_log_and_actual_ballot_tree_equidistribution_core)
export CollatzAnalytic.UnconditionalLinearDeltaBallotAndRunPairCore
  (unconditional_bugeaud_laurent_linear_delta_spectral_gap_and_run_pair_core)
export CollatzAnalytic.UnconditionalAdelicDualityAndHighRayBallotCore
  (unconditional_adelic_duality_three_adic_bugeaud_laurent_and_high_ray_core)
export CollatzAnalytic.UnconditionalFullDimensionAdelicPerturbedRayCore
  (unconditional_full_dimension_adelic_perturbed_ray_and_shell_l2_core)
export CollatzAnalytic.UnconditionalUniversalGapAndExponentialDensityOneCore
  (unconditional_universal_gap_and_exponential_density_one_core)
export CollatzAnalytic.UnconditionalZeroDimSpectrumAndBallotExcursionCore
  (unconditional_zero_dim_spectrum_and_ballot_excursion_core)
export CollatzAnalytic.UnconditionalTiltedBallotZeroExceptionAndBiDirRunPairCore
  (unconditional_tilted_ballot_zero_exception_and_bidir_run_pair_core)
export CollatzAnalytic.UnconditionalRealMellinWrapAndCrossAdelicEquidistCore
  (unconditional_real_mellin_wrap_and_cross_adelic_equidist_core)
export CollatzAnalytic.UnconditionalOddProfiniteAndFutureParityEquidistCore
  (unconditional_odd_profinite_and_future_parity_equidist_core)
export CollatzAnalytic.UnconditionalZ3ProfiniteOutputAndReflectionBarrierCore
  (unconditional_z3_profinite_output_and_reflection_barrier_core)
export CollatzAnalytic.UnconditionalTreeExcisionLaplaceMalliavinAndSubshiftCore
  (unconditional_tree_excision_laplace_malliavin_and_subshift_core)
export CollatzSynthesis (tao_remark_1_16_unconditional_natural_density_one)

/-- For every nonperiodic shortcut orbit starting at `x₀ ≥ 1`, the reciprocal power series
`∑ 1 / (iterShortcut n x₀) ^ (19 / 20)` converges with a uniform bound `C` independent of `x₀`. -/
theorem nonperiodic_shortcut_orbit_nineteen_twentieths_summable :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x₀ : ℕ}, 1 ≤ x₀ → Function.Injective (fun n : ℕ => iterShortcut n x₀) →
        Summable (fun n : ℕ => (1 : ℝ) / (iterShortcut n x₀ : ℝ) ^ (19 / 20 : ℝ)) ∧
        ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / (iterShortcut n x₀ : ℝ) ^ (19 / 20 : ℝ) ≤ C :=
  nonperiodic_shortcut_orbit_rpow_summable binaryEntropy_log3_two_lt_nineteen_twentieths

/-- For every fixed `1`-run length `b ≥ 1`, there exists `S₀` such that for all `S ≥ S₀` and every
valid non-subconvergent primitive Christoffel triple `(A, S, c)` (`2^S < 2 * 3^A`), transposing a
leading `1^b 0` / `0 1^b` run yields `(2^S - 3^A) ∤ wordC S w_rot`. -/
theorem one_run_transposition_sturmian_effective_finiteness :
    ∀ b : ℕ, 1 ≤ b → ∃ S₀ : ℕ, ∀ (A S c : ℕ), S₀ ≤ S → 2 ≤ A → A < S → c ≤ S - 2 →
      Nat.Coprime A S → 3 ^ A < 2 ^ S → 2 ^ S < 2 * 3 ^ A →
      let wc : ℕ → Bool := fun k => decide (CollatzAnalytic.NoChristoffelCycles.isMechOne A S c (k % S))
      (((∀ i < b, wc i = true) ∧ wc b = false) →
        ¬ ((2 ^ S - 3 ^ A) ∣ CollatzAnalytic.TwoSwapCutRotation.wordC S
          (CollatzAnalytic.RunTranspositionChristoffelReduction.rotPrefixRight S b wc))) ∧
      ((wc 0 = false ∧ (∀ i : ℕ, 1 ≤ i → i ≤ b → wc i = true)) →
        ¬ ((2 ^ S - 3 ^ A) ∣ CollatzAnalytic.TwoSwapCutRotation.wordC S
          (CollatzAnalytic.RunTranspositionChristoffelReduction.rotPrefixLeft S b wc))) :=
  one_run_transposition_dual_pinch_and_effective_finiteness.2

/-- Every periodic `iterShortcut` orbit with period `S ≥ 1` and minimum `x_min ≥ 1` satisfies the
unconditional Wu `κ = 9` polynomial cap `x_min ≤ (C₉ / 3) * S ^ 10`. -/
theorem shortcut_cycle_kappa9_polynomial_min_bound :
    ∃ C₉ : ℝ, 0 < C₉ ∧
      ∀ S x_min : ℕ, 1 ≤ S → 1 ≤ x_min →
        iterShortcut S x_min = x_min →
        (∀ t : ℕ, x_min ≤ iterShortcut t x_min) →
        (x_min : ℝ) ≤ (C₉ / 3) * (S : ℝ) ^ (10 : ℝ) :=
  shortcut_cycle_kappa9_unconditional_min_cap.1

end UnconditionalFlagships

#print axioms UnconditionalFlagships.christoffelC_closed_form_monomial_mod_cycleDen
#print axioms UnconditionalFlagships.unknot_unique_torus_braid_collatz_cycle
#print axioms UnconditionalFlagships.nonperiodic_shortcut_orbit_nineteen_twentieths_summable
#print axioms UnconditionalFlagships.adjacent_swap_christoffel_effective_finiteness
#print axioms UnconditionalFlagships.one_run_transposition_sturmian_effective_finiteness
#print axioms UnconditionalFlagships.unconditional_gpf_two_pow_sub_three_pow_tendsto_atTop
#print axioms UnconditionalFlagships.linear_form_two_log_kappa9_unconditional
#print axioms UnconditionalFlagships.shortcut_cycle_kappa9_polynomial_min_bound
#print axioms UnconditionalFlagships.parametric_linear_sturmian_defect_poly_box_finiteness
#print axioms UnconditionalFlagships.tao_remark_1_16_unconditional_natural_density_one
#print axioms UnconditionalFlagships.unconditional_linear_horizon_ballot_disjointness_reduction
#print axioms UnconditionalFlagships.zero_wrap_two_prime_reciprocity_and_strict_ballot_carry_sandwich
#print axioms UnconditionalFlagships.foil_minus_infinite_ballot_cone_and_lagarias_punctured_shell_unification
#print axioms UnconditionalFlagships.linear_horizon_twentyone_subshell_extinction_and_power_saving
#print axioms UnconditionalFlagships.sign_asymmetric_transcendental_carryActive_floor_and_foil_cycle_separation
#print axioms UnconditionalFlagships.mirror_shell_reciprocity_three_adic_band_and_top_shell_obstruction
#print axioms UnconditionalFlagships.garner_terras_stopping_time_power_saving_and_sign_duality
#print axioms UnconditionalFlagships.rational_ghost_interior_shell_accumulation_and_target_evacuation
#print axioms UnconditionalFlagships.korec_power_saving_exponent_drop_and_phase_transition
#print axioms UnconditionalFlagships.rational_ghost_topological_density_and_linear_weight_evacuation
#print axioms UnconditionalFlagships.diophantine_ballot_exit_pinch_and_polylog_total_stopping
#print axioms UnconditionalFlagships.shifted_even_defect_valuation_lock_and_subcritical_shell_gap
#print axioms UnconditionalFlagships.glide_peak_excursion_pinch_and_polynomial_orbit_cap
#print axioms UnconditionalFlagships.backward_preimage_half_bit_cap_and_three_adic_phase_lock
#print axioms UnconditionalFlagships.strict_ballot_three_adic_fiber_collapse_and_collision_pinch
#print axioms UnconditionalFlagships.backward_preimage_half_fibonacci_floor_and_bipartite_basin
#print axioms UnconditionalFlagships.divergence_upward_exit_top_sixth_and_frequent_shell_reduction
#print axioms UnconditionalFlagships.supercritical_subhorizon_ghost_evacuation_and_offset_dominance
#print axioms UnconditionalFlagships.shell_shift_near_critical_band_and_bohr_phase_rigidity
#print axioms UnconditionalFlagships.multi_cut_tower_and_bounded_zero_run_ghost_evacuation
#print axioms UnconditionalFlagships.odd_quotient_run_pair_exponential_upward_exit_and_two_block_convolution
#print axioms UnconditionalFlagships.three_block_bohr_zero_wrap_lifting_slab_collinearity_and_linear_zero_run_evacuation
#print axioms UnconditionalFlagships.even_step_ballot_swap_trapezoid_conditioned_supermartingale_and_thinning_bridge
#print axioms UnconditionalFlagships.carry_quotient_unwrap_linear_collision_ballot_monotonicity_and_effective_two_log_core
#print axioms UnconditionalFlagships.farey_lifting_log_concavity_vertex_loud_and_all_freq_thinning_core
#print axioms UnconditionalFlagships.vertical_recurrence_base3_zero_block_two_step_and_corridor_closure_core
#print axioms UnconditionalFlagships.all_frequency_three_regime_k_invariant_and_lattice_collinearity_core
#print axioms UnconditionalFlagships.transducer_pythagorean_twin_gap_k_and_jensen_barrier_core
#print axioms UnconditionalFlagships.coset_cyclotomic_complex_diamond_and_abs_cos_barrier_core
#print axioms UnconditionalFlagships.transfer_operator_coset_amgm_and_spike_barrier_core
#print axioms UnconditionalFlagships.mellin_conductor_shell_and_top_shell_barrier_core
#print axioms UnconditionalFlagships.aperiodic_ballot_reduction_and_arbitrary_k_telescoping_core
#print axioms UnconditionalFlagships.positive_offset_cycle_ballot_exit_and_residue_dictionary_core
#print axioms UnconditionalFlagships.l4_twin_parallelogram_and_single_slice_mellin_clearance_core
#print axioms UnconditionalFlagships.pascal_ray_greens_function_and_weighted_mellin_barrier_core
#print axioms UnconditionalFlagships.pascal_supermartingale_ridout_delta_zero_clearance_and_weyl_equidistribution_core
#print axioms UnconditionalFlagships.actual_strict_ballot_tree_weyl_equidistribution_and_fork_annihilation_core
#print axioms UnconditionalFlagships.unconditional_two_adic_two_log_and_actual_ballot_tree_equidistribution_core
#print axioms UnconditionalFlagships.unconditional_bugeaud_laurent_linear_delta_spectral_gap_and_run_pair_core
#print axioms UnconditionalFlagships.unconditional_adelic_duality_three_adic_bugeaud_laurent_and_high_ray_core
#print axioms UnconditionalFlagships.unconditional_full_dimension_adelic_perturbed_ray_and_shell_l2_core
#print axioms UnconditionalFlagships.unconditional_universal_gap_and_exponential_density_one_core
#print axioms UnconditionalFlagships.unconditional_zero_dim_spectrum_and_ballot_excursion_core
#print axioms UnconditionalFlagships.unconditional_tilted_ballot_zero_exception_and_bidir_run_pair_core
#print axioms UnconditionalFlagships.unconditional_real_mellin_wrap_and_cross_adelic_equidist_core
#print axioms UnconditionalFlagships.unconditional_odd_profinite_and_future_parity_equidist_core
#print axioms UnconditionalFlagships.unconditional_z3_profinite_output_and_reflection_barrier_core
#print axioms UnconditionalFlagships.unconditional_tree_excision_laplace_malliavin_and_subshift_core

-- APAF Bioinformatics | UnconditionalFlagships.lean | Approved | 2026-12-20
