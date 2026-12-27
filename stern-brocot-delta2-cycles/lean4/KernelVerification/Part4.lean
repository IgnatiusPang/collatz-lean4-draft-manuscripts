/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SharpK00PhaseTransitionCore
import CollatzAnalytic.Sharp2DK00K000PhaseTransitionCore
import CollatzAnalytic.UnconditionalBlockCountWuFloorCore
import CollatzAnalytic.KirchhoffOperatorNilpotencyCore
import CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore
import CollatzAnalytic.TruncatedSubshiftKirchhoffCore
import CollatzAnalytic.ConstantValSuperBlockWuFloorCore
import CollatzAnalytic.PeriodicPairFinitenessAndWall2BridgeCore
import CollatzAnalytic.KrasikovMod2bCollapseBase
import CollatzAnalytic.AscRunAllGlideWuFloorAndWall2Core
import CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore
import CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore
import CollatzAnalytic.KrasikovFeketeSpectralCollapseCore
import CollatzAnalytic.ZeroZeroFreeAllPairCycleAndSuperlogCore
import CollatzAnalytic.CyclePeriodAscRunFloorAndOddCZeroZeroFreeCore
import CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore
import CollatzAnalytic.KrasikovBellmanStageOneReachesSeedCore
import CollatzAnalytic.OddCAscRunBallotAndCycleMedianFloorCore
import CollatzAnalytic.KrasikovProfiniteVariationalAndThreadCore
import CollatzAnalytic.OddCBackwardTreeAndTwoPincerCore
import CollatzAnalytic.KrasikovTwoMapWordBridgeAndPrimitiveRootCore
import CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore
import CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore
import CollatzAnalytic.KrasikovHaarMutualSingularityCore
import CollatzAnalytic.KrasikovConvolutionConductorRigidityCore
import CollatzAnalytic.KrasikovWordConservationCycleDecayAndEnergyDivergenceCore
import CollatzAnalytic.KrasikovBellmanPowerScalingCore
import CollatzAnalytic.KrasikovStrictSubadditivityDefectCore
import CollatzAnalytic.KrasikovFiniteLevelStrictGapCore
import CollatzAnalytic.KrasikovHaarLogRatioConservationAndTvDefectCore
import CollatzAnalytic.KrasikovGeneralWeightLogRatioAndSizeBiasedCore
import CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapLawAndFiberSandwichCore
import CollatzAnalytic.KrasikovBellmanMultiScaleTowerAndSpreadExponentCore
import CollatzAnalytic.KrasikovBellmanKakutaniCornerExplosionAndSyracuseRatioCore
import CollatzAnalytic.KrasikovBellmanDoobQuotientAndStepRatioMonotonicityCore
import CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore
import CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore
import CollatzAnalytic.KrasikovDoobRankOneMixingAndDirichletEnergyCore
import CollatzAnalytic.KrasikovDoobTowerNilpotencyAndPolicyKLCore
import CollatzAnalytic.KrasikovDoobAdjointDonskerVaradhanAndFiberSummabilityCore
import CollatzAnalytic.KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore
import CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore
import CollatzAnalytic.KrasikovUltrametricMuckenhouptAndOdometerCv0Core
import CollatzAnalytic.KrasikovRank1PullbackJensenNoGoAndKPDualityCore
import CollatzAnalytic.KrasikovSharpJensenDefectAndShellConservationCore
import CollatzAnalytic.BellmanHellmannFeynmanGreenKubo
import CollatzAnalytic.KrasikovBellmanTropicalMpgMonotonicity
import CollatzAnalytic.KrasikovFiniteAlphaDoubleShiftReduction
import CollatzAnalytic.KrasikovConductorFourierCocycleBase
import CollatzAnalytic.KrasikovMartingaleSublevelIntersection
import CollatzAnalytic.KrasikovSubexpMinToQ1Bridge
import CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore
import CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Core
import CollatzAnalytic.KrasikovPoleConditionalEntropyFloorCore
import CollatzAnalytic.KrasikovHalvingChainEntryBandCore
import CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftCore
import CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceCore
import CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxCore
import CollatzAnalytic.KrasikovEntryBandSchurAndWrapStepCore
import CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapCore
import CollatzAnalytic.KrasikovAffineCarryRotationAndPoleNoGoCore
import CollatzAnalytic.KrasikovCappedRatioAndHotPoleStepExclusionCore
import CollatzAnalytic.KrasikovFibreEntropyAndTailShiftCore
import CollatzAnalytic.KrasikovOpenStripMomentsAndSubUnitNoGoCore
import CollatzAnalytic.KrasikovRelFibreMonotonicityAndModP2PrefixTaxCore
import CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityCore
import CollatzAnalytic.FixedSumSuffixConvolutionAndCharSpectrumNoGoCore
import CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichCore
import CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore
import CollatzAnalytic.KrasikovTruncatedBellmanZeroClosureAndFixedPointCapCore
import CollatzAnalytic.SumsetAvoidanceEquipartitionAndCarryWordCollapseCore
import CollatzAnalytic.KrasikovConstantPolicyFixedPointRigidityCore
import CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore
import CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore
import CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFCore
import CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenCore
import CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationCore
import CollatzAnalytic.KrasikovCarrySplitConvolutionAndPigeonholeCeilingCore
import CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore
import CollatzAnalytic.KrasikovRank1ProductMeasureRStepDVBoundCore
import CollatzAnalytic.KrasikovMultiBranchNegMomentDecorrelationAMGMCore
import CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeCore
import CollatzAnalytic.KrasikovPoleCappedOdometerFejerDiscrepancyCore
import CollatzAnalytic.KrasikovBridgedPathEntropyAndGibbsDualCore

/-!
# End-to-End Lean 4 Kernel Verification (`KernelVerification.Part4`)

Frozen strict-ballot phase-transition, zero-axiom block-count / super-block / `ascRunCount`
Wu-floor exclusion, `1`-pair Pillai finiteness, `3`-adic Kirchhoff, and Krasikov-Lagarias
MDP lift duality / `mod 2^b` collapse declarations:
- `#620` (`SharpK00PhaseTransitionCore`),
- `#621` (`Sharp2DK00K000PhaseTransitionCore`),
- `#622` (`UnconditionalBlockCountWuFloorCore`),
- `#623` (`KirchhoffOperatorNilpotencyCore`),
- `#624` (`ParametricKirchhoffPhaseTransitionCore`),
- `#626` (`TruncatedSubshiftKirchhoffCore`),
- `#632` (`ConstantValSuperBlockWuFloorCore`),
- `#633` (`PeriodicPairFinitenessAndWall2BridgeCore`),
- `#634` (`KrasikovMod2bCollapseBase`),
- `#635` (`AscRunAllGlideWuFloorAndWall2Core`),
- `#636` (`KrasikovTelescopingAndSyracuseFloorBridgeCore`),
- `#637` (`CycleAscRunWuFloorAndSuperBlockSchlickeweiCore`),
- `#638` (`KrasikovFeketeSpectralCollapseCore`), and
- `#639` (`ZeroZeroFreeAllPairCycleAndSuperlogCore`),
- `#640` (`CyclePeriodAscRunFloorAndOddCZeroZeroFreeCore`),
- `#641` (`KrasikovPowerMeanCappedEscapeAndP3MartingaleCore`), and
- `#643` (`KrasikovBellmanStageOneReachesSeedCore`),
- `#644` (`OddCAscRunBallotAndCycleMedianFloorCore`),
- `#645` (`KrasikovProfiniteVariationalAndThreadCore`),
- `#646` (`OddCBackwardTreeAndTwoPincerCore`), and
- `#647` (`KrasikovTwoMapWordBridgeAndPrimitiveRootCore`),
- `#648` (`KrasikovTwoMapCyclicPositivityAndEntropyCore`),
- `#649` (`KrasikovPrimeDichotomyAndHaarSeparationCore`), and
- `#650` (`KrasikovHaarMutualSingularityCore`),
- `#651` (`KrasikovConvolutionConductorRigidityCore`), and
- `#652` (`KrasikovWordConservationCycleDecayAndEnergyDivergenceCore`),
- `#653` (`KrasikovBellmanPowerScalingCore`), and
- `#654` (`KrasikovStrictSubadditivityDefectCore`), and
- `#655` (`KrasikovFiniteLevelStrictGapCore`), and
- `#656` (`KrasikovHaarLogRatioConservationAndTvDefectCore`), and
- `#657` (`KrasikovGeneralWeightLogRatioAndSizeBiasedCore`), and
- `#658` (`KrasikovBellmanEigenvectorTwoMapLawAndFiberSandwichCore`), and
- `#659` (`KrasikovBellmanMultiScaleTowerAndSpreadExponentCore`), and
- `#660` (`KrasikovBellmanKakutaniCornerExplosionAndSyracuseRatioCore`),
- `#661` (`KrasikovBellmanDoobQuotientAndStepRatioMonotonicityCore`),
- `#662` (`KrasikovBellmanMartingaleQuotientAndL2EnergyCore`), and
- `#663` (`KrasikovOperatorL2SandwichAndDoobKLConvergenceCore`), and
- `#664` (`KrasikovDoobRankOneMixingAndDirichletEnergyCore`), and
- `#665` (`KrasikovDoobTowerNilpotencyAndPolicyKLCore`), and
- `#666` (`KrasikovDoobAdjointDonskerVaradhanAndFiberSummabilityCore`), and
- `#667` (`KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore`), and
- `#668` (`KrasikovNegativeMomentElevationAndBootstrapCore`), and
- `#669` (`KrasikovUltrametricMuckenhouptAndOdometerCv0Core`), and
- `#670` (`KrasikovRank1PullbackJensenNoGoAndKPDualityCore`), and
- `#671` (`KrasikovSharpJensenDefectAndShellConservationCore`), and
- `#672` (`BellmanHellmannFeynmanGreenKubo`), and
- `#673` (`KrasikovBellmanTropicalMpgMonotonicity` + `KrasikovFiniteAlphaDoubleShiftReduction`), and
- `#674` (`KrasikovConductorFourierCocycleBase`), and
- `#675` (`KrasikovMartingaleSublevelIntersection`), and
- `#676` (`KrasikovSubexpMinToQ1Bridge`), and
- `#677` (`KrasikovSpineTiltInvarianceAndBulkDecouplingCore`), and
- `#678` (`KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Core`), and
- `#679` (`KrasikovPoleConditionalEntropyFloorCore`), and
- `#680` (`KrasikovHalvingChainEntryBandCore`), and
- `#681` (`KrasikovCoveringEntropyAndMinSumShiftCore`), and
- `#682` (`KrasikovEntryBandBellmanConeInvarianceCore`), and
- `#683` (`KrasikovEntryBandDualMeasureAndMinmaxCore`), and
- `#684` (`KrasikovEntryBandSchurAndWrapStepCore`), and
- `#685` (`KrasikovOdometerShellAndHenselOverlapCore`), and
- `#686` (`KrasikovAffineCarryRotationAndPoleNoGoCore`), and
- `#687` (`KrasikovCappedRatioAndHotPoleStepExclusionCore`), and
- `#688` (`KrasikovFibreEntropyAndTailShiftCore`), and
- `#689` (`KrasikovOpenStripMomentsAndSubUnitNoGoCore`), and
- `#690` (`KrasikovRelFibreMonotonicityAndModP2PrefixTaxCore`), and
- `#691` (`SyracuseLocalSwapCongruenceAndMultShellIdentityCore`), and
- `#692` (`FixedSumSuffixConvolutionAndCharSpectrumNoGoCore`), and
- `#693` (`KrasikovTruncationTailShiftAndSandwichCore`), and
- `#694` (`KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore`), and
- `#695` (`KrasikovTruncatedBellmanZeroClosureAndFixedPointCapCore`), and
- `#696` (`SumsetAvoidanceEquipartitionAndCarryWordCollapseCore`), and
- `#697` (`KrasikovConstantPolicyFixedPointRigidityCore`), and
- `#698` (`KrasikovDoobDVKSAndModP2RowSumCore`), and
- `#699` (`KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore`), and
- `#700` (`KrasikovDelayedControlPercolationAndFeynmanKacCGFCore`), and
- `#701` (`KrasikovUniformTwistedNilpotencyAndUntiltedJensenCore`), and
- `#702` (`KrasikovSelfConvProjectionAndCharFactorisationCore`), and
- `#703` (`KrasikovCarrySplitConvolutionAndPigeonholeCeilingCore`), and
- `#704` (`KrasikovColdSublevelLegendreAndSB677BinomialCore`), and
- `#705` (`KrasikovRank1ProductMeasureRStepDVBoundCore`), and
- `#706` (`KrasikovMultiBranchNegMomentDecorrelationAMGMCore`), and
- `#707` (`KrasikovFullPeriodOdometerColdRunEscapeCore`), and
- `#708` (`KrasikovPoleCappedOdometerFejerDiscrepancyCore`), and
- `#709` (`KrasikovBridgedPathEntropyAndGibbsDualCore`).
-/

-- Sharp Two-Sided k_00 Phase Transition (#620)
#check @CollatzAnalytic.SharpK00PhaseTransitionCore.sharp_k00_phase_transition_subcritical_and_converse
#print axioms CollatzAnalytic.SharpK00PhaseTransitionCore.sharp_k00_phase_transition_subcritical_and_converse

-- Sharp 2D (k_00, k_000) Phase-Transition Frontier (#621)
#check @CollatzAnalytic.Sharp2DK00K000PhaseTransitionCore.sharp_2d_k00_k000_phase_transition_subcritical_and_converse
#print axioms CollatzAnalytic.Sharp2DK00K000PhaseTransitionCore.sharp_2d_k00_k000_phase_transition_subcritical_and_converse

-- Unconditional 0-Axiom Block-Count Subclass Upgrade of #598 (#622)
#check @CollatzAnalytic.UnconditionalBlockCountWuFloorCore.unconditional_blockcount_wu_floor_and_sublog_598_upgrade_core
#print axioms CollatzAnalytic.UnconditionalBlockCountWuFloorCore.unconditional_blockcount_wu_floor_and_sublog_598_upgrade_core

-- Universal r-Step Rank-1 Nilpotency, Odd-c Conjugacy, & #389 Bridge (#623)
#check @CollatzAnalytic.KirchhoffOperatorNilpotencyCore.kirchhoff_operator_universal_nilpotency_conjugacy_and_tower_bridge_core
#print axioms CollatzAnalytic.KirchhoffOperatorNilpotencyCore.kirchhoff_operator_universal_nilpotency_conjugacy_and_tower_bridge_core

-- All-s Parametric 3-Adic Kirchhoff Operator, Odd-c #421 Transfer, & Kakutani Threshold (#624)
#check @CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore.parametric_kirchhoff_nilpotency_lp_odd_c_transfer_and_kakutani_threshold_core
#print axioms CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore.parametric_kirchhoff_nilpotency_lp_odd_c_transfer_and_kakutani_threshold_core

-- Truncated 0^A-Free Subshift Kirchhoff Operator & Volume-Obstruction Dichotomy (#626)
#check @CollatzAnalytic.TruncatedSubshiftKirchhoffCore.truncated_subshift_kirchhoff_nilpotency_and_volume_obstruction_core
#print axioms CollatzAnalytic.TruncatedSubshiftKirchhoffCore.truncated_subshift_kirchhoff_nilpotency_and_volume_obstruction_core

-- All-(L, M) 1-Pair 00-Free Cycle Finiteness & Constant-Valuation Super-Block Upgrade (#632)
#check @CollatzAnalytic.ConstantValSuperBlockWuFloorCore.one_pair_pillai_finiteness_and_constant_val_superblock_wu_floor_core
#print axioms CollatzAnalytic.ConstantValSuperBlockWuFloorCore.one_pair_pillai_finiteness_and_constant_val_superblock_wu_floor_core

-- Arbitrary-Period Rational-Centre Cycle Finiteness, All-v Recurrence, & Wall-2 Bridge (#633)
#check @CollatzAnalytic.PeriodicPairFinitenessAndWall2BridgeCore.general_periodic_pair_finiteness_and_wall2_suffix_min_blockcount_core
#print axioms CollatzAnalytic.PeriodicPairFinitenessAndWall2BridgeCore.general_periodic_pair_finiteness_and_wall2_suffix_min_blockcount_core

-- Krasikov-Lagarias MDP Lift Duality & Universal mod 2^b Collapse (#634)
#check @CollatzAnalytic.KrasikovMod2bCollapseBase.krasikov_lagarias_mdp_lift_duality_and_mod2b_collapse_core
#print axioms CollatzAnalytic.KrasikovMod2bCollapseBase.krasikov_lagarias_mdp_lift_duality_and_mod2b_collapse_core

-- All-u=1-Glide ascRunCount Wu-Floor Upgrade & Wall-2 #541 Bridge (#635)
#check @CollatzAnalytic.AscRunAllGlideWuFloorAndWall2Core.asc_run_all_glide_wu_floor_separation_and_wall2_bridge_core
#print axioms CollatzAnalytic.AscRunAllGlideWuFloorAndWall2Core.asc_run_all_glide_wu_floor_separation_and_wall2_bridge_core

-- Multi-Scale Telescoping T_lift, Syracuse Density Floor, & Real Dual Reach Bridge (#636)
#check @CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore.krasikov_telescoping_syracuse_floor_and_reach_bridge_core
#print axioms CollatzAnalytic.KrasikovTelescopingAndSyracuseFloorBridgeCore.krasikov_telescoping_syracuse_floor_and_reach_bridge_core

-- FrontierCycleWitness ascRunCount Wu Floor & 00-Free Super-Block Schlickewei Upgrade (#637)
#check @CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore.frontier_cycle_asc_run_wu_floor_and_superblock_schlickewei_core
#print axioms CollatzAnalytic.CycleAscRunWuFloorAndSuperBlockSchlickeweiCore.frontier_cycle_asc_run_wu_floor_and_superblock_schlickewei_core

-- Fekete Krasikov Spectral Collapse & Non-Wiener Q_B Log-Jensen Escape Bridge (#638)
#check @CollatzAnalytic.KrasikovFeketeSpectralCollapseCore.krasikov_fekete_spectral_collapse_and_jensen_escape_core
#print axioms CollatzAnalytic.KrasikovFeketeSpectralCollapseCore.krasikov_fekete_spectral_collapse_and_jensen_escape_core

-- All-d 00-Free Positive Cycle Wu kappa=9 Height Bound & Conditional #598 Finiteness (#639)
#check @CollatzAnalytic.ZeroZeroFreeAllPairCycleAndSuperlogCore.zero_zero_free_all_pair_cycle_finiteness_and_superlog_core
#print axioms CollatzAnalytic.ZeroZeroFreeAllPairCycleAndSuperlogCore.zero_zero_free_all_pair_cycle_finiteness_and_superlog_core

-- Universal Cycle Period ascRunCount Floor & Odd-c All-d 00-Free Finiteness (#640)
#check @CollatzAnalytic.CyclePeriodAscRunFloorAndOddCZeroZeroFreeCore.cycle_period_ascRun_floor_and_odd_c_zeroZeroFree_core
#print axioms CollatzAnalytic.CyclePeriodAscRunFloorAndOddCZeroZeroFreeCore.cycle_period_ascRun_floor_and_odd_c_zeroZeroFree_core

-- Power-Mean & Spike-Capped Fekete Escape, Concrete p=3 Martingale, & 3-Adic Anti-Starvation (#641)
#check @CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore.krasikov_power_mean_capped_escape_and_p3_martingale_core
#print axioms CollatzAnalytic.KrasikovPowerMeanCappedEscapeAndP3MartingaleCore.krasikov_power_mean_capped_escape_and_p3_martingale_core

-- Krasikov-Bellman-Fekete Spectral Equivalence, Log-Convexity, Policy Upper Bound, & Stage-1 Bridge (#643)
#check @CollatzAnalytic.KrasikovBellmanStageOneReachesSeedCore.krasikov_bellman_spectral_equiv_and_stage_one_bridge_core
#print axioms CollatzAnalytic.KrasikovBellmanStageOneReachesSeedCore.krasikov_bellman_spectral_equiv_and_stage_one_bridge_core

-- Universal Odd-c ascRunCount Strict-Ballot Exclusion & Cycle-Period Floor (#644)
#check @CollatzAnalytic.OddCAscRunBallotAndCycleMedianFloorCore.odd_c_ascRun_ballot_exclusion_and_cycle_median_floor_core
#print axioms CollatzAnalytic.OddCAscRunBallotAndCycleMedianFloorCore.odd_c_ascRun_ballot_exclusion_and_cycle_median_floor_core

-- Profinite Variational Continuity & Realising p-Adic Unit Thread (#645)
#check @CollatzAnalytic.KrasikovProfiniteVariationalAndThreadCore.krasikov_profinite_variational_continuity_and_thread_core
#print axioms CollatzAnalytic.KrasikovProfiniteVariationalAndThreadCore.krasikov_profinite_variational_continuity_and_thread_core

-- Universal Odd-c Backward-Tree Krasikov Growth, 3x+5 Basins, & Two-Pincer Closure (#646)
#check @CollatzAnalytic.OddCBackwardTreeAndTwoPincerCore.odd_c_backward_tree_krasikov_and_two_pincer_core
#print axioms CollatzAnalytic.OddCBackwardTreeAndTwoPincerCore.odd_c_backward_tree_krasikov_and_two_pincer_core

-- Two-Map Forward-Collatz Profinite Transfer, Parity-Word Expansion, & Artin Primitive-Root Iff (#647)
#check @CollatzAnalytic.KrasikovTwoMapWordBridgeAndPrimitiveRootCore.krasikov_two_map_collatz_transfer_word_bridge_and_primitive_root_core
#print axioms CollatzAnalytic.KrasikovTwoMapWordBridgeAndPrimitiveRootCore.krasikov_two_map_collatz_transfer_word_bridge_and_primitive_root_core

-- Two-Map Transfer Level-2 Cylinder Cap, div2-Closed Support, & Cyclic Log-Product (#648)
#check @CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore.krasikov_two_map_cyclic_support_level2_cap_and_log_prod_core
#print axioms CollatzAnalytic.KrasikovTwoMapCyclicPositivityAndEntropyCore.krasikov_two_map_cyclic_support_level2_cap_and_log_prod_core

-- Odd-Prime Sub-Unit Dichotomy, Exact Zero-Slack Eigenmeasure, & p = 3 Haar Separation (#649)
#check @CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore.krasikov_prime_dichotomy_exact_eigenmeasure_and_haar_separation_core
#print axioms CollatzAnalytic.KrasikovPrimeDichotomyAndHaarSeparationCore.krasikov_prime_dichotomy_exact_eigenmeasure_and_haar_separation_core

-- Kahane-Peyriere Freezing, Exact KL/JS Rigidity, & Complete Haar Mutual Singularity (#650)
#check @CollatzAnalytic.KrasikovHaarMutualSingularityCore.krasikov_kahane_peyriere_kl_rigidity_and_mutual_singularity_core
#print axioms CollatzAnalytic.KrasikovHaarMutualSingularityCore.krasikov_kahane_peyriere_kl_rigidity_and_mutual_singularity_core

-- Multiplicative Convolution, Dirichlet Envelope, Conductor-Shift Nilpotency, & Primitive Cascade (#651)
#check @CollatzAnalytic.KrasikovConvolutionConductorRigidityCore.krasikov_convolution_dirichlet_envelope_and_conductor_shift_core
#print axioms CollatzAnalytic.KrasikovConvolutionConductorRigidityCore.krasikov_convolution_dirichlet_envelope_and_conductor_shift_core

-- Parity-Word Conservation, p-Adic Cycle Decay, Kakutani Suppression, & Energy Divergence (#652)
#check @CollatzAnalytic.KrasikovWordConservationCycleDecayAndEnergyDivergenceCore.krasikov_word_conservation_cycle_decay_and_energy_divergence_core
#print axioms CollatzAnalytic.KrasikovWordConservationCycleDecayAndEnergyDivergenceCore.krasikov_word_conservation_cycle_decay_and_energy_divergence_core

-- Krasikov-Bellman-Fekete Power Scaling & Non-Strict Endpoint Transfer (#653)
#check @CollatzAnalytic.KrasikovBellmanPowerScalingCore.krasikov_bellman_power_scaling_core
#print axioms CollatzAnalytic.KrasikovBellmanPowerScalingCore.krasikov_bellman_power_scaling_core

-- Strict Two-Map Subadditivity Defect & Two-Root Phase Core (#654)
#check @CollatzAnalytic.KrasikovStrictSubadditivityDefectCore.krasikov_strict_subadditivity_defect_and_two_root_core
#print axioms CollatzAnalytic.KrasikovStrictSubadditivityDefectCore.krasikov_strict_subadditivity_defect_and_two_root_core

-- Finite-Level Policy + Defect Identity & Strict Bellman Power Scaling (#655)
#check @CollatzAnalytic.KrasikovFiniteLevelStrictGapCore.krasikov_finite_level_strict_gap_and_policy_defect_core
#print axioms CollatzAnalytic.KrasikovFiniteLevelStrictGapCore.krasikov_finite_level_strict_gap_and_policy_defect_core

-- Universal Haar Log-Ratio Conservation, TV-to-Defect Floor & Prime Cutoff (#656)
#check @CollatzAnalytic.KrasikovHaarLogRatioConservationAndTvDefectCore.krasikov_haar_log_ratio_conservation_and_tv_defect_core
#print axioms CollatzAnalytic.KrasikovHaarLogRatioConservationAndTvDefectCore.krasikov_haar_log_ratio_conservation_and_tv_defect_core

-- General-Weight Log-Ratio Master Identity, Zero-TV Defect Floor & Size-Biased π₁ Core (#657)
#check @CollatzAnalytic.KrasikovGeneralWeightLogRatioAndSizeBiasedCore.krasikov_general_weight_log_ratio_and_size_biased_core
#print axioms CollatzAnalytic.KrasikovGeneralWeightLogRatioAndSizeBiasedCore.krasikov_general_weight_log_ratio_and_size_biased_core

-- Nonlinear Bellman Eigenvector Two-Map Law, Shell Reduction & Fiber Sandwich (#658)
#check @CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapLawAndFiberSandwichCore.krasikov_bellman_eigenvector_two_map_law_and_fiber_sandwich_core
#print axioms CollatzAnalytic.KrasikovBellmanEigenvectorTwoMapLawAndFiberSandwichCore.krasikov_bellman_eigenvector_two_map_law_and_fiber_sandwich_core

-- Multi-Scale Cylinder Tower, Green's Sandwich & Sub-Exponential Spread Criterion (#659)
#check @CollatzAnalytic.KrasikovBellmanMultiScaleTowerAndSpreadExponentCore.krasikov_bellman_multiscale_tower_and_spread_exponent_core
#print axioms CollatzAnalytic.KrasikovBellmanMultiScaleTowerAndSpreadExponentCore.krasikov_bellman_multiscale_tower_and_spread_exponent_core

-- Kakutani Corner Spread Explosion (DE-0377) & Syracuse Quotient Sharpness (#660)
#check @CollatzAnalytic.KrasikovBellmanKakutaniCornerExplosionAndSyracuseRatioCore.krasikov_bellman_kakutani_corner_explosion_and_syracuse_ratio_core
#print axioms CollatzAnalytic.KrasikovBellmanKakutaniCornerExplosionAndSyracuseRatioCore.krasikov_bellman_kakutani_corner_explosion_and_syracuse_ratio_core

-- Doob h-Transform Desingularised Bellman Quotient & Step-Ratio Monotonicity (#661)
#check @CollatzAnalytic.KrasikovBellmanDoobQuotientAndStepRatioMonotonicityCore.krasikov_bellman_doob_quotient_and_step_ratio_monotonicity_core
#print axioms CollatzAnalytic.KrasikovBellmanDoobQuotientAndStepRatioMonotonicityCore.krasikov_bellman_doob_quotient_and_step_ratio_monotonicity_core

-- Universal Stationary Martingale Doob Quotient, Strict Sub-Unit Pinch & L² Dichotomy (#662)
#check @CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore.krasikov_bellman_martingale_quotient_and_l2_energy_core
#print axioms CollatzAnalytic.KrasikovBellmanMartingaleQuotientAndL2EnergyCore.krasikov_bellman_martingale_quotient_and_l2_energy_core

-- Two-Sided L² Operator Sandwich, Doob Markov Contraction & KL Convergence (#663)
#check @CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore.krasikov_operator_l2_sandwich_and_doob_kl_convergence_core
#print axioms CollatzAnalytic.KrasikovOperatorL2SandwichAndDoobKLConvergenceCore.krasikov_operator_l2_sandwich_and_doob_kl_convergence_core

-- Rank-1 Fiber-Average Mixing, Quotient Ceiling, Dirichlet Energy & Pinsker KL (#664)
#check @CollatzAnalytic.KrasikovDoobRankOneMixingAndDirichletEnergyCore.krasikov_doob_rank_one_mixing_and_dirichlet_energy_core
#print axioms CollatzAnalytic.KrasikovDoobRankOneMixingAndDirichletEnergyCore.krasikov_doob_rank_one_mixing_and_dirichlet_energy_core

-- Doob Tower Intertwining, Rank-1 Nilpotency, Reversed-Kernel Policy KL & Renyi Ceiling (#665)
#check @CollatzAnalytic.KrasikovDoobTowerNilpotencyAndPolicyKLCore.krasikov_doob_tower_nilpotency_and_policy_kl_core
#print axioms CollatzAnalytic.KrasikovDoobTowerNilpotencyAndPolicyKLCore.krasikov_doob_tower_nilpotency_and_policy_kl_core

-- Doob Adjoint Reverse Projection, Zero-Gap Donsker-Varadhan & All-Policy Fiber Summability (#666)
#check @CollatzAnalytic.KrasikovDoobAdjointDonskerVaradhanAndFiberSummabilityCore.krasikov_doob_adjoint_donsker_varadhan_and_fiber_summability_core
#print axioms CollatzAnalytic.KrasikovDoobAdjointDonskerVaradhanAndFiberSummabilityCore.krasikov_doob_adjoint_donsker_varadhan_and_fiber_summability_core

-- Truncated-Geometric Kernel Laws & Thermodynamic Free-Energy Core (#667)
#check @CollatzAnalytic.KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore.krasikov_doob_geometric_kernel_and_thermodynamic_free_energy_core
#print axioms CollatzAnalytic.KrasikovDoobGeometricKernelAndThermodynamicFreeEnergyCore.krasikov_doob_geometric_kernel_and_thermodynamic_free_energy_core

-- Full-Wrap Policy Independence, Odometer Isometry, Martingale Orthogonality & Negative-Moment Elevation (#668)
#check @CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore.krasikov_odometer_martingale_orthogonality_and_negative_moment_elevation_core
#print axioms CollatzAnalytic.KrasikovNegativeMomentElevationAndBootstrapCore.krasikov_odometer_martingale_orthogonality_and_negative_moment_elevation_core

-- Ultrametric Tree-Doubling, Convex Domination, Coifman-Fefferman, (CV_0), (WD_eps) & Odometer Annihilation (#669)
#check @CollatzAnalytic.KrasikovUltrametricMuckenhouptAndOdometerCv0Core.krasikov_ultrametric_muckenhoupt_coifman_fefferman_and_cv0_core
#print axioms CollatzAnalytic.KrasikovUltrametricMuckenhouptAndOdometerCv0Core.krasikov_ultrametric_muckenhoupt_coifman_fefferman_and_cv0_core

-- Rank-1 Odometer Pullback, Pure-Jensen No-Go, Kahane-Peyrière Duality & Frozen Separator (#670)
#check @CollatzAnalytic.KrasikovRank1PullbackJensenNoGoAndKPDualityCore.krasikov_rank1_odometer_pullback_jensen_nogo_and_kp_duality
#print axioms CollatzAnalytic.KrasikovRank1PullbackJensenNoGoAndKPDualityCore.krasikov_rank1_odometer_pullback_jensen_nogo_and_kp_duality

-- All-α Tree-Doubling, Parametric Coifman-Fefferman, Sharp Jensen Defect & Shell Conservation (#671)
#check @CollatzAnalytic.KrasikovSharpJensenDefectAndShellConservationCore.krasikov_all_alpha_cf_shell_conservation_and_sharp_jensen_defect
#print axioms CollatzAnalytic.KrasikovSharpJensenDefectAndShellConservationCore.krasikov_all_alpha_cf_shell_conservation_and_sharp_jensen_defect

-- Policy-Fixed Hellmann-Feynman, Green-Kubo, Kipnis-Varadhan Poisson-Martingale, & Odometer Conservation (#672)
#check @CollatzAnalytic.BellmanHellmannFeynmanGreenKubo.bellman_hellmann_feynman_green_kubo_poisson_core
#print axioms CollatzAnalytic.BellmanHellmannFeynmanGreenKubo.bellman_hellmann_feynman_green_kubo_poisson_core

-- Tropical Max-Min MPG Monotonicity & Finite-α Double-Shift Reduction (#673)
#check @CollatzAnalytic.KrasikovFiniteAlphaDoubleShiftReduction.krasikov_tropical_mpg_monotonicity_and_double_shift_core
#print axioms CollatzAnalytic.KrasikovFiniteAlphaDoubleShiftReduction.krasikov_tropical_mpg_monotonicity_and_double_shift_core

-- Conductor-Raising Additive Fourier Cocycle, LTE Phase Cancellation, & L^s Derivative (#674)
#check @CollatzAnalytic.KrasikovConductorFourierCocycleBase.krasikov_conductor_fourier_cocycle_base_core
#print axioms CollatzAnalytic.KrasikovConductorFourierCocycleBase.krasikov_conductor_fourier_cocycle_base_core

-- Martingale Simultaneous Sublevel-Set Intersection & c_min-Slack Covering Bounds (#675)
#check @CollatzAnalytic.KrasikovMartingaleSublevelIntersection.krasikov_martingale_sublevel_intersection_core
#print axioms CollatzAnalytic.KrasikovMartingaleSublevelIntersection.krasikov_martingale_sublevel_intersection_core

-- Subexponential & Polynomial Minimum to Q1 Bridge (#676)
#check @CollatzAnalytic.KrasikovSubexpMinToQ1Bridge.krasikov_subexp_min_to_q1_bridge_core
#print axioms CollatzAnalytic.KrasikovSubexpMinToQ1Bridge.krasikov_subexp_min_to_q1_bridge_core

-- Spine-Tilt Renewal Invariance & Bulk-vs-Negative-Moment Decoupling (#677)
#check @CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore.krasikov_spine_tilt_invariance_and_bulk_decoupling_core
#print axioms CollatzAnalytic.KrasikovSpineTiltInvarianceAndBulkDecouplingCore.krasikov_spine_tilt_invariance_and_bulk_decoupling_core

-- Additive-Block Convolution, DE-0485 Parseval Floor, & Multi-Factor Q1 Reduction (#678)
#check @CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Core.krasikov_additive_block_convolution_and_multi_factor_q1_core
#print axioms CollatzAnalytic.KrasikovAdditiveBlockConvolutionAndMultiFactorQ1Core.krasikov_additive_block_convolution_and_multi_factor_q1_core

-- Cramer-Kakutani Pole-Conditional Digit-Entropy Floor (#679)
#check @CollatzAnalytic.KrasikovPoleConditionalEntropyFloorCore.krasikov_pole_conditional_entropy_floor_core
#print axioms CollatzAnalytic.KrasikovPoleConditionalEntropyFloorCore.krasikov_pole_conditional_entropy_floor_core

-- Halving-Chain Entry-Band Confinement & 2-Power Scaling Invariance (#680)
#check @CollatzAnalytic.KrasikovHalvingChainEntryBandCore.krasikov_halving_chain_entry_band_core
#print axioms CollatzAnalytic.KrasikovHalvingChainEntryBandCore.krasikov_halving_chain_entry_band_core

-- Binomial Covering Entropy Floor, S_min_X Shift & Non-Wieferich x_last (#681)
#check @CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftCore.krasikov_covering_entropy_and_min_sum_shift_core
#print axioms CollatzAnalytic.KrasikovCoveringEntropyAndMinSumShiftCore.krasikov_covering_entropy_and_min_sum_shift_core

-- Entry-Band Bellman Cone Invariance & Exact (p - 1)x Spectral Compression (#682)
#check @CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceCore.krasikov_entry_band_bellman_cone_invariance_core
#print axioms CollatzAnalytic.KrasikovEntryBandBellmanConeInvarianceCore.krasikov_entry_band_bellman_cone_invariance_core

-- Entry-Band Collatz-Wielandt Duality, Dual Measures, Iterated Cone Bounds & Doob Halving Invariance (#683)
#check @CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxCore.krasikov_entry_band_dual_measure_and_minmax_core
#print axioms CollatzAnalytic.KrasikovEntryBandDualMeasureAndMinmaxCore.krasikov_entry_band_dual_measure_and_minmax_core

-- Entry-Band Finite-Set & Single-Pole Schur Reduction & Wrap-Step Lift-Branch Ratio Identity (#684)
#check @CollatzAnalytic.KrasikovEntryBandSchurAndWrapStepCore.krasikov_entry_band_schur_and_wrap_step_core
#print axioms CollatzAnalytic.KrasikovEntryBandSchurAndWrapStepCore.krasikov_entry_band_schur_and_wrap_step_core

-- Odometer-Shell Exclusion, Hensel d-Shift Overlap, S_min Lipschitz & Upper Local Dimension (#685)
#check @CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapCore.krasikov_odometer_shell_and_hensel_overlap_core
#print axioms CollatzAnalytic.KrasikovOdometerShellAndHenselOverlapCore.krasikov_odometer_shell_and_hensel_overlap_core

-- Affine Carry-Rotation Disintegration & 1^L Kakutani Pole No-Go (#686)
#check @CollatzAnalytic.KrasikovAffineCarryRotationAndPoleNoGoCore.krasikov_affine_carry_rotation_and_pole_nogo_core
#print axioms CollatzAnalytic.KrasikovAffineCarryRotationAndPoleNoGoCore.krasikov_affine_carry_rotation_and_pole_nogo_core

-- Capped Step-Ratio Reduction & Hot-Pole Uncapped Exclusion (#687)
#check @CollatzAnalytic.KrasikovCappedRatioAndHotPoleStepExclusionCore.krasikov_capped_ratio_and_hot_pole_step_exclusion_core
#print axioms CollatzAnalytic.KrasikovCappedRatioAndHotPoleStepExclusionCore.krasikov_capped_ratio_and_hot_pole_step_exclusion_core

-- Fibre Word Entropy, Short-Sum Floor & Non-Wieferich Tail-Shift Carry Bounds (#688)
#check @CollatzAnalytic.KrasikovFibreEntropyAndTailShiftCore.krasikov_fibre_entropy_and_tail_shift_core
#print axioms CollatzAnalytic.KrasikovFibreEntropyAndTailShiftCore.krasikov_fibre_entropy_and_tail_shift_core

-- Open-Strip Moments, r_crit Bifurcation, & Multi-Step Sub-Unit L^q No-Go (#689)
#check @CollatzAnalytic.KrasikovOpenStripMomentsAndSubUnitNoGoCore.krasikov_open_strip_moments_and_sub_unit_nogo_core
#print axioms CollatzAnalytic.KrasikovOpenStripMomentsAndSubUnitNoGoCore.krasikov_open_strip_moments_and_sub_unit_nogo_core

-- Relative-Fibre Ratio Monotonicity, Mod p^2 Prefix Tax, & REQ-06 Disjointness (#690)
#check @CollatzAnalytic.KrasikovRelFibreMonotonicityAndModP2PrefixTaxCore.syracuseRelFibreMonoAndModP2Tax_core
#print axioms CollatzAnalytic.KrasikovRelFibreMonotonicityAndModP2PrefixTaxCore.syracuseRelFibreMonoAndModP2Tax_core

-- Syracuse Local-Swap Congruence, Hamming-2 Criterion & Multiplicity-Shell Identity (#691)
#check @CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityCore.syracuse_local_swap_congruence_and_mult_shell_identity_core
#print axioms CollatzAnalytic.SyracuseLocalSwapCongruenceAndMultShellIdentityCore.syracuse_local_swap_congruence_and_mult_shell_identity_core

-- Fixed-Sum Suffix Convolution, Scaling Limit & Character-Spectrum No-Go (#692)
#check @CollatzAnalytic.FixedSumSuffixConvolutionAndCharSpectrumNoGoCore.fixed_sum_suffix_convolution_and_char_spectrum_nogo_core
#print axioms CollatzAnalytic.FixedSumSuffixConvolutionAndCharSpectrumNoGoCore.fixed_sum_suffix_convolution_and_char_spectrum_nogo_core

-- Truncation-Tail Shift Identity, ord_{p^2}(2) Periodicity & Bellman Sandwich (#693)
#check @CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichCore.krasikov_truncation_tail_shift_and_sandwich_core
#print axioms CollatzAnalytic.KrasikovTruncationTailShiftAndSandwichCore.krasikov_truncation_tail_shift_and_sandwich_core

-- Unit-Group Additive Energy, p-Adic Ball Coincidence & Linearised Regime (#694)
#check @CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore.krasikov_unit_group_additive_energy_and_ball_coincidence_core
#print axioms CollatzAnalytic.KrasikovUnitGroupAdditiveEnergyAndBallCoincidenceCore.krasikov_unit_group_additive_energy_and_ball_coincidence_core

-- Truncated-Bellman Zero-Closure, 1-Branch Fixed-Point Cap & K=5 Dichotomy (#695)
#check @CollatzAnalytic.KrasikovTruncatedBellmanZeroClosureAndFixedPointCapCore.krasikov_truncated_bellman_zero_closure_and_fixed_point_cap_core
#print axioms CollatzAnalytic.KrasikovTruncatedBellmanZeroClosureAndFixedPointCapCore.krasikov_truncated_bellman_zero_closure_and_fixed_point_cap_core

-- Sumset-Avoidance #615 Equipartition, Carry-Word Collapse & Delayed k=7 u_y1 (#696)
#check @CollatzAnalytic.SumsetAvoidanceEquipartitionAndCarryWordCollapseCore.sumset_avoidance_equipartition_and_carry_word_collapse_core
#print axioms CollatzAnalytic.SumsetAvoidanceEquipartitionAndCarryWordCollapseCore.sumset_avoidance_equipartition_and_carry_word_collapse_core

-- Constant-Policy Fixed-Point Rigidity, Fermat All-1 Lower Bound & p=3 3-Cycle (#697)
#check @CollatzAnalytic.KrasikovConstantPolicyFixedPointRigidityCore.krasikov_constant_policy_fixed_point_rigidity_core
#print axioms CollatzAnalytic.KrasikovConstantPolicyFixedPointRigidityCore.krasikov_constant_policy_fixed_point_rigidity_core

-- Doob Gibbs/DV/KS/EP Identities & Policy-Independent mod p^2 Entry-Band Row Sums (#698)
#check @CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore.krasikov_doob_dv_ks_and_mod_p2_rowsum_core
#print axioms CollatzAnalytic.KrasikovDoobDVKSAndModP2RowSumCore.krasikov_doob_dv_ks_and_mod_p2_rowsum_core

-- Doubly-Stochastic P_unif_row, mod p^2 Marginals & Coarse-Grained KL Chain Rule (#699)
#check @CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore.krasikov_doubly_stochastic_unif_row_and_coarse_kl_chain_rule_core
#print axioms CollatzAnalytic.KrasikovDoublyStochasticUnifRowAndCoarseKLChainRuleCore.krasikov_doubly_stochastic_unif_row_and_coarse_kl_chain_rule_core

-- (B - 2)-Step Delayed-Control Percolation & Uniform-Lift Feynman-Kac CGF Bound (#700)
#check @CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFCore.krasikov_delayed_control_percolation_and_feynman_kac_cgf_core
#print axioms CollatzAnalytic.KrasikovDelayedControlPercolationAndFeynmanKacCGFCore.krasikov_delayed_control_percolation_and_feynman_kac_cgf_core

-- Universal Twisted Rank-1 Nilpotency, Spectrum, Untilted DV/Jensen & SB #677 Contrast (#701)
#check @CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenCore.krasikov_uniform_twisted_nilpotency_and_untilted_jensen_core
#print axioms CollatzAnalytic.KrasikovUniformTwistedNilpotencyAndUntiltedJensenCore.krasikov_uniform_twisted_nilpotency_and_untilted_jensen_core

-- Self-Convolution Projection, Character Factorisation & Garsia Entropy (#702)
#check @CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationCore.krasikov_self_conv_projection_and_char_factorisation_core
#print axioms CollatzAnalytic.KrasikovSelfConvProjectionAndCharFactorisationCore.krasikov_self_conv_projection_and_char_factorisation_core

-- Carry-Split Convolution, Pigeonhole Ceiling & Fermat Kakutani Carry Atom (#703)
#check @CollatzAnalytic.KrasikovCarrySplitConvolutionAndPigeonholeCeilingCore.krasikov_carry_split_convolution_and_pigeonhole_ceiling_core
#print axioms CollatzAnalytic.KrasikovCarrySplitConvolutionAndPigeonholeCeilingCore.krasikov_carry_split_convolution_and_pigeonhole_ceiling_core

-- Cold-Sublevel Markov/Legendre Bounds, Cold-Tree Branching & SB #677 Binomial Core (#704)
#check @CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore.krasikov_cold_sublevel_legendre_and_sb677_binomial_core
#print axioms CollatzAnalytic.KrasikovColdSublevelLegendreAndSB677BinomialCore.krasikov_cold_sublevel_legendre_and_sb677_binomial_core

-- Rank-1 Product-Measure r-Step DV Lower Bounds, Perron Asymptote & SB #677 Zero-Entry Contrast (#705)
#check @CollatzAnalytic.KrasikovRank1ProductMeasureRStepDVBoundCore.krasikov_rank1_product_measure_rstep_dv_bound_core
#print axioms CollatzAnalytic.KrasikovRank1ProductMeasureRStepDVBoundCore.krasikov_rank1_product_measure_rstep_dv_bound_core

-- Multi-Branch AM-GM Negative-Moment Decorrelation, Participation Ratio, Affine Shift, SB #677 Cascade & SB #669 Bridge (#706)
#check @CollatzAnalytic.KrasikovMultiBranchNegMomentDecorrelationAMGMCore.krasikov_multi_branch_neg_moment_decorrelation_amgm_core
#print axioms CollatzAnalytic.KrasikovMultiBranchNegMomentDecorrelationAMGMCore.krasikov_multi_branch_neg_moment_decorrelation_amgm_core

-- Hull-Dobell / LTE Full-Period T_d Odometer, p^r-Transversal Equidistribution, Cold-Run Escape Bounds & Conditional SB #676 Bridge (#707)
#check @CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeCore.krasikov_full_period_odometer_cold_run_escape_core
#print axioms CollatzAnalytic.KrasikovFullPeriodOdometerColdRunEscapeCore.krasikov_full_period_odometer_cold_run_escape_core

-- Symmetric Fejer Kernel, 1-Step Pole-Capped T_d-Odometer Discrepancy Bounds & Conditional SB #676 Bridge (#708)
#check @CollatzAnalytic.KrasikovPoleCappedOdometerFejerDiscrepancyCore.krasikov_pole_capped_odometer_fejer_discrepancy_core
#print axioms CollatzAnalytic.KrasikovPoleCappedOdometerFejerDiscrepancyCore.krasikov_pole_capped_odometer_fejer_discrepancy_core

-- Bridged-Path Gibbs Equality, Local Dimension Split, SB #677 Contrast, Top-Digit Cyclic Shift, Backward-Policy Sion Dual & SB #676 Bridge (#709)
#check @CollatzAnalytic.KrasikovBridgedPathEntropyAndGibbsDualCore.krasikov_bridged_path_entropy_and_gibbs_dual_core
#print axioms CollatzAnalytic.KrasikovBridgedPathEntropyAndGibbsDualCore.krasikov_bridged_path_entropy_and_gibbs_dual_core

/- APAF Bioinformatics | Part4.lean | Approved | 2026-12-27 -/
