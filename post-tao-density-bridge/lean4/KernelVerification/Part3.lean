/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import PostTaoBridge.KappaOnePlusEpsCycleCompression
import CollatzAnalytic.TwoLogWuPadeKappa9
import PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore
import PostTaoBridge.OddCModularTwistedTransferCore
import PostTaoBridge.OddCHalvingTupleTransferBase
import PostTaoBridge.OddCMultiLegCoalescenceCore
import PostTaoBridge.OddCRenewalAndClimbingCore
import PostTaoBridge.OddCSuffixMomentAndWindowCore
import PostTaoBridge.OddCWindowedSuffixCheckpointCore
import PostTaoBridge.OddCFixedFloorCheckpointCore
import PostTaoBridge.OddCQuasiPolylogAndLinearStoppingCore
import PostTaoBridge.OddCErgodicStoppingLawCore
import PostTaoBridge.OddCNonperiodicHarmonicConvergenceCore
import PostTaoBridge.OddCUnifiedFiniteNRateFamilyCore
import PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore
import PostTaoBridge.OddCSuffixMinRepulsionAndMinBoundCore
import PostTaoBridge.OddCSuffixMinAscRunAndRemainderOscillationCore
import PostTaoBridge.OddCSubUnitSummabilityAndMahlerTailCore
import PostTaoBridge.OddCValleyExcessAndHighAltitudeExpulsionCore
import PostTaoBridge.OddCInfiniteBallotRayAndExactTailCore
import PostTaoBridge.OddCHarmonicPotentialAndValuationRunCore
import PostTaoBridge.OddCHarmonicMomentsExcursionAndCongruenceCore
import PostTaoBridge.OddCKorecExcursionDensityAndHazardEntropyCore
import PostTaoBridge.OddCLogAveragingPassOptBase
import PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore
import PostTaoBridge.OddCFirstPassageChernoffAndParamsBase
import PostTaoBridge.OddCFirstPassageShellBadTailCore
import PostTaoBridge.OddCFirstPassageNoneTailCore
import PostTaoBridge.OddCFirstPassageCoarseCouplingCore
import PostTaoBridge.OddCFirstPassageBadTrajAndInteriorCore
import PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore
import PostTaoBridge.OddCFirstPassageFineOscillationCore
import PostTaoBridge.OddCFirstPassageFineOscTailCore
import PostTaoBridge.OddCFirstPassageStabilizationMainCore
import PostTaoBridge.OddCPreExhaustionGreenBase
import PostTaoBridge.OddCGreenSuperOrliczBoundBase
import PostTaoBridge.OddCSuperOrliczNaturalDensityCore
import PostTaoBridge.OddCSharpCriticalLpBase
import PostTaoBridge.OddCSharpCriticalLpTransferCore
import PostTaoBridge.OddCPeriodicSeedFrontierCore
import PostTaoBridge.OddCExplicitQuantNatDensityRateCore
import PostTaoBridge.OddCStationaryMomentsAndCheckpointCore
import PostTaoBridge.OddCBohmValleyDriftBase
import PostTaoBridge.OddCValleySparsityAndCycleCollapseCore
import PostTaoBridge.OddCShortIntervalBranchReturnCore
import PostTaoBridge.OddCDirichletMultiPrimeAndCrtCore
import PostTaoBridge.OddCSmoothBiRadixCrtCore
import PostTaoBridge.OddCStrictValleyPairwiseABCRepulsion
import PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingBase
import PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore
import PostTaoBridge.OddCWittSimplexDualWeightCore
import PostTaoBridge.OddCPostExhaustionPlancherelCore
import PostTaoBridge.OddCProjectiveRenewalDecayCore
import PostTaoBridge.OddCThreeAdicSimplexPinskerCore
import PostTaoBridge.OddCSyracuseEulerAndCubicCore
import PostTaoBridge.OddCSyracusePreExhaustionCoalescenceCore
import PostTaoBridge.OddCSection7NegBinPMFBase
import PostTaoBridge.OddCSection7LocalLimitBase
import PostTaoBridge.OddCSection7Lemma79Base
import PostTaoBridge.OddCSection7EpochTrackerBase
import PostTaoBridge.OddCSection7StagePigeonholeBase
import PostTaoBridge.OddCSection7StageTailCore
import PostTaoBridge.OddCTwistedProposition71Base
import PostTaoBridge.OddCTwistedProposition117Core
import PostTaoBridge.OddCDoubleExpAndCriticalL2EndpointCore
import PostTaoBridge.OddCQuantPolyLogSubexpNatDensityRateCore
import PostTaoBridge.OddCSlowGrowthQuantNatDensityRateCore
import PostTaoBridge.OddCAllTauStretchedExpNatDensityRateCore
import PostTaoBridge.OddCQuantCesaroAndMomentMinimaBase
import PostTaoBridge.OddCQuantCesaroAndMomentMinimaCore
import PostTaoBridge.OddCQuantShortIntervalAndArithProgBase
import PostTaoBridge.OddCQuantShortIntervalAndArithProgCore
import PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityBase
import PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityCore
import PostTaoBridge.OddCLocalDescentAndCriticalExponentCore
import PostTaoBridge.OddCCeilingAndEscapeBridgeCore
import PostTaoBridge.OddCEntryAtomPowAndDirichletCeilingCore
import PostTaoBridge.OddCMacroOneTailBackwardTreeAndHalfPlusEscapeCore
import PostTaoBridge.OddCFiveNinthsDirichletAndEscapeBridgeCore
import PostTaoBridge.OddCIncTreeSlopeSeparationCore
import PostTaoBridge.OddCForwardLargeDeviationSlopeDichotomyCore
import PostTaoBridge.OddCUniversalPAndLogDensityCore
import PostTaoBridge.OddCKorecOptimalScalingCore
import PostTaoBridge.OddCTrajectoryTubeAndTerrasCore
import PostTaoBridge.OddCStopTimeConcentrationAndEscapeCore
import PostTaoBridge.OddCLundbergRuinAndExcursionDualityCore
import PostTaoBridge.OddCTwoBarrierRuinWaldAndOccupationCore
import PostTaoBridge.OddCWienerHopfRecordRenewalCore
import PostTaoBridge.OddCWienerHopfSpitzerCouplingCore
import PostTaoBridge.OddCWienerHopfMultiLadderDescentCore
import PostTaoBridge.OddCCycleNonreturnAndDualCore
import PostTaoBridge.OddCBasinDensityAndLundbergTwoPincerCore
import PostTaoBridge.OddCFixedBarrierPowerSavingCore
import PostTaoBridge.OddCShaikFixedBarrierCore
import PostTaoBridge.OddCShaikMazurTwoPieceStitchCore
import PostTaoBridge.OddCSharpCramerFixedBarrierCore
import PostTaoBridge.OddCUnconditionalOneStepRecursionCore
import PostTaoBridge.OddCTwistedFixedSumDFTBase
import PostTaoBridge.OddCUnconditionalTopTransferCore
import PostTaoBridge.OddCTier1FixedBarrierHeadlineCore
import PostTaoBridge.OddCTier2FixedBarrierHeadlineCore
import PostTaoBridge.OddCTwoLogWuKappa9Adapter
import PostTaoBridge.OddCBSplineCharFuncBase
import PostTaoBridge.OddCWidenedTopTransferCore
import PostTaoBridge.OddCTier3CramerRationalBoundsBase
import PostTaoBridge.OddCTier3SharpCramerHeadlineCore
import PostTaoBridge.OddCTwoWindowParametricStitchCore
import PostTaoBridge.OddCMultiWindowQuarticAndCosetBarrierCore
import PostTaoBridge.OddCPostExhaustionCarryMixingCore
import PostTaoBridge.OddCSyracuseFixedSliceAdditiveWindowCore
import PostTaoBridge.OddCTao2022InterfaceAndProjectiveCore
import PostTaoBridge.OddCCarryAsymmetryAndModThreeFloorCore
import PostTaoBridge.OddCCycleEntropyAndFoilCore
import PostTaoBridge.OddCSubcriticalLpGreenTauberianCore
import PostTaoBridge.OddCErgodicDriftLowerConcentrationCore
import PostTaoBridge.OddCTimeBoundedTauberianCore
import PostTaoBridge.OddCOrliczGreenTauberianCore
import PostTaoBridge.OddCSyracuseKLRegularityCore
import PostTaoBridge.OddCDynamicalTauberianWeightAbsorptionCore
import PostTaoBridge.OddCSyracuseMutualInfoCriteriaCore
import PostTaoBridge.OddCTwistedSyracuseCharacteristicCore
import PostTaoBridge.OddCSyracuseValuationCylindersCore
import PostTaoBridge.OddCSection7TriangleGeometryBase
import PostTaoBridge.OddCSection7PairExpectationBase
import PostTaoBridge.OddCSection7WhiteContractionCore
import PostTaoBridge.OddCSection7PairCombinatorsBase
import PostTaoBridge.OddCSection7PairCombinatorsCore
import PostTaoBridge.OddCSection7WallCoordinatesBase
import PostTaoBridge.OddCSection7LargeTrianglesCore
import PostTaoBridge.OddCSection7EpochPigeonholeCore
import PostTaoBridge.OddCSection7Proposition117Core
import PostTaoBridge.OddCIntervalCompressionBase
import PostTaoBridge.OddCIntervalCompressionCore
import PostTaoBridge.OddCIntervalCompressionCarryBase
import PostTaoBridge.OddCIntervalCompressionSuperCramerCore
import PostTaoBridge.OddCIntervalCompressionNonAlignedBase
import PostTaoBridge.OddCIntervalCompressionNonAlignedCore

/-!
# End-to-End Lean 4 Kernel Verification (`KernelVerification.Part3`)

Active frontier: Wu `κ = 9` unification, explicit finite-`N` ergodic rates, and odd-`c` transfers (`#224`--`#342`).
-/

-- Master Post-#623 Queue (S2, S3a, S3b): 7 Principal Decls #224-#230
#check @CollatzAnalytic.TwoLogWuPadeKappa9.wu_transfinite_kernel_bound_and_arithmetic
#print axioms CollatzAnalytic.TwoLogWuPadeKappa9.wu_transfinite_kernel_bound_and_arithmetic
#check @CollatzAnalytic.TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional
#print axioms CollatzAnalytic.TwoLogWuPadeKappa9.linear_form_two_log_kappa9_unconditional
#check @PostTaoBridge.KappaOnePlusEpsCycleCompression.kappa9_unification_and_cycle_compression_core
#print axioms PostTaoBridge.KappaOnePlusEpsCycleCompression.kappa9_unification_and_cycle_compression_core
#check @PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore.quantitative_dyadic_shell_to_finite_natDensity_bound
#print axioms PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore.quantitative_dyadic_shell_to_finite_natDensity_bound
#check @PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore.unconditional_ergodic_stopping_explicit_finite_N_natural_density_rates_core
#print axioms PostTaoBridge.QuantitativeErgodicNaturalDensityRateCore.unconditional_ergodic_stopping_explicit_finite_N_natural_density_rates_core
#check @PostTaoBridge.OddCModularTwistedTransferCore.odd_c_twisted_fourier_and_modular_slice_transfer_core
#print axioms PostTaoBridge.OddCModularTwistedTransferCore.odd_c_twisted_fourier_and_modular_slice_transfer_core
#check @PostTaoBridge.OddCModularTwistedTransferCore.odd_c_conditional_nat_density_one_closure_core
#print axioms PostTaoBridge.OddCModularTwistedTransferCore.odd_c_conditional_nat_density_one_closure_core

-- Odd-c Halving-Tuple, Chernoff Tail, & Pointwise L^∞ Fiber Transfer (#231)
#check @PostTaoBridge.OddCHalvingTupleTransferBase.odd_c_halving_tuple_chernoff_and_pointwise_fiber_transfer_core
#print axioms PostTaoBridge.OddCHalvingTupleTransferBase.odd_c_halving_tuple_chernoff_and_pointwise_fiber_transfer_core

-- N02-B: Five residue_only Odd-c Modules (#232-#235)
#check @PostTaoBridge.OddCRenewalAndClimbingCore.odd_c_renewal_l1_and_three_adic_climbing_cantor_core
#print axioms PostTaoBridge.OddCRenewalAndClimbingCore.odd_c_renewal_l1_and_three_adic_climbing_cantor_core
#check @PostTaoBridge.OddCMultiLegCoalescenceCore.odd_c_multileg_coalescence_and_sharp_fiber_core
#print axioms PostTaoBridge.OddCMultiLegCoalescenceCore.odd_c_multileg_coalescence_and_sharp_fiber_core
#check @PostTaoBridge.OddCSuffixMomentAndWindowCore.odd_c_suffix_moment_and_good_slice_drop_window_core
#print axioms PostTaoBridge.OddCSuffixMomentAndWindowCore.odd_c_suffix_moment_and_good_slice_drop_window_core
#check @PostTaoBridge.OddCWindowedSuffixCheckpointCore.odd_c_windowed_suffix_checkpoint_and_joint_fiber_core
#print axioms PostTaoBridge.OddCWindowedSuffixCheckpointCore.odd_c_windowed_suffix_checkpoint_and_joint_fiber_core

-- N02-C: Odd-c Archimedean Closure, Stopping-Time Laws, & Track 84A (#236-#239)
#check @PostTaoBridge.OddCFixedFloorCheckpointCore.odd_c_fixed_floor_checkpoint_hierarchy_and_dyadic_lift_core
#print axioms PostTaoBridge.OddCFixedFloorCheckpointCore.odd_c_fixed_floor_checkpoint_hierarchy_and_dyadic_lift_core
#check @PostTaoBridge.OddCQuasiPolylogAndLinearStoppingCore.odd_c_quasi_polylog_linear_stopping_and_finite_N_rate_core
#print axioms PostTaoBridge.OddCQuasiPolylogAndLinearStoppingCore.odd_c_quasi_polylog_linear_stopping_and_finite_N_rate_core
#check @PostTaoBridge.OddCErgodicStoppingLawCore.odd_c_exact_ergodic_stopping_law_and_finite_N_rate_core
#print axioms PostTaoBridge.OddCErgodicStoppingLawCore.odd_c_exact_ergodic_stopping_law_and_finite_N_rate_core
#check @PostTaoBridge.OddCNonperiodicHarmonicConvergenceCore.odd_c_unconditional_nonperiodic_harmonic_convergence_core
#print axioms PostTaoBridge.OddCNonperiodicHarmonicConvergenceCore.odd_c_unconditional_nonperiodic_harmonic_convergence_core

-- Unified 3-Tier Odd-c Finite-N Natural-Density Rate Family (#240)
#check @PostTaoBridge.OddCUnifiedFiniteNRateFamilyCore.odd_c_unified_finite_N_natural_density_rate_family_core
#print axioms PostTaoBridge.OddCUnifiedFiniteNRateFamilyCore.odd_c_unified_finite_N_natural_density_rate_family_core

-- Unconditional Odd-c Carry-Product Lock & 3R - c Remainder Cascade (#241)
#check @PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore.odd_c_unconditional_archimedean_remainder_core
#print axioms PostTaoBridge.OddCUnconditionalArchimedeanRemainderCore.odd_c_unconditional_archimedean_remainder_core

-- Unconditional Odd-c Wu kappa=9 Suffix-Min Repulsion & Quantitative OddCMinBound (#242)
#check @PostTaoBridge.OddCSuffixMinRepulsionAndMinBoundCore.odd_c_suffix_min_repulsion_ballot_horizon_and_minbound_core
#print axioms PostTaoBridge.OddCSuffixMinRepulsionAndMinBoundCore.odd_c_suffix_min_repulsion_ballot_horizon_and_minbound_core

-- Odd-c Remainder Oscillation, Suffix-Min ascRunCount Floor, & 3-Tier OddCMinBound (#243)
#check @PostTaoBridge.OddCSuffixMinAscRunAndRemainderOscillationCore.odd_c_suffix_min_ascRun_remainder_oscillation_and_minbound_core
#print axioms PostTaoBridge.OddCSuffixMinAscRunAndRemainderOscillationCore.odd_c_suffix_min_ascRun_remainder_oscillation_and_minbound_core

-- Odd-c Sub-Unit Power Summability, Mahler o(u_N^{-1/20}) Tail, & S^{20/19} Cycle Floor (#244)
#check @PostTaoBridge.OddCSubUnitSummabilityAndMahlerTailCore.odd_c_sub_unit_summability_mahler_tail_and_cycle_floor_core
#print axioms PostTaoBridge.OddCSubUnitSummabilityAndMahlerTailCore.odd_c_sub_unit_summability_mahler_tail_and_cycle_floor_core

-- Odd-c Valley-to-Valley Excess, Sub-Unit Peak-Drop Ceiling, & (M, eta) Altitude Expulsion (#245)
#check @PostTaoBridge.OddCValleyExcessAndHighAltitudeExpulsionCore.odd_c_valley_excess_sub_unit_peak_drop_and_altitude_expulsion_core
#print axioms PostTaoBridge.OddCValleyExcessAndHighAltitudeExpulsionCore.odd_c_valley_excess_sub_unit_peak_drop_and_altitude_expulsion_core

-- Odd-c Exact Relative-Excess Tail Series, Drop-Band Cap, & Infinite Strict-Ballot Rays (#246)
#check @PostTaoBridge.OddCInfiniteBallotRayAndExactTailCore.odd_c_exact_tail_identity_infinite_ballot_ray_and_drop_band_core
#print axioms PostTaoBridge.OddCInfiniteBallotRayAndExactTailCore.odd_c_exact_tail_identity_infinite_ballot_ray_and_drop_band_core

-- Odd-c Harmonic Potential Tail Series, v_2 Ascending-Run Lock, & All-K Ascent-Density Floor (#247)
#check @PostTaoBridge.OddCHarmonicPotentialAndValuationRunCore.odd_c_harmonic_potential_v2_run_lock_and_ray_ascent_density_core
#print axioms PostTaoBridge.OddCHarmonicPotentialAndValuationRunCore.odd_c_harmonic_potential_v2_run_lock_and_ray_ascent_density_core

-- Odd-c Second-Order Harmonic Moments, Excursion Locks, & Mod-4/8 Congruence Densities (#248)
#check @PostTaoBridge.OddCHarmonicMomentsExcursionAndCongruenceCore.odd_c_harmonic_moments_excursion_and_congruence_core
#print axioms PostTaoBridge.OddCHarmonicMomentsExcursionAndCongruenceCore.odd_c_harmonic_moments_excursion_and_congruence_core

-- Odd-c Global Korec Excursion Density, M_alpha(c) Summability, & Harmonic Hazard-Entropy (#249)
#check @PostTaoBridge.OddCKorecExcursionDensityAndHazardEntropyCore.odd_c_korec_excursion_density_global_min_and_hazard_entropy_core
#print axioms PostTaoBridge.OddCKorecExcursionDensityAndHazardEntropyCore.odd_c_korec_excursion_density_global_min_and_hazard_entropy_core

-- Odd-c 1A-ii Phase 1: Log-Averaging Outer Reduction & Syracuse Bijection (#250)
#check @PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore.odd_c_log_averaging_first_passage_and_bijection_phase1_core
#print axioms PostTaoBridge.OddCLogAveragingOddShellsAndBijectionCore.odd_c_log_averaging_first_passage_and_bijection_phase1_core

-- Odd-c 1A-ii Phase 2: Cylinder Chernoff, Shell Bad-Tuple Tail, None-Tail, & CoarseValidC (#251)
#check @PostTaoBridge.OddCFirstPassageNoneTailCore.odd_c_first_passage_none_tail_and_coarse_valid_core
#print axioms PostTaoBridge.OddCFirstPassageNoneTailCore.odd_c_first_passage_none_tail_and_coarse_valid_core

-- Odd-c 1A-ii Phase 3: Coarse Coupling, Bad-Trajectory Bound, Interior Steps, & Backward Coupling (#252)
#check @PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore.odd_c_first_passage_coarse_coupling_and_backward_core
#print axioms PostTaoBridge.OddCFirstPassageTrajGoodBackwardCore.odd_c_first_passage_coarse_coupling_and_backward_core

-- Odd-c 1A-ii Phase 4 Closure: SyracuseFirstPassageStabilizationC & TaoTheorem13HarmonicC under AllLevelTwistedFourierDecay (#253)
#check @PostTaoBridge.OddCFirstPassageStabilizationMainCore.odd_c_syracuse_first_passage_stabilization_core
#print axioms PostTaoBridge.OddCFirstPassageStabilizationMainCore.odd_c_syracuse_first_passage_stabilization_core

-- Odd-c 1A-iii Closure: Super-Orlicz Log-to-Shell Transfer & Natural-Density-1 Closure (#254)
#check @PostTaoBridge.OddCSuperOrliczNaturalDensityCore.odd_c_tao_nat_density_one_closure_core
#print axioms PostTaoBridge.OddCSuperOrliczNaturalDensityCore.odd_c_tao_nat_density_one_closure_core

-- Odd-c 1A-iv Closure: Sharp Critical L^p (p in (1,2)), L^{4/3} Ratio Moment, & Track A5 L^2 Endpoint (#255)
#check @PostTaoBridge.OddCSharpCriticalLpTransferCore.odd_c_sharp_critical_lp_and_l2_endpoint_core
#print axioms PostTaoBridge.OddCSharpCriticalLpTransferCore.odd_c_sharp_critical_lp_and_l2_endpoint_core

-- Odd-c 1A-v Closure: Periodic-Seed Nat-Density-0, Super-Dyadic Effective Frontier, & Explicit f(N) Rate (#256)
#check @PostTaoBridge.OddCExplicitQuantNatDensityRateCore.odd_c_periodic_frontier_and_explicit_quant_nat_density_core
#print axioms PostTaoBridge.OddCExplicitQuantNatDensityRateCore.odd_c_periodic_frontier_and_explicit_quant_nat_density_core

-- Odd-c 1A-vi Closure: Uniform Stationary L^{q1}, Super-Orlicz, Double-Exp Step Decay, & Checkpoint Bridge (#257)
#check @PostTaoBridge.OddCStationaryMomentsAndCheckpointCore.odd_c_stationary_moments_double_exp_and_checkpoint_core
#print axioms PostTaoBridge.OddCStationaryMomentsAndCheckpointCore.odd_c_stationary_moments_double_exp_and_checkpoint_core

-- Odd-c 1A-vii Closure: Böhm–Sontacchi Cycle Law, 3∤c Obstruction, Terras Bijection, Explicit Period-Free Sparsity, & Trap-Cycle Cert (#258)
#check @PostTaoBridge.OddCValleySparsityAndCycleCollapseCore.odd_c_bohm_valley_drift_period_free_sparsity_and_cycle_collapse_core
#print axioms PostTaoBridge.OddCValleySparsityAndCycleCollapseCore.odd_c_bohm_valley_drift_period_free_sparsity_and_cycle_collapse_core

-- Odd-c 1A-viii Closure: Global Cycle abc Radical Collapse, Short-Interval Branch-Return Sieve, κ-Compression, & Trap-Cycle Cert (#259)
#check @PostTaoBridge.OddCShortIntervalBranchReturnCore.odd_c_short_interval_branch_return_and_kappa_compression_core
#print axioms PostTaoBridge.OddCShortIntervalBranchReturnCore.odd_c_short_interval_branch_return_and_kappa_compression_core

-- Odd-c 1A-ix Closure: Dirichlet Sublinear Kappa Barrier, Exact N Orbit-Return & Multiplicity Balance, Primitive CRT Sieve, Horner Equidistribution Tail, & Trap-Cycle Cert (#260)
#check @PostTaoBridge.OddCDirichletMultiPrimeAndCrtCore.odd_c_dirichlet_multi_prime_crt_and_horner_tail_core
#print axioms PostTaoBridge.OddCDirichletMultiPrimeAndCrtCore.odd_c_dirichlet_multi_prime_crt_and_horner_tail_core

-- Odd-c 1A-x Closure: Unit-Slope Translation Barrier, gcd(2^S - 3^m, c) Splitting, Smooth Bi-Radix CRT, 3-Adic Tail-Pinch Uniqueness, & Twisted Horner Bridge (#261)
#check @PostTaoBridge.OddCSmoothBiRadixCrtCore.odd_c_smooth_biradix_crt_and_horner_bridge_core
#print axioms PostTaoBridge.OddCSmoothBiRadixCrtCore.odd_c_smooth_biradix_crt_and_horner_bridge_core

-- Odd-c 1A-xi Closure: Pairwise Strict-Valley ABC Cluster Exclusion, primeRadical c Tracking, & c=5 Primitive Witness (#262)
#check @PostTaoBridge.OddCStrictValleyPairwiseABCRepulsion.odd_c_strict_valley_pairwise_abc_localised_exclusion_core
#print axioms PostTaoBridge.OddCStrictValleyPairwiseABCRepulsion.odd_c_strict_valley_pairwise_abc_localised_exclusion_core

-- Odd-c 1A-xii Closure: 2-Adic/3-Adic Resonance Decoupling, Finite Trap-Set Bias Barrier, Stopped Carry-Regeneration Coupling, & Lock B Dichotomy (#263)
#check @PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore.odd_c_two_three_adic_resonance_decoupling_core
#print axioms PostTaoBridge.OddCTwoThreeAdicResonanceDecouplingCore.odd_c_two_three_adic_resonance_decoupling_core

-- Odd-c 1A-xiii Closure: Dual Witt-Jet Simplex, Zero 3-Adic Verschiebung Shift, Radical-c Multi-Block Conservation, & 3x+5 Witnesses (#264)
#check @PostTaoBridge.OddCWittSimplexDualWeightCore.odd_c_witt_simplex_dual_weight_and_multiblock_barrier_core
#print axioms PostTaoBridge.OddCWittSimplexDualWeightCore.odd_c_witt_simplex_dual_weight_and_multiblock_barrier_core

-- Odd-c 1A-xiv Closure: Post-Exhaustion Plancherel L^2 Decomposition, Trap-Set Coupling, Zig-Zag Cantor Upgrade, & Bilinear Contractivity (#265)
#check @PostTaoBridge.OddCPostExhaustionPlancherelCore.odd_c_post_exhaustion_plancherel_and_bilinear_contractivity_core
#print axioms PostTaoBridge.OddCPostExhaustionPlancherelCore.odd_c_post_exhaustion_plancherel_and_bilinear_contractivity_core

-- Odd-c 1A-xv Closure: Projective Renewal Fixed-Point, Top-Trit Unit Invariance, Block-Scale Contraction, & Multi-Scale Decay (#266)
#check @PostTaoBridge.OddCProjectiveRenewalDecayCore.odd_c_projective_renewal_and_multiscale_decay_core
#print axioms PostTaoBridge.OddCProjectiveRenewalDecayCore.odd_c_projective_renewal_and_multiscale_decay_core

-- Odd-c 1A-xvi Closure: 3-Simplex Fair-Pair Gain, Affine Fibre Invariance, & Projective Pinsker Bound (#267)
#check @PostTaoBridge.OddCThreeAdicSimplexPinskerCore.odd_c_three_adic_simplex_pinsker_core
#print axioms PostTaoBridge.OddCThreeAdicSimplexPinskerCore.odd_c_three_adic_simplex_pinsker_core

-- Odd-c 1A-xvii Closure: Real Euler Product, Dyadic Same-K Collision Lock, & 3-Cubic Ramanujan Annihilation (#268)
#check @PostTaoBridge.OddCSyracuseEulerAndCubicCore.odd_c_syracuse_euler_same_k_and_cubic_ramanujan_core
#print axioms PostTaoBridge.OddCSyracuseEulerAndCubicCore.odd_c_syracuse_euler_same_k_and_cubic_ramanujan_core

-- Odd-c 1A-xviii Closure: Pre-Exhaustion Coalescence & Terras Stopping-Time Natural Density 1 (#269)
#check @PostTaoBridge.OddCSyracusePreExhaustionCoalescenceCore.odd_c_syracuse_pre_exhaustion_coalescence_core
#print axioms PostTaoBridge.OddCSyracusePreExhaustionCoalescenceCore.odd_c_syracuse_pre_exhaustion_coalescence_core

-- Odd-c 1A-xix Closure: Joint Bi-Radix Carry Transition, Spectral-Gap Bridge, & Exclusion Floor (#270)
#check @PostTaoBridge.OddCPostExhaustionCarryMixingCore.odd_c_post_exhaustion_carry_mixing_core
#print axioms PostTaoBridge.OddCPostExhaustionCarryMixingCore.odd_c_post_exhaustion_carry_mixing_core

-- Odd-c 1A-xx Closure: Fixed-S Syracuse Affine Block Law & Additive Pair-Capacity Depth (#271)
#check @PostTaoBridge.OddCSyracuseFixedSliceAdditiveWindowCore.odd_c_syracuse_fixed_slice_additive_window_core
#print axioms PostTaoBridge.OddCSyracuseFixedSliceAdditiveWindowCore.odd_c_syracuse_fixed_slice_additive_window_core

-- Odd-c 1A-xxi Closure: Tao2022 Unshortcut Interface & Projective Renewal Consistency (#272)
#check @PostTaoBridge.OddCTao2022InterfaceAndProjectiveCore.odd_c_tao2022_interface_and_projective_consistency_core
#print axioms PostTaoBridge.OddCTao2022InterfaceAndProjectiveCore.odd_c_tao2022_interface_and_projective_consistency_core

-- Odd-c 1A-xxii Closure: Base-2/3 Carry Asymmetry & Mod-3 Renewal Floor (#273)
#check @PostTaoBridge.OddCCarryAsymmetryAndModThreeFloorCore.odd_c_carry_asymmetry_and_mod_three_floor_core
#print axioms PostTaoBridge.OddCCarryAsymmetryAndModThreeFloorCore.odd_c_carry_asymmetry_and_mod_three_floor_core

-- Odd-c 1A-xxiii Closure: Wu κ=9 Cycle Entropy, Primitive-Divisor Rényi Decay, & 3x-c Foil (#274)
#check @PostTaoBridge.OddCCycleEntropyAndFoilCore.odd_c_cycle_entropy_and_foil_core
#print axioms PostTaoBridge.OddCCycleEntropyAndFoilCore.odd_c_cycle_entropy_and_foil_core

-- Odd-c 1A-xxiv Closure: Subcritical L^p Phase Transition & Green UI Tauberian Bridge (#275)
#check @PostTaoBridge.OddCSubcriticalLpGreenTauberianCore.odd_c_subcritical_lp_green_tauberian_core
#print axioms PostTaoBridge.OddCSubcriticalLpGreenTauberianCore.odd_c_subcritical_lp_green_tauberian_core

-- Odd-c 1A-xxv Closure: Two-Sided Ergodic Lower-Drift Concentration & 5x+1 Slope Contrast (#276)
#check @PostTaoBridge.OddCErgodicDriftLowerConcentrationCore.odd_c_ergodic_drift_lower_concentration_core
#print axioms PostTaoBridge.OddCErgodicDriftLowerConcentrationCore.odd_c_ergodic_drift_lower_concentration_core

-- Odd-c 1A-xxvi Closure: Time-Bounded Dynamical Tauberian & Direct 1/y Harmonic Bound (#277)
#check @PostTaoBridge.OddCTimeBoundedTauberianCore.odd_c_time_bounded_tauberian_core
#print axioms PostTaoBridge.OddCTimeBoundedTauberianCore.odd_c_time_bounded_tauberian_core

-- Odd-c 1A-xxvii Closure: L log L Orlicz Green Tauberian & Superpolynomial Upgrade (#278)
#check @PostTaoBridge.OddCOrliczGreenTauberianCore.odd_c_orlicz_green_tauberian_core
#print axioms PostTaoBridge.OddCOrliczGreenTauberianCore.odd_c_orlicz_green_tauberian_core

-- Odd-c 1A-xxviii Closure: 3-Adic Syracuse KL-Divergence Regularity & c=3 Collapse (#279)
#check @PostTaoBridge.OddCSyracuseKLRegularityCore.odd_c_syracuse_kl_regularity_core
#print axioms PostTaoBridge.OddCSyracuseKLRegularityCore.odd_c_syracuse_kl_regularity_core

-- Odd-c 1A-xxix Closure: Unbounded Dynamical Tauberian & Weight Absorption (#280)
#check @PostTaoBridge.OddCDynamicalTauberianWeightAbsorptionCore.odd_c_dynamical_tauberian_weight_absorption_core
#print axioms PostTaoBridge.OddCDynamicalTauberianWeightAbsorptionCore.odd_c_dynamical_tauberian_weight_absorption_core

-- Odd-c 1A-xxx Closure: Finite-Slice Mutual-Information & Orlicz Criteria (#281)
#check @PostTaoBridge.OddCSyracuseMutualInfoCriteriaCore.odd_c_syracuse_mutual_info_criteria_core
#print axioms PostTaoBridge.OddCSyracuseMutualInfoCriteriaCore.odd_c_syracuse_mutual_info_criteria_core

-- Odd-c 1A-xxxi Closure: Twisted Syracuse Characteristic, Gibbs Entropy, & Weighted Fourier (#282)
#check @PostTaoBridge.OddCTwistedSyracuseCharacteristicCore.odd_c_twisted_syracuse_characteristic_core
#print axioms PostTaoBridge.OddCTwistedSyracuseCharacteristicCore.odd_c_twisted_syracuse_characteristic_core

-- Odd-c Section 7 Renewal DAG (Layer 1): Valuation Cylinders & ZMod (3^n) Offset Congruence (#283)
#check @PostTaoBridge.OddCSyracuseValuationCylindersCore.odd_c_syracuse_valuation_cylinders_core
#print axioms PostTaoBridge.OddCSyracuseValuationCylindersCore.odd_c_syracuse_valuation_cylinders_core

-- Odd-c Section 7 Renewal DAG (Layer 2): Triangle Geometry, White Moat, & Contraction Constants (#284)
#check @PostTaoBridge.OddCSection7TriangleGeometryBase.odd_c_section7_triangle_geometry_core
#print axioms PostTaoBridge.OddCSection7TriangleGeometryBase.odd_c_section7_triangle_geometry_core

-- Odd-c Section 7 Renewal DAG (Layer 3): Real Pair-Sum Expectation & Diagonal Truncation (#285)
#check @PostTaoBridge.OddCSection7PairExpectationBase.odd_c_section7_pair_expectation_core
#print axioms PostTaoBridge.OddCSection7PairExpectationBase.odd_c_section7_pair_expectation_core

-- Odd-c Section 7 Renewal DAG (Layer 4): White-Step Contraction & Renewal Supermartingale (#286)
#check @PostTaoBridge.OddCSection7WhiteContractionCore.odd_c_section7_white_contraction_core
#print axioms PostTaoBridge.OddCSection7WhiteContractionCore.odd_c_section7_white_contraction_core

-- Odd-c Section 7 Renewal DAG (Layer 5): Pair Combinators, Pascal MGF, Chernoff, & whiteCountC Shifts (#287)
#check @PostTaoBridge.OddCSection7PairCombinatorsCore.odd_c_section7_pair_combinators_core
#print axioms PostTaoBridge.OddCSection7PairCombinatorsCore.odd_c_section7_pair_combinators_core

-- Odd-c Section 7 Renewal DAG (Layer 6): Large Triangles, Strip Covering, & Same-Wall Preservation (#288)
#check @PostTaoBridge.OddCSection7LargeTrianglesCore.odd_c_section7_large_triangles_core
#print axioms PostTaoBridge.OddCSection7LargeTrianglesCore.odd_c_section7_large_triangles_core

-- Odd-c Section 7 Renewal DAG (Layer 7): Epoch Tracker, Binary-Tree Dichotomy, & Pigeonhole (#289)
#check @PostTaoBridge.OddCSection7EpochPigeonholeCore.odd_c_section7_epoch_pigeonhole_core
#print axioms PostTaoBridge.OddCSection7EpochPigeonholeCore.odd_c_section7_epoch_pigeonhole_core

-- Odd-c Section 7 Renewal DAG (Layer 8): Proposition 1.17 Stage Product & Characteristic Stabilisation (#290)
#check @PostTaoBridge.OddCSection7Proposition117Core.odd_c_section7_proposition_117_core
#print axioms PostTaoBridge.OddCSection7Proposition117Core.odd_c_section7_proposition_117_core

-- Odd-c Section 7 Local Limit Theorem (1D Negative-Binomial Convolution) (#291)
#check @PostTaoBridge.OddCSection7LocalLimitBase.geomPairTupleExpect_sum_eq_local_limit
#print axioms PostTaoBridge.OddCSection7LocalLimitBase.geomPairTupleExpect_sum_eq_local_limit

-- Odd-c Section 7 Unconditional Lemma 7.10 (Large Triangles, zero hpt premise) (#292)
#check @PostTaoBridge.OddCSection7LocalLimitBase.tao_lemma_7_10_large_triangles_c_uncond
#print axioms PostTaoBridge.OddCSection7LocalLimitBase.tao_lemma_7_10_large_triangles_c_uncond

-- Odd-c Section 7 Lemma 7.9 (Many Triangles Implies White Steps) (#293)
#check @PostTaoBridge.OddCSection7Lemma79Base.tao_lemma_7_9_many_triangles_white_c
#print axioms PostTaoBridge.OddCSection7Lemma79Base.tao_lemma_7_9_many_triangles_white_c

-- Odd-c Section 7 Single-Stage Tail Bound (Discharges hstage) (#294)
#check @PostTaoBridge.OddCSection7StageTailCore.stage_whiteCount_le_inv_two_pow_c
#print axioms PostTaoBridge.OddCSection7StageTailCore.stage_whiteCount_le_inv_two_pow_c

-- Odd-c Twisted Proposition 7.1 (Uniform Renewal Supermartingale Bound) (#295)
#check @PostTaoBridge.OddCTwistedProposition71Base.tao_twisted_proposition_7_1_c
#print axioms PostTaoBridge.OddCTwistedProposition71Base.tao_twisted_proposition_7_1_c

-- Unconditional AllLevelTwistedFourierDecay (Closes Twisted Proposition 1.17) (#296)
#check @PostTaoBridge.OddCTwistedProposition117Core.tao_twisted_proposition_1_17_uncond
#print axioms PostTaoBridge.OddCTwistedProposition117Core.tao_twisted_proposition_1_17_uncond

-- Unconditional Zero-Premise Odd-c Tao Remark 1.16 Theorem (#297)
#check @PostTaoBridge.OddCTwistedProposition117Core.odd_c_tao_remark_1_16_unconditional
#print axioms PostTaoBridge.OddCTwistedProposition117Core.odd_c_tao_remark_1_16_unconditional

-- Principal Zero-Premise Odd-c Twisted Tao Remark 1.16 Verification Bundle (#298)
#check @PostTaoBridge.OddCTwistedProposition117Core.odd_c_twisted_tao_remark_1_16_core
#print axioms PostTaoBridge.OddCTwistedProposition117Core.odd_c_twisted_tao_remark_1_16_core

-- Unconditional Double-Exp Twisted Decay & Track A5 Critical L^2 Endpoint Bundle (#299)
#check @PostTaoBridge.OddCDoubleExpAndCriticalL2EndpointCore.odd_c_double_exp_and_critical_l2_endpoint_core
#print axioms PostTaoBridge.OddCDoubleExpAndCriticalL2EndpointCore.odd_c_double_exp_and_critical_l2_endpoint_core

-- Unconditional Polynomial-in-(log N) Subexponential Natural-Density Rates Bundle (#300)
#check @PostTaoBridge.OddCQuantPolyLogSubexpNatDensityRateCore.odd_c_quant_polylog_subexp_nat_density_rate_core
#print axioms PostTaoBridge.OddCQuantPolyLogSubexpNatDensityRateCore.odd_c_quant_polylog_subexp_nat_density_rate_core

-- Unconditional Slow-Growth Quantitative Natural-Density Rates Bundle (#301)
#check @PostTaoBridge.OddCSlowGrowthQuantNatDensityRateCore.odd_c_slow_growth_quant_nat_density_rate_core
#print axioms PostTaoBridge.OddCSlowGrowthQuantNatDensityRateCore.odd_c_slow_growth_quant_nat_density_rate_core

-- Unconditional All-τ Stretched-Exponential Finite-N Natural-Density Rates Bundle (#302)
#check @PostTaoBridge.OddCAllTauStretchedExpNatDensityRateCore.odd_c_all_tau_stretched_exp_nat_density_rate_core
#print axioms PostTaoBridge.OddCAllTauStretchedExpNatDensityRateCore.odd_c_all_tau_stretched_exp_nat_density_rate_core

-- Unconditional Quantitative Cesàro Moments, Markov Converses, & Sharp Log-Density Bundle (#303)
#check @PostTaoBridge.OddCQuantCesaroAndMomentMinimaCore.odd_c_quant_cesaro_and_moment_minima_core
#print axioms PostTaoBridge.OddCQuantCesaroAndMomentMinimaCore.odd_c_quant_cesaro_and_moment_minima_core

-- Unconditional Quantitative AP, Short-Interval, & Maximal-Gap Bounds Bundle (#304)
#check @PostTaoBridge.OddCQuantShortIntervalAndArithProgCore.odd_c_quant_short_interval_and_arith_prog_core
#print axioms PostTaoBridge.OddCQuantShortIntervalAndArithProgCore.odd_c_quant_short_interval_and_arith_prog_core

-- Unconditional Dyadic-Interval, Borel-Cantelli Tail, & Dirichlet-Density Bundle (#305)
#check @PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityCore.odd_c_quant_dyadic_shell_and_dirichlet_density_core
#print axioms PostTaoBridge.OddCQuantDyadicShellAndDirichletDensityCore.odd_c_quant_dyadic_shell_and_dirichlet_density_core

-- Unconditional Layer-Cake Critical Exponent, AP Equidistribution, & Forward Cramér Ballot Ceiling (#306)
#check @PostTaoBridge.OddCLocalDescentAndCriticalExponentCore.odd_c_local_descent_and_critical_exponent_core
#print axioms PostTaoBridge.OddCLocalDescentAndCriticalExponentCore.odd_c_local_descent_and_critical_exponent_core

-- Unconditional Odd-c Ceiling, Octave Bottoms, Cost-of-Escape, & Critical-Exponent Bridge (#307)
#check @PostTaoBridge.OddCCeilingAndEscapeBridgeCore.odd_c_ceiling_and_escape_bridge_core
#print axioms PostTaoBridge.OddCCeilingAndEscapeBridgeCore.odd_c_ceiling_and_escape_bridge_core

-- Unconditional Odd-c 3∤b Entry-Atom Fix, 2/5-Power Backward Tree, Dirichlet Fixed-Ceiling Bridge, & Multi-Orbit Escape (#308)
#check @PostTaoBridge.OddCEntryAtomPowAndDirichletCeilingCore.odd_c_entry_atom_pow_and_dirichlet_ceiling_core
#print axioms PostTaoBridge.OddCEntryAtomPowAndDirichletCeilingCore.odd_c_entry_atom_pow_and_dirichlet_ceiling_core

-- Unconditional Odd-c Macro-Step (a, 1^k) Backward Tree, 5/9-Power Entry Atom (K_pos = 20000 / 2200), & Multi-Orbit Escape (#309)
#check @PostTaoBridge.OddCMacroOneTailBackwardTreeAndHalfPlusEscapeCore.odd_c_macro_one_tail_backward_tree_and_half_plus_escape_core
#print axioms PostTaoBridge.OddCMacroOneTailBackwardTreeAndHalfPlusEscapeCore.odd_c_macro_one_tail_backward_tree_and_half_plus_escape_core

-- Unconditional Alpha-Power Abel Summation, sigma <= 5/9 Basin Divergence, 3 | b Dichotomy, & PT #305 Escape Bridge (#310)
#check @PostTaoBridge.OddCFiveNinthsDirichletAndEscapeBridgeCore.odd_c_five_ninths_dirichlet_and_escape_bridge_core
#print axioms PostTaoBridge.OddCFiveNinthsDirichletAndEscapeBridgeCore.odd_c_five_ninths_dirichlet_and_escape_bridge_core

-- Unconditional c-Independent 5x+c Strictly-Increasing Backward-Tree Upper Bounds (11/20, 7/20, 2/5), 3x+c vs 5x+c O(N^{-1/20}) Separation, & Descending a=1 Obstruction (#311)
#check @PostTaoBridge.OddCIncTreeSlopeSeparationCore.odd_c_inc_tree_slope_separation_core
#print axioms PostTaoBridge.OddCIncTreeSlopeSeparationCore.odd_c_inc_tree_slope_separation_core

-- Unconditional General Odd-p Prefix-Stopping Cylinder Bijection, 5x+c Forward Power-Law Escape & Bounded-Step Full-Basin O((B+1) N^{24/25}), and 3x+c vs 5x+c Forward Slope-Foil Dichotomy (#312)
#check @PostTaoBridge.OddCForwardLargeDeviationSlopeDichotomyCore.odd_c_forward_large_deviation_slope_dichotomy_core
#print axioms PostTaoBridge.OddCForwardLargeDeviationSlopeDichotomyCore.odd_c_forward_large_deviation_slope_dichotomy_core

-- Unconditional Universal Odd-p >= 5 Forward Escape, p >= 9 Fast-Decay N^{12/13}, Mod-ord_p(2) Bounded-Step Full-Basin Decay, Sharp p = 3 Phase Transition, and Intrinsic-Horizon k(x) = floor(log_2 x / 3) Convergent Reciprocal Sums & All-sigma Density-1 (#313)
#check @PostTaoBridge.OddCUniversalPAndLogDensityCore.odd_c_universal_p_and_log_density_core
#print axioms PostTaoBridge.OddCUniversalPAndLogDensityCore.odd_c_universal_p_and_log_density_core

-- Unconditional Universal All-Odd p >= 3, All-Odd c >= 1 Optimal Single-Shot 2-Adic Korec Two-Sided Scaling (log_4 p), Concrete 3x + c -> 2 x^{4/5} + 6 c x^{1/20} (3^250 <= 2^397, C_harm = 117129936000), Strict Korec Barrier (> x^{log_4 3 + eta/13}), Phase Transition & Ratio Separation, and All-Odd p >= 5 Full-Horizon No-Dip (#314)
#check @PostTaoBridge.OddCKorecOptimalScalingCore.odd_c_korec_optimal_scaling_core
#print axioms PostTaoBridge.OddCKorecOptimalScalingCore.odd_c_korec_optimal_scaling_core

-- Unconditional Universal All-Odd p >= 3, All-Odd c >= 1 Multi-Stage 2-Adic Affine Bijection & Bit-Conservation Barrier, Unified Everett-Terras KL Rate & Prefactor-1 Finite-N Exponential Tails, Simultaneous Full-Path Trajectory Tube (C_harm_tube = 192/eta^2 + 768/eta^4 + 18432/eta^6), Dynamical 3x + c Stopping-Time Tail, Ratio Tube & Critical-Slope Dichotomy, and Multi-Prime Foil Witnesses (#315)
#check @PostTaoBridge.OddCTrajectoryTubeAndTerrasCore.odd_c_trajectory_tube_and_terras_core
#print axioms PostTaoBridge.OddCTrajectoryTubeAndTerrasCore.odd_c_trajectory_tube_and_terras_core

-- Unconditional Universal All-Odd p >= 3, All-Odd c >= 1 Finite-N Stopping-Time Everett-Terras Large-Deviation Concentration, L^r Moment Convergence O((log(M+2)/M)^{r/2}), Convergent Reciprocal Sum, O(1/log(N+1)) Tao Log Density, All-sigma in [0, 1) Density-1, Permanent Escape and Min Altitude >= x^{1-eps} for Odd p >= 5, and Slope-Foil Separation (#316)
#check @PostTaoBridge.OddCStopTimeConcentrationAndEscapeCore.odd_c_stop_time_concentration_and_escape_core
#print axioms PostTaoBridge.OddCStopTimeConcentrationAndEscapeCore.odd_c_stop_time_concentration_and_escape_core

-- Unconditional Universal All-Odd p >= 3, All-Odd c >= 1 Exact 2-Adic Cramer-Lundberg Ruin Inequalities, Maximal-Excursion L^r Phase Transition at r = 1, Optimal theta_+(3) = 1, All-Odd p >= 5 Downward-Dip Root theta_-(p) & Wall 1/Wall 3 Duality (1 - theta_-(5) = s_*(5)), and Slope-Foil Separation (#317)
#check @PostTaoBridge.OddCLundbergRuinAndExcursionDualityCore.odd_c_lundberg_ruin_and_excursion_duality_core
#print axioms PostTaoBridge.OddCLundbergRuinAndExcursionDualityCore.odd_c_lundberg_ruin_and_excursion_duality_core

-- Unconditional Universal All-Odd p >= 3, All-Odd c >= 1 Exact 2-Adic Two-Barrier Gambler's Ruin, Discrete Overshoot Identities (Infinite & Finite Depth), Lundberg Overshoot Sharpening (p/2)^(-theta_-(p)), Wald Expected Exit-Time Bounds, Uniform Geometric Last-Exit & Occupation Laws on dyadicOddShell M, and 3x - 1 Oscillation Foil Separation (#318)
#check @PostTaoBridge.OddCTwoBarrierRuinWaldAndOccupationCore.odd_c_two_barrier_ruin_wald_and_occupation_core
#print axioms PostTaoBridge.OddCTwoBarrierRuinWaldAndOccupationCore.odd_c_two_barrier_ruin_wald_and_occupation_core

-- Unconditional Universal All-Odd p >= 3, All-Odd c >= 1 Exact 2-Adic Wiener-Hopf Discounted Factorisation, Doob h-Transform Kernels, Cramer-Lundberg Sharpening (72/73 on p = 3 & Closed-Form uDownP p on p >= 5), Record-Epoch Renewal Phase Dichotomy, dyadicOddShell M Actual-Orbit Carry Transfers, and Dual 3x - 1 / 5x + 1 Foil Separation (#319)
#check @PostTaoBridge.OddCWienerHopfRecordRenewalCore.odd_c_wiener_hopf_ladder_renewal_and_excursion_dichotomy_core
#print axioms PostTaoBridge.OddCWienerHopfRecordRenewalCore.odd_c_wiener_hopf_ladder_renewal_and_excursion_dichotomy_core

-- Unconditional Universal All-Odd p >= 3, All-Odd c >= 1 Exact 2-Adic Branching Singularity s_*(p) > 1, Joint (tau_-, w_{tau_-}) Wiener-Hopf GF Factorisation, Finite-Shell Super-Unit GF Bounds (log 2 / log(3/2) on p = 3 vs < 1 & Defective Survival on p >= 5), All-Order Moment Hierarchy (k! / (1 - 18/19)^k), Exact p = 3 Wald Mean/Second-Moment/Variance Brackets (12/5 < E[tau_-] < 5, E[tau_-^2] < 375/4, Var < 88), Actual-Orbit dyadicOddShell M Carry Transfers, Peak-Duration Excursion Couplings, and Dual 3x - 1 / 5x + 1 Foil Separation (#320)
#check @PostTaoBridge.OddCWienerHopfSpitzerCouplingCore.odd_c_wiener_hopf_spitzer_generating_moments_and_excursion_coupling_core
#print axioms PostTaoBridge.OddCWienerHopfSpitzerCouplingCore.odd_c_wiener_hopf_spitzer_generating_moments_and_excursion_coupling_core

-- Unconditional Universal All-Odd p >= 3, All-Odd c >= 1 Multi-Record Ladder Super-Unit Generating Functions, 2-Adic Chernoff Tail, Dual Exponential Record Concentration, NegBin(r, 1/2) Overshoot MGF, and Actual-Orbit Geometric Descent (#321)
#check @PostTaoBridge.OddCWienerHopfMultiLadderDescentCore.odd_c_wiener_hopf_multi_record_ladder_concentration_and_dual_dichotomy_core
#print axioms PostTaoBridge.OddCWienerHopfMultiLadderDescentCore.odd_c_wiener_hopf_multi_record_ladder_concentration_and_dual_dichotomy_core

-- Unconditional Universal All-Odd p >= 3, All-Odd c >= 1 Two-Sided 2-Adic Chernoff Bounds, Running-Maximum Drawup Dichotomy, Occupation & Last-Visit Tails/Moments, Simultaneous Two-Sided Tube, and Finite-Shell Cycle-Return Exclusion Fraction (#322)
#check @PostTaoBridge.OddCCycleNonreturnAndDualCore.odd_c_drawup_occupation_last_visit_and_cycle_nonreturn_dichotomy_core
#print axioms PostTaoBridge.OddCCycleNonreturnAndDualCore.odd_c_drawup_occupation_last_visit_and_cycle_nonreturn_dichotomy_core

-- Conditional Odd-c Basin-Density Closure Bridge & Two-Pincer Lundberg Threshold (El Jaouhari / Nashida Contracts, Track W1C-T1) (#323)
#check @PostTaoBridge.OddCBasinDensityAndLundbergTwoPincerCore.odd_c_basin_density_and_lundberg_two_pincer_core
#print axioms PostTaoBridge.OddCBasinDensityAndLundbergTwoPincerCore.odd_c_basin_density_and_lundberg_two_pincer_core

-- Un-Scooped Odd-c Fixed-Barrier Power-Saving Natural-Density Bounds (Nashida Generalisation, Zero PT #298, Track E2) (#324)
#check @PostTaoBridge.OddCFixedBarrierPowerSavingCore.odd_c_fixed_barrier_power_saving_core
#print axioms PostTaoBridge.OddCFixedBarrierPowerSavingCore.odd_c_fixed_barrier_power_saving_core

-- Odd-c Shaik Linear-in-M Fixed-Barrier Re-Certification Bound (Stage 1 of Two-Piece Odd-c Nashida Bridge, Zero PT #298, Zero MeasureTheory) (#325)
#check @PostTaoBridge.OddCShaikFixedBarrierCore.odd_c_shaik_linear_m_recertification_core
#print axioms PostTaoBridge.OddCShaikFixedBarrierCore.odd_c_shaik_linear_m_recertification_core

-- Conditional Odd-c Shaik and Mazur Two-Piece Stitching Bridge (Stage 2A of Two-Piece Odd-c Nashida Bridge, Zero PT #298, Zero MeasureTheory) (#326)
#check @PostTaoBridge.OddCShaikMazurTwoPieceStitchCore.odd_c_shaik_mazur_two_piece_stitch_core
#print axioms PostTaoBridge.OddCShaikMazurTwoPieceStitchCore.odd_c_shaik_mazur_two_piece_stitch_core

-- Unconditional Odd-c Sharp Terras/Cramer Fixed-Barrier Base-Window Theorem (Flagship 1 M1-B Lever 2, cBSharpConcrete = 33/1000 > 80 * fbFixedRate, Zero PT #298, Zero MeasureTheory) (#327)
#check @PostTaoBridge.OddCSharpCramerFixedBarrierCore.odd_c_sharp_cramer_fixed_barrier_core
#print axioms PostTaoBridge.OddCSharpCramerFixedBarrierCore.odd_c_sharp_cramer_fixed_barrier_core

-- Unconditional Odd-c One-Step Log-Window Recursion at c_s = 1/8 = 5x Nashida/Mazur & Dyadic-Block Dominance (Flagship 1 M1-B Lever 1 Part 1, Zero MeasureTheory) (#328)
#check @PostTaoBridge.OddCUnconditionalOneStepRecursionCore.odd_c_unconditional_one_step_recursion_core
#print axioms PostTaoBridge.OddCUnconditionalOneStepRecursionCore.odd_c_unconditional_one_step_recursion_core

-- Unconditional Twisted Fixed-Sum Finite DFT Decoupling & Strong-Markov Renewal Base (Flagship 1 M1-B, Zero PT #298, Zero MeasureTheory) (#329)
#check @PostTaoBridge.OddCTwistedFixedSumDFTBase.odd_c_twisted_fixed_sum_dft_base
#print axioms PostTaoBridge.OddCTwistedFixedSumDFTBase.odd_c_twisted_fixed_sum_dft_base

-- Unconditional Odd-c Top-Transfer Theorem Eliminating Nashida's NDM2Bounds for All Odd c >= 1, 3 nmid c, A >= 1 (Flagship 1 M1-B, Zero MeasureTheory) (#330)
#check @PostTaoBridge.OddCUnconditionalTopTransferCore.odd_c_unconditional_top_transfer_core
#print axioms PostTaoBridge.OddCUnconditionalTopTransferCore.odd_c_unconditional_top_transfer_core

-- Unconditional Odd-c Tier 1 Fixed-Barrier Headline Record on Literal collatzStep & All Odd c >= 1, 3 nmid c (c' = 33/(9000 ln 2) > 1,508x Nashida, Rational 1/200, Limit 0.00556050 - eps) (#331)
#check @PostTaoBridge.OddCTier1FixedBarrierHeadlineCore.odd_c_tier1_fixed_barrier_headline_core
#print axioms PostTaoBridge.OddCTier1FixedBarrierHeadlineCore.odd_c_tier1_fixed_barrier_headline_core

-- Unconditional Odd-c Tier 2 Fixed-Barrier Headline Record on Literal collatzStep & All Odd c >= 1, 3 nmid c (c' = 132/(13000 ln 2) > 4,178x Nashida, Rational 7/500 > 1/100, Limit 4/9 = 4,391.8x, Supremum (1/3) c'_Cramer - eps = 4,757.8x) (#332)
#check @PostTaoBridge.OddCTier2FixedBarrierHeadlineCore.odd_c_tier2_fixed_barrier_headline_core
#print axioms PostTaoBridge.OddCTier2FixedBarrierHeadlineCore.odd_c_tier2_fixed_barrier_headline_core

-- Unconditional kappa = 9 Irrationality-Measure Adapter Isolating CollatzAnalytic.TwoLogWuPadeKappa9 (Flagship 1 M1-B Tier 3 Diophantine Base, Zero PT #298) (#333)
#check @PostTaoBridge.OddCTwoLogWuKappa9Adapter.odd_c_twolog_wu_kappa9_adapter_core
#print axioms PostTaoBridge.OddCTwoLogWuKappa9Adapter.odd_c_twolog_wu_kappa9_adapter_core

-- Unconditional Tier 3 Characteristic-Function Gap & k-th Order Trapezoidal B-Spline Harmonic Engine (Flagship 1 M1-B Tier 3 Harmonic Base, Zero PT #298) (#334)
#check @PostTaoBridge.OddCBSplineCharFuncBase.odd_c_tier3_bspline_char_func_base
#print axioms PostTaoBridge.OddCBSplineCharFuncBase.odd_c_tier3_bspline_char_func_base

-- Unconditional Odd-c Widened Top-Transfer Theorem (6-step (50/51)^6 < 9/10 annular telescoping reducing trivial low-n tail from 2 X^(-1/51) to 2 X^(-1/10), Flagship 1 M1-B Tier 3) (#335)
#check @PostTaoBridge.OddCWidenedTopTransferCore.odd_c_widened_top_transfer_core
#print axioms PostTaoBridge.OddCWidenedTopTransferCore.odd_c_widened_top_transfer_core

-- Pure-Kernel Artanh Rational Bounds (cPrimeTier3Rational = 1/20 > 14,260x Nashida r8, cramerPowerSavingCeiling > 14,273x Nashida r8) & Parametric Tier 3 Master Stitch Engine (#336)
#check @PostTaoBridge.OddCTier3CramerRationalBoundsBase.odd_c_tier3_cramer_rational_bounds_base
#print axioms PostTaoBridge.OddCTier3CramerRationalBoundsBase.odd_c_tier3_cramer_rational_bounds_base

-- Unconditional Target Tier 3 Sharp Cramer Power-Saving Headline on Literal collatzStep & All Odd c >= 1, 3 nmid c (c' = 1/20 > 14,260x Nashida r8 and forall eps > 0, c' = 1 - h_2(1/log_2 3) - eps > 14,273x Nashida r8) (#337)
#check @PostTaoBridge.OddCTier3SharpCramerHeadlineCore.odd_c_tier3_sharp_cramer_headline_core
#print axioms PostTaoBridge.OddCTier3SharpCramerHeadlineCore.odd_c_tier3_sharp_cramer_headline_core

-- Conditional Odd-c Two-Window Parametric Fixed-Barrier Stitch, Lossless Convex Fixed-k Slice CS, +c <-> -c Duality, Arbitrary-Small-beta Upgrade to PT #337, & 7/7 Multi-Foil Witnesses (Zero MeasureTheory) (#338)
#check @PostTaoBridge.OddCTwoWindowParametricStitchCore.odd_c_two_window_parametric_stitch_core
#print axioms PostTaoBridge.OddCTwoWindowParametricStitchCore.odd_c_two_window_parametric_stitch_core

-- Multi-Window Quartic Optimum No-Go, Universal p' >= 2 Ridge Barrier, All-k Coset-Parseval Satellite Cascade, Shifted Archimedean Lift (lam < sqrt 3), Partial-t Dirichlet Kernel, & Zero-y0-Dispersion Lower Bound (Zero MeasureTheory) (#339)
#check @PostTaoBridge.OddCMultiWindowQuarticAndCosetBarrierCore.odd_c_multi_window_quartic_and_coset_barrier_core
#print axioms PostTaoBridge.OddCMultiWindowQuarticAndCosetBarrierCore.odd_c_multi_window_quartic_and_coset_barrier_core

-- Unconditional Odd-c Uniform-in-Translate Interval Labelled-Image Compression, Depth-Shifted Cramer Envelope, & Conditional Super-Cramer Walsh-Fourier/TV Upgrade Interface (PT #340, credits hailstone_trio / rStation collatz_518, Zero MeasureTheory)
#check @PostTaoBridge.OddCIntervalCompressionCore.pt340_odd_c_interval_compression_and_translate_core
#print axioms PostTaoBridge.OddCIntervalCompressionCore.pt340_odd_c_interval_compression_and_translate_core

-- Unconditional Odd-c Separated Base-4 Carry Algebra, 2^s-Block Walsh-Fourier Character Factorisation, Bit-2 Overlap TV = 1/2 Boundary, Two-Log Wu kappa = 9 Carry-Gap Bridge, & Decoupled Super-Cramer Interval Compression (PT #341, credits hailstone_trio / rStation collatz_518, Zero MeasureTheory)
#check @PostTaoBridge.OddCIntervalCompressionSuperCramerCore.pt341_odd_c_separated_carry_super_cramer_core
#print axioms PostTaoBridge.OddCIntervalCompressionSuperCramerCore.pt341_odd_c_separated_carry_super_cramer_core

-- Unconditional Odd-c Non-Aligned Interval Block-Remainder Decomposition, Box-Constrained Exact Discrete Extreme-Point TV Bound (ratio = 1 Sharpness at R = 1 and R = L - 1), Smooth Concave 4x Envelope, Non-Aligned Labelled-Image Compression, Exact 4x Super-Cramer M/L Threshold Reduction, & Pure-Kernel c = 1, 5, 7 Witnesses (PT #342, credits hailstone_trio / rStation collatz_518, Zero MeasureTheory)
#check @PostTaoBridge.OddCIntervalCompressionNonAlignedCore.pt342_odd_c_nonaligned_interval_remainder_core
#print axioms PostTaoBridge.OddCIntervalCompressionNonAlignedCore.pt342_odd_c_nonaligned_interval_remainder_core

/- APAF Bioinformatics | Part3.lean | Approved | 2027-01-01 -/
