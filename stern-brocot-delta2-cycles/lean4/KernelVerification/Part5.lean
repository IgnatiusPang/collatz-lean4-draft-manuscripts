/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
import CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffCore
import CollatzAnalytic.GeneralPrimeKakutaniCornerCore
import CollatzAnalytic.MacroChainResolventKirchhoffCore
import CollatzAnalytic.SyracuseStepAlgebraAndAltCentreChainCore
import CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore
import CollatzAnalytic.MahlerAndCongruenceCoveringInstantiationsCore
import CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore
import CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore
import CollatzAnalytic.KrasikovSingleSpeedHolderReductionCore
import CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityCore
import CollatzAnalytic.KrasikovWindowedParsevalCarryShellCore
import CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceCore
import CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionCore
import CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionCore
import CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingCore
import CollatzAnalytic.KrasikovReverseDepthPartitionAndSubexpThresholdCore
import CollatzAnalytic.KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceCore
import CollatzAnalytic.KrasikovDeflectionTerminationValuationCancellationAndSubBudgetConverseCore
import CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningCore
import CollatzAnalytic.KrasikovT0PrefixFlatteningCore
import CollatzAnalytic.KrasikovSubBudgetMprefLqCore
import CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsCore
import CollatzSynthesis.SubDoubleExpStationaryChi2
import CollatzSynthesis.UntruncatedStationaryChi2Core
import CollatzAnalytic.Section7SubDoubleExpMDiv
import CollatzAnalytic.KrasikovT0PrefixStretchedLogHighShell
import CollatzAnalytic.KrasikovT0PrefixStretchedLogUnshifted
import CollatzAnalytic.Section7P5SubDoubleExpProp117
import CollatzAnalytic.KirchhoffHolderJacobianDichotomyAndP5TwinCore
import CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore
import CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore
import CollatzAnalytic.PadicMellinAndSaddleSharpnessCore
import CollatzAnalytic.TwinRootOpNormBarrierCore
import CollatzAnalytic.PadicCosetTensorAndAmenableBarrierCore
import CollatzAnalytic.PostAmenableIdentitiesAndParityRuleCore
import CollatzAnalytic.HyperbolaSectorsShrinkingMarginAndPeeledRecursionCore
import CollatzAnalytic.KpSectorTransitionEllSufAndPrimeSeparationCore
import CollatzAnalytic.P3AllQBernsteinOrbitRayleighAndPrimitiveShellCore
import CollatzAnalytic.AdditiveFourierDiagonalAnnihilationToeplitzEll1AndSB738BridgeCore
import CollatzAnalytic.P3Term12SelfSimilarityRemainderDoublingAndDE0647BarriersCore
import CollatzAnalytic.ClosedCycleEndpointDropAndW88Core
import CollatzAnalytic.ZeroZeroFreeLinearBoundedRunAndCrossPairCore
import CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity
import CollatzAnalytic.PrimePowZsigmondyLteAndSB745Core
import CollatzAnalytic.OneOneOneFreeChernoffAndSB746Core
import CollatzAnalytic.AllAFreeChernoffAndSB747Core
import CollatzAnalytic.TwoSidedABFreeChernoffAndSB748Core
import CollatzAnalytic.B2AffineAutomatonAndSB749Core
import CollatzAnalytic.CramerCutCouplingRotMinCeilingAndSB750Core
import CollatzAnalytic.FloorAlphaRotMinTwoCutCramerAndSB751Core
import CollatzAnalytic.SyracusePrimitiveHadamardAndPostnikovCore
import CollatzAnalytic.SyracuseMinEntropyTransitionAndPlancherelCore

/-!
# End-to-End Lean 4 Kernel Verification (`KernelVerification.Part5`)

Active standalone Mathlib-only Kirchhoff and Syracuse step-algebra frontier (`~18`-file cone):
- `#625` (`GeneralPrimeKirchhoffOperatorCore`),
- `#627` (`GeneralPrimeTruncatedSubshiftKirchhoffCore`),
- `#628` (`GeneralPrimeKakutaniCornerCore`),
- `#629` (`MacroChainResolventKirchhoffCore`),
- `#630` (`SyracuseStepAlgebraAndAltCentreChainCore`),
- `#631` (`PeriodicCrossPrimeAndMultiPairPillaiCore`), and
- `#642` (`MahlerAndCongruenceCoveringInstantiationsCore`),
- `#710` (`KrasikovReversibleStationaryChainCheegerCore`),
- `#711` (`KrasikovMultiStepForwardKernelDoeblinCore`),
- `#712` (`KrasikovSingleSpeedHolderReductionCore`), and
- `#713` (`KrasikovConditionalSumTiltingAndCarryCapacityCore`), and
- `#714` (`KrasikovWindowedParsevalCarryShellCore`), and
- `#715` (`KrasikovOffDiagCarryCovarianceAndHalvingInvarianceCore`), and
- `#716` (`KrasikovMultiWindowHolderAndLastStepAntiCollisionCore`), and
- `#717` (`KrasikovSameSumInjectivityAndArchimedeanAntiCollisionCore`), and
- `#718` (`KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingCore`), and
- `#719` (`KrasikovReverseDepthPartitionAndSubexpThresholdCore`), and
- `#720` (`KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceCore`), and
- `#721` (`KrasikovDeflectionTerminationValuationCancellationAndSubBudgetConverseCore`), and
- `#722` (`KrasikovRawCarryMartingaleFlatteningCore`), and
- `#723` (`KrasikovT0PrefixFlatteningCore`), and
- `#724` (`KrasikovSubBudgetMprefLqCore`), and
- `#725` (`KrasikovMultistepTreeDoublingAndWarmGibbsCore`), and
- `#726` (`SubDoubleExpStationaryChi2`), and
- `#727` (`UntruncatedStationaryChi2Core`), and
- `#728` (`Section7SubDoubleExpMDiv`, `KrasikovT0PrefixStretchedLogHighShell`, `KrasikovT0PrefixStretchedLogUnshifted`),
- `#729` (`Section7P5SubDoubleExpProp117`),
- `#730` (`KirchhoffHolderJacobianDichotomyAndP5TwinCore`),
- `#731` (`OddPrimeLqCollisionTrichotomyBase`, `OddPrimeLqCollisionTrichotomyCore`), and
- `#732` (`KrasikovSharpThetaQPhaseBoundaryCore`),
- `#733` (`PadicMellinAndSaddleSharpnessCore`),
- `#734` (`TwinRootOpNormBarrierCore`),
- `#735` (`PadicCosetTensorAndAmenableBarrierCore`),
- `#736` (`PostAmenableIdentitiesAndParityRuleCore`),
- `#737` (`HyperbolaSectorsShrinkingMarginAndPeeledRecursionCore`), and
- `#738` (`KpSectorTransitionEllSufAndPrimeSeparationCore`), and
- `#742` (`ClosedCycleEndpointDropAndW88Core`), and
- `#743` (`NonCovariantSlopePinchingAndCyclotomicBase`, `ZeroZeroFreeLinearBoundedRunAndCrossPairCore`), and
- `#744` (`UniversalSlopeConesGFloorAndDispersionBase`, `DualLinearDSolitonDominanceAndPureBlockInjectivity`), and
- `#745` (`CompositePrimitiveInjectivityAndZeroHypSB742`, `OneOneOneFreeSuperBlockBoundedAscentBase`, `PrimePowZsigmondyLteAndSB745Core`), and
- `#746` (`QuotientCarryLtePreClimbAndBreachDichotomy`, `CoupledDispersionAndBalancedG2Base`, `OneOneOneFreeChernoffAndSB746Core`), and
- `#747` (`TwoStepQuotientCouplingAndUrMinStaircase`, `CompositeGCarryEnvelopeAndUnbalG2Base`, `AllAFreeChernoffAndSB747Core`), and
- `#748` (`KCircuitThreeAdicLteAndZeroSchlickeweiBase`, `CoprimeRotMinAndEliahouBase`, `TwoSidedABFreeChernoffAndSB748Core`), and
- `#749` (`MultiRotMomentsAndCappedPadicBase`, `CyclicReturnBoundedDropBase`, `B2AffineAutomatonAndSB749Core`), and
- `#750` (`B2MacroPhaseAutomatonAndMiMFloorBase`, `SpikeQuotientLockAndPrefixTelescopingBase`, `CramerCutCouplingRotMinCeilingAndSB750Core`), and
- `#751` (`RAlt2AndThreeLetterMacroAutomatonBase`, `SSpikeDichotomyAndR12QuotientLockBase`, `FloorAlphaRotMinTwoCutCramerAndSB751Core`), and
- `#752` (`SyracusePrimitiveCharactersBase`, `SyracusePrimitiveHadamardAndPostnikovBase`, `SyracusePrimitiveAliasingAndCosetBase`, `SyracusePrimitiveCosetExtremalBase`, `SyracusePrimitiveHadamardAndPostnikovCore`), and
- `#753` (`SyracuseMinEntropyTransitionBase`, `SyracusePlancherelAutocorrelationBase`, `SyracuseFourthMomentBase`, `SyracuseFibreOscillationBase`, `SyracuseMinEntropyTransitionAndPlancherelCore`).
-/

-- Universal All-Odd-Prime Kirchhoff Operator, Dead Cosets, & Slope Dichotomy (#625)
#check @CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore.general_prime_kirchhoff_universal_nilpotency_dead_cosets_and_slope_dichotomy_core
#print axioms CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore.general_prime_kirchhoff_universal_nilpotency_dead_cosets_and_slope_dichotomy_core

-- General-Prime Truncated 0^A-Free Subshift Kirchhoff Operator & Dichotomy (#627)
#check @CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffCore.general_prime_truncated_subshift_kirchhoff_nilpotency_dead_cosets_and_dichotomy_core
#print axioms CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffCore.general_prime_truncated_subshift_kirchhoff_nilpotency_dead_cosets_and_dichotomy_core

-- General-Prime Kakutani Corner-Factor Dichotomy & Moment-Phase Theorem (#628)
#check @CollatzAnalytic.GeneralPrimeKakutaniCornerCore.general_prime_kakutani_corner_dichotomy_and_moment_phase_core
#print axioms CollatzAnalytic.GeneralPrimeKakutaniCornerCore.general_prime_kakutani_corner_dichotomy_and_moment_phase_core

-- Macro-Chain Resolvent, Sherman-Morrison Eigenvalue, & Endpoint Lock (#629)
#check @CollatzAnalytic.MacroChainResolventKirchhoffCore.macro_chain_resolvent_kirchhoff_sherman_morrison_and_endpoint_lock_core
#print axioms CollatzAnalytic.MacroChainResolventKirchhoffCore.macro_chain_resolvent_kirchhoff_sherman_morrison_and_endpoint_lock_core

-- Syracuse Step Algebra, 0^A-Free Resolvent, & Alternating-Centre Chains (#630)
#check @CollatzAnalytic.SyracuseStepAlgebraAndAltCentreChainCore.syracuse_step_algebra_subshift_resolvent_and_alt_centre_chain_core
#print axioms CollatzAnalytic.SyracuseStepAlgebraAndAltCentreChainCore.syracuse_step_algebra_subshift_resolvent_and_alt_centre_chain_core

-- Periodic-Multiplier Algebra, Cross-Prime Equilibrium, & 00-Free Pillai Core (#631)
#check @CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore.periodic_cross_prime_kirchhoff_and_multi_pair_pillai_core
#print axioms CollatzAnalytic.PeriodicCrossPrimeAndMultiPairPillaiCore.periodic_cross_prime_kirchhoff_and_multi_pair_pillai_core

-- Standalone Pure-Mathlib Projective Digit-Erasure Algebra, General-Base Kirchhoff, Mahler-Cartier, & Disjoint Congruence Coverings (#642)
#check @CollatzAnalytic.MahlerAndCongruenceCoveringInstantiationsCore.projective_digit_erasure_general_base_mahler_and_covering_core
#print axioms CollatzAnalytic.MahlerAndCongruenceCoveringInstantiationsCore.projective_digit_erasure_general_base_mahler_and_covering_core

-- Standalone Pure-Finset Reversible Stationary Chain, Forward Syracuse Fibre Compression, Cheeger Symmetry, & SB #677 Spectral Gap Contrast (#710)
#check @CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore.krasikov_reversible_stationary_chain_cheeger_core
#print axioms CollatzAnalytic.KrasikovReversibleStationaryChainCheegerCore.krasikov_reversible_stationary_chain_cheeger_core

-- Standalone Pure-Finset Multi-Step Forward Syracuse Kernel, Gram-Matrix Chi-Squared Spectral Parity, Doeblin/Sigma2 Monotonicity, & SB #677 Disjoint-Support Contrast (#711)
#check @CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore.krasikov_multistep_forward_kernel_doeblin_core
#print axioms CollatzAnalytic.KrasikovMultiStepForwardKernelDoeblinCore.krasikov_multistep_forward_kernel_doeblin_core

-- Standalone Pure-Finset Single-Speed Holder Carry-Escape Reduction, Halving Containment, Renyi-q Capacity Boundary, & SB #677 Zero-Carry Contrast (#712)
#check @CollatzAnalytic.KrasikovSingleSpeedHolderReductionCore.krasikov_single_speed_holder_reduction_core
#print axioms CollatzAnalytic.KrasikovSingleSpeedHolderReductionCore.krasikov_single_speed_holder_reduction_core

-- Standalone Pure-Finset Conditional Sum Tilting, Typical-Parent Window Concentration, Carry Renyi-q Capacity Ceiling, Windowed q=2 Slack Recovery, Two-Map L^q Recursion & Phase Dichotomy, & SB #677 Contrast (#713)
#check @CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityCore.krasikov_conditional_sum_tilting_and_carry_capacity_core
#print axioms CollatzAnalytic.KrasikovConditionalSumTiltingAndCarryCapacityCore.krasikov_conditional_sum_tilting_and_carry_capacity_core

-- Standalone Additive & Multiplicative Carry-Shell Parseval Pythagoras, Word-Collision Split, General-(p, alpha) Windowed q=2 Shannon Capacity, Carry-Shell-Ratio Markov Good-Parent Floor, & SB #677 Contrast (#714)
#check @CollatzAnalytic.KrasikovWindowedParsevalCarryShellCore.krasikov_windowed_parseval_carry_shell_core
#print axioms CollatzAnalytic.KrasikovWindowedParsevalCarryShellCore.krasikov_windowed_parseval_carry_shell_core

-- Standalone Two-Scale Off-Diagonal Carry Covariance, Per-Shell Ramanujan Valuation, Non-Wieferich Last-Step Anti-Collision, OffDiag-to-CSR2 Markov Transfer, SB #677 Positive Contrast, & Off-Shell Halving Centred-Moment Invariance (#715)
#check @CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceCore.krasikov_offdiag_carry_covariance_and_halving_invariance_core
#print axioms CollatzAnalytic.KrasikovOffDiagCarryCovarianceAndHalvingInvarianceCore.krasikov_offdiag_carry_covariance_and_halving_invariance_core

-- Standalone Universal Decrement Anti-Collision, Windowed Geometric Lag Antitonicity, Exact Closed-Form Negative Shell/Total Ratios, Non-Wieferich LTE, Unconditional lcp = b - 1 Off-Diagonal Non-Positivity, Bulk-Mode (W_bulk) & Multi-Window (W_K) Union Single-Speed Holder Carry-Escape (#716)
#check @CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionCore.krasikov_multi_window_holder_and_last_step_anti_collision_core
#print axioms CollatzAnalytic.KrasikovMultiWindowHolderAndLastStepAntiCollisionCore.krasikov_multi_window_holder_and_last_step_anti_collision_core

-- Standalone Cleared-Denominator Same-Sum Injectivity, Sharp Archimedean Sandwich & Zero-Exclusion Anti-Collision, Exact lcp = b - 2 Delta_S = 0 Non-Wieferich Anti-Collision (All T, p = 3 & p = 5), & Bimodal Pigeonhole Bulk-Mode Holder Escape (#717)
#check @CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionCore.krasikov_same_sum_injectivity_and_archimedean_anti_collision_core
#print axioms CollatzAnalytic.KrasikovSameSumInjectivityAndArchimedeanAntiCollisionCore.krasikov_same_sum_injectivity_and_archimedean_anti_collision_core

-- Standalone Single-Sum Slice Alpha-Invariance, Parseval Carry-Energy Floor (-1 <= carryCovRatio), K-Atom Renyi-q Ceiling, (4/7, 2/7, 1/7) Geometric-Halving DE-0549 Spike Law, Pole-Excised Width-Floored Bulk Holder Escape, & lcp = b - 3 Diagonal Non-Wieferich Zero-Collision (#718)
#check @CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingCore.krasikov_single_sum_carry_floor_and_halving_spike_ceiling_core
#print axioms CollatzAnalytic.KrasikovSingleSumCarryFloorAndHalvingSpikeCeilingCore.krasikov_single_sum_carry_floor_and_halving_spike_ceiling_core

-- Standalone Reverse-Depth Carry Partition & k = 1 Same-Sum Vanishing, Multi-Shell Nested-Projection Convex Laws, Universal k-Term Cancellation, Sharpened lcp = b - 3 Positive-Entry Diagonal Bounds (T <= 55/56, 501/502, sharp T = 57), & Subexponential Deeply-Cold Threshold Calibration (#719)
#check @CollatzAnalytic.KrasikovReverseDepthPartitionAndSubexpThresholdCore.krasikov_reverse_depth_partition_and_subexp_threshold_core
#print axioms CollatzAnalytic.KrasikovReverseDepthPartitionAndSubexpThresholdCore.krasikov_reverse_depth_partition_and_subexp_threshold_core

-- Standalone Renyi-q Aspect-Ratio Ceiling & Scale-d Unsigned Holder Dichotomy, 3-Adic 7 mod 9 Backward-Lift Annihilation & 1/40 (565 mod 729) Two-Branch Deflection Confluence, & Length-k Prefix-Invariance of Reverse-Depth Collisions and Deficit D_k(T) (#720)
#check @CollatzAnalytic.KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceCore.krasikov_aspect_ratio_ceiling_cold_deflection_and_prefix_invariance_core
#print axioms CollatzAnalytic.KrasikovAspectRatioCeilingColdDeflectionAndPrefixInvarianceCore.krasikov_aspect_ratio_ceiling_cold_deflection_and_prefix_invariance_core

-- Standalone 4 mod 9 Active k = 2 Hot-Lift Escape & 2-Step 1/40 Deflection Termination (Plus 5/119 Fixed Point), Prime-General Valuation-Stratified Top-Digit Annihilation, & Sub-Budget Shrinking-tau Holder Converse and Unit-Ring Sigma Offset (#721)
#check @CollatzAnalytic.KrasikovDeflectionTerminationValuationCancellationAndSubBudgetConverseCore.krasikov_deflection_termination_valuation_cancellation_and_subbudget_converse_core
#print axioms CollatzAnalytic.KrasikovDeflectionTerminationValuationCancellationAndSubBudgetConverseCore.krasikov_deflection_termination_valuation_cancellation_and_subbudget_converse_core

-- Standalone Unconditional Raw-Carry Martingale KL/TV/L^q Flattening (T0-raw), 2-Uniform Convexity, SB #677 & Frozen Separations, and SB #671 Finite alpha_max Upper Bound (#722)
#check @CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningCore.krasikov_raw_carry_martingale_flattening_core
#print axioms CollatzAnalytic.KrasikovRawCarryMartingaleFlatteningCore.krasikov_raw_carry_martingale_flattening_core

-- Standalone Unconditional T0-prefix-unshifted & T0-prefix-shifted Flattening (p = 3, all 3 nmid c, alpha = 1, 1 <= q < 2, fixed d >= 1), Ramanujan d >= 2 Annihilation, & SB #677 det1 Separation (#723)
#check @CollatzAnalytic.KrasikovT0PrefixFlatteningCore.krasikov_t0_prefix_unshifted_and_shifted_flattening_core
#print axioms CollatzAnalytic.KrasikovT0PrefixFlatteningCore.krasikov_t0_prefix_unshifted_and_shifted_flattening_core

-- Standalone Unconditional Sub-Budget ExactPrefixGood L^{q'} Bound, Polynomial-Block (d <= c_0 b^{9/16}) T0-prefix-unshifted Upgrade, Sharp Shifted CLT Barrier, & Wieferich p = 1093 Q2 Refutation (#724)
#check @CollatzAnalytic.KrasikovSubBudgetMprefLqCore.krasikov_subbudget_mpref_lq_and_polyblock_t0_prefix_core
#print axioms CollatzAnalytic.KrasikovSubBudgetMprefLqCore.krasikov_subbudget_mpref_lq_and_polyblock_t0_prefix_core

-- Standalone Universal All-Odd-Prime Multi-Step Tree-Doubling Monotonicity, Bernstein-Certified Mod-27 All-Alpha in (0, 1] alpha_max < 2 Bound, Two-Sided Gibbs Taylor-Tree-Doubling Equivalence, & Superpolynomial Warm-Region Truncation Reduction (#725)
#check @CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsCore.krasikov_multistep_tree_doubling_and_warm_gibbs_core
#print axioms CollatzAnalytic.KrasikovMultistepTreeDoublingAndWarmGibbsCore.krasikov_multistep_tree_doubling_and_warm_gibbs_core

-- Standalone Unconditional Sub-Doubly-Exponential Twisted Proposition 1.17 (exp(c_0 A^{5/2})), Slack-Free Log-Domain L^1 Step Absorption (Retiring 40^9 + 205), Stretched-Logarithmic Decay (exp(-c_s (log(M + 2))^{5/3})) for L^1 Step, nu_M-Weighted chi^2, Warm-Region Gibbs chi^2, and Gibbs delta_M, Plus Untruncated E_Haar[chi^2_M] Foil Witness (#726)
#check @CollatzAnalytic.stage_whiteCount_prob_bound_gen
#check @CollatzAnalytic.SubDoubleExpTwistedFourierDecay
#check @CollatzAnalytic.tao_twisted_proposition_1_17_subdouble_exp_subgap
#check @CollatzAnalytic.tao_twisted_proposition_1_17_subdouble_exp
#check @CollatzSynthesis.SubDoubleExpStepAbsorption.twisted_liftDiffC_l1_subdouble_exp_decay_aux
#check @CollatzSynthesis.SubDoubleExpStationaryChi2.twisted_liftDiffC_l1_subdouble_exp_decay
#check @CollatzSynthesis.SubDoubleExpStationaryChi2.p3_a1_l1_and_nu_chi2_stretched_log_decay
#check @CollatzSynthesis.SubDoubleExpStationaryChi2.p3_a1_warm_gibbs_chi2_and_delta_stretched_log_decay
#check @CollatzSynthesis.SubDoubleExpStationaryChi2.untruncated_haar_chi2_foil_witness
#check @CollatzSynthesis.SubDoubleExpStationaryChi2.subdoubleexp_nonvacuity_and_scope_witness
#check @CollatzSynthesis.SubDoubleExpStationaryChi2.subdoubleexp_prop117_and_stationary_chi2_core
#print axioms CollatzSynthesis.SubDoubleExpStationaryChi2.subdoubleexp_prop117_and_stationary_chi2_core

-- Standalone Unconditional Reverse-Minkowski Operator, Exact Eigenpairs, Compact k = 2/3 Certificates, DE-0578 Strict Barrier, and Untruncated Stationary Chi-Squared Stretched-Log Closure (#727)
#check @CollatzAnalytic.ReverseMinkowskiOperatorBase.rmLiftOp_global_mean_conservation
#check @CollatzAnalytic.ReverseMinkowskiOperatorBase.rmLiftOp_lift_compat
#check @CollatzAnalytic.ReverseMinkowskiOperatorBase.rmLiftOp_rmOp_le_rmOp_rmLiftOp
#check @CollatzAnalytic.ReverseMinkowskiInductionAndBarrier.rm_subeig_induction_neg_moment
#check @CollatzAnalytic.ReverseMinkowskiInductionAndBarrier.rm_subeig_induction_inf
#check @CollatzAnalytic.ReverseMinkowskiInductionAndBarrier.rm_operator_strict_barrier
#check @CollatzAnalytic.ReverseMinkowskiCertificates.p3_k1_rm_inf_exact_eigenpair
#check @CollatzAnalytic.ReverseMinkowskiCertificates.p5_k1_a1_exact_and_four_regime_separation
#check @CollatzAnalytic.ReverseMinkowskiCertificates.rm_local_res_sound_p3_a1
#check @CollatzAnalytic.ReverseMinkowskiCertificates.p3_a1_k3_rm_certificates
#check @CollatzSynthesis.UntruncatedStationaryChi2Core.p3_all_c_uniform_gibbsZ_q0
#check @CollatzSynthesis.UntruncatedStationaryChi2Core.markov_coldSet_le_of_gibbsZ
#check @CollatzSynthesis.UntruncatedStationaryChi2Core.p3_a1_untruncated_chi2_and_sub_q0_tilted_interp
#check @CollatzSynthesis.UntruncatedStationaryChi2Core.p3_a1_untruncated_haar_chi2_stretched_log_closure
#check @CollatzSynthesis.UntruncatedStationaryChi2Core.beta_ge_q0_tilted_chi2_foil_witness
#check @CollatzSynthesis.UntruncatedStationaryChi2Core.rm_operator_and_untruncated_chi2_core
#print axioms CollatzSynthesis.UntruncatedStationaryChi2Core.rm_operator_and_untruncated_chi2_core

-- Standalone Unconditional General-M_div >= 16 Sub-Doubly-Exponential Twisted Proposition 1.17, High-Shell Stretched-Log Decay (exp(-c*(log b)^(5/3))), and Arbitrary Sublinear d <= c_eps * b^(1 - eps) T0-Prefix-Unshifted Flattening (#728)
#check @CollatzAnalytic.stageK_mdiv_lower_bound
#check @CollatzAnalytic.tao_twisted_proposition_1_17_subdouble_exp_subgap_mdiv
#check @CollatzAnalytic.KrasikovT0PrefixStretchedLogHighShell.p3_a1_pref_high_shell_twisted_l1_subdouble_exp_mdiv
#check @CollatzAnalytic.KrasikovT0PrefixStretchedLogHighShell.p3_a1_pref_high_shell_twisted_l1_stretched_log_mdiv
#check @CollatzAnalytic.KrasikovT0PrefixStretchedLogUnshifted.p3_a1_t0_prefix_unshifted_subdouble_exp_sublinear
#check @CollatzAnalytic.KrasikovT0PrefixStretchedLogUnshifted.p3_a1_t0_prefix_unshifted_stretched_log_sublinear
#check @CollatzAnalytic.KrasikovT0PrefixStretchedLogUnshifted.p3_a1_t0_prefix_unshifted_stretched_log_nonvacuity_witness
#check @CollatzAnalytic.KrasikovT0PrefixStretchedLogUnshifted.krasikov_t0_prefix_stretched_log_and_sublinear_core
#print axioms CollatzAnalytic.KrasikovT0PrefixStretchedLogUnshifted.krasikov_t0_prefix_stretched_log_and_sublinear_core

-- Standalone Unconditional p = 5 General-q_0 (q_0 in [163/256, 327/512] Containing p5_twin) Sub-Doubly-Exponential Twisted Proposition 1.17 for All M_div >= 16, Plus Rational-Bracket IVT Twin-Root Non-Vacuity Witness (#729)
#check @CollatzAnalytic.tao_twisted_proposition_1_17_p5_twin_interval_nonvacuity_witness
#check @CollatzAnalytic.tao_lemma_7_7_p5_stop
#check @CollatzAnalytic.tao_lemma_7_9_p5_vertical
#check @CollatzAnalytic.tao_lemma_7_10_p5_large_triangles
#check @CollatzAnalytic.stage_whiteCount_prob_bound_p5_gen
#check @CollatzAnalytic.stageKDiv_mdiv_lower_bound
#check @CollatzAnalytic.tao_twisted_proposition_1_17_p5_subdouble_exp_subgap
#check @CollatzAnalytic.tao_twisted_proposition_1_17_p5_general_q0_core
#print axioms CollatzAnalytic.tao_twisted_proposition_1_17_p5_general_q0_core

-- Standalone Odd-Prime Syracuse Word Injectivity, Holder-L^q Jacobian-Mismatch Dichotomy, & p = 5 Twin Structure (#730)
#check @CollatzAnalytic.KirchhoffHolderJacobianDichotomyAndP5TwinCore.kirchhoff_holder_jacobian_dichotomy_and_p5_twin_core
#print axioms CollatzAnalytic.KirchhoffHolderJacobianDichotomyAndP5TwinCore.kirchhoff_holder_jacobian_dichotomy_and_p5_twin_core

-- Standalone Odd-Prime L^q-Collision Threshold, Unique p = 5 L^2 Supercriticality, and T_m Affine-Shift Parseval Decomposition (#731, Base 443L + Core 542L)
#check @CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.sum_rpow_le_rpow_sum
#check @CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.periodic_geom_rpow_sum_ge
#check @CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.klCycleSum_lq_superadditive
#check @CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.statSyracuseDensity_lq_exp_lower_bound
#check @CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.cq_twin_threshold_trichotomy
#check @CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.l2_unique_p5_supercritical_trichotomy
#check @CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.klCycleSum_l2_two_map_energy_identity_standalone
#check @CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.klCycleSum_l2_affine_shift_tm_identity
#check @CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.klCycleSum_l2_cs_upper_bound_eq_p
#check @CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.uniform_l2_bounded_of_shift_corr_bound
#check @CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.four_regime_nonvacuity_witnesses
#check @CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.odd_prime_lq_collision_trichotomy_core
#print axioms CollatzAnalytic.OddPrimeLqCollisionTrichotomyCore.odd_prime_lq_collision_trichotomy_core

-- Standalone Sharp theta_q Phase Boundary, Exact Exponential Growth Limit, and Linear-d L^1 -> L^q Reduction (#732, 643L, Zero MeasureTheory, Zero Legacy Hubs)
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.thetaQ
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.thetaOnePlus
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.budget_le_iff_le_thetaQ
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.thetaQ_lt_thetaOnePlus
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.thetaOnePlus_bracket
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.thetaQ_five_quarters_bracket
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.thetaQ_three_halves_bracket
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.lpNorm_one_p3PrefDensityOnUnit_eq_one
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.p3_a1_pref_lpMean_sharp_lower_bound
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.p3_a1_pref_supercritical_blowup
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.p3_a1_pref_exact_growth_rate_limit
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.p3_a1_linear_d_poly_weighted_t0_reduction
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.p3_a1_uniform_lqp_l1_to_lq_reduction
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.krasikov_sharp_theta_q_nonvacuity_witness
#check @CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.krasikov_sharp_theta_q_phase_boundary_core
#print axioms CollatzAnalytic.KrasikovSharpThetaQPhaseBoundaryCore.krasikov_sharp_theta_q_phase_boundary_core

-- Standalone Odd-Prime p-Adic Mellin Factorisation, Complete M >= 2 Flat Isometry, Half-Exponent Saddle Separation, & Closed-Form MSB Kernel (#733, 4 files < 780L each, Zero MeasureTheory, Zero Legacy Hubs)
#check @CollatzAnalytic.PadicMellinAndSaddleSharpnessCore.padic_mellin_and_saddle_sharpness_core
#print axioms CollatzAnalytic.PadicMellinAndSaddleSharpnessCore.padic_mellin_and_saddle_sharpness_core

-- Standalone General-c Physical 2^k-Shift Autocorrelation, Universal Twin-Root d_1 Barrier vs C_2 < 1 & Non-Wieferich d_2 Contraction, and Exact Signed 2-Step Fixed-Total Shell Expansion (#734, 4 files < 650L each, Zero MeasureTheory, Zero Legacy Hubs)
#check @CollatzAnalytic.TwinRootOpNormBarrierCore.twinRoot_opNorm_upper_bound_d1
#check @CollatzAnalytic.TwinRootOpNormBarrierCore.twinRoot_u1_orbit_avg_prim_max_le_twinBoundD1
#check @CollatzAnalytic.PadicMellinShiftAutocorrBase.mellin_shift_autocorr_d1_upper_bound
#check @CollatzAnalytic.TwinRootElementaryBoundsBase.twinBoundD1_gt_coth_half_all_odd_p_ge_five
#check @CollatzAnalytic.TwinRootElementaryBoundsBase.nonWieferich_boundD2_lt_one_all_p_ge_seven
#check @CollatzAnalytic.SignedFixedTotalShellBase.shellDiscrepancy_two_step_exact
#check @CollatzAnalytic.SignedFixedTotalShellBase.shellDiscrepancy_n3_boundary_exact
#check @CollatzAnalytic.TwinRootOpNormBarrierCore.padic_mellin_shift_autocorr_twin_barrier_and_signed_shell_core
#print axioms CollatzAnalytic.TwinRootOpNormBarrierCore.padic_mellin_shift_autocorr_twin_barrier_and_signed_shell_core

-- Standalone Exact H_1-Coset Rank-1 Tensor Factorisation, G_0 Elimination, All-M p = 3 & p = 7 Closed Forms, H_1-hat Block Orthogonality, and Amenable Metabelian Aff(Z_p) Two-Step Barrier (#735, 4 files <= 650/600/650/300L, Zero MeasureTheory, Zero Legacy Hubs)
#check @CollatzAnalytic.PadicCosetTensorAndAmenableBarrierCore.topDigitEquivariantLift_mem_l2PrimH1
#check @CollatzAnalytic.PadicCosetTensorAndAmenableBarrierCore.sb735_nonvacuity_witness_p3
#check @CollatzAnalytic.PadicCosetTensorAndAmenableBarrierCore.sb735_nonvacuity_witness_p5
#check @CollatzAnalytic.PadicCosetTensorAndAmenableBarrierCore.sb735_nonvacuity_witness_p7
#check @CollatzAnalytic.PadicCosetTensorAndAmenableBarrierCore.sb735_nonvacuity_witness_p11
#check @CollatzAnalytic.PadicCosetTensorAndAmenableBarrierCore.sb735_nonvacuity_witness_p13
#check @CollatzAnalytic.AmenableAffZpTwoStepBarrierBase.amenableBarrierF_gt_one_of_pos
#check @CollatzAnalytic.AmenableAffZpTwoStepBarrierBase.continuum_k_step_recurrence_and_v_inf
#check @CollatzAnalytic.AmenableAffZpTwoStepBarrierBase.aff_zmod_prime_pow_metabelian_commutator_eq_id
#check @CollatzAnalytic.AmenableAffZpTwoStepBarrierBase.zero_holonomy_equivariant_top_digit_lift_inner
#check @CollatzAnalytic.AmenableAffZpTwoStepBarrierBase.h2_projection_delta_norm_sq_exact
#check @CollatzAnalytic.AmenableAffZpTwoStepBarrierBase.h2_projection_rayleigh_loss_wc_bound
#check @CollatzAnalytic.AmenableAffZpTwoStepBarrierBase.mu_am_minus_l_h2_wc_p_ge_threshold_gt_one_witnesses
#check @CollatzAnalytic.PadicCosetTensorAndAmenableBarrierCore.padic_coset_tensor_and_amenable_barrier_core
#print axioms CollatzAnalytic.PadicCosetTensorAndAmenableBarrierCore.padic_coset_tensor_and_amenable_barrier_core

-- Standalone Post-Amenable Full-Space Identity, All-w p = 3 Level-1 Formula, Cauchy-Schwarz Lag-Energy Bounds, Finite-Level Chi-Squared Surrogate Barrier, & Mod-p a_1 Parity Selection Rule (#736, 4 files <= 650/600/600/300L, Zero MeasureTheory, Zero Legacy Hubs)
#check @CollatzAnalytic.PostAmenableIdentitiesAndParityRuleCore.sb736_nonvacuity_witness_p3
#check @CollatzAnalytic.PostAmenableIdentitiesAndParityRuleCore.sb736_nonvacuity_witness_p5
#check @CollatzAnalytic.PostAmenableIdentitiesAndParityRuleCore.sb736_nonvacuity_witness_p7
#check @CollatzAnalytic.PostAmenableIdentitiesAndParityRuleCore.sb736_nonvacuity_witness_p11
#check @CollatzAnalytic.PostAmenableIdentitiesAndParityRuleCore.sb736_nonvacuity_witness_p13
#check @CollatzAnalytic.PostAmenableFullSpaceAndLagEnergyBase.kpOp_eq_klCycleSum_div_kirchhoffLamP
#check @CollatzAnalytic.PostAmenableFullSpaceAndLagEnergyBase.kpFullIter_eq_statSyracuseDensity
#check @CollatzAnalytic.PostAmenableFullSpaceAndLagEnergyBase.kpOp_three_v1_to_v2_norm_sq_exact
#check @CollatzAnalytic.PostAmenableFullSpaceAndLagEnergyBase.kpOp_lag_energy_cauchy_schwarz_exact_bound
#check @CollatzAnalytic.FiniteLevelChiSqSurrogateBarrierBase.chi_sq_martingale_energy_identity
#check @CollatzAnalytic.FiniteLevelChiSqSurrogateBarrierBase.statSyracuseDensity_chi_sq_witness_p3_exact
#check @CollatzAnalytic.FiniteLevelChiSqSurrogateBarrierBase.statSyracuseDensity_chi_sq_witnesses_p5_p11_p13
#check @CollatzAnalytic.ShiftedPrefixNonMatchAndA1ParityRuleBase.ramanujan_sum_prime_pow_eq_zero_of_not_dvd
#check @CollatzAnalytic.ShiftedPrefixNonMatchAndA1ParityRuleBase.nonmatch_total_primitive_sum_eq_zero
#check @CollatzAnalytic.ShiftedPrefixNonMatchAndA1ParityRuleBase.modp_one_step_a1_unique_vanishing_class
#check @CollatzAnalytic.ShiftedPrefixNonMatchAndA1ParityRuleBase.p3_a1_even_vanishes_identically
#check @CollatzAnalytic.ShiftedPrefixNonMatchAndA1ParityRuleBase.p5_twin_a1_three_mod_four_vanishes_identically
#check @CollatzAnalytic.PostAmenableIdentitiesAndParityRuleCore.post_amenable_identities_chi2_barrier_and_modp_a1_parity_rule_core
#print axioms CollatzAnalytic.PostAmenableIdentitiesAndParityRuleCore.post_amenable_identities_chi2_barrier_and_modp_a1_parity_rule_core

-- Standalone Top-Digit Hyperbola Sectors & Odd-Order Coset Fibre Vanishing, Unconditional Shrinking-Margin Chernoff Diagonal-Tail Bound, & Universal All-Pair Peeled Recursion with c == 2 mod 3 Two-Scaling Symmetry (#737, 4 files <= 650/600/600/300L, Zero MeasureTheory, Zero Legacy Hubs)
#check @CollatzAnalytic.HyperbolaSectorsShrinkingMarginAndPeeledRecursionCore.sb737_nonvacuity_witness_p3
#check @CollatzAnalytic.HyperbolaSectorsShrinkingMarginAndPeeledRecursionCore.sb737_nonvacuity_witness_p5
#check @CollatzAnalytic.HyperbolaSectorsShrinkingMarginAndPeeledRecursionCore.sb737_nonvacuity_witness_p7
#check @CollatzAnalytic.HyperbolaSectorsShrinkingMarginAndPeeledRecursionCore.sb737_nonvacuity_witness_p11
#check @CollatzAnalytic.HyperbolaSectorsShrinkingMarginAndPeeledRecursionCore.sb737_nonvacuity_witness_p13
#check @CollatzAnalytic.HyperbolaSectorsShrinkingMarginAndPeeledRecursionCore.sb737_nonvacuity_witness_theta_one_fifth_and_k5
#check @CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase.kpOp_maps_sector_to_c_mul_h1_and_hyperbola_modes
#check @CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase.kpOp_adjoint_comp_preserves_hyperbola_sector
#check @CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase.universal_zero_trace_non_wieferich
#check @CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase.odd_ord_coset_fibre_vanishing_all_r
#check @CollatzAnalytic.PadicTopDigitHyperbolaSectorsBase.p7_exact_lag_energy_zero_all_sectors_and_m
#check @CollatzAnalytic.ShrinkingMarginChernoffDiagTailBase.negBinTailHalf_at_two_mul_eq_half
#check @CollatzAnalytic.ShrinkingMarginChernoffDiagTailBase.fixed_delta_zero_ubDiagTail_ge_one
#check @CollatzAnalytic.ShrinkingMarginChernoffDiagTailBase.negBinTailHalf_shrinking_margin_le_rpow
#check @CollatzAnalytic.ShrinkingMarginChernoffDiagTailBase.dEffUnnorm_elem_binomial_upper_bound
#check @CollatzAnalytic.ShrinkingMarginChernoffDiagTailBase.ubDiagTail_tendsto_zero_of_lt_thetaOnePlus
#check @CollatzAnalytic.UniversalAllPairPeeledRecursionBase.ramanujan_primFreqs_three_eq_primKernel
#check @CollatzAnalytic.UniversalAllPairPeeledRecursionBase.universal_all_pair_peeled_recursion_raw
#check @CollatzAnalytic.UniversalAllPairPeeledRecursionBase.universal_all_pair_peeled_recursion_normed
#check @CollatzAnalytic.UniversalAllPairPeeledRecursionBase.c_mod3_eq_two_forbids_a1_one_and_ap_one
#check @CollatzAnalytic.UniversalAllPairPeeledRecursionBase.s_k1_two_scaling_exact_of_c_mod3_eq_two
#check @CollatzAnalytic.UniversalAllPairPeeledRecursionBase.s_k1_two_scaling_sharpness_counterexample_c1
#check @CollatzAnalytic.UniversalAllPairPeeledRecursionBase.proliferation_family_diag_a_a_ceff
#check @CollatzAnalytic.UniversalAllPairPeeledRecursionBase.proliferation_family_offdiag_2a_plus1_2a_minus1_ceff
#check @CollatzAnalytic.HyperbolaSectorsShrinkingMarginAndPeeledRecursionCore.hyperbola_sectors_shrinking_margin_and_peeled_recursion_core
#print axioms CollatzAnalytic.HyperbolaSectorsShrinkingMarginAndPeeledRecursionCore.hyperbola_sectors_shrinking_margin_and_peeled_recursion_core

-- Standalone Doubly-Stochastic K_p Sector Transition Matrix & Resonant-Fibre Congruence, General-R_2 Telescoping & ell_suf = b - 1 Closed Forms with (b, s_lo)-Invariance, & x_0 = 0 c-Invariance with p = 3 vs p = 5 k = 2 Prime Separation (#738, 4 files <= 650/600/600/300L, Zero MeasureTheory, Zero Legacy Hubs)
#check @CollatzAnalytic.KpSectorTransitionEllSufAndPrimeSeparationCore.sb738_nonvacuity_witness_p3
#check @CollatzAnalytic.KpSectorTransitionEllSufAndPrimeSeparationCore.sb738_nonvacuity_witness_p5
#check @CollatzAnalytic.KpSectorTransitionEllSufAndPrimeSeparationCore.sb738_nonvacuity_witness_p7
#check @CollatzAnalytic.KpSectorTransitionEllSufAndPrimeSeparationCore.sb738_nonvacuity_witness_p11
#check @CollatzAnalytic.KpSectorTransitionEllSufAndPrimeSeparationCore.sb738_nonvacuity_witness_p13
#check @CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase.kpTransitionEntry_row_sum_one
#check @CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase.kpTransitionEntry_col_sum_one
#check @CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase.kpTransitionEntry_self_lt_one
#check @CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase.kpTransitionEntry_self_lt_two_over_p_sub_one
#check @CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase.kpOp_const_sector_energy_eq_transition_mul
#check @CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase.resonantFibreSet_card_le_two
#check @CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase.resonantFibreSet_diag_card_le_one
#check @CollatzAnalytic.PadicKpSectorTransitionAndResonantFibreBase.resonantFibreSet_diag_empty_of_odd_ord
#check @CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase.r2_peel_geometric_sum_eq
#check @CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase.oFull_eq_r2_telescoping_sum
#check @CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase.ord_two_mod_prime_pow_eq_of_non_wieferich
#check @CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase.ell_suf_b_minus_1_closed_form
#check @CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase.ell_suf_b_minus_1_strictly_neg
#check @CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase.ell_suf_b_minus_1_p3_qhalf_d1_eq_neg_8_21
#check @CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase.ell_suf_b_minus_1_p3_qhalf_d2_eq
#check @CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase.ell_suf_b_minus_1_ratio_b_slo_invariant
#check @CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase.ell_suf_b_minus_1_ratio_p3_qhalf_d1_eq_neg_2_7
#check @CollatzAnalytic.SyracuseEllSufClosedFormAndR2TelescopingBase.ell_suf_b_minus_1_ratio_p3_qhalf_d2_eq
#check @CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase.syrWordRemX0_zero_eq_c_mul
#check @CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase.oWindowX0_zero_c_invariant
#check @CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase.x0_one_positivity_p3_cm1_b2_d1_W3_5
#check @CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase.x0_one_positivity_p3_cm1_b2_d2_W4_8
#check @CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase.x0_one_positivity_p3_cp1_b2_d2_W4_8
#check @CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase.k2_p3_d1_mod18_eq_neg_34280_203889
#check @CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase.k2_p5_d1_mod100_pos
#check @CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase.k2_p5_d1_sh14_exact_num_pos
#check @CollatzAnalytic.SyracuseX0CInvarianceAndP3P5K2SeparationBase.p3_p5_k2_d1_prime_separation
#check @CollatzAnalytic.KpSectorTransitionEllSufAndPrimeSeparationCore.kp_sector_transition_ell_suf_and_prime_separation_core
#print axioms CollatzAnalytic.KpSectorTransitionEllSufAndPrimeSeparationCore.kp_sector_transition_ell_suf_and_prime_separation_core
#check @CollatzAnalytic.P3AllQBernsteinOrbitRayleighAndPrimitiveShellCore.sb739_nonvacuity_witness_p3
#check @CollatzAnalytic.P3AllQBernsteinOrbitRayleighAndPrimitiveShellCore.sb739_nonvacuity_witness_p5
#check @CollatzAnalytic.P3AllQBernsteinOrbitRayleighAndPrimitiveShellCore.sb739_nonvacuity_witness_p7
#check @CollatzAnalytic.SyracuseP3AllQBernsteinCertBase.evalPolyList_eq_bernstein_mobius
#check @CollatzAnalytic.SyracuseP3AllQBernsteinCertBase.evalPolyList_neg_of_bernstein_neg
#check @CollatzAnalytic.SyracuseP3AllQBernsteinCertBase.d18Poly_pos
#check @CollatzAnalytic.SyracuseP3AllQBernsteinCertBase.d54Poly_pos
#check @CollatzAnalytic.SyracuseP3AllQBernsteinCertBase.p3_k2_d1_all_q_neg
#check @CollatzAnalytic.SyracuseP3AllQBernsteinCertBase.p3_k2_d2_all_q_neg
#check @CollatzAnalytic.SyracuseP3AllQBernsteinCertBase.p3_k3_d1_all_q_neg
#check @CollatzAnalytic.SyracuseP3AllQBernsteinCertBase.p3_bernstein_q_half_exact_values
#check @CollatzAnalytic.SyracuseOrbitRayleighAndTransientNilpotencyBase.orbit_rayleigh_exact_identity
#check @CollatzAnalytic.SyracuseOrbitRayleighAndTransientNilpotencyBase.orbit_rayleigh_eq_sb734_lag_energy
#check @CollatzAnalytic.SyracuseOrbitRayleighAndTransientNilpotencyBase.koopmanModPM_preserves_constMod_step
#check @CollatzAnalytic.SyracuseOrbitRayleighAndTransientNilpotencyBase.koopmanModPM_pow_m_const
#check @CollatzAnalytic.SyracuseOrbitRayleighAndTransientNilpotencyBase.markovModPM_pow_m_zero_on_zero_sum
#check @CollatzAnalytic.SyracuseOrbitRayleighAndTransientNilpotencyBase.markovModPM_pow_m_sub_1_nonzero_geom_tail
#check @CollatzAnalytic.SyracuseOrbitRayleighAndTransientNilpotencyBase.markovModP2_exact_index_two_all_w
#check @CollatzAnalytic.SyracuseOrbitRayleighAndTransientNilpotencyBase.markovMod3_exact_index_m_1to4_at_half
#check @CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase.kpOp_comm_fibrePullback_of_ge_two
#check @CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase.primShell_recursion_eq_kpOp_of_ge_three
#check @CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase.fibreAvg_statH_eq_prev
#check @CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase.statH_haarNormSq_eq_sum_primShell
#check @CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase.m2_discrepancy_p5_whalf_c1_exact
#check @CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase.shiftArg_addTopDigit_comm_of_dvd
#check @CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase.topDigitFT_shiftedTildeOp_eq
#check @CollatzAnalytic.PadicPrimitiveShellRecursionAndSectorDiagonalityBase.sb734_sector_lag_offdiag_eq_zero
#check @CollatzAnalytic.P3AllQBernsteinOrbitRayleighAndPrimitiveShellCore.p3_all_q_bernstein_orbit_rayleigh_and_primitive_shell_core
#print axioms CollatzAnalytic.P3AllQBernsteinOrbitRayleighAndPrimitiveShellCore.p3_all_q_bernstein_orbit_rayleigh_and_primitive_shell_core

-- Standalone Exact All-q SB-738 Rational Linkage & Universal Toeplitz ell_suf >= 1 Reduction, Additive-Fourier Diagonal Annihilation & Coset-Norm Scaling, and Twin-Root r_min_mu Brackets with DE-0645(a) Coset-CS Barrier (#740, 5 files <= 650/450/600/600/300L, Zero MeasureTheory, Zero Legacy Hubs)
#check @CollatzAnalytic.AdditiveFourierDiagonalAnnihilationToeplitzEll1AndSB738BridgeCore.sb740_nonvacuity_witness_p3
#check @CollatzAnalytic.AdditiveFourierDiagonalAnnihilationToeplitzEll1AndSB738BridgeCore.sb740_nonvacuity_witness_p5
#check @CollatzAnalytic.AdditiveFourierDiagonalAnnihilationToeplitzEll1AndSB738BridgeCore.sb740_nonvacuity_witness_p7_to_p29
#check @CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base.gSum_sq_eq_eval_dlogConvSqPolyQ
#check @CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base.k2ModMFoldedO_3_1_eq_core321_div_d18_all_q
#check @CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base.k2ModMFoldedO_3_1_neg_all_q
#check @CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base.k2ModMFoldedO_3_2_eq_core322_div_d54_all_q
#check @CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base.k2ModMFoldedO_3_2_neg_all_q
#check @CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base.pNegBinom_pos
#check @CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base.pNegBinom_conv_geom_eq_succ
#check @CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base.pNegBinom_partial_sum_add_tail_eq_one
#check @CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base.toeplitz_oAvg_ell_suf_nonpos_of_ell1_nonpos
#check @CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base.toeplitz_oAvg_ell2_shift_recurrence
#check @CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base.spike_s9_k3_d2_q23_cancellation_witness
#check @CollatzAnalytic.SyracuseSB738AllQBridgeAndToeplitzEll1Base.cert_213_unreduced_core39_all_q_neg
#check @CollatzAnalytic.SyracuseSB738K3AllQLinkageBase.evalPolyList_eq_of_abs_lt_eval_base_eq
#check @CollatzAnalytic.SyracuseSB738K3AllQLinkageBase.k3P3D1FoldedOReal_eq_core331_div_d54_all_q
#check @CollatzAnalytic.SyracuseSB738K3AllQLinkageBase.k3P3D1FoldedOReal_neg_all_q
#check @CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase.addFT_parseval_haar
#check @CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase.addFT_primShell_eq_zero_of_dvd
#check @CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase.addFT_primShell_one_step_pullback
#check @CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase.addFT_topDigit_selection_rule_eq
#check @CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase.affine_shift_diag_annihilation_of_non_wieferich
#check @CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase.mult_shift_offdiag_eq_zero_diag_lock
#check @CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase.p3_r1_unique_surviving_coset_pair
#check @CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase.primShell_coset_norm_sq_scaling_all_m_ge_two
#check @CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase.csCosetClosedForm_eq_csPair_mul_ratio
#check @CollatzAnalytic.PadicAdditiveFourierDiagonalAnnihilationAndCosetNormBase.exact_p3_p5_m3_whalf_diag_annihilation_witnesses
#check @CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase.muMargin_strictMono_on_unit
#check @CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase.trivTailBound_strictMono_on_unit
#check @CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase.twin_root_exact_nat_bracket_p7_to_p29
#check @CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase.r_min_mu_triv1_lt_mu_p11_p13_p19_p29
#check @CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase.r_min_mu_triv3_lt_mu_p23
#check @CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase.r_min_mu_triv4_lt_mu_p7
#check @CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase.r_min_mu_sharp_prev_gt_mu_hi_all_six
#check @CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase.de0645_coset_cs_full_tail_gt_mu_p7_to_p23
#check @CollatzAnalytic.PadicRMinMuTailBracketsAndCosetCSBarrierBase.de0645_coset_cs_r1_only_beats_mu_p19_p23
#check @CollatzAnalytic.AdditiveFourierDiagonalAnnihilationToeplitzEll1AndSB738BridgeCore.additive_fourier_diagonal_annihilation_toeplitz_ell1_and_sb738_bridge_core
#print axioms CollatzAnalytic.AdditiveFourierDiagonalAnnihilationToeplitzEll1AndSB738BridgeCore.additive_fourier_diagonal_annihilation_toeplitz_ell1_and_sb738_bridge_core

-- Standalone Exact p = 3 Term_(1,2) Self-Similarity & Remainder Doubling, DE-0646(a) Causal ell_suf = 1 & DE-0647(c) H_CS Barriers, and Universal k-Step Lag Pullback Projection Identity with p = 5, M = 4 Witnesses (#741, 4 files <= 600/600/600/300L, Zero MeasureTheory, Zero Legacy Hubs)
#check @CollatzAnalytic.P3Term12SelfSimilarityRemainderDoublingAndDE0647BarriersCore.sb741_nonvacuity_witness_p3_k2_k3_k4
#check @CollatzAnalytic.P3Term12SelfSimilarityRemainderDoublingAndDE0647BarriersCore.sb741_nonvacuity_witness_p5_m4_whalf
#check @CollatzAnalytic.P3Term12SelfSimilarityRemainderDoublingAndDE0647BarriersCore.sb741_nonvacuity_witness_de0646a_q78
#check @CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase.orderOf_two_mod_three_pow
#check @CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase.gP3Seq_doubling_eq_inv_q_mul
#check @CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase.p3Term12_eq_lambda_mul_lag1_prev
#check @CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase.p3Lag1_eq_term12_add_rem
#check @CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase.p3WRem_div_lambda_eq_closed_form
#check @CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase.p3WRem_div_lambda_pos_and_strictMono_q
#check @CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase.p3WRem_div_lambda_tendsto_asymp
#check @CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase.p3_corr14_eq_q_mul_shift_m1
#check @CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase.p3_corr32_eq_doubling_4z5_and_8z10
#check @CollatzAnalytic.SyracuseP3Term12SelfSimilarityAndRemainderDoublingBase.p3_g12_seed_vs_primShell_distinction_q_half
#check @CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase.de0647c_hcs_iff_w_rem_ratio_lt_abs_rho1
#check @CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase.de0647c_hcs_fails_of_abs_rho1_le_w_rem_ratio
#check @CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase.de0647c_hcs_asymptotic_failure_of_tendsto_zero
#check @CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase.de0647c_hcs_failure_witnesses_k2_q_half_23_34
#check @CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase.hrel_nonvacuity_pass_witnesses_k2_q_quarter_half
#check @CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase.causalOAvgEll1_eq_gPre_add_base
#check @CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase.de0646a_rSpike_sign_flip_and_abs
#check @CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase.intervalDpOAvgEll1_sound
#check @CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase.de0646a_causal_ell1_pos_witness_k4_d2_slo10_q78
#check @CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase.de0646a_w79_rspike_witness_k4_d2_slo10_q78
#check @CollatzAnalytic.SyracuseDE0646CausalEll1AndDE0647HCSBarrierBase.de0646a_causal_ell1_pos_witness_k4_d2_slo10_q45
#check @CollatzAnalytic.PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase.haarInner_kpIterOp_eq_kpAdjIterOp
#check @CollatzAnalytic.PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase.haarInner_projVM_left_of_inVM
#check @CollatzAnalytic.PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase.haarInner_kpIter_shift_eq_qLagPullback
#check @CollatzAnalytic.PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase.statH_primShell_eq_kpIter_of_ge_two
#check @CollatzAnalytic.PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase.p5_m2_kp_g1_ne_g2_witness
#check @CollatzAnalytic.PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase.p5_m4_whalf_exact_g1_g2_norm2_witness
#check @CollatzAnalytic.PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase.p5_m4_whalf_exact_q2_q3_pullback_witnesses
#check @CollatzAnalytic.PadicQ2Q3ProjectionIdentityAndP5M4ExactWitnessBase.de0647b_multilag_tail_budget_formula_and_p7_p23_framing
#check @CollatzAnalytic.P3Term12SelfSimilarityRemainderDoublingAndDE0647BarriersCore.p3_term12_self_similarity_remainder_doubling_and_de0647_barriers_core
#print axioms CollatzAnalytic.P3Term12SelfSimilarityRemainderDoublingAndDE0647BarriersCore.p3_term12_self_similarity_remainder_doubling_and_de0647_barriers_core

-- Standalone Unconditional 0-Axiom Removal of SchlickeweiSAdicSubspaceProp from SB #639/#640, All-k-Block Periodic Cycle Finiteness, Pillai Spacer Dual Divisibility, and t-Step Backward 3-Adic Endpoint-Drop Cap (#742, 4 files < 750L: 550/728/726/372L, Zero MeasureTheory, Zero Legacy Hubs)
#check @CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase.zeroZeroFree_pair_forward_peeling_int
#check @CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase.zeroZeroFree_pair_backward_peeling
#check @CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase.zeroZeroFree_d_pair_cycle_finiteness_unconditional_odd_c
#check @CollatzAnalytic.ZeroZeroFreeMimNoSchlickeweiBase.zeroZeroFree_d_pair_cycle_finiteness_unconditional_c1
#check @CollatzAnalytic.AllKBlockPeriodicFinitenessBase.block_denom_odd_and_ne_zero
#check @CollatzAnalytic.AllKBlockPeriodicFinitenessBase.block_iter_2adic_peeling_and_int_8_5_bound
#check @CollatzAnalytic.AllKBlockPeriodicFinitenessBase.interior_min_rotation_split_bound
#check @CollatzAnalytic.AllKBlockPeriodicFinitenessBase.all_kBlock_nondegen_pos_cycles_finite_unconditional
#check @CollatzAnalytic.PillaiSpacerDualDivisibilityBase.pillai_spacer_dual_equations_exact
#check @CollatzAnalytic.PillaiSpacerDualDivisibilityBase.all_spacer_twoBlock_pos_cycles_finite_unconditional
#check @CollatzAnalytic.ClosedCycleEndpointDropAndW88Core.t_step_backward_three_adic_drop_identity
#check @CollatzAnalytic.ClosedCycleEndpointDropAndW88Core.endpoint_drop_u_last_log_cubed_cap
#check @CollatzAnalytic.ClosedCycleEndpointDropAndW88Core.w88_seven_concrete_witnesses
#check @CollatzAnalytic.ClosedCycleEndpointDropAndW88Core.single_descent_and_single_ascent_linear_d_identity
#check @CollatzAnalytic.ClosedCycleEndpointDropAndW88Core.w88_f3_axiom_removal_and_multiblock_core
#print axioms CollatzAnalytic.ClosedCycleEndpointDropAndW88Core.w88_f3_axiom_removal_and_multiblock_core

-- Standalone Unconditional 0-Axiom Non-Covariant Pure-Integer Slope Pinching, Cyclotomic Base Retention, Bounded-Mean-Run 00-Free Linear-in-d Bounds, Cross-Pair BL Identities, and Inductive t-Step Backward Drop Core (#743, 2 files < 650L: 486/596L, Zero direct MeasureTheory, Zero direct Legacy Hubs)
#check @CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase.pos_shortcut_cycle_slope_pinching_bounds
#check @CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase.pos_cycle_rational_cone_exclusion
#check @CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase.rational_cone_mono_x0
#check @CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase.pos_cycle_non_covariant_integer_slope_pinching
#check @CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase.pos_shortcut_cycle_c1_slope_pinching
#check @CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase.slope_pinching_sharpness_and_widening_witnesses
#check @CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase.pow_sub_pow_eq_mul_cyclotomicQuot
#check @CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase.cyclotomic_base_quotient_factor_eq
#check @CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase.int_gcd_sub_cyclotomicQuot_eq
#check @CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase.cyclotomic_base_quotient_gcd_eq
#check @CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase.two_pow_sub_three_pow_ne_one_of_ge_three
#check @CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase.c1_nontrivial_pos_cycle_retains_base_ge_five_and_cyclotomic_quotient
#check @CollatzAnalytic.NonCovariantSlopePinchingAndCyclotomicBase.witness_3x13_at_131_cyclotomic_cancellation
#check @CollatzAnalytic.ZeroZeroFreeLinearBoundedRunAndCrossPairCore.zeroZeroFree_bounded_mean_run_pure_int_linear_d
#check @CollatzAnalytic.ZeroZeroFreeLinearBoundedRunAndCrossPairCore.zeroZeroFree_cross_pair_eliminated_2adic_and_3adic_identities
#check @CollatzAnalytic.ZeroZeroFreeLinearBoundedRunAndCrossPairCore.t_step_backward_drop_nt_coprime_six_and_pre_peak_bound
#check @CollatzAnalytic.ZeroZeroFreeLinearBoundedRunAndCrossPairCore.w89_f3_boundary_and_foil_witnesses
#check @CollatzAnalytic.ZeroZeroFreeLinearBoundedRunAndCrossPairCore.w89_f3_noncovariant_pinching_and_linear_00free_core
#print axioms CollatzAnalytic.ZeroZeroFreeLinearBoundedRunAndCrossPairCore.w89_f3_noncovariant_pinching_and_linear_00free_core

-- Standalone Unconditional 0-Axiom Reconciled Slope-Cone Ladder, g-Independent Wu Reduced-Period Floor, Cyclotomic Block-Carry Dispersion, Dual-Side Linear-in-d Bounds, Exact 11-Free Classification, 111-Free #617-Soliton Dominance, and Zero-Hypothesis Simple-Cycle Pure-Block Injectivity Core (#744, 2 files < 650L: 621/594L, Zero direct MeasureTheory, Zero direct Legacy Hubs)
#check @CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase.upper_cone_ladder_c1_pure_int
#check @CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase.reconciled_x_odd_c13_and_485_306_table
#check @CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase.farey_jump_determinants_eight_ray_ladder
#check @CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase.zsigmondy_exceptions_vacuous_for_two_pow_three_pow
#check @CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase.reduced_ray_pure_int_g_cancellation
#check @CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase.reduced_ray_log_and_int_ceiling
#check @CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase.reduced_ray_c1_exact_ceilings
#check @CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase.reduced_ray_wu_kappa9_period_floor
#check @CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase.exists_wu_kappa9_reduced_period_floor
#check @CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase.blockCarry_flatten_eq_dispersion
#check @CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase.blockCarry_replicate_eq_mul_cyclotomicQuot
#check @CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase.blockCarry_dispersion_mod_D0_and_dvd_iff
#check @CollatzAnalytic.UniversalSlopeConesGFloorAndDispersionBase.witness_3x13_at_131_dispersion_and_mod_D0
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.dual_side_linear_d_of_slope_pinching
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.dr_coprime_six_and_c5_divisibility_caveat
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.eleven_free_pos_cycle_classification
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.witness_11free_3x17_at_1
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.triple_free_soliton_21_dominance_int
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.triple_free_soliton_21_slope_cone_ladder
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.triple_free_soliton_21_asymptotic_real_bounds
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.pureBlock_closed_forms
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.pureBlock_gcd_identities
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.pureBlock_r0_degeneracy_and_pos_nondegen
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.pureBlock_fixed_point_injective_cleared
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.pureBlock_three_term_switch_identity
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.all_simple_pureBlock_pos_cycles_finite_zero_hyp
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.w91_f3_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.w91_f3_slope_cones_g_floor_and_zero_hyp_pure_block_core
#print axioms CollatzAnalytic.DualLinearDSolitonDominanceAndPureBlockInjectivity.w91_f3_slope_cones_g_floor_and_zero_hyp_pure_block_core

-- Standalone Unconditional 0-Axiom Universal 2-Adic Primitive Parity-Word Bijection & Zero-Hypothesis Multi-Pattern SB #742 Upgrade, 111-Free Exclusion Strictly Past SB #622 (16.72x), Reconciled Bounded-Ascent Staircase Cutoff (u_max <= 358,872,302 & u_max = 2..8 Rate Brackets), and Elementary Prime-Power Zsigmondy & Exact LTE Core (#745, 3 files < 700L: 698/547/435L, Zero direct MeasureTheory, Zero Padic, Zero direct Legacy Hubs)
#check @CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742.blockApplyQ_fixedPtQ_eq
#check @CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742.blockFixedPtQ_replicate_eq
#check @CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742.blockApplyQ_2adic_orbit_valid_of_fixed_point
#check @CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742.fixedPtQ_2adic_valuation_readouts
#check @CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742.composite_block_fixed_point_eq_iff_sameInfWord
#check @CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742.composite_block_fixed_point_eq_iff_prim_eq
#check @CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742.composite_primitive_rotation_fixed_points_distinct
#check @CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742.simple_pos_multi_pattern_cycle_zero_fixed_point_hits_sb742_upgrade
#check @CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742.all_simple_multi_pattern_pos_cycles_finite_zero_hyp
#check @CollatzAnalytic.CompositePrimitiveInjectivityAndZeroHypSB742.w92_c1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase.log2_3_high_precision_bounds
#check @CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase.superblock_110_iter_2adic_lock
#check @CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase.separator_10r_and_110r_contraction_bounds
#check @CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase.oneOneOneFree_constants_beat_sb622
#check @CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase.oneOneOneFree_110_superblock_altRun_lower_bound_past_sb622
#check @CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase.wu_kappa9_period_A0_bound
#check @CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase.w92_c2a_strict_ballot_and_foil_witnesses
#check @CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase.bounded_ascent_staircase_growth_base_lt_gammaBi_le_358872302
#check @CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase.bounded_ascent_spectrum_u2_to_u8_brackets
#check @CollatzAnalytic.OneOneOneFreeSuperBlockBoundedAscentBase.bounded_ascent_spectrum_u2_to_u8_rate_brackets
#check @CollatzAnalytic.PrimePowZsigmondyLteAndSB745Core.pow2_pow3_not_zsigmondy_exception
#check @CollatzAnalytic.PrimePowZsigmondyLteAndSB745Core.prime_power_cyclotomic_primitive_prime_divisor_mod_eq_one_elem
#check @CollatzAnalytic.PrimePowZsigmondyLteAndSB745Core.lte_two_pow_sub_three_pow_odd_prime
#check @CollatzAnalytic.PrimePowZsigmondyLteAndSB745Core.lte_D0_Qg_and_mod5_mod13_foil_separation
#check @CollatzAnalytic.PrimePowZsigmondyLteAndSB745Core.w92_c3a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.PrimePowZsigmondyLteAndSB745Core.w92_f3_prim_injectivity_111free_staircase_and_prime_pow_zsig_core
#print axioms CollatzAnalytic.PrimePowZsigmondyLteAndSB745Core.w92_f3_prim_injectivity_111free_staircase_and_prime_pow_zsig_core

-- Standalone Unconditional 0-Axiom Quotient-Carry 2-Adic LTE / Mod-8 / Ultrametric Locks & Post-358,872,302 Pre-Climb Dichotomy, (blockOnes, blockCarry) Bijection, Cross-Rotation Dispersion & Elementary Omega(g) Prime Divisors, Balanced g = 2 Exclusion, and 111-Free Polynomial-Eigenvector Chernoff & Half-Word Injectivity Core (#746, 3 files < 610L: 609/471/465L, Zero direct MeasureTheory, Zero Padic, Zero direct Legacy Hubs)
#check @CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy.pure_mersenne_valley_drop_lte_and_sign_asymmetry
#check @CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy.quotient_carry_2adic_floor_mod8_and_ultrametric_lock
#check @CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy.run_pair_single_step_preclimb_contraction
#check @CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy.run_pair_preclimb_pure_int_contraction_and_cycle_budget
#check @CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy.preclimb_asymptotic_ratio_brackets
#check @CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy.post_w92_umax_358872302_breach_height_and_period_dichotomy
#check @CollatzAnalytic.QuotientCarryLtePreClimbAndBreachDichotomy.w93_c1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.CoupledDispersionAndBalancedG2Base.blockCarry_mod_two_pow_injective_fixed_weight
#check @CollatzAnalytic.CoupledDispersionAndBalancedG2Base.blockOnes_blockCarry_pair_injective_and_prim_block_aperiodic
#check @CollatzAnalytic.CoupledDispersionAndBalancedG2Base.cross_rotation_dispersion_diff_and_composite_omega_prime_divisors_elem
#check @CollatzAnalytic.CoupledDispersionAndBalancedG2Base.balanced_g2_c1_no_prim_pos_cycle_low_rays
#check @CollatzAnalytic.OneOneOneFreeChernoffAndSB746Core.words111State_lengths
#check @CollatzAnalytic.OneOneOneFreeChernoffAndSB746Core.words111Free_length_eq_n111Count
#check @CollatzAnalytic.OneOneOneFreeChernoffAndSB746Core.n111Vec_poly_eigenvector_conservation
#check @CollatzAnalytic.OneOneOneFreeChernoffAndSB746Core.oneOneOneFree_poly_eigenvector_chernoff_bound
#check @CollatzAnalytic.OneOneOneFreeChernoffAndSB746Core.oneOneOneFree_poly_eigenvector_chernoff_and_pigeonhole_core
#check @CollatzAnalytic.OneOneOneFreeChernoffAndSB746Core.w93_f3_quotient_lte_preclimb_dispersion_and_111free_chernoff_core
#print axioms CollatzAnalytic.OneOneOneFreeChernoffAndSB746Core.w93_f3_quotient_lte_preclimb_dispersion_and_111free_chernoff_core

-- Standalone Unconditional 0-Axiom 2-Step Quotient-Carry Coupling & Shift Sharpness, Universal (u_max, r_min) Descent & r_min = 1..5 Cutoff Ladder, Exact {10, 110}* Binomial Rate, Universal Carry Extremal Envelope & Unbalanced/Balanced g >= 2 Laws, and All-A >= 2 1^A-Free Polynomial-Eigenvector Chernoff Family With Unique Sub-Half Threshold A_* = 3 Core (#747, 3 files < 680L: 584/382/678L, Zero direct MeasureTheory, Zero Padic, Zero direct Legacy Hubs)
#check @CollatzAnalytic.TwoStepQuotientCouplingAndUrMinStaircase.log2_3_lt_301994_div_190537
#check @CollatzAnalytic.TwoStepQuotientCouplingAndUrMinStaircase.two_step_quotient_coupling_and_shift_sharpness
#check @CollatzAnalytic.TwoStepQuotientCouplingAndUrMinStaircase.urmin_descent_delta_shift_and_cutoffs
#check @CollatzAnalytic.TwoStepQuotientCouplingAndUrMinStaircase.words_10_110_star_exact_count_and_rate_bound
#check @CollatzAnalytic.TwoStepQuotientCouplingAndUrMinStaircase.w94_a1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.CompositeGCarryEnvelopeAndUnbalG2Base.blockCarry_extremal_envelope_and_sharp_witnesses
#check @CollatzAnalytic.CompositeGCarryEnvelopeAndUnbalG2Base.unbalanced_g2_and_balanced_g_sum_of_carries_law
#check @CollatzAnalytic.CompositeGCarryEnvelopeAndUnbalG2Base.balanced_g2_sharpened_eliahou_carry_bound
#check @CollatzAnalytic.CompositeGCarryEnvelopeAndUnbalG2Base.balanced_g2_sharpened_k_bound_closures_low_rays
#check @CollatzAnalytic.CompositeGCarryEnvelopeAndUnbalG2Base.w94_b1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.AllAFreeChernoffAndSB747Core.wordsAFreeState_lengths
#check @CollatzAnalytic.AllAFreeChernoffAndSB747Core.wordsAFree_length_eq_nAFreeCount
#check @CollatzAnalytic.AllAFreeChernoffAndSB747Core.nAFreeCount_three_eq_n111Count
#check @CollatzAnalytic.AllAFreeChernoffAndSB747Core.nAFreeCount_mono_A
#check @CollatzAnalytic.AllAFreeChernoffAndSB747Core.all_a_poly_eigenvector_identity_and_conservation
#check @CollatzAnalytic.AllAFreeChernoffAndSB747Core.all_a_one_pow_a_free_chernoff_bound
#check @CollatzAnalytic.AllAFreeChernoffAndSB747Core.mean1PowA_strictMono
#check @CollatzAnalytic.AllAFreeChernoffAndSB747Core.unique_sub_half_threshold_a_star_eq_3
#check @CollatzAnalytic.AllAFreeChernoffAndSB747Core.w94_f3_2step_coupling_urmin_unbalg2_and_all_a_chernoff_core
#print axioms CollatzAnalytic.AllAFreeChernoffAndSB747Core.w94_f3_2step_coupling_urmin_unbalg2_and_all_a_chernoff_core

-- Standalone Unconditional 0-Axiom k-Circuit Shifted Carry, Exact 3-Adic LTE & Zero-Schlickewei Fixed-k Finiteness, Coprime-Slice gcd(S, m) = 1 Rotation-Minimum & Eliahou Bounds, and All-A,B >= 2 Two-Sided (1^A, 0^B)-Free Polynomial-Eigenvector Chernoff Family With Complete Sub-Half Classification Core (#748, 3 files < 680L: 679/596/679L, Zero direct MeasureTheory, Zero direct Padic, Zero direct Legacy Hubs)
#check @CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase.kcircuit_shifted_carry_and_three_det
#check @CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase.kcircuit_simons_de_weger_product_and_bounds
#check @CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase.exact_3adic_lte_two_pow_sub_one
#check @CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase.kcircuit_dual_23adic_mod6_and_3adic_lte
#check @CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase.kcircuit_pure_int_growth_and_zero_schlickewei_finiteness
#check @CollatzAnalytic.KCircuitThreeAdicLteAndZeroSchlickeweiBase.w95_a1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.CoprimeRotMinAndEliahouBase.coprime_word_primitive_and_rot_carries_distinct
#check @CollatzAnalytic.CoprimeRotMinAndEliahouBase.wordRot_shift_identity_and_rotMin_ends
#check @CollatzAnalytic.CoprimeRotMinAndEliahouBase.coprime_dual_end_peeling
#check @CollatzAnalytic.CoprimeRotMinAndEliahouBase.wordRot_cyclic_sum_and_mod_denom_invariance
#check @CollatzAnalytic.CoprimeRotMinAndEliahouBase.cMinRot_ge_and_eliahou_pure_int
#check @CollatzAnalytic.CoprimeRotMinAndEliahouBase.w95_b1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.TwoSidedABFreeChernoffAndSB748Core.two_sided_ab_free_eigenvector_and_chernoff_bound
#check @CollatzAnalytic.TwoSidedABFreeChernoffAndSB748Core.ab_free_feasibility_and_a2_vs_5x1_separation
#check @CollatzAnalytic.TwoSidedABFreeChernoffAndSB748Core.two_sided_ab_free_complete_sub_half_classification
#check @CollatzAnalytic.TwoSidedABFreeChernoffAndSB748Core.w95_f3_kcircuit_3adic_lte_coprime_rotmin_and_abfree_chernoff_core
#print axioms CollatzAnalytic.TwoSidedABFreeChernoffAndSB748Core.w95_f3_kcircuit_3adic_lte_coprime_rotmin_and_abfree_chernoff_core

-- Standalone Unconditional 0-Axiom Multi-Rotation Carry Moments, Capped p-Adic Invariance & Dual-End Peeling, Cyclic-Return Backward Bounds, Bounded-Drop 11-Coeff Linear Collapse & Balanced k = 3 Wu Crossover (S_min = 382), and Binary-Digit {1, 5} Carry Algebra With B = 2 Affine Transition Automaton Core (#749, 3 files < 680L: 616/550/668L, Zero direct MeasureTheory, Zero direct Padic, Zero direct Legacy Hubs)
#check @CollatzAnalytic.MultiRotMomentsAndCappedPadicBase.subword_and_dual_prefix_suffix_elimination
#check @CollatzAnalytic.MultiRotMomentsAndCappedPadicBase.multirot_moment_law_all_r
#check @CollatzAnalytic.MultiRotMomentsAndCappedPadicBase.multirot_gcd_capped_vp_and_non_denom_divisor
#check @CollatzAnalytic.MultiRotMomentsAndCappedPadicBase.dual_end_mod_peeling_congruences
#check @CollatzAnalytic.MultiRotMomentsAndCappedPadicBase.w96_a1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.CyclicReturnBoundedDropBase.alpha_log2_three_bounds
#check @CollatzAnalytic.CyclicReturnBoundedDropBase.cyclic_return_backward_bound
#check @CollatzAnalytic.CyclicReturnBoundedDropBase.single_drop_necessity
#check @CollatzAnalytic.CyclicReturnBoundedDropBase.bounded_drop_pure_int_collapse
#check @CollatzAnalytic.CyclicReturnBoundedDropBase.three_adic_lte_u_next_slack
#check @CollatzAnalytic.CyclicReturnBoundedDropBase.balanced_k3_wu_crossover_382
#check @CollatzAnalytic.CyclicReturnBoundedDropBase.w96_b1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.B2AffineAutomatonAndSB749Core.binary_digit_15_swap_identity_and_b2_monotonicity
#check @CollatzAnalytic.B2AffineAutomatonAndSB749Core.b2_extrema_closed_form_and_uniqueness
#check @CollatzAnalytic.B2AffineAutomatonAndSB749Core.b2_affine_fixed_points_and_preceded_run_locks
#check @CollatzAnalytic.B2AffineAutomatonAndSB749Core.b2_c1_transition_automaton_and_peak_floor
#check @CollatzAnalytic.B2AffineAutomatonAndSB749Core.w96_c1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.B2AffineAutomatonAndSB749Core.w96_f3_multirot_moments_bidir_bounded_drop_and_b2_affine_automaton_core
#print axioms CollatzAnalytic.B2AffineAutomatonAndSB749Core.w96_f3_multirot_moments_bidir_bounded_drop_and_b2_affine_automaton_core

-- Standalone Unconditional 0-Axiom {10, 110}* Macro-Phase Coupled (2, 3)-Adic Automaton, Complete R_alt = 1 Exclusion & MiM Floor, r_j = 1 Spike Quotient Lock & Prefix Telescoping, and Pointwise 2x2 Cramer Cut Laws With Universal Rotation-Minimal Ceiling Core (#750, 3 files < 680L: 676/600/641L, Zero direct MeasureTheory, Zero direct Padic, Zero direct Legacy Hubs)
#check @CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase.b2_block_exit_mod3_invariance
#check @CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase.b2_coupled_23adic_automaton
#check @CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase.b2_positive_slope_bounds
#check @CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase.b2_ralt_1_2_cramer_formulas
#check @CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase.b2_ralt_1_exclusion_and_general_finiteness
#check @CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase.b2_c1_climbing_peak_floor_355745
#check @CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase.b2_zero_const_mim_floor_and_rate
#check @CollatzAnalytic.B2MacroPhaseAutomatonAndMiMFloorBase.w97_c1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.SpikeQuotientLockAndPrefixTelescopingBase.rj1_mod4_parity_lock_and_quotient_recurrence
#check @CollatzAnalytic.SpikeQuotientLockAndPrefixTelescopingBase.pure_power_q1_lte_spike_collapse
#check @CollatzAnalytic.SpikeQuotientLockAndPrefixTelescopingBase.mstep_rj1_quotient_carry_locking
#check @CollatzAnalytic.SpikeQuotientLockAndPrefixTelescopingBase.prefix_telescoping_and_residual_nonspike_bounds
#check @CollatzAnalytic.SpikeQuotientLockAndPrefixTelescopingBase.two_regime_hasTwoLogMeasure9_finiteness
#check @CollatzAnalytic.SpikeQuotientLockAndPrefixTelescopingBase.w97_b1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.CramerCutCouplingRotMinCeilingAndSB750Core.pointwise_2x2_cramer_cut_laws_and_sign_cone
#check @CollatzAnalytic.CramerCutCouplingRotMinCeilingAndSB750Core.endpoint_pinned_subword_carry_envelopes
#check @CollatzAnalytic.CramerCutCouplingRotMinCeilingAndSB750Core.cramer_rotmin_global_carry_ceiling
#check @CollatzAnalytic.CramerCutCouplingRotMinCeilingAndSB750Core.mid_cut_hasTwoLogMeasure9_valley_pinching
#check @CollatzAnalytic.CramerCutCouplingRotMinCeilingAndSB750Core.w97_a1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.CramerCutCouplingRotMinCeilingAndSB750Core.w97_f3_b2_macro_automaton_spike_quotient_lock_and_cramer_rotmin_core
#print axioms CollatzAnalytic.CramerCutCouplingRotMinCeilingAndSB750Core.w97_f3_b2_macro_automaton_spike_quotient_lock_and_cramer_rotmin_core

-- Standalone Unconditional 0-Axiom R_alt = 2 Elementary L_1 Finiteness, 3-Letter {10, 110, 1110}* Coupled Automaton & Complete HasTwoLogMeasure 9 1 Exclusion, r_j = 2 Quotient Lock & s-Spike Dichotomy, and Floor-Alpha Rotation-Minimal Ceiling With Elementary Gap >= 5 & Two-Cut Cramer Core (#751, 3 files < 680L: 678/593/504L, Zero direct MeasureTheory, Zero direct Padic, Zero direct Legacy Hubs)
#check @CollatzAnalytic.RAlt2AndThreeLetterMacroAutomatonBase.pow_two_sub_three_ge_log_gap
#check @CollatzAnalytic.RAlt2AndThreeLetterMacroAutomatonBase.padicValNat_eq_of_dvd_not_dvd
#check @CollatzAnalytic.RAlt2AndThreeLetterMacroAutomatonBase.ralt2_l1_bound_and_effective_finiteness
#check @CollatzAnalytic.RAlt2AndThreeLetterMacroAutomatonBase.universal_one_run_exit_mod3_invariance
#check @CollatzAnalytic.RAlt2AndThreeLetterMacroAutomatonBase.three_letter_macro_automaton_and_locks
#check @CollatzAnalytic.RAlt2AndThreeLetterMacroAutomatonBase.three_letter_qs_cramer_and_complete_c1_exclusion
#check @CollatzAnalytic.RAlt2AndThreeLetterMacroAutomatonBase.three_letter_mim_growth_bounds
#check @CollatzAnalytic.RAlt2AndThreeLetterMacroAutomatonBase.w98_c1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.SSpikeDichotomyAndR12QuotientLockBase.rj2_mod4_parity_lock_and_quotient_recurrence
#check @CollatzAnalytic.SSpikeDichotomyAndR12QuotientLockBase.pure_power_q1_rj2_impossible
#check @CollatzAnalytic.SSpikeDichotomyAndR12QuotientLockBase.mstep_r12_quotient_carry_locking
#check @CollatzAnalytic.SSpikeDichotomyAndR12QuotientLockBase.s_spike_linear_exponent_and_residual_dichotomy
#check @CollatzAnalytic.SSpikeDichotomyAndR12QuotientLockBase.w98_b1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.FloorAlphaRotMinTwoCutCramerAndSB751Core.floor_alpha_rotmin_carry_ceiling
#check @CollatzAnalytic.FloorAlphaRotMinTwoCutCramerAndSB751Core.elem_two_pow_sub_three_pow_ge_five
#check @CollatzAnalytic.FloorAlphaRotMinTwoCutCramerAndSB751Core.three_piece_two_cut_cramer_and_mod_denom_div
#check @CollatzAnalytic.FloorAlphaRotMinTwoCutCramerAndSB751Core.w98_a1a_nonvacuity_and_foil_witnesses
#check @CollatzAnalytic.FloorAlphaRotMinTwoCutCramerAndSB751Core.w98_f3_ralt2_3letter_automaton_sspike_and_floor_alpha_rotmin_core
#print axioms CollatzAnalytic.FloorAlphaRotMinTwoCutCramerAndSB751Core.w98_f3_ralt2_3letter_automaton_sspike_and_floor_alpha_rotmin_core

-- Standalone Unconditional 0-Axiom Syracuse Primitive-Character Complex-Hadamard Postnikov Stationary-Phase Formula, Column Isometry, k-Step Flatness, Primitive Parseval Aliasing Deficit, and 6-Mode Coset Operator-Norm Ceiling with Multi-Foil Witnesses (#752, 5 files < 749L: 637/721/748/726/373L, Zero MeasureTheory, Zero Padic, Zero Legacy Hubs)
#check @CollatzAnalytic.card_unitMod3Pow
#check @CollatzAnalytic.card_primModes3Pow
#check @CollatzAnalytic.order_two_mod_three_pow
#check @CollatzAnalytic.dlog3Pow_lift_compat
#check @CollatzAnalytic.chi3Pow_char_orthog
#check @CollatzAnalytic.chi3Pow_prim_orthog
#check @CollatzAnalytic.syracuseKStepKernel_c_covariance
#check @CollatzAnalytic.syracuseCouplingG_c_covariance
#check @CollatzAnalytic.postnikov_critical_point_exists_unique
#check @CollatzAnalytic.syracuseKStepKernel_postnikov_exact
#check @CollatzAnalytic.syracuseCouplingG_postnikov_exact
#check @CollatzAnalytic.syracuseKStepKernel_flatness_and_covariance
#check @CollatzAnalytic.syracuseCouplingG_complex_hadamard_flatness
#check @CollatzAnalytic.syracuseCouplingG_column_isometry_and_row_norm
#check @CollatzAnalytic.syracuse_primitive_parseval_aliasing_exact
#check @CollatzAnalytic.syracuse_primitive_aliasing_negative_bias
#check @CollatzAnalytic.syracuse_primitive_aliasing_tendsto
#check @CollatzAnalytic.syracuse_transfer_factorisation_and_flat_output
#check @CollatzAnalytic.syracuse_sigma_plus_strict_bounds
#check @CollatzAnalytic.syracuse_coset_max_eig_le_sigma_plus_sq
#check @CollatzAnalytic.syracuse_one_step_operator_norm_upper_bound
#check @CollatzAnalytic.syracuse_one_step_operator_norm_exact_attainment_and_tendsto
#check @CollatzAnalytic.sb752_multi_foil_and_nonvacuity_witnesses
#check @CollatzAnalytic.sb752_syracuse_primitive_hadamard_postnikov_and_spectral_core
#print axioms CollatzAnalytic.sb752_syracuse_primitive_hadamard_postnikov_and_spectral_core

-- Standalone Unconditional 0-Axiom Syracuse Min-Entropy Critical Transition, Zero-Leakage Plancherel Affine Autocorrelation, Exact Finite-M Fourth Moment, k_0 = 2 Rational Cert, and Universal All-k Fibre-Oscillation Limit > 1 (#753, 5 files < 749L: 722/732/416/739/288L)
#check @CollatzAnalytic.critical_point_identities
#check @CollatzAnalytic.subcritical_strict_contraction
#check @CollatzAnalytic.subcritical_one_defect_tendsto_zero
#check @CollatzAnalytic.critical_syracuse_neg_one_growth
#check @CollatzAnalytic.supercritical_exponential_blowup
#check @CollatzAnalytic.odd_prime_uniform_floor_implies_fekete_eq_one
#check @CollatzAnalytic.zero_non_primitive_leakage
#check @CollatzAnalytic.quadratic_symmetry
#check @CollatzAnalytic.pre_spectrum_eq_coupling_apply
#check @CollatzAnalytic.parseval_l2_and_plancherel_l4
#check @CollatzAnalytic.fibre_coset_autocorr_and_kurtosis
#check @CollatzAnalytic.real_cone_pullback_blowup
#check @CollatzAnalytic.exact_finite_M_fourth_moment
#check @CollatzAnalytic.strict_fourth_and_third_moment_bounds
#check @CollatzAnalytic.z50_rational_k0_2_cert
#check @CollatzAnalytic.three_elem_fibre_oscillation_exact
#check @CollatzAnalytic.k1_exact_finite_M_oscillation
#check @CollatzAnalytic.universal_all_k_oscillation_limit_gt_one
#check @CollatzAnalytic.sb753_foil_3x1_regime_trichotomy
#check @CollatzAnalytic.sb753_foil_3x5_and_3x_neg1_cycles
#check @CollatzAnalytic.sb753_foil_5x1_slope_separation
#check @CollatzAnalytic.sb753_shell_transfer_nonvacuity
#check @CollatzAnalytic.sb753_syracuse_min_entropy_plancherel_and_oscillation_core
#print axioms CollatzAnalytic.sb753_syracuse_min_entropy_plancherel_and_oscillation_core

/- APAF Bioinformatics | Part5.lean | Approved | 2026-12-31 -/
