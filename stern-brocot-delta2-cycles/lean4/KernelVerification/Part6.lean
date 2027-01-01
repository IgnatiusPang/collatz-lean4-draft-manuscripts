/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.P5TwinReachabilityAndHalvingOrbitCore
import CollatzAnalytic.SyracusePrimitive5HadamardPostnikovAndFeketeCore
import CollatzAnalytic.SyracusePrimitive5AliasingCosetAndPlancherelCore
import CollatzAnalytic.SyracuseFourthMoment5AndTransitionCore
import CollatzAnalytic.SyracuseUniversalOddPrimeSpectralAtlasCore
import CollatzAnalytic.SyracuseUniversalCosetNormAndPlancherelCore
import CollatzAnalytic.ElJaouhariDefinitionalBridgeCore
import CollatzAnalytic.H2GlideWuFloorAndChristoffelBiRadixCore
import CollatzAnalytic.P5TwinHitChainBellmanFeketeCore
import CollatzAnalytic.FixedTotalShellFourRegimePhaseCore
import CollatzAnalytic.FixedTotalShellCrossTermAndProjectedMixingCore
import CollatzAnalytic.FixedTotalShellCoarseFibreTelescopingCore
import CollatzAnalytic.FixedTotalShellBilinearSelectedBlockCore

/-!
# End-to-End Lean 4 Kernel Verification (`KernelVerification.Part6`)

Standalone Mathlib-only continuation of `KernelVerification.Part5` (opened after `Part5.lean`
reached `798` lines), auditing:
- `#754` (`P5TwinFullUnitReachabilityBase`, `P5TwinHalvingOrbitNonShieldingBase`,
  `P5TwinFeketeBinaryAndHolderEscapeBase`, `P5TwinReachabilityAndHalvingOrbitCore`).
- `#755` (`SyracusePrimitive5CharactersBase`, `SyracusePrimitive5HadamardAndPostnikovBase`,
  `P5TwinFourChainAndFeketeCertBase`, `SyracusePrimitive5HadamardPostnikovAndFeketeCore`).
- `#756` (`SyracusePrimitive5AliasingAndCosetBase`, `SyracusePrimitive5CosetExtremalBase`,
  `SyracusePrimitive5PlancherelBase`, `SyracusePrimitive5AliasingCosetAndPlancherelCore`).
- `#757` (`SyracuseMinEntropy5TransitionBase`, `SyracuseFiveFibreOscillationBase`,
  `SyracuseFourthMoment5Base`, `SyracuseFourthMoment5AndTransitionCore`).
- `#758` (`SyracuseUniversalCharactersBase`, `SyracuseUniversalHadamardPostnikovBase`,
  `SyracuseUniversalAliasingAndOscillationBase`, `SyracuseUniversalMinEntropyAndObstructionsBase`,
  `SyracuseUniversalOddPrimeSpectralAtlasCore`).
- `#759` (`SyracuseUniversalCosetToeplitzBase`, `SyracuseUniversalCosetOperatorNormBase`,
  `SyracuseUniversalPlancherelBase`, `SyracuseUniversalFourthMomentBase`,
  `SyracuseUniversalReachabilityBase`, `SyracuseUniversalCosetNormAndPlancherelCore`).
- `#760` (`ElJaouhariDefinitionalBridgeBase`, `ElJaouhariDefinitionalBridgeCore`: unconditional
  all-`k ≥ 1`, all-`3 ∤ c` definitional equivalence to El Jaouhari's `SyracuseReport.density`
  `doi:10.5281/zenodo.23377671` plus conditional `MainTheoremA → feketeKrasikovFloor 3 1 = 1`).
- `#761` (`H2GlideEpochSeparationBase`, `H2GlideEpochContractionBase`,
  `ChristoffelCarrySupremumAndBiRadixLockBase`, `H2GlideWuFloorAndChristoffelBiRadixCore`:
  unconditional `0`-axiom `h_min = 2` `(110)^M` glide-epoch Wu floor, `111`-free separation,
  exact Christoffel minimax carry supremum vs. `SB #751`, and Regime-II-free midpoint bi-radix lock).
- `#762` (`P5TwinHitChainBellmanCertData`, `P5TwinHitChainBellmanFeketeCore`:
  unconditional `0`-axiom level-`B = 6` (`2,500`-leaf balanced tree, zero `native_decide`)
  hit-chain Bellman Fekete floor `632/1000 <= feketeKrasikovFloor 5 (twinRootS 5)` and
  `alpha_max(nu_{5, s_*(5)}) < 9/7 < 13/10`, doubling `SB #755`'s `316/1000` floor).
- `#763` (`FixedTotalShellAlgebraBase`, `FixedTotalShellDeadCosetBase`,
  `FixedTotalShellParsevalBase`, `FixedTotalShellN2AntiClusterBase`,
  `FixedTotalShellCosetRecursionBase`, `FixedTotalShellFourRegimePhaseCore`:
  unconditional zero-Jacobian fixed-total Syracuse shell disintegration refuting `DE-0664`,
  universal non-primitive-root dead-coset vanishing and unit-circle character locking with
  certified `p in {7, 17, 23, 31}` and `p = 7` Legendre witnesses, exact `n = 2` closed-form
  sub-Poissonian anti-clustering `< <-> p + 1 <= s` and `O(s^{-2})` decay, all-`n`
  coset-orthogonal diagonal `p`-cancellation convex average and short-excess exact Poisson
  identity for `n <= s < n + p - 1`, and sharp four-regime exponential discrimination).
- `#764` (`FixedTotalShellCrossTermBase`, `FixedTotalShellProjectedMixingBase`,
  `FixedTotalShellCrossTermAndProjectedMixingCore`:
  unconditional diagonal plus same-coset cross decomposition of `shellPrimL2Sq`, short-excess
  cross vanishing, `n = 3` Ramanujan-sum evaluation and `s = p + 2` exact dichotomy
  (`p = 3, s = 5 -> -1/3`; `p = 5, s = 7 -> 0`), period-block Cauchy-Schwarz bound,
  projected `m < n` level-stratified Parseval `L^2 -> L^1` mixing and atom floor, and
  zero-Jacobian projected shell mixture bridge).
- `#765` (`FixedTotalShellCoarseFibreBase`, `FixedTotalShellCoarseFibreLiftHitsBase`,
  `FixedTotalShellCoarseFibreTelescopingCore`:
  unconditional coarse-fibre conditional law and weighted Parseval decomposition, within-fibre
  `L^2 -> L^inf` and `L^2 -> L^1` bounds, two-scale atom floor and odd-`c` twist conjugacy,
  exact all-`(p, s)` `n = 3` Ramanujan lift-hit sign dichotomy, all-depth finite telescoping
  product floor theorem coupled to `tiltedProjectedSyracuseLawP`, and pure-kernel `p = 3, 5`
  witnesses including strictly positive `p = 3, n = 3, m0 = 1, m = 2, s = 7` floor).
- `#766` (`FixedTotalShellBilinearSelectedBlockBase`,
  `FixedTotalShellBilinearSelectedBlockCore`:
  unconditional head-tail Vandermonde bilinear convolution, punctured coarse-fibre shift
  bijection, capped-multiplicity `L^1 -> L^inf` and `L^2`-Parseval atom floors, universal
  Artin-primitive `k = 2` bijection and off-central closed-form floor, tilted-mixture
  coupling, and pure-kernel `p = 3` (`27 / 756261275`) and `p = 5` (`p5_twin`, `35 / 116`
  factor) strictly positive witnesses).

Attribution: explicitly credits `rStation collatz_489` and `collatz_491` by `cassian_mahler`
for the prose `5x + 1` Kontorovich-Lagarias lower exponent `>= s_*(5)`.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`,
`p5_twin_q1_closed_ours = false`.
-/

-- Standalone Unconditional 0-Axiom p = 5 Twin-Root Full-Unit Reachability, Mod-25 Halving-Orbit Non-Shielding, Binary Fekete Dichotomy, and Pure-Finset Holder Escape (#754, 4 files < 749L: 485/744/432/301L)
#check @CollatzAnalytic.two_pow_five_pow_lte
#check @CollatzAnalytic.orderOf_two_zmod_five_pow
#check @CollatzAnalytic.mul2PowP_five_surjective_on_units
#check @CollatzAnalytic.klCycleSum_norm_eq_sum_p5StepKernel
#check @CollatzAnalytic.p5_one_step_full_unit_reachability
#check @CollatzAnalytic.p5_no_proper_backward_trapped_subshift
#check @CollatzAnalytic.p5_minSyracuseDensity_pos_all
#check @CollatzAnalytic.p5_twin_kirchhoff_lam_eq_one_and_not_tmin
#check @CollatzAnalytic.p5_reachability_nonvacuity_witness
#check @CollatzAnalytic.oddChildModP_five_mod25_mem_hitSet
#check @CollatzAnalytic.dualCP_five_eq_zero_of_not_hit
#check @CollatzAnalytic.halving_orbit_six_step_exact_identity
#check @CollatzAnalytic.normalized_and_hStatIter_halving_orbit_exact
#check @CollatzAnalytic.p5_global_min_entry_confinement
#check @CollatzAnalytic.p5_coarse_bulk_non_shielding_unconditional
#check @CollatzAnalytic.p5_twin_root_and_six_step_multiplier_bracket
#check @CollatzAnalytic.p5_hStatIter_comparability
#check @CollatzAnalytic.p5_twin_nonvacuity_and_bddAbove
#check @CollatzAnalytic.p5_twin_uniform_floor_implies_fekete_eq_one
#check @CollatzAnalytic.p5_twin_subunit_decay_implies_fekete_lt_one
#check @CollatzAnalytic.transfer_bulk_escape_floor
#check @CollatzAnalytic.lq_bulk_escape_lower_bound
#check @CollatzAnalytic.holder_three_halves_threshold_iff
#check @CollatzAnalytic.paley_zygmund_two_point_zero_set_sharpness
#check @CollatzAnalytic.sb754_foil_p5_vs_p7_dead_coset
#check @CollatzAnalytic.sb754_foil_5x1_vs_3x1_3x5_3xneg1_cycles
#check @CollatzAnalytic.sb754_nonvacuity_witnesses
#check @CollatzAnalytic.sb754_p5_twin_reachability_halving_orbit_and_holder_escape_core
#print axioms CollatzAnalytic.sb754_p5_twin_reachability_halving_orbit_and_holder_escape_core

-- Standalone Unconditional 0-Axiom p = 5 Primitive-Character Complex-Hadamard Postnikov Formula, Mod-25 Four-Chain Partition, Pure-Kernel Fekete Floor (316/1000, alpha_max < 7/4 < 2), Three-Threshold Separation, and Multi-Foil Core (#755, 4 files <= 749L: 642/749/744/297L)
#check @CollatzAnalytic.phi5Pow
#check @CollatzAnalytic.unitMod5Pow
#check @CollatzAnalytic.primModes5Pow
#check @CollatzAnalytic.uCoeff5
#check @CollatzAnalytic.card_unitMod5Pow
#check @CollatzAnalytic.card_primModes5Pow
#check @CollatzAnalytic.sixteen_pow_five_pow_eq
#check @CollatzAnalytic.uCoeff5_succ_mod_all
#check @CollatzAnalytic.order_two_mod_five_pow
#check @CollatzAnalytic.existsUnique_dlog5Pow
#check @CollatzAnalytic.dlog5Pow
#check @CollatzAnalytic.chi5Pow
#check @CollatzAnalytic.dlog5Pow_lift_compat
#check @CollatzAnalytic.chi5Pow_char_orthog
#check @CollatzAnalytic.chi5Pow_point_orthog
#check @CollatzAnalytic.chi5Pow_prim_orthog
#check @CollatzAnalytic.syracuseCouplingG5
#check @CollatzAnalytic.syracuseKStepKernel5
#check @CollatzAnalytic.syracuseKStepKernel5_c_covariance
#check @CollatzAnalytic.postnikov_critical_point5_exists_unique
#check @CollatzAnalytic.leg5
#check @CollatzAnalytic.postnikovEps5
#check @CollatzAnalytic.norm_postnikovEps5
#check @CollatzAnalytic.odd_gauss5_eval
#check @CollatzAnalytic.syracuseKStepKernel5_postnikov_exact
#check @CollatzAnalytic.syracuseCouplingG5_postnikov_exact
#check @CollatzAnalytic.syracuseKStepKernel5_flatness_and_covariance
#check @CollatzAnalytic.syracuseCouplingG5_complex_hadamard_flatness
#check @CollatzAnalytic.syracuseCouplingG5_column_isometry_and_row_norm
#check @CollatzAnalytic.p5Chain11
#check @CollatzAnalytic.p5Chain6
#check @CollatzAnalytic.p5Chain16
#check @CollatzAnalytic.p5Chain21
#check @CollatzAnalytic.p5R0
#check @CollatzAnalytic.p5_mod25_four_chain_disjoint_partition
#check @CollatzAnalytic.p5_four_chain_exact_scaling
#check @CollatzAnalytic.feketeKrasikovFloor_ge_one_step_rmin_light
#check @CollatzAnalytic.p5_mod25_relative_ratio_ge_R0
#check @CollatzAnalytic.p5_twin_z_star_bracket
#check @CollatzAnalytic.p5_twin_fekete_ge_316_div_1000
#check @CollatzAnalytic.p5_twin_alpha_max_lt_seven_fourths
#check @CollatzAnalytic.p5_three_threshold_separation
#check @CollatzAnalytic.p5_c2_lt_one_iff
#check @CollatzAnalytic.p5_c2_twin_gt_one
#check @CollatzAnalytic.p5_four_regime_and_p7_separation
#check @CollatzAnalytic.sb755_foil_p5_vs_p3_vs_p7
#check @CollatzAnalytic.sb755_foil_literal_integer_cycles
#check @CollatzAnalytic.sb755_nonvacuity_witnesses
#check @CollatzAnalytic.sb755_p5_hadamard_postnikov_and_fekete_core
#print axioms CollatzAnalytic.sb755_p5_hadamard_postnikov_and_fekete_core

-- Standalone Unconditional 0-Axiom p = 5 Primitive Parseval Aliasing, 20-Mode Coset Operator Norm, 5-Adic Plancherel & Real-Cone Kurtosis Blowup, and Multi-Foil Core (#756, 4 files <= 749L: 747/722/718/370L)
#check @CollatzAnalytic.syracuseDiagLambda5
#check @CollatzAnalytic.syracuseStepOperatorMatrix5
#check @CollatzAnalytic.qM5
#check @CollatzAnalytic.sigmaPlus5Sq
#check @CollatzAnalytic.sigmaPlus5
#check @CollatzAnalytic.omega5
#check @CollatzAnalytic.cosetAvg5
#check @CollatzAnalytic.toeplitzCoeff5
#check @CollatzAnalytic.syracuse_primitive_parseval_aliasing5_exact
#check @CollatzAnalytic.syracuse_primitive_aliasing5_negative_bias
#check @CollatzAnalytic.syracuse_primitive_aliasing5_tendsto
#check @CollatzAnalytic.syracuse_transfer5_factorisation_and_flat_output
#check @CollatzAnalytic.coset20_avg_a_r_eq
#check @CollatzAnalytic.coset20_toeplitz_entry_abs_le_zero
#check @CollatzAnalytic.syracuse_sigma_plus5_strict_bounds
#check @CollatzAnalytic.p5_twin_c2_lt_sigma_plus5_sq_lt_five
#check @CollatzAnalytic.primModes5_coset20_bijection
#check @CollatzAnalytic.range_G5_coset_zero_sum_decomp
#check @CollatzAnalytic.coset20_hermitian_toeplitz_quadform
#check @CollatzAnalytic.coset20_quadform_le_sigma_plus5_sq
#check @CollatzAnalytic.syracuse_step_operator5_l2_norm_le_sigma_plus5
#check @CollatzAnalytic.syracuse_step_operator5_norm_asymptotic_sharpness
#check @CollatzAnalytic.subH5Pow
#check @CollatzAnalytic.card_subH5Pow
#check @CollatzAnalytic.ZeroFibreSum5
#check @CollatzAnalytic.syracusePhysicalLift5
#check @CollatzAnalytic.syracusePreSpectrum5
#check @CollatzAnalytic.affineAutocorr5
#check @CollatzAnalytic.kurtosisPre2_5
#check @CollatzAnalytic.zero_non_primitive_leakage5
#check @CollatzAnalytic.fourfold_symmetry5
#check @CollatzAnalytic.pre_spectrum_eq_coupling_apply5
#check @CollatzAnalytic.parseval_l2_and_plancherel_l4_5
#check @CollatzAnalytic.fibre_coset_autocorr_and_kurtosis5
#check @CollatzAnalytic.real_cone_pullback_blowup5
#check @CollatzAnalytic.sb756_foil_p5_vs_p3_spectral_and_kurtosis
#check @CollatzAnalytic.sb756_nonvacuity_witnesses
#check @CollatzAnalytic.sb756_p5_aliasing_coset_norm_and_plancherel_core
#print axioms CollatzAnalytic.sb756_p5_aliasing_coset_norm_and_plancherel_core

-- Standalone Unconditional 0-Axiom p = 5 Min-Entropy Critical Transition, Exact Finite-M Fourth Moment, Five-Element Fibre Oscillation, and Multi-Foil Core (#757, 4 files <= 749L: 729/743/460/340L)
#check @CollatzAnalytic.syracuseAlphaCrit5
#check @CollatzAnalytic.syracuseGamma5
#check @CollatzAnalytic.syracuseNegThird5
#check @CollatzAnalytic.critical_point_identities5
#check @CollatzAnalytic.subcritical_quarter_band5
#check @CollatzAnalytic.subcritical_strict_contraction5
#check @CollatzAnalytic.one_defect_word_sum_eq5
#check @CollatzAnalytic.subcritical_one_defect_tendsto_zero5
#check @CollatzAnalytic.critical_all_one_word_eq_one5
#check @CollatzAnalytic.critical_one_defect_word_sum_eq5
#check @CollatzAnalytic.syracuse_neg_one_third_recurrence5
#check @CollatzAnalytic.critical_syracuse_neg_one_third_growth5
#check @CollatzAnalytic.supercritical_exponential_blowup5
#check @CollatzAnalytic.syracuse_neg_one_j1_recurrence5
#check @CollatzAnalytic.p5_fekete_bddAbove
#check @CollatzAnalytic.syracuseMaxRowSumS2b5
#check @CollatzAnalytic.syracuseMod25LowerBound5
#check @CollatzAnalytic.syracuseStepKernel5
#check @CollatzAnalytic.syracuseFibreOscTheta5
#check @CollatzAnalytic.maxSyracuseDensity5
#check @CollatzAnalytic.five_elem_fibre_oscillation_exact
#check @CollatzAnalytic.k1_exact_finite_M_oscillation5
#check @CollatzAnalytic.universal_all_k_oscillation_limit_gt_one5
#check @CollatzAnalytic.primMeanLam4_5
#check @CollatzAnalytic.primMeanLam3_5
#check @CollatzAnalytic.exact_finite_M_fourth_moment5
#check @CollatzAnalytic.strict_fourth_and_third_moment_bounds5
#check @CollatzAnalytic.z200_rational_k0_2_cert5
#check @CollatzAnalytic.sb757_foil_p5_vs_p3_critical_and_oscillation
#check @CollatzAnalytic.sb757_nonvacuity_witnesses
#check @CollatzAnalytic.sb757_p5_min_entropy_fourth_moment_and_oscillation_core
#print axioms CollatzAnalytic.sb757_p5_min_entropy_fourth_moment_and_oscillation_core

-- Standalone Unconditional 0-Axiom Universal Odd-Prime-p Syracuse Spectral Atlas (#758, 5 files <= 749L / Core 318L: 728/749/707/744/318L)
#check @CollatzAnalytic.phiPPow
#check @CollatzAnalytic.unitModPPow
#check @CollatzAnalytic.primModesPPow
#check @CollatzAnalytic.uCoeffP
#check @CollatzAnalytic.card_unitModPPow
#check @CollatzAnalytic.card_primModesPPow
#check @CollatzAnalytic.two_pow_totient_p_pow_eq
#check @CollatzAnalytic.uCoeffP_congr_add
#check @CollatzAnalytic.order_two_mod_p_pow
#check @CollatzAnalytic.existsUnique_dlogPPow
#check @CollatzAnalytic.dlogPPow
#check @CollatzAnalytic.chiPPow
#check @CollatzAnalytic.dlogPPow_lift_compat
#check @CollatzAnalytic.chiPPow_one_add_lin
#check @CollatzAnalytic.chiPPow_char_orthog
#check @CollatzAnalytic.chiPPow_point_orthog
#check @CollatzAnalytic.chiPPow_prim_orthog
#check @CollatzAnalytic.syracuseKStepKernelP
#check @CollatzAnalytic.syracuseCouplingGP
#check @CollatzAnalytic.syracuseKStepKernelP_c_covariance
#check @CollatzAnalytic.postnikov_critical_pointP_exists_unique
#check @CollatzAnalytic.quadGaussSumP
#check @CollatzAnalytic.norm_quadGaussSumP
#check @CollatzAnalytic.postnikovEpsP
#check @CollatzAnalytic.norm_postnikovEpsP
#check @CollatzAnalytic.syracuseKStepKernelP_postnikov_exact
#check @CollatzAnalytic.syracuseCouplingGP_postnikov_exact
#check @CollatzAnalytic.syracuseKStepKernelP_flatness_and_covariance
#check @CollatzAnalytic.syracuseCouplingGP_complex_hadamard_flatness
#check @CollatzAnalytic.syracuseCouplingGP_column_isometry_and_row_norm
#check @CollatzAnalytic.syracuseDiagLambdaP
#check @CollatzAnalytic.qMP
#check @CollatzAnalytic.aliasingFactorP
#check @CollatzAnalytic.syracuse_primitive_parseval_aliasingP_exact
#check @CollatzAnalytic.syracuse_primitive_aliasingP_negative_bias
#check @CollatzAnalytic.syracuse_primitive_aliasingP_tendsto
#check @CollatzAnalytic.aliasingFactorP_three_and_five_eq
#check @CollatzAnalytic.cTwoP_lt_one_iff_all_odd_prime
#check @CollatzAnalytic.odd_p_elem_fibre_oscillation_exact
#check @CollatzAnalytic.odd_p_elem_fibre_oscillation_specialises_three_and_five
#check @CollatzAnalytic.syracuseAlphaCritP
#check @CollatzAnalytic.syracuseNegInvPMinus2
#check @CollatzAnalytic.critical_point_identitiesP
#check @CollatzAnalytic.syracuseAlphaCritP_strictAnti
#check @CollatzAnalytic.subcritical_strict_contractionP
#check @CollatzAnalytic.one_defect_word_sum_eqP
#check @CollatzAnalytic.subcritical_one_defect_tendsto_zeroP
#check @CollatzAnalytic.critical_all_one_word_eq_oneP
#check @CollatzAnalytic.critical_one_defect_word_sum_eqP
#check @CollatzAnalytic.oddChildModP_negInvPMinus2
#check @CollatzAnalytic.syracuse_neg_inv_p_minus_2_recurrenceP
#check @CollatzAnalytic.critical_non_contractionP
#check @CollatzAnalytic.supercritical_exponential_blowupP
#check @CollatzAnalytic.artin_primitive_prime_witness_family
#check @CollatzAnalytic.non_primitive_root_obstructions_p7_p17
#check @CollatzAnalytic.wieferich_prime_1093_obstruction
#check @CollatzAnalytic.sb758_universal_vs_obstructed_prime_separation
#check @CollatzAnalytic.sb758_unification_recovers_p3_and_p5_atlas
#check @CollatzAnalytic.sb758_nonvacuity_witnesses
#check @CollatzAnalytic.sb758_universal_odd_prime_syracuse_spectral_atlas_core
#print axioms CollatzAnalytic.sb758_universal_odd_prime_syracuse_spectral_atlas_core

-- Standalone Unconditional 0-Axiom Universal Odd-Prime-p Coset Operator Norm, Plancherel Kurtosis, Finite-M Fourth Moment, and Reachability Core (#759, 6 files <= 749L / Core 286L: 741/747/728/740/416/286L)
#check @CollatzAnalytic.syracuseStepOperatorMatrixP
#check @CollatzAnalytic.cosetAvgP
#check @CollatzAnalytic.toeplitzCoeffP
#check @CollatzAnalytic.secularWeightP
#check @CollatzAnalytic.sigmaPlusPSq
#check @CollatzAnalytic.sigmaPlusP
#check @CollatzAnalytic.cosetAvgP_eq_mean_diagLambdaP_sq
#check @CollatzAnalytic.toeplitzCoeffP_dft_eq
#check @CollatzAnalytic.toeplitzCoeffP_domination
#check @CollatzAnalytic.secularWeightP_strict_max_and_second
#check @CollatzAnalytic.sigmaPlusPSq_secular_spec
#check @CollatzAnalytic.sigmaPlusPSq_universal_bounds
#check @CollatzAnalytic.sigmaPlusPSq_recovers_p3_and_p5
#check @CollatzAnalytic.cosetPIdx
#check @CollatzAnalytic.primModesPPow_coset_bijection
#check @CollatzAnalytic.range_GP_coset_zero_sum_decomp
#check @CollatzAnalytic.cosetP_hermitian_toeplitz_quadform
#check @CollatzAnalytic.cosetPExtremalVec
#check @CollatzAnalytic.cosetP_quadform_le_sigmaPlusPSq_and_sharp
#check @CollatzAnalytic.syracuse_step_operatorP_l2_norm_le_sigmaPlusP
#check @CollatzAnalytic.syracuse_step_operatorP_norm_asymptotic_sharpness
#check @CollatzAnalytic.subHPPow
#check @CollatzAnalytic.ZeroFibreSumP
#check @CollatzAnalytic.syracusePhysicalLiftP
#check @CollatzAnalytic.syracusePreSpectrumP
#check @CollatzAnalytic.affineAutocorrP
#check @CollatzAnalytic.kurtosisPre2P
#check @CollatzAnalytic.card_subHPPow
#check @CollatzAnalytic.zero_non_primitive_leakageP
#check @CollatzAnalytic.p_sub_one_fold_symmetryP
#check @CollatzAnalytic.pre_spectrum_eq_coupling_applyP
#check @CollatzAnalytic.parseval_l2_and_plancherel_l4P
#check @CollatzAnalytic.fibre_coset_autocorr_and_kurtosisP
#check @CollatzAnalytic.real_cone_pullback_blowupP
#check @CollatzAnalytic.primMeanLam4P
#check @CollatzAnalytic.primMeanLam3P
#check @CollatzAnalytic.fourthMomentPenaltyP
#check @CollatzAnalytic.exact_finite_M_fourth_momentP
#check @CollatzAnalytic.fourthMomentPenaltyP_pos
#check @CollatzAnalytic.strict_fourth_and_third_moment_boundsP
#check @CollatzAnalytic.exact_finite_M_fourth_momentP_recovers_p3_and_p5
#check @CollatzAnalytic.pStepKernel
#check @CollatzAnalytic.mul2PowP_surjective_on_unitsP
#check @CollatzAnalytic.klCycleSum_norm_eq_sum_pStepKernel
#check @CollatzAnalytic.p_one_step_full_unit_reachability
#check @CollatzAnalytic.p_no_proper_backward_trapped_subshift
#check @CollatzAnalytic.p_minSyracuseDensity_pos_all
#check @CollatzAnalytic.p_reachability_recovers_p5
#check @CollatzAnalytic.dead_coset_reachability_obstructions_p7_p17_p1093
#check @CollatzAnalytic.sb759_universal_recovers_p3_and_p5_pillars
#check @CollatzAnalytic.sb759_artin_vs_obstructed_reachability_separation
#check @CollatzAnalytic.sb759_nonvacuity_witnesses
#check @CollatzAnalytic.sb759_universal_odd_prime_coset_norm_and_plancherel_core
#print axioms CollatzAnalytic.sb759_universal_odd_prime_coset_norm_and_plancherel_core

-- Standalone Unconditional 0-Axiom El Jaouhari Definitional-Equivalence Bridge (`SyracuseReport.density` <-> `statSyracuseDensity`, all `k >= 1`, all `3 nmid c`) & Conditional `MainTheoremA -> feketeKrasikovFloor 3 1 = 1` (#760, 2 files: 560/490L)
#check @CollatzAnalytic.ElJaouhariDefinitionalBridgeBase.ejLetterLaw
#check @CollatzAnalytic.ElJaouhariDefinitionalBridgeBase.ejSyracuseLaw
#check @CollatzAnalytic.ElJaouhariDefinitionalBridgeBase.ejDensity
#check @CollatzAnalytic.ElJaouhariDefinitionalBridgeBase.ejUniformAtomFloor
#check @CollatzAnalytic.ElJaouhariDefinitionalBridgeBase.statSyracuseDensity_c1_eq_ejDensity
#check @CollatzAnalytic.ElJaouhariDefinitionalBridgeCore.statSyracuseDensity_c_conjugacy
#check @CollatzAnalytic.ElJaouhariDefinitionalBridgeCore.eljaouhari_density_eq_statSyracuseDensity
#check @CollatzAnalytic.ElJaouhariDefinitionalBridgeCore.eljaouhari_c1_totient_form
#check @CollatzAnalytic.ElJaouhariDefinitionalBridgeCore.standalone_statSyracuseDensity_eq_canonical
#check @CollatzAnalytic.ElJaouhariDefinitionalBridgeCore.eljaouhari_density_eq_standalone_statSyracuseDensity
#check @CollatzAnalytic.ElJaouhariDefinitionalBridgeCore.eljaouhari_mainTheoremA_implies_feketeKrasikovFloor_eq_one
#check @CollatzAnalytic.ElJaouhariDefinitionalBridgeCore.eljaouhari_bridge_nonvacuity_and_twist_separation
#check @CollatzAnalytic.ElJaouhariDefinitionalBridgeCore.sb760_eljaouhari_definitional_equivalence_and_bridge_core
#print axioms CollatzAnalytic.ElJaouhariDefinitionalBridgeCore.sb760_eljaouhari_definitional_equivalence_and_bridge_core

-- Standalone Unconditional 0-Axiom h_min = 2 (110)^M Glide-Epoch Wu Floor, Exact Christoffel Minimax Carry Supremum, and Regime-II-Free Midpoint Bi-Radix Lock (#761, 4 files <= 565L: 540/391/554/565L)
#check @CollatzAnalytic.H2GlideWuFloorAndChristoffelBiRadixCore.unconditional_wu_floor_h2GlideAsc_lower_bound
#check @CollatzAnalytic.H2GlideWuFloorAndChristoffelBiRadixCore.unconditional_log_h2GlideAsc_elimination
#check @CollatzAnalytic.H2GlideWuFloorAndChristoffelBiRadixCore.wall2_suffix_min_forces_log_h2GlideAsc
#check @CollatzAnalytic.H2GlideWuFloorAndChristoffelBiRadixCore.unconditional_hasTwoLogMeasure9_midpoint_biradix_lock
#check @CollatzAnalytic.H2GlideWuFloorAndChristoffelBiRadixCore.h2_glide_wu_floor_christoffel_supremum_and_regime2_free_biradix_core
#print axioms CollatzAnalytic.H2GlideWuFloorAndChristoffelBiRadixCore.h2_glide_wu_floor_christoffel_supremum_and_regime2_free_biradix_core

-- Standalone Unconditional 0-Axiom Level-B = 6 Hit-Chain Bellman Fekete Floor (632/1000) and alpha_max(nu_{5, s_*(5)}) < 9/7 (#762, 2 files: 461/690L)
#check @CollatzAnalytic.P5TwinHitChainBellmanCertData.p5B6_hit_cert
#check @CollatzAnalytic.p5_twin_b6_subeig
#check @CollatzAnalytic.p5_twin_fekete_ge_of_level_subeig
#check @CollatzAnalytic.p5_twin_fekete_ge_632_div_1000
#check @CollatzAnalytic.p5_twin_alpha_max_lt_nine_sevenths
#check @CollatzAnalytic.sb762_p5_twin_hit_chain_bellman_fekete_core
#print axioms CollatzAnalytic.sb762_p5_twin_hit_chain_bellman_fekete_core

-- Standalone Unconditional Track 1 (Wall 3 F2-A & F2-B) Fixed-Total Shell Conditioning, Non-Primitive-Root Dead-Coset Locking, Exact n = 2 Anti-Clustering, All-n Coset Recursion, and Four-Regime Dichotomy (#763, 6 files <= 759L: 759/410/317/701/696/742L)
#check @CollatzAnalytic.posComps
#check @CollatzAnalytic.card_posComps_eq_choose
#check @CollatzAnalytic.shellWordResNat_mem_unitModPPow
#check @CollatzAnalytic.shellAffineStepNat_zmod_eq
#check @CollatzAnalytic.shellCountP_step_recurrence
#check @CollatzAnalytic.shellCountP_c_twist_conjugacy
#check @CollatzAnalytic.tiltedWordWeight_const_on_shell
#check @CollatzAnalytic.fixed_total_shell_finite_mixture_decomp
#check @CollatzAnalytic.hasSum_negBinomShellWeight
#check @CollatzAnalytic.summable_shell_disintegration
#check @CollatzAnalytic.shell_window_floor_implies_mixture_floor
#check @CollatzAnalytic.non_primitive_root_dead_coset_shell_zero
#check @CollatzAnalytic.non_primitive_root_shell_char_norm_eq_one
#check @CollatzAnalytic.dead_coset_shell_witnesses_p7_p17_p23_p31
#check @CollatzAnalytic.shellFourierP_c_twist
#check @CollatzAnalytic.shellPrimL2Sq_and_FullL2Sq_c_invariance
#check @CollatzAnalytic.shellPrimL2Sq_eq_parseval_diff
#check @CollatzAnalytic.shellPrimL2Sq_eq_fibre_variance
#check @CollatzAnalytic.shell_n2_primL2Sq_closed_form
#check @CollatzAnalytic.shell_n2_sub_poissonian_anti_clustering
#check @CollatzAnalytic.shellFourierP_step_factorisation
#check @CollatzAnalytic.shellLiftFourierP_mod_pow_invariance
#check @CollatzAnalytic.shellPrimL2Sq_coset_orthog_cross_zero
#check @CollatzAnalytic.shellPrimL2Sq_lift_eq_p_mul
#check @CollatzAnalytic.shellPrimL2Sq_diag_poisson_ratio_convex_avg
#check @CollatzAnalytic.shellPrimL2Sq_eq_diag_of_excess_lt
#check @CollatzAnalytic.shellPrimL2Sq_eq_rand_of_excess_lt
#check @CollatzAnalytic.choose_mul_lower_bound
#check @CollatzAnalytic.choose_mul_upper_bound
#check @CollatzAnalytic.shellRandPrimL2Sq_p3_central_tendsto_zero
#check @CollatzAnalytic.shellRandPrimL2Sq_p3_subcrit_tendsto_zero
#check @CollatzAnalytic.shellRandPrimL2Sq_p5_twin_tendsto_zero
#check @CollatzAnalytic.shellFullL2Sq_ge_phi_div_choose
#check @CollatzAnalytic.shellCountP_zero_of_choose_lt_phi
#check @CollatzAnalytic.shellFullL2Sq_frozen_p5_a1_blowup
#check @CollatzAnalytic.shellFullL2Sq_frozen_p3_a2_blowup
#check @CollatzAnalytic.sb763_fixed_total_shell_dead_coset_and_anticluster_core
#print axioms CollatzAnalytic.sb763_fixed_total_shell_dead_coset_and_anticluster_core

-- Standalone Unconditional Track 1 (Wall 3 F2-A & F2-B) Fixed-Total Shell Same-Coset Cross-Term Decomposition, Period-Block CS Bound, n = 3 s = p + 2 Dichotomy, and Projected m < n L^2 -> L^1 Mixing Core (#764, 3 files <= 649L: 649/558/495L)
#check @CollatzAnalytic.shellPrimL2SqDiag
#check @CollatzAnalytic.sameCosetCrossPairs
#check @CollatzAnalytic.shellCrossModeSum
#check @CollatzAnalytic.shellPrimL2SqSameCosetCross
#check @CollatzAnalytic.shellPrimL2SqDiag_c_invariance
#check @CollatzAnalytic.shellPrimL2SqSameCosetCross_c_invariance
#check @CollatzAnalytic.shellPrimL2Sq_eq_diag_add_same_coset_cross
#check @CollatzAnalytic.shellPrimL2SqSameCosetCross_eq_zero_of_excess_lt
#check @CollatzAnalytic.shellPrimL2Sq_n3_decomp
#check @CollatzAnalytic.shellPrimL2Sq_n3_cross_eq_zero_of_lt
#check @CollatzAnalytic.ramanujan_sum_unitModPPow_two
#check @CollatzAnalytic.shell_n2_lift_pair_ramanujan_sum
#check @CollatzAnalytic.abs_shellPrimL2SqSameCosetCross_le_pairwise
#check @CollatzAnalytic.shellPrimL2Sq_le_period_block_mul_diag
#check @CollatzAnalytic.shellPrimL2SqSameCosetCross_le_period_block_mul_diag
#check @CollatzAnalytic.shellModProjCountP
#check @CollatzAnalytic.shellModProjProbP
#check @CollatzAnalytic.shellModProjProbP_eq_shellProjProbP
#check @CollatzAnalytic.shellModProjProbP_self_eq_shellProbP
#check @CollatzAnalytic.shellProjProbP_proj_compat
#check @CollatzAnalytic.sum_shellModProjCountP_eq_choose
#check @CollatzAnalytic.sum_shellModProjProbP_eq_one
#check @CollatzAnalytic.shellModProjCountP_c_twist_conjugacy
#check @CollatzAnalytic.shellModProjProbP_c_twist_conjugacy
#check @CollatzAnalytic.shellProjFourierP
#check @CollatzAnalytic.shellProjFullL2ExcessSq
#check @CollatzAnalytic.shellProjPrimL2SqAtLevel
#check @CollatzAnalytic.shellProjL1Dist
#check @CollatzAnalytic.shellProjFourierP_eq_shellFourierP
#check @CollatzAnalytic.shellProjFourierP_c_twist
#check @CollatzAnalytic.shellProj_c_invariance
#check @CollatzAnalytic.shellProjFullL2ExcessSq_eq_sum_levels
#check @CollatzAnalytic.shellProjL1Dist_le_sqrt_excess
#check @CollatzAnalytic.shellModProjProbP_atom_floor
#check @CollatzAnalytic.sameCosetCrossPairs_n2_p_add_two
#check @CollatzAnalytic.shellPrimL2Sq_n3_cross_at_p_add_two
#check @CollatzAnalytic.tiltedProjectedSyracuseLawP
#check @CollatzAnalytic.tiltedProjectedSyracuseLawP_eq_sum_tiltedSyracuseLawP
#check @CollatzAnalytic.shell_proj_window_floor_implies_mixture_floor
#check @CollatzAnalytic.shell_proj_excess_window_implies_mixture_floor
#check @CollatzAnalytic.shellPrimL2SqSameCosetCross_p3_n2_s5
#check @CollatzAnalytic.shellPrimL2SqSameCosetCross_p5_n2_s7
#check @CollatzAnalytic.sb764_witness_p3_nonvacuous
#check @CollatzAnalytic.sb764_witness_p5_nonvacuous
#check @CollatzAnalytic.sb764_fixed_total_shell_cross_term_and_projected_mixing_core
#print axioms CollatzAnalytic.sb764_fixed_total_shell_cross_term_and_projected_mixing_core

-- Standalone Unconditional Track 2 (Wall 3 F2-A & F2-B) Coarse-Fibre Telescoping Atom Floor, All-(p, s) n = 3 Ramanujan Lift-Hit Sign Law, and Mixture Coupling (#765, 3 files <= 462L: 452/458/462L)
#check @CollatzAnalytic.coarseFibreUnits
#check @CollatzAnalytic.shellCoarseFibreCondProb
#check @CollatzAnalytic.shellCoarseFibreL2Excess
#check @CollatzAnalytic.shellCoarseFibreL1Dist
#check @CollatzAnalytic.phiPPow_eq_mul_pow
#check @CollatzAnalytic.card_coarseFibreUnits
#check @CollatzAnalytic.shellModProjProbP_nonneg
#check @CollatzAnalytic.shellCoarseFibreL2Excess_nonneg
#check @CollatzAnalytic.shellModProjProbP_eq_zero_of_coarse_eq_zero
#check @CollatzAnalytic.sum_shellCoarseFibreCondProb_eq_one
#check @CollatzAnalytic.shellCoarseFibre_weighted_excess_eq_sub
#check @CollatzAnalytic.shellCoarseFibre_weighted_parseval_eq_sum_levels
#check @CollatzAnalytic.shellCoarseFibre_weighted_parseval_density_form
#check @CollatzAnalytic.shellCoarseFibreCondProb_linf_lower_bound
#check @CollatzAnalytic.shellCoarseFibreL1Dist_le_sqrt_excess
#check @CollatzAnalytic.shellCoarseFibre_two_scale_atom_floor
#check @CollatzAnalytic.shellCoarseFibre_two_scale_atom_floor_uniform
#check @CollatzAnalytic.shellCoarseFibreL2Excess_c_twist_conjugacy
#check @CollatzAnalytic.shellCoarseFibreL1Dist_c_twist_conjugacy
#check @CollatzAnalytic.n2LiftResNat
#check @CollatzAnalytic.n3CrossPosHits
#check @CollatzAnalytic.n3CrossNegOnlyHits
#check @CollatzAnalytic.shell_n2_lift_pair_ramanujan_sum_gen
#check @CollatzAnalytic.shellLiftFourierP_n2_eq_sum
#check @CollatzAnalytic.shellPrimL2Sq_n3_cross_eq_lift_hits
#check @CollatzAnalytic.shellPrimL2Sq_n3_cross_sign_iff
#check @CollatzAnalytic.shell_coarse_fibre_telescoping_floor
#check @CollatzAnalytic.shell_coarse_fibre_telescoping_implies_mixture_floor
#check @CollatzAnalytic.shellPrimL2SqSameCosetCross_p3_n2_s7
#check @CollatzAnalytic.shellPrimL2SqSameCosetCross_p5_n2_s8_s9
#check @CollatzAnalytic.sb765_witness_p3_positive_coarse_fibre_floor
#check @CollatzAnalytic.sb765_fixed_total_shell_coarse_fibre_telescoping_core
#print axioms CollatzAnalytic.sb765_fixed_total_shell_coarse_fibre_telescoping_core

-- Standalone Unconditional Bilinear Selected-Block L^1 -> L^inf Atom Floor and Universal Artin-Primitive k = 2 Bijection (#766, 2 files <= 592L: 592/587L)
#check @CollatzAnalytic.headTruncWordResNat
#check @CollatzAnalytic.headSliceMultiplicity
#check @CollatzAnalytic.puncturedCoarseFibreUnits
#check @CollatzAnalytic.hypergeomShellWeight
#check @CollatzAnalytic.headTruncWordResNat_c_twist_modEq
#check @CollatzAnalytic.headSliceMultiplicity_c_twist_conjugacy
#check @CollatzAnalytic.shellWordResNat_append_mod_eq
#check @CollatzAnalytic.card_puncturedCoarseFibreUnits
#check @CollatzAnalytic.puncturedCoarseFibre_shift_bij
#check @CollatzAnalytic.shellModProjCountP_eq_filter_posComps
#check @CollatzAnalytic.shellModProjProbP_eq_head_tail_bilinear
#check @CollatzAnalytic.headTruncWordResNat_two_modEq
#check @CollatzAnalytic.headTruncWordResNat_k2_universal_bijection
#check @CollatzAnalytic.headSliceMultiplicity_k2_eq_one
#check @CollatzAnalytic.headCappedFibreDensity
#check @CollatzAnalytic.headCappedFibreDensity_c_twist_conjugacy
#check @CollatzAnalytic.shell_bilinear_selected_block_atom_floor
#check @CollatzAnalytic.shell_bilinear_selected_block_l2_floor
#check @CollatzAnalytic.shell_bilinear_k2_universal_offcentral_floor
#check @CollatzAnalytic.shell_bilinear_selected_block_implies_mixture_floor
#check @CollatzAnalytic.shellModProjCountP_m1_eq_sum
#check @CollatzAnalytic.sb766_nonvacuity_witnesses_p3_and_p5
#check @CollatzAnalytic.sb766_fixed_total_shell_bilinear_selected_block_core
#print axioms CollatzAnalytic.sb766_fixed_total_shell_bilinear_selected_block_core

/- APAF Bioinformatics | Part6.lean | Approved | 2027-01-01 -/
