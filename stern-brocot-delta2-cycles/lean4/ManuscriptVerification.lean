/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.AffineCycleSharpness
import CollatzAnalytic.AffineSternBrocotCocycle
import CollatzAnalytic.AsyncSmoothDetFloor
import CollatzAnalytic.CircularTwoBalancedStructure
import CollatzAnalytic.DeltaTwoPhaseTransition
import CollatzAnalytic.DiophantineCycleBounds
import CollatzAnalytic.LowSelfShiftSwapExclusion
import CollatzAnalytic.MultiBlockSynchronousClosure
import CollatzAnalytic.MyhillDeltaTwoStructure
import CollatzAnalytic.MyhillPythagoreanSpread
import CollatzAnalytic.NoChristoffelCycles
import CollatzAnalytic.ParameterizedDiophantineTower
import CollatzAnalytic.PolynomialSpreadBroxMyhill
import CollatzAnalytic.QuasiSturmianDeltaTwoStammer
import CollatzAnalytic.SubshiftFreeSubwordVise
import CollatzAnalytic.SynchronousBlockSubshiftClosure
import CollatzAnalytic.TwoLogMeasureSharp
import CollatzAnalytic.UniformSpreadCycleExclusion
import CollatzLean.ChristoffelCycles
import CollatzSynthesis.AsyncSmoothDetEvaderBarrier
import CollatzSynthesis.CFTowerRenormBarrier

/-!
# Manuscript End-to-End Kernel Verification (`ManuscriptVerification`)

Explicitly resolves, type-checks, and prints the kernel axiom footprint of all 118
Lean 4 declarations cited in `manuscript/main.tex` (Table 5).
-/

-- §1 (`sec:intro`) -> CollatzAnalytic/NoChristoffelCycles.lean:L439-L512
#check @CollatzAnalytic.NoChristoffelCycles.no_nontrivial_balanced_cycle
#print axioms CollatzAnalytic.NoChristoffelCycles.no_nontrivial_balanced_cycle

-- §1 (`sec:intro`) -> CollatzAnalytic/PolynomialSpreadBroxMyhill.lean:L514-L572
#check @CollatzAnalytic.PolynomialSpreadBroxMyhill.narrow_spread_four_forces_myhill_dissonance_le_two
#print axioms CollatzAnalytic.PolynomialSpreadBroxMyhill.narrow_spread_four_forces_myhill_dissonance_le_two

-- §2 (`sec:prelim`) -> CollatzLean/ChristoffelCycles.lean:L60-L64
#check @CollatzLean.shortcutWordDrift
#print axioms CollatzLean.shortcutWordDrift

-- §2 (`sec:prelim`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean:L100-L107
#check @CollatzAnalytic.AsyncSmoothDetFloor.fastOnesDrift
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.fastOnesDrift

-- §2 (`sec:prelim`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean:L600-L656
#check @CollatzAnalytic.AsyncSmoothDetFloor.periodic_collatz_trajectory_rot_eq
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.periodic_collatz_trajectory_rot_eq

-- §2 (`prop:spread-four-clamp`) -> CollatzAnalytic/MyhillDeltaTwoStructure.lean:L42-L60
#check @CollatzAnalytic.MyhillDeltaTwoStructure.strict_spread_four_forbids_double_zero
#print axioms CollatzAnalytic.MyhillDeltaTwoStructure.strict_spread_four_forbids_double_zero

-- §2 (`prop:spread-four-clamp`) -> CollatzAnalytic/MyhillDeltaTwoStructure.lean:L61-L79
#check @CollatzAnalytic.MyhillDeltaTwoStructure.spread_four_forbids_quadruple_one
#print axioms CollatzAnalytic.MyhillDeltaTwoStructure.spread_four_forbids_quadruple_one

-- §2 (`sec:prelim`) -> CollatzAnalytic/MyhillPythagoreanSpread.lean:L103-L147
#check @CollatzAnalytic.MyhillPythagoreanSpread.pythagorean_comma_myhill_spread_pump
#print axioms CollatzAnalytic.MyhillPythagoreanSpread.pythagorean_comma_myhill_spread_pump

-- §3 (`sec:sync`) -> CollatzAnalytic/SynchronousBlockSubshiftClosure.lean:L37-L40
#check @CollatzAnalytic.SynchronousBlockSubshiftClosure.genBlocksWord
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.genBlocksWord

-- §3 (`sec:sync`) -> CollatzAnalytic/SynchronousBlockSubshiftClosure.lean:L43-L45
#check @CollatzAnalytic.SynchronousBlockSubshiftClosure.selPoly
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.selPoly

-- §3 (`lem:sel-poly`) -> CollatzAnalytic/SynchronousBlockSubshiftClosure.lean:L102-L121
#check @CollatzAnalytic.SynchronousBlockSubshiftClosure.shortcutWordDrift_genBlocksWord_eq
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.shortcutWordDrift_genBlocksWord_eq

-- §3 (`lem:sel-poly`) -> CollatzAnalytic/SynchronousBlockSubshiftClosure.lean:L126-L134
#check @CollatzAnalytic.SynchronousBlockSubshiftClosure.selPoly_add_map_not
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.selPoly_add_map_not

-- §3 (`lem:sel-poly`) -> CollatzAnalytic/SynchronousBlockSubshiftClosure.lean:L269-L287
#check @CollatzAnalytic.SynchronousBlockSubshiftClosure.selPoly_rotateWordLeft1_diff_lt_geomPQ
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.selPoly_rotateWordLeft1_diff_lt_geomPQ

-- §3 (`sec:sync`) -> CollatzAnalytic/SynchronousBlockSubshiftClosure.lean:L223-L266
#check @CollatzAnalytic.SynchronousBlockSubshiftClosure.selPoly_rotateWordLeft1_ne
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.selPoly_rotateWordLeft1_ne

-- §3 (`thm:sync-closure`) -> CollatzAnalytic/SynchronousBlockSubshiftClosure.lean:L520-L586
#check @CollatzAnalytic.SynchronousBlockSubshiftClosure.synchronous_subshift_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.synchronous_subshift_all_selectors_no_integer_cycle

-- §3 (`thm:sync-closure`) -> CollatzAnalytic/SynchronousBlockSubshiftClosure.lean:L604-L614
#check @CollatzAnalytic.SynchronousBlockSubshiftClosure.five_three_subshift_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.five_three_subshift_all_selectors_no_integer_cycle

-- §3 (`thm:sync-closure`) -> CollatzAnalytic/SynchronousBlockSubshiftClosure.lean:L743-L831
#check @CollatzAnalytic.SynchronousBlockSubshiftClosure.five_three_coprime_subshift_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.five_three_coprime_subshift_all_selectors_no_integer_cycle

-- §3 (`thm:sync-closure`) -> CollatzAnalytic/LowSelfShiftSwapExclusion.lean
#check @CollatzAnalytic.LowSelfShiftSwapExclusion.shortcutWordDrift_adjacent_swap
#print axioms CollatzAnalytic.LowSelfShiftSwapExclusion.shortcutWordDrift_adjacent_swap

-- §3 (`thm:sync-closure`) -> CollatzAnalytic/SynchronousBlockSubshiftClosure.lean
#check @CollatzAnalytic.SynchronousBlockSubshiftClosure.adjacent_swap_synchronous_nonconst_no_integer_cycle
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.adjacent_swap_synchronous_nonconst_no_integer_cycle

-- §3 (`rem:sync-height`) -> CollatzAnalytic/SynchronousBlockSubshiftClosure.lean
#check @CollatzAnalytic.SynchronousBlockSubshiftClosure.synchronous_subshift_drift_sandwich
#print axioms CollatzAnalytic.SynchronousBlockSubshiftClosure.synchronous_subshift_drift_sandwich

-- §3 (`thm:sync-closure`) -> CollatzAnalytic/QuasiSturmianDeltaTwoStammer.lean:L189-L217
#check @CollatzAnalytic.QuasiSturmianDeltaTwoStammer.coprime_five_three_stammer_no_cycle
#print axioms CollatzAnalytic.QuasiSturmianDeltaTwoStammer.coprime_five_three_stammer_no_cycle

-- §3 (`thm:sync-closure`) -> CollatzAnalytic/QuasiSturmianDeltaTwoStammer.lean:L285-L312
#check @CollatzAnalytic.QuasiSturmianDeltaTwoStammer.coprime_c27_c19_stammer_no_cycle
#print axioms CollatzAnalytic.QuasiSturmianDeltaTwoStammer.coprime_c27_c19_stammer_no_cycle

-- §3 (`sec:sync`) -> CollatzAnalytic/QuasiSturmianDeltaTwoStammer.lean
#check @CollatzAnalytic.QuasiSturmianDeltaTwoStammer.no_stammering_collatz_cycle_of_den_gt_detAbs
#print axioms CollatzAnalytic.QuasiSturmianDeltaTwoStammer.no_stammering_collatz_cycle_of_den_gt_detAbs

-- §4 (`sec:async-floor`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean:L52-L53
#check @CollatzAnalytic.AsyncSmoothDetFloor.asyncBlocksWord
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.asyncBlocksWord

-- §4 (`sec:async-floor`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean:L87-L90
#check @CollatzAnalytic.AsyncSmoothDetFloor.listStammerDet
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.listStammerDet

-- §4 (`sec:async-floor`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean:L129-L132
#check @CollatzAnalytic.AsyncSmoothDetFloor.asyncSelPoly
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.asyncSelPoly

-- §4 (`thm:async-floor`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean:L156-L224
#check @CollatzAnalytic.AsyncSmoothDetFloor.asyncBlocksWord_drift_det_identity
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.asyncBlocksWord_drift_det_identity

-- §4 (`thm:async-floor`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean:L661-L666
#check @CollatzAnalytic.AsyncSmoothDetFloor.drift_UV_sub_drift_VU
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.drift_UV_sub_drift_VU

-- §4 (`thm:async-floor`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean:L710-L743
#check @CollatzAnalytic.AsyncSmoothDetFloor.asyncBlocksWord_drift_le_sorted
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.asyncBlocksWord_drift_le_sorted

-- §4 (`thm:async-floor`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean:L552-L598
#check @CollatzAnalytic.AsyncSmoothDetFloor.async_smooth_det_all_block_boundaries_floor
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.async_smooth_det_all_block_boundaries_floor

-- §4 (`thm:async-floor`) -> CollatzAnalytic/DeltaTwoPhaseTransition.lean:L64-L125
#check @CollatzAnalytic.DeltaTwoPhaseTransition.async_sorted_below_floor_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.async_sorted_below_floor_all_selectors_no_integer_cycle

#check @CollatzAnalytic.DeltaTwoPhaseTransition.async_sorted_below_floor_infinite_ray_no_integer_cycle
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.async_sorted_below_floor_infinite_ray_no_integer_cycle

-- §4 (`sec:async-floor`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean:L277-L289
#check @CollatzAnalytic.AsyncSmoothDetFloor.rotateWordLeft_asyncBlockOffset
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.rotateWordLeft_asyncBlockOffset

-- §4 (`sec:async-floor`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean:L134-L148
#check @CollatzAnalytic.AsyncSmoothDetFloor.asyncSelPoly_pos_iff
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.asyncSelPoly_pos_iff

-- §4 (`thm:async-floor`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean
#check @CollatzAnalytic.AsyncSmoothDetFloor.listStammerDet_sternBrocot_recurrences
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.listStammerDet_sternBrocot_recurrences

#check @CollatzAnalytic.AsyncSmoothDetFloor.lowerSternBrocotPair_stammerDet
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.lowerSternBrocotPair_stammerDet

#check @CollatzAnalytic.AsyncSmoothDetFloor.upperSternBrocotPair_stammerDet
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.upperSternBrocotPair_stammerDet

-- §4 (`tab:cf-tower`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean
#check @CollatzAnalytic.AsyncSmoothDetFloor.cf_tower_levels_sternBrocot_witnesses
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.cf_tower_levels_sternBrocot_witnesses

-- §4 (`sec:async-floor`) -> CollatzAnalytic/DeltaTwoPhaseTransition.lean:L153-L200
#check @CollatzAnalytic.DeltaTwoPhaseTransition.c27_c19_65_41_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.c27_c19_65_41_all_selectors_no_integer_cycle

-- §4 (`sec:async-floor`) -> CollatzAnalytic/DeltaTwoPhaseTransition.lean:L202-L245
#check @CollatzAnalytic.DeltaTwoPhaseTransition.c27_c19_149_94_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.c27_c19_149_94_all_selectors_no_integer_cycle

-- §4 (`sec:async-floor`) -> CollatzAnalytic/AsyncSmoothDetFloor.lean:L834-L889
#check @CollatzAnalytic.AsyncSmoothDetFloor.c27_c19_485_306_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.AsyncSmoothDetFloor.c27_c19_485_306_all_selectors_no_integer_cycle

-- §4 (`sec:async-floor`) -> CollatzAnalytic/DeltaTwoPhaseTransition.lean
#check @CollatzAnalytic.DeltaTwoPhaseTransition.cf_tower_infinite_rays_no_integer_cycle
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.cf_tower_infinite_rays_no_integer_cycle

-- §5 (`thm:async-barriers`) -> CollatzAnalytic/DeltaTwoPhaseTransition.lean:L312-L329
#check @CollatzAnalytic.DeltaTwoPhaseTransition.no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.no_c27_c19_or_c485_c84_rotation_of_slope_lt_17_27

-- §5 (`thm:async-barriers`) -> CollatzSynthesis/CFTowerRenormBarrier.lean:L368-L441
#check @CollatzSynthesis.CFTowerRenormBarrier.wSlopeFamily_symbolic
#print axioms CollatzSynthesis.CFTowerRenormBarrier.wSlopeFamily_symbolic

-- §5 (`thm:async-barriers`) -> CollatzSynthesis/CFTowerRenormBarrier.lean:L543-L649
#check @CollatzSynthesis.CFTowerRenormBarrier.cf_tower_renorm_and_high_multiplier_evader_barrier
#print axioms CollatzSynthesis.CFTowerRenormBarrier.cf_tower_renorm_and_high_multiplier_evader_barrier

-- §5 (`thm:async-barriers`) -> CollatzSynthesis/AsyncSmoothDetEvaderBarrier.lean:L324-L417
#check @CollatzSynthesis.AsyncSmoothDetEvaderBarrier.async_smooth_det_submodulus_evader_barrier
#print axioms CollatzSynthesis.AsyncSmoothDetEvaderBarrier.async_smooth_det_submodulus_evader_barrier

-- §5 (`tab:regime-overview`) -> CollatzAnalytic/DeltaTwoPhaseTransition.lean
#check @CollatzAnalytic.DeltaTwoPhaseTransition.delta_two_phase_transition_dichotomy
#print axioms CollatzAnalytic.DeltaTwoPhaseTransition.delta_two_phase_transition_dichotomy

-- §4 (`thm:baker-rhin-tower`) -> CollatzAnalytic/TwoLogMeasureSharp.lean
#check @CollatzAnalytic.linear_form_kappa14_tight_small
#print axioms CollatzAnalytic.linear_form_kappa14_tight_small

-- §4 (`thm:baker-rhin-tower`) -> CollatzAnalytic/DiophantineCycleBounds.lean
#check @CollatzAnalytic.DiophantineCycleBounds.baker_rhin_cycle_min_poly_bound
#print axioms CollatzAnalytic.DiophantineCycleBounds.baker_rhin_cycle_min_poly_bound

#check @CollatzAnalytic.DiophantineCycleBounds.mechList_suffixBounded6
#print axioms CollatzAnalytic.DiophantineCycleBounds.mechList_suffixBounded6

#check @CollatzAnalytic.DiophantineCycleBounds.baker_rhin_stern_brocot_tower_no_cycle
#print axioms CollatzAnalytic.DiophantineCycleBounds.baker_rhin_stern_brocot_tower_no_cycle

-- §4 (`cor:c485-c1054`) -> CollatzAnalytic/DiophantineCycleBounds.lean
#check @CollatzAnalytic.DiophantineCycleBounds.c485_c1054_sub_two_pow_57_no_cycle
#print axioms CollatzAnalytic.DiophantineCycleBounds.c485_c1054_sub_two_pow_57_no_cycle

-- §5 (`thm:sub-17-27-no-cycle`) -> CollatzAnalytic/DiophantineCycleBounds.lean
#check @CollatzAnalytic.DiophantineCycleBounds.no_nontrivial_cycle_of_slope_le_17_27
#print axioms CollatzAnalytic.DiophantineCycleBounds.no_nontrivial_cycle_of_slope_le_17_27

-- §2 (`prop:spread-three-floor`) -> CollatzAnalytic/UniformSpreadCycleExclusion.lean
#check @CollatzAnalytic.UniformSpreadCycleExclusion.nontrivial_cycle_spread_gt_three
#print axioms CollatzAnalytic.UniformSpreadCycleExclusion.nontrivial_cycle_spread_gt_three

#check @CollatzAnalytic.UniformSpreadCycleExclusion.no_nontrivial_isCollatzStep_cycle_of_spread_le_three
#print axioms CollatzAnalytic.UniformSpreadCycleExclusion.no_nontrivial_isCollatzStep_cycle_of_spread_le_three

-- §2 (`lem:pigeonhole-odd`, `prop:spread-four-clamp`, `prop:three-letter-structure`) -> CollatzAnalytic/CircularTwoBalancedStructure.lean
#check @CollatzAnalytic.CircularTwoBalancedStructure.primitive_cycle_odd_count_le
#print axioms CollatzAnalytic.CircularTwoBalancedStructure.primitive_cycle_odd_count_le

#check @CollatzAnalytic.CircularTwoBalancedStructure.primitive_strict_spread_four_forces_global_delta_le_two
#print axioms CollatzAnalytic.CircularTwoBalancedStructure.primitive_strict_spread_four_forces_global_delta_le_two

#check @CollatzAnalytic.CircularTwoBalancedStructure.no_cycle_in_110_1110_subshift
#print axioms CollatzAnalytic.CircularTwoBalancedStructure.no_cycle_in_110_1110_subshift

#check @CollatzAnalytic.CircularTwoBalancedStructure.strict_spread_four_parses_three_letter
#print axioms CollatzAnalytic.CircularTwoBalancedStructure.strict_spread_four_parses_three_letter

#check @CollatzAnalytic.CircularTwoBalancedStructure.delta_le_two_forbids_1110111_and_0101010
#print axioms CollatzAnalytic.CircularTwoBalancedStructure.delta_le_two_forbids_1110111_and_0101010

-- §4 (`thm:baker-rhin-tower`) -> CollatzAnalytic/DiophantineCycleBounds.lean
#check @CollatzAnalytic.DiophantineCycleBounds.baker_rhin_upper_stern_brocot_tower_no_cycle
#print axioms CollatzAnalytic.DiophantineCycleBounds.baker_rhin_upper_stern_brocot_tower_no_cycle

-- §6 (`sec:gen-ab`) -> CollatzAnalytic/AffineSternBrocotCocycle.lean
#check @CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift

#check @CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift_append
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift_append

#check @CollatzAnalytic.AffineSternBrocotCocycle.genStammerDet
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genStammerDet

#check @CollatzAnalytic.AffineSternBrocotCocycle.genAsyncBlocksWord_det_identity
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genAsyncBlocksWord_det_identity

#check @CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift_commutator
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift_commutator

#check @CollatzAnalytic.AffineSternBrocotCocycle.genStammerDet_sternBrocot_recurrences
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genStammerDet_sternBrocot_recurrences

#check @CollatzAnalytic.AffineSternBrocotCocycle.lowerSternBrocotPair_genStammerDet
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.lowerSternBrocotPair_genStammerDet

#check @CollatzAnalytic.AffineSternBrocotCocycle.upperSternBrocotPair_genStammerDet
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.upperSternBrocotPair_genStammerDet

#check @CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift_adjacent_swap
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift_adjacent_swap

#check @CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift_two_three
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genHornerDrift_two_three

#check @CollatzAnalytic.AffineSternBrocotCocycle.genStammerDet_two_three
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genStammerDet_two_three

#check @CollatzAnalytic.AffineSternBrocotCocycle.gen_async_sternBrocot_divisibility_floor
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.gen_async_sternBrocot_divisibility_floor

#check @CollatzAnalytic.AffineSternBrocotCocycle.gen_affine_sharpness_witnesses
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.gen_affine_sharpness_witnesses

-- §6 (`sec:gen-ab`, `thm:hh-envelope`, `cor:hh-level0`) -> CollatzAnalytic/AffineSternBrocotCocycle.lean
#check @CollatzAnalytic.AffineSternBrocotCocycle.isGenAffineStep_block_eq
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.isGenAffineStep_block_eq

#check @CollatzAnalytic.AffineSternBrocotCocycle.periodic_genAffineStep_cycle_eq
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.periodic_genAffineStep_cycle_eq

#check @CollatzAnalytic.AffineSternBrocotCocycle.genBlocksWord_drift_le_sorted
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genBlocksWord_drift_le_sorted

#check @CollatzAnalytic.AffineSternBrocotCocycle.genBlocksWord_drift_ge_reverse_sorted
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.genBlocksWord_drift_ge_reverse_sorted

#check @CollatzAnalytic.AffineSternBrocotCocycle.sternBrocot_halbeisen_hungerbuhler_envelope
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.sternBrocot_halbeisen_hungerbuhler_envelope

#check @CollatzAnalytic.AffineSternBrocotCocycle.halbeisen_hungerbuhler_level0_corollary
#print axioms CollatzAnalytic.AffineSternBrocotCocycle.halbeisen_hungerbuhler_level0_corollary

-- §4 (`thm:param-tower`, `tab:param-tower`) -> CollatzAnalytic/ParameterizedDiophantineTower.lean
#check @CollatzAnalytic.ParameterizedDiophantineTower.HasLogMeasure
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.HasLogMeasure

#check @CollatzAnalytic.ParameterizedDiophantineTower.pade_kappa14_hasLogMeasure
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.pade_kappa14_hasLogMeasure

#check @CollatzAnalytic.ParameterizedDiophantineTower.gen_log_measure_cycle_min_poly_bound
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.gen_log_measure_cycle_min_poly_bound

#check @CollatzAnalytic.ParameterizedDiophantineTower.mechList_gen_suffixBounded
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.mechList_gen_suffixBounded

#check @CollatzAnalytic.ParameterizedDiophantineTower.gen_measure_stern_brocot_tower_no_cycle
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.gen_measure_stern_brocot_tower_no_cycle

#check @CollatzAnalytic.ParameterizedDiophantineTower.c485_c1054_unconditional_pade_no_cycle
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.c485_c1054_unconditional_pade_no_cycle

#check @CollatzAnalytic.ParameterizedDiophantineTower.c485_c1054_kappa2_no_cycle
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.c485_c1054_kappa2_no_cycle

#check @CollatzAnalytic.ParameterizedDiophantineTower.c485_c1054_kappa1_no_cycle
#print axioms CollatzAnalytic.ParameterizedDiophantineTower.c485_c1054_kappa1_no_cycle

-- §6 (`cor:gen-sharpness`) -> CollatzAnalytic/AffineCycleSharpness.lean
#check @CollatzAnalytic.AffineCycleSharpness.three_x_plus_five_synchronous_sharpness
#print axioms CollatzAnalytic.AffineCycleSharpness.three_x_plus_five_synchronous_sharpness

#check @CollatzAnalytic.AffineCycleSharpness.five_x_plus_one_real_cycles
#print axioms CollatzAnalytic.AffineCycleSharpness.five_x_plus_one_real_cycles

#check @CollatzAnalytic.AffineCycleSharpness.three_x_minus_one_spread_two_cycle
#print axioms CollatzAnalytic.AffineCycleSharpness.three_x_minus_one_spread_two_cycle

-- §3 (`thm:kary-sync`, `cor:high-entropy`) -> CollatzAnalytic/MultiBlockSynchronousClosure.lean
#check @CollatzAnalytic.MultiBlockSynchronousClosure.kBlocksWord
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.kBlocksWord

#check @CollatzAnalytic.MultiBlockSynchronousClosure.weightedSelPoly
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.weightedSelPoly

#check @CollatzAnalytic.MultiBlockSynchronousClosure.shortcutWordDrift_kBlocksWord_eq
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.shortcutWordDrift_kBlocksWord_eq

#check @CollatzAnalytic.MultiBlockSynchronousClosure.weightedSelPoly_shift_identity
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.weightedSelPoly_shift_identity

#check @CollatzAnalytic.MultiBlockSynchronousClosure.multi_block_synchronous_nonconst_no_integer_cycle
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.multi_block_synchronous_nonconst_no_integer_cycle

#check @CollatzAnalytic.MultiBlockSynchronousClosure.multi_block_synchronous_all_selectors_no_integer_cycle
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.multi_block_synchronous_all_selectors_no_integer_cycle

#check @CollatzAnalytic.MultiBlockSynchronousClosure.ternary_five_three_subshift_no_integer_cycle
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.ternary_five_three_subshift_no_integer_cycle

#check @CollatzAnalytic.MultiBlockSynchronousClosure.high_entropy_seven_four_subshift_no_integer_cycle
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.high_entropy_seven_four_subshift_no_integer_cycle

-- §6 (`thm:balanced-2b-class`, `cor:non-mersenne-balanced`) -> CollatzAnalytic/AffineCycleSharpness.lean
#check @CollatzAnalytic.AffineCycleSharpness.balanced_two_b_drift_coprime
#print axioms CollatzAnalytic.AffineCycleSharpness.balanced_two_b_drift_coprime

#check @CollatzAnalytic.AffineCycleSharpness.two_pow_sub_odd_pow_eq_one_iff
#print axioms CollatzAnalytic.AffineCycleSharpness.two_pow_sub_odd_pow_eq_one_iff

#check @CollatzAnalytic.AffineCycleSharpness.balanced_two_b_cycle_classification
#print axioms CollatzAnalytic.AffineCycleSharpness.balanced_two_b_cycle_classification

#check @CollatzAnalytic.AffineCycleSharpness.no_balanced_cycle_of_non_mersenne_odd
#print axioms CollatzAnalytic.AffineCycleSharpness.no_balanced_cycle_of_non_mersenne_odd

-- §6 (`thm:gen-2b-swap-sync`) -> CollatzAnalytic/MultiBlockSynchronousClosure.lean
#check @CollatzAnalytic.MultiBlockSynchronousClosure.gen_two_b_adjacent_swap_synchronous_nonconst_no_cycle
#print axioms CollatzAnalytic.MultiBlockSynchronousClosure.gen_two_b_adjacent_swap_synchronous_nonconst_no_cycle

-- §4 (`subsec:subshift-free`, `thm:subshift-free-vise`) -> CollatzAnalytic/SubshiftFreeSubwordVise.lean
#check @CollatzAnalytic.SubshiftFreeSubwordVise.local_block_lagarias_shift_eq
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.local_block_lagarias_shift_eq

#check @CollatzAnalytic.SubshiftFreeSubwordVise.local_block_lagarias_div_three
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.local_block_lagarias_div_three

#check @CollatzAnalytic.SubshiftFreeSubwordVise.local_block_lagarias_div_two_pow
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.local_block_lagarias_div_two_pow

#check @CollatzAnalytic.SubshiftFreeSubwordVise.subshift_free_lower_sternBrocot_junction_floor
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.subshift_free_lower_sternBrocot_junction_floor

#check @CollatzAnalytic.SubshiftFreeSubwordVise.c27_c19_subshift_free_junction_floor
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.c27_c19_subshift_free_junction_floor

#check @CollatzAnalytic.SubshiftFreeSubwordVise.c485_c84_subshift_free_junction_floor
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.c485_c84_subshift_free_junction_floor

#check @CollatzAnalytic.SubshiftFreeSubwordVise.subshift_free_bounded_spread_sternBrocot_no_cycle
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.subshift_free_bounded_spread_sternBrocot_no_cycle

#check @CollatzAnalytic.SubshiftFreeSubwordVise.c485_c1054_subshift_free_spread_four_no_cycle
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.c485_c1054_subshift_free_spread_four_no_cycle

-- §4 (`subsec:subshift-free`, `thm:unrestricted-subword-caps`) -> CollatzAnalytic/SubshiftFreeSubwordVise.lean
#check @CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_cycle_state_bound
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_cycle_state_bound

#check @CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_cycle_zero_run_cap
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_cycle_zero_run_cap

#check @CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_supercritical_stammerDet_natAbs_lt
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_supercritical_stammerDet_natAbs_lt

#check @CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_supercritical_stammer_no_cycle
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_supercritical_stammer_no_cycle

#check @CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_subcritical_stammer_no_cycle
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.unrestricted_subcritical_stammer_no_cycle

#check @CollatzAnalytic.SubshiftFreeSubwordVise.subshift_free_vise_nonvacuity_witnesses
#print axioms CollatzAnalytic.SubshiftFreeSubwordVise.subshift_free_vise_nonvacuity_witnesses
