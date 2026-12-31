/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.P5TwinReachabilityAndHalvingOrbitCore

/-!
# End-to-End Lean 4 Kernel Verification (`KernelVerification.Part6`)

Standalone Mathlib-only continuation of `KernelVerification.Part5` (opened after `Part5.lean`
reached `798` lines), auditing:
- `#754` (`P5TwinFullUnitReachabilityBase`, `P5TwinHalvingOrbitNonShieldingBase`,
  `P5TwinFeketeBinaryAndHolderEscapeBase`, `P5TwinReachabilityAndHalvingOrbitCore`).

Attribution: explicitly credits `rStation collatz_489` and `collatz_491` by `cassian_mahler`
for the prose `5x + 1` Kontorovich-Lagarias lower exponent `>= s_*(5)`.
Closure posture: `collatz_conjecture_closed = false`, `wall3_q1_closed_ours = false`.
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

/- APAF Bioinformatics | Part6.lean | Approved | 2026-12-31 -/
