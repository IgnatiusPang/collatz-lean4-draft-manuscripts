/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore
import CollatzAnalytic.MartingaleDifferenceTraceAndStarvationEscapeCore
import CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore
import CollatzAnalytic.TauberianWinWinCollapseAndJointSideBranchCore
import CollatzAnalytic.HighCarryPointConvolutionParsevalAndF3SeparationCore
import CollatzAnalytic.EffectiveABCCompositeParsevalAndTier3ASynthesisCore

/-!
# Campaign 59 Synthesis Facade: Subcritical `$L^{3/2}$` Doob Log-Shave, Tauberian Collapse, & High-Carry Parseval Pinch (`#421..#426`)

Clean synthesis facade re-exporting all six principal declarations of Campaign 59:

- `#421`: `tower_syracIterDist_exact_equivalence_and_unconditional_lp_orlicz_bounds`
- `#422`: `martingale_difference_homogeneous_resolvent_and_starvation_well_escape`
- `#423`: `unconditional_doob_l32_maximal_eliminates_log_x_in_tree_win_win`
- `#424`: `tauberian_win_win_collapse_and_joint_sidebranch_tao_obstruction`
- `#425`: `high_carry_point_convolution_parseval_pinch_and_subhalf_minimax_flip`
- `#426`: `effective_abc_and_high_carry_parseval_close_elevated_band_cycles`
-/

namespace CollatzAnalytic.Campaign59SubcriticalLpLogShaveAndHighCarryParseval

export CollatzAnalytic.TowerSyracIterDistEquivalenceAndLpMomentCore
  (tower_syracIterDist_exact_equivalence_and_unconditional_lp_orlicz_bounds
    towerEigVec_eq_seven_mul_three_pow_syracIterDist
    unconditional_towerEigVec_lp_uniform_bound
    unconditional_towerEigVec_l2_poly_bound
    unconditional_towerEigVec_orlicz_llogl_uniform_bound)

export CollatzAnalytic.MartingaleDifferenceTraceAndStarvationEscapeCore
  (martingale_difference_homogeneous_resolvent_and_starvation_well_escape
    towerMartDiff
    towerMartDiff_doubling_eq
    de0140_starvation_well_and_variance_certificates
    thirteen_w_sub_one_starvation_well_escape
    PointwiseSeedCesaroTowerFloor
    linear_variance_and_floor_implies_pointwise_cesaro)

export CollatzAnalytic.DoobSubcriticalLpMaximalAndLogFreeTreeDensityCore
  (unconditional_doob_l32_maximal_eliminates_log_x_in_tree_win_win
    holder_three_halves_finset
    tower_doob_l32_maximal_inequality
    unconditional_towerMaxEnv_l32_uniform_bound
    optStopTerm2_doob_l32_log_free_bound
    unconditional_doob_l32_log_free_empirical_win_win)

export CollatzAnalytic.TauberianWinWinCollapseAndJointSideBranchCore
  (tauberian_win_win_collapse_and_joint_sidebranch_tao_obstruction
    pointwise_cesaro_floor_forces_undivided_log_density
    joint_roots_wt_cancelled_optStopTerm2_bound
    UniformPostRecordCesaroTowerFloor
    JointPostRecordVanishingNatDensity
    unconditional_tao_remark116_kills_above_floor_joint_oddAllSet
    uniform_floor_and_vanishing_density_imply_trap_free_cesaro)

export CollatzAnalytic.HighCarryPointConvolutionParsevalAndF3SeparationCore
  (high_carry_point_convolution_parseval_pinch_and_subhalf_minimax_flip
    elevated_band_high_word_point_convolution
    zmod_point_convolution_fourier_eq
    zmod_point_convolution_parseval_pinch
    finset_zmod_point_convolution_parseval_pinch
    subhalf_minimax_exponent_flip
    HighCarryQuasiUniformL2Hypothesis
    high_carry_quasi_uniform_implies_two_block_pinch)

export CollatzAnalytic.EffectiveABCCompositeParsevalAndTier3ASynthesisCore
  (effective_abc_and_high_carry_parseval_close_elevated_band_cycles
    effective_abc_composite_radical_pow_two_lower_bound
    composite_parseval_twoblock_margin_certificates)

end CollatzAnalytic.Campaign59SubcriticalLpLogShaveAndHighCarryParseval

-- APAF Bioinformatics | Campaign59SubcriticalLpLogShaveAndHighCarryParseval.lean | Approved | 2026-12-15
