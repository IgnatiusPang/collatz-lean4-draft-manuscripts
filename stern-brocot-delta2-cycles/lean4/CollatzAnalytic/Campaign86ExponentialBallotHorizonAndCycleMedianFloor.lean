/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ExponentialBallotHorizonAndSuffixRepulsionCore
import CollatzAnalytic.UniversalCycleMedianFloorAndTwoSidedBallotCore

/-!
# Campaign 86: Exponential Ballot-Cone Horizon & Universal Cycle Median Floor (`#541`–`#542`)

Facade exporting both principal Campaign 86 (`Track 86A`) declarations (`0` `sorryAx`,
`0` `Lean.ofReduceBool`):
1. `unconditional_exponential_ballot_horizon_and_suffix_minimum_repulsion` (`#541`)
2. `universal_frontier_cycle_median_floor_and_two_sided_ballot_repulsion` (`#542`)
-/

namespace CollatzAnalytic.Campaign86ExponentialBallotHorizonAndCycleMedianFloor

export CollatzAnalytic.ExponentialBallotHorizonAndSuffixRepulsionCore (
  syrValleyHarmonicTail_sub_le_div_of_suffix_min
  syrDeltaS_ge_steps
  strict_tail_record_deltaS_lt_three_mul
  elementary_full_block_ballot_horizon
  unconditional_wu_exponential_ballot_horizon_and_repulsion
  openai_382_quadratic_root_ballot_horizon_and_repulsion
  unconditional_exponential_ballot_horizon_and_suffix_minimum_repulsion
)

export CollatzAnalytic.UniversalCycleMedianFloorAndTwoSidedBallotCore (
  frontier_cycle_half_elements_super_power_floor
  iterShortcut_three_pow_mul_le_two_pow_mul
  frontier_cycle_backward_ballot_strict
  universal_frontier_cycle_median_floor_and_two_sided_ballot_repulsion
)

end CollatzAnalytic.Campaign86ExponentialBallotHorizonAndCycleMedianFloor

-- APAF Bioinformatics | Campaign86ExponentialBallotHorizonAndCycleMedianFloor.lean | Approved | 2026-12-17
