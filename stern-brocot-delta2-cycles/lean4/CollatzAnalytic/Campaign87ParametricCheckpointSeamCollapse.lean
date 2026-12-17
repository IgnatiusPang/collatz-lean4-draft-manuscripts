/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ParametricCheckpointSeamCollapseCore

/-!
# Campaign 87: Parametric `k`-Checkpoint Seam Collapse (`#543`)

Facade exporting the principal Campaign 87 (`Track 87A`) declarations (`0` `sorryAx`,
`0` `Lean.ofReduceBool`):
1. `checkpointSurvivorSet` & `ParametricHighAltitudeExclusion`
2. `parametricHighAltitudeExclusion_one_iff_seam2B`
3. `frontier_cycle_block_endpoint_slope_lock`
4. `parametric_k_checkpoint_pigeonhole` & `frontier_witness_embeds_into_checkpointSurvivorSet`
5. `sub_half_checkpoint_survivor_bound_caps_period_and_xmin`
6. `parametric_tier3a_two_wall_reduction` (`#543`)
-/

namespace CollatzAnalytic.Campaign87ParametricCheckpointSeamCollapse

export CollatzAnalytic.ParametricCheckpointSeamCollapseCore (
  checkpointSurvivorSet
  ParametricHighAltitudeExclusion
  parametricHighAltitudeExclusion_one_iff_seam2B
  frontier_cycle_block_endpoint_slope_lock
  parametric_k_checkpoint_pigeonhole
  frontier_witness_embeds_into_checkpointSurvivorSet
  sub_half_checkpoint_survivor_bound_caps_period_and_xmin
  parametric_tier3a_two_wall_reduction
)

end CollatzAnalytic.Campaign87ParametricCheckpointSeamCollapse

-- APAF Bioinformatics | Campaign87ParametricCheckpointSeamCollapse.lean | Approved | 2026-12-17
