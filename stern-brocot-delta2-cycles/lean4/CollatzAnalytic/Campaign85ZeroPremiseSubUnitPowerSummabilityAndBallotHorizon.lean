/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.ZeroPremiseSubUnitOrbitSummabilityAndBallotHorizonCore

/-!
# Campaign 85 Facade: Zero-Premise Sub-Unit Power Summability & Linear Ballot-Cone Horizon (`#539`–`#540`)

Re-exports the zero-premise Track 85A declarations eliminating `ExactErgodicQuasiPolylogShellDecay`:
1. **`#539` (`zero_premise_sub_unit_orbit_power_summability_and_supercritical_tier3c_suite`):**
   Uniform `σ`-summability `∑ 1 / u(t)^σ ≤ C_σ < ∞` for all `σ > binaryEntropy (log 2 / log 3)`
   (`binaryEntropy (log 2 / log 3) < 19 / 20`, separating `3x + 1` from `5x + 1`),
   `(log u(t))^p / u(t)` summability, and full zero-premise promotion of Campaigns 61–70.
2. **`#540` (`unconditional_divergent_suffix_min_power_tail_ballot_horizon_and_seam2a_sub_power_discharge`):**
   Power-law suffix-min tail `o(u(N)^(-(1 - σ)))`, linear ballot-cone horizon
   `2 ^ ΔS_K(N) < 3 ^ K`, and unconditional `FrontierCycleWitness` / `Seam2A` `S^(20/19)` floor.
-/

namespace CollatzAnalytic.Campaign85ZeroPremiseSubUnitPowerSummabilityAndBallotHorizon

export CollatzAnalytic.ZeroPremiseSubUnitOrbitEntropyBootstrapBase
  (iterShortcut_two_pow_mul_le binaryEntropy bool_words_high_ones_card_le
   binaryEntropy_log3_two_lt_nineteen_twentieths forward_invariant_inj_prefix_card_bound)

export CollatzAnalytic.ZeroPremiseSubUnitOrbitSummabilityAndBallotHorizonCore
  (forward_invariant_inj_finset_rpow_sum_le forward_invariant_inj_rpow_summable
   nonperiodic_shortcut_orbit_rpow_summable nonperiodic_syracuse_orbit_rpow_summable
   zero_premise_sub_unit_orbit_power_summability_and_supercritical_tier3c_suite
   unconditional_divergent_suffix_min_power_tail_and_linear_ballot_horizon
   frontier_cycle_uniform_rpow_sum_and_seam2a_sub_power_discharge
   unconditional_divergent_suffix_min_power_tail_ballot_horizon_and_seam2a_sub_power_discharge)

end CollatzAnalytic.Campaign85ZeroPremiseSubUnitPowerSummabilityAndBallotHorizon

-- APAF Bioinformatics | Campaign85ZeroPremiseSubUnitPowerSummabilityAndBallotHorizon.lean | Approved | 2026-12-17
