/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Tactic
import CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
import CollatzAnalytic.UniversalSiblingTripleModThreePowZeroSumCore
import CollatzAnalytic.AdaptiveModThreePowKirchhoffTaoCascadeCore

/-!
# Campaign 57 Synthesis Facade: Universal `mod 3^k` Martingale Tower, Sibling-Ray Renormalisation, & Tier 3C Cascade (`#389..#391`)

Clean synthesis facade re-exporting all three principal declarations of Campaign 57:

- `#389`: `mod_three_pow_tower_martingale_resolvent_and_l2_orthogonality`
- `#390`: `universal_syracuse_sibling_triple_mod3pow_zero_sum_and_ray_renormalisation`
- `#391`: `adaptive_mod3pow_tower_kirchhoff_budget_drives_tao_wu_baker_cascade`
-/

namespace CollatzAnalytic.Campaign57Mod3PowMartingaleTowerAndSiblingRenormalisation

export CollatzAnalytic.ModThreePowMartingaleOrthogonalityAndSingularityCore
  (mod_three_pow_tower_martingale_resolvent_and_l2_orthogonality)

export CollatzAnalytic.UniversalSiblingTripleModThreePowZeroSumCore
  (universal_syracuse_sibling_triple_mod3pow_zero_sum_and_ray_renormalisation)

export CollatzAnalytic.AdaptiveModThreePowKirchhoffTaoCascadeCore
  (adaptive_mod3pow_tower_kirchhoff_budget_drives_tao_wu_baker_cascade)

end CollatzAnalytic.Campaign57Mod3PowMartingaleTowerAndSiblingRenormalisation

-- APAF Bioinformatics | Campaign57Mod3PowMartingaleTowerAndSiblingRenormalisation.lean | Approved | 2026-12-15
