/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.UnconditionalSupercriticalOrbitPromotionCore

/-!
# Campaign 84 Facade: Unconditional Tier 3C Stage 1 & Supercritical Orbit Promotion (`#537`–`#538`)

Re-exports Track 84A (`UnconditionalSupercriticalOrbitPromotionCore`):
1. `ExactErgodicQuasiPolylogShellDecay` and `ergodicShellDensity`: clean-room counterpart of the
   `0`-premise theorem `PostTaoBridge.ExactErgodicStoppingTimeLaw.unconditional_collatz_exact_ergodic_stopping_upper_bound`.
2. `exact_ergodic_shell_decay_implies_syracuse_harmonic_convergence`: unconditional harmonic
   convergence `∑_{t=0}^∞ 1 / u(t) < ∞` and `∑_{t=0}^∞ (log u(t))^p / u(t) < ∞`.
3. `#537` (`unconditional_supercritical_tier3c_promotion_suite`): unconditionally discharges the
   `∑ 1 / u(t) ≤ C` premise across Campaigns 61–70 (`#440`, `#447`, `#452`, `#453`, `#458`,
   `#464`, `#491`).
4. `#538` (`frontier_cycle_superpoly_shell_forced_into_ergodic_exceptional_set`): every nontrivial
   cycle iterate in a dyadic shell `[2^K, 2^(K+1))` (`K ≥ 4`) with `M(K) < W.x_min` lies in
   the ergodic exceptional set `E_ε`.
-/

namespace CollatzAnalytic.Campaign84UnconditionalTier3CStage1AndSupercriticalPromotion

export CollatzAnalytic.UnconditionalSupercriticalOrbitPromotionCore
  (ergodicShellDensity
   ExactErgodicQuasiPolylogShellDecay
   exact_ergodic_shell_decay_implies_syracuse_harmonic_convergence
   unconditional_supercritical_tier3c_promotion_suite
   frontier_cycle_superpoly_shell_forced_into_ergodic_exceptional_set)

end CollatzAnalytic.Campaign84UnconditionalTier3CStage1AndSupercriticalPromotion

-- APAF Bioinformatics | Campaign84UnconditionalTier3CStage1AndSupercriticalPromotion.lean | Approved | 2026-12-17
