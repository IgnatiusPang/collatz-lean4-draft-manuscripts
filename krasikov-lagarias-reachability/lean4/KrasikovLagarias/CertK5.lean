/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import KrasikovLagarias.MellinDualLPTheorem

namespace KrasikovLagarias.CertK5

open KrasikovLagarias.ExactTreeIdentities
open KrasikovLagarias.MellinDualLPTheorem

private def lamTreeK5 : BitTrie ℕ :=
  (.node (.node (.node (.node (.node (.node (.leaf 10308) (.leaf 6205)) (.node (.node (.leaf 3731) (.leaf 18209)) .empty)) (.node (.node (.leaf 10582) (.leaf 10968)) (.leaf 17591))) (.node (.node (.node (.node (.leaf 6370) (.leaf 4434)) .empty) (.node (.leaf 20972) (.leaf 2529))) (.node (.node (.leaf 15289) (.leaf 18810)) (.leaf 10595)))) (.node (.node (.node (.node (.leaf 13834) (.leaf 2663)) (.leaf 4510)) (.node (.node (.node (.leaf 12634) (.leaf 17643)) .empty) (.node (.leaf 23568) (.leaf 4796)))) (.node (.node (.node (.leaf 3847) (.leaf 12452)) (.leaf 11331)) (.node (.node (.leaf 6378) (.leaf 7002)) (.leaf 9130))))) (.node (.node (.node (.node (.node (.node (.leaf 8330) (.leaf 10914)) .empty) (.node (.leaf 16268) (.leaf 9798))) (.node (.node (.leaf 6570) (.leaf 5012)) (.leaf 2709))) (.node (.node (.node (.leaf 7607) (.leaf 10627)) (.leaf 12341)) (.node (.node (.node (.leaf 14199) (.leaf 3951)) .empty) (.node (.leaf 12242) (.leaf 3012))))) (.node (.node (.node (.node (.leaf 7430) (.leaf 7972)) (.leaf 7497)) (.node (.node (.leaf 11631) (.leaf 4576)) (.leaf 6397))) (.node (.node (.node (.node (.leaf 3835) (.leaf 25376)) .empty) (.node (.leaf 4212) (.leaf 7371))) (.node (.node (.leaf 2372) (.leaf 17114)) (.leaf 5495))))))

private def muTreeK5 : BitTrie ℕ :=
  (.node (.node (.node (.node (.node (.node .empty (.node (.node .empty (.leaf 326)) .empty)) (.node (.node .empty (.node .empty (.leaf 824))) (.node (.leaf 134) .empty))) (.node (.node .empty (.node .empty (.node (.leaf 497) (.leaf 582)))) (.node (.node .empty (.leaf 81)) (.node (.node .empty (.leaf 1261)) .empty)))) (.node (.node (.node .empty (.node (.leaf 4241) .empty)) (.node .empty (.node (.leaf 300) .empty))) (.node (.node .empty (.node .empty (.leaf 7949))) (.node (.node .empty (.node .empty (.leaf 875))) (.node (.leaf 3236) .empty))))) (.node (.node (.node (.node (.node (.node .empty (.leaf 582)) .empty) .empty) (.node (.node .empty (.leaf 2557)) (.node .empty (.leaf 7713)))) (.node (.node (.node .empty (.node .empty (.leaf 7263))) .empty) (.node (.node (.node .empty (.leaf 897)) (.leaf 369)) .empty))) (.node (.node (.node (.node (.leaf 1633) .empty) (.node (.node .empty (.leaf 156)) .empty)) (.node .empty (.node (.leaf 3180) (.leaf 4792)))) (.node (.node (.node (.node .empty (.leaf 930)) (.leaf 7142)) (.node .empty (.node .empty (.leaf 91)))) (.node (.node .empty (.leaf 1951)) .empty))))) (.node (.node (.node (.node (.node (.node .empty (.node (.leaf 1487) (.leaf 1323))) (.node (.leaf 12047) .empty)) (.node (.node (.node (.leaf 965) .empty) .empty) (.node .empty (.node .empty (.leaf 34))))) (.node (.node .empty (.node (.node (.leaf 1542) .empty) (.leaf 150))) (.node (.node .empty (.node (.leaf 258) .empty)) (.node .empty (.leaf 4650))))) (.node (.node (.node (.node .empty (.leaf 1451)) (.node .empty (.node .empty (.leaf 939)))) .empty) (.node (.node (.node .empty (.node (.leaf 541) (.leaf 697))) (.node (.leaf 1367) (.leaf 222))) (.node (.node .empty (.leaf 965)) (.node .empty (.leaf 2091)))))) (.node (.node (.node (.node (.node .empty (.leaf 985)) (.node .empty (.leaf 156))) .empty) (.node (.node .empty (.node .empty (.node (.leaf 5820) (.leaf 94)))) (.node (.node (.leaf 2654) (.leaf 1918)) (.node (.node (.leaf 2889) .empty) .empty)))) (.node (.node (.node (.node .empty (.node .empty (.leaf 1600))) (.node (.leaf 1156) (.leaf 4306))) (.node (.node (.node .empty (.leaf 1742)) (.leaf 1558)) .empty)) (.node (.node (.node (.leaf 2194) .empty) (.node (.node .empty (.leaf 3509)) (.leaf 57))) .empty)))))

private theorem cert_k5_ok :
    checkBinPow (lpRowCheck 5 1000000 602903 1344456 30256 lamTreeK5 muTreeK5) 8 0 = true := by
  rfl

/-- **Exact Krasikov–Lagarias Reachability Bound at `k = 5` (`α = 73/100`):**
unconditional lower bound `reachCount X ≥ c · X^(73/100)` verified by pure kernel `rfl`. -/
theorem reachesOne_count_k5_lower_bound :
    ∀ X : ℕ, 1 ≤ X →
      ((1 : ℝ) / ((1000000 : ℝ) * (30256 : ℝ))) * (X : ℝ) ^ ((73 : ℝ) / (100 : ℝ)) ≤
        (reachCount X : ℝ) :=
  krasikov_lagarias_dual_lp_reachability_bound
    5 8 1000000 602903 1344456 30256 73 100 lamTreeK5 muTreeK5
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) cert_k5_ok

end KrasikovLagarias.CertK5
