/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import KrasikovLagarias.MellinDualLPTheorem

namespace KrasikovLagarias.CertK2

open KrasikovLagarias.ExactTreeIdentities
open KrasikovLagarias.MellinDualLPTheorem

private def lamTreeK2 : BitTrie ℕ :=
  (.node (.leaf 2516) (.leaf 1858))

private def muTreeK2 : BitTrie ℕ :=
  (.node (.node (.node (.leaf 1848) (.leaf 1372)) (.leaf 2082)) (.node (.node (.leaf 1546) .empty) .empty))

private theorem cert_k2_ok :
    checkBinPow (lpRowCheck 2 1000000 742261 1190472 4598 lamTreeK2 muTreeK2) 4 0 = true := by
  rfl

/-- **Exact Krasikov–Lagarias Reachability Bound at `k = 2` (`α = 43/100`):**
unconditional lower bound `reachCount X ≥ c · X^(43/100)` verified by pure kernel `rfl`. -/
theorem reachesOne_count_k2_lower_bound :
    ∀ X : ℕ, 1 ≤ X →
      ((1 : ℝ) / ((1000000 : ℝ) * (4598 : ℝ))) * (X : ℝ) ^ ((43 : ℝ) / (100 : ℝ)) ≤
        (reachCount X : ℝ) :=
  krasikov_lagarias_dual_lp_reachability_bound
    2 4 1000000 742261 1190472 4598 43 100 lamTreeK2 muTreeK2
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num) cert_k2_ok

end KrasikovLagarias.CertK2
