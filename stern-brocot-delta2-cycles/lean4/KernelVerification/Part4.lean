/-
Copyright (c) 2026 Ignatius Pang.
SPDX-License-Identifier: Apache-2.0
-/
import CollatzAnalytic.SharpK00PhaseTransitionCore
import CollatzAnalytic.Sharp2DK00K000PhaseTransitionCore
import CollatzAnalytic.UnconditionalBlockCountWuFloorCore
import CollatzAnalytic.KirchhoffOperatorNilpotencyCore
import CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore
import CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore
import CollatzAnalytic.TruncatedSubshiftKirchhoffCore
import CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffCore
import CollatzAnalytic.GeneralPrimeKakutaniCornerCore

/-!
# End-to-End Lean 4 Kernel Verification (`KernelVerification.Part4`)

Continuation of `KernelVerification.Part3` explicitly resolving, type-checking, and printing the
kernel axiom footprint of declarations `620` (`SharpK00PhaseTransitionCore`, exact closed-form
two-sided `k_00` phase transition at `ρ* ≈ 0.0956425305`), `621`
(`Sharp2DK00K000PhaseTransitionCore`, exact 2D `(k_00, k_000)` phase-transition frontier), `622`
(`UnconditionalBlockCountWuFloorCore`, unconditional `0`-axiom block-count subclass upgrade of
`#598`), `623` (`KirchhoffOperatorNilpotencyCore`, universal `r`-step rank-`1` nilpotency,
odd-`c` conjugacy, and `#389` `towerEigVec` bridge for `K_r^{(c)}`), `624`
(`ParametricKirchhoffPhaseTransitionCore`, all-`s` parametric `3`-adic Kirchhoff operator
`K_r^{(c)}(s)`, odd-`c` `#421` `L^p`/Orlicz transfer, and sharp Kakutani threshold
`s_sing = log_2(3/2)`), `625` (`GeneralPrimeKirchhoffOperatorCore`, universal all-odd-prime
`p ≥ 3` Kirchhoff operator `K_{p, r}^{(c)}(s)`, positivity vs. dead-coset dichotomy, and
critical-slope dichotomy `p = 3` vs. `∀ p ≥ 5`), and `626` (`TruncatedSubshiftKirchhoffCore`,
truncated `0^A`-free subshift Kirchhoff operator `K_r^{(c, A)}(s)`, universal `r`-step rank-`1`
nilpotency, dominance by `#624`, and sharp W1-B subshift volume-obstruction dichotomy `A ≤ 3` vs.
`A ≥ 4` with `3 / 5 < s_*(4) < 2 / 3` and `s_*(A) → 1`), and `627`
(`GeneralPrimeTruncatedSubshiftKirchhoffCore`, universal all-odd-prime `p ≥ 3` truncated
`0^A`-free Kirchhoff operator `K_{p, r}^{(c, A)}(s)`, exact `ord_p(2)` double dead-coset and
divisibility fidelity dichotomies, and prime-subshift critical-exponent dichotomy `A ≤ p` vs.
`A ≥ p + 1` with `s_*(3, A) → 1`, `s_*(p, A) ↑ s_*(p) < 1` for `∀ p ≥ 5`, and
`1 / 4 < s_*(5, 6) < 1 / 3`), and `628`
(`GeneralPrimeKakutaniCornerCore`, universal all-odd-prime `p ≥ 3`, all-`A ≥ 1`, all-`r ≥ 1`,
all-`s > 0`, all-`p ∤ c` Kakutani corner-factor dichotomy `A ≤ p` vs. `A ≥ p + 1` and
moment-phase identity `Φ_{p, A}(s, q) = λ_p^{(A)}(s q) / λ_p^{(A)}(s)^q`).
-/

-- Sharp Two-Sided k_00 Phase Transition (#620)
#check @CollatzAnalytic.SharpK00PhaseTransitionCore.sharp_k00_phase_transition_subcritical_and_converse
#print axioms CollatzAnalytic.SharpK00PhaseTransitionCore.sharp_k00_phase_transition_subcritical_and_converse

-- Sharp 2D (k_00, k_000) Phase-Transition Frontier (#621)
#check @CollatzAnalytic.Sharp2DK00K000PhaseTransitionCore.sharp_2d_k00_k000_phase_transition_subcritical_and_converse
#print axioms CollatzAnalytic.Sharp2DK00K000PhaseTransitionCore.sharp_2d_k00_k000_phase_transition_subcritical_and_converse

-- Unconditional 0-Axiom Block-Count Subclass Upgrade of #598 (#622)
#check @CollatzAnalytic.UnconditionalBlockCountWuFloorCore.unconditional_blockcount_wu_floor_and_sublog_598_upgrade_core
#print axioms CollatzAnalytic.UnconditionalBlockCountWuFloorCore.unconditional_blockcount_wu_floor_and_sublog_598_upgrade_core

-- Universal r-Step Rank-1 Nilpotency, Odd-c Conjugacy, & #389 Bridge (#623)
#check @CollatzAnalytic.KirchhoffOperatorNilpotencyCore.kirchhoff_operator_universal_nilpotency_conjugacy_and_tower_bridge_core
#print axioms CollatzAnalytic.KirchhoffOperatorNilpotencyCore.kirchhoff_operator_universal_nilpotency_conjugacy_and_tower_bridge_core

-- All-s Parametric 3-Adic Kirchhoff Operator, Odd-c #421 Transfer, & Kakutani Threshold (#624)
#check @CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore.parametric_kirchhoff_nilpotency_lp_odd_c_transfer_and_kakutani_threshold_core
#print axioms CollatzAnalytic.ParametricKirchhoffPhaseTransitionCore.parametric_kirchhoff_nilpotency_lp_odd_c_transfer_and_kakutani_threshold_core

-- Universal All-Odd-Prime Kirchhoff Operator, Dead Cosets, & Slope Dichotomy (#625)
#check @CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore.general_prime_kirchhoff_universal_nilpotency_dead_cosets_and_slope_dichotomy_core
#print axioms CollatzAnalytic.GeneralPrimeKirchhoffOperatorCore.general_prime_kirchhoff_universal_nilpotency_dead_cosets_and_slope_dichotomy_core

-- Truncated 0^A-Free Subshift Kirchhoff Operator & Volume-Obstruction Dichotomy (#626)
#check @CollatzAnalytic.TruncatedSubshiftKirchhoffCore.truncated_subshift_kirchhoff_nilpotency_and_volume_obstruction_core
#print axioms CollatzAnalytic.TruncatedSubshiftKirchhoffCore.truncated_subshift_kirchhoff_nilpotency_and_volume_obstruction_core

-- General-Prime Truncated 0^A-Free Subshift Kirchhoff Operator & Dichotomy (#627)
#check @CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffCore.general_prime_truncated_subshift_kirchhoff_nilpotency_dead_cosets_and_dichotomy_core
#print axioms CollatzAnalytic.GeneralPrimeTruncatedSubshiftKirchhoffCore.general_prime_truncated_subshift_kirchhoff_nilpotency_dead_cosets_and_dichotomy_core

-- General-Prime Kakutani Corner-Factor Dichotomy & Moment-Phase Theorem (#628)
#check @CollatzAnalytic.GeneralPrimeKakutaniCornerCore.general_prime_kakutani_corner_dichotomy_and_moment_phase_core
#print axioms CollatzAnalytic.GeneralPrimeKakutaniCornerCore.general_prime_kakutani_corner_dichotomy_and_moment_phase_core

/- APAF Bioinformatics | Part4.lean | Approved | 2026-12-24 -/
