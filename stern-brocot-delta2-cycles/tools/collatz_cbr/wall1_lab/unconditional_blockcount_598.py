"""Overnight W08 analyser and `#622` modular Lean 4 promotion blueprint builder.

Composes `unconditional_blockcount_598_ops.py` behind `BaseRoundTriageAnalyzer` to verify
the unconditional `0`-axiom block-count subclass upgrade of `#598`/`#599`/`#606`/`#607`/`#611`,
removing `SchlickeweiSAdicSubspaceProp` on bounded `R(w) <= K`, `R(w) <= c_0 log L / (log log L)^2`,
and `R(w) <= c log L` (`c < 2 / log gammaBi = 4.342532488763`) inside the Wu record floor.
Strictly AST zero-loop, Python 3.9.6-safe.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Tuple

from .round_triage_common import BaseRoundTriageAnalyzer
from .unconditional_blockcount_598_ops import (
    audit_exact_ballot_tree_min_alt_runs,
    compute_explicit_elimination_thresholds,
    derive_sympy_bidirectional_contraction,
    extract_orbit_run_pairs_and_audit,
    verify_three_adic_lte_even,
)


@dataclass(frozen=True)
class UnconditionalBlockCount598Config:
    """Immutable configuration for Overnight W08 unconditional block-count `#598` upgrade."""

    max_l_tree: int = 16
    max_r_lte: int = 500
    tree_horizons: Tuple[int, ...] = (6, 8, 10, 12, 14, 16)


def build_lean622_promotion_spec(metrics: Dict[str, object]) -> Dict[str, object]:
    """Emit modular `< 600`-line Lean 4 blueprint for Side-A milestone `#622`."""
    sym = metrics.get("sympy_contraction", {})
    two_over = sym.get("two_over_log_gamma_bi") if isinstance(sym, dict) else None
    ss = sym.get("side_b_steady_state_adversary", {}) if isinstance(sym, dict) else {}
    return {
        "milestone": "#622",
        "kind": "Side A unconditional 0-axiom block-count subclass upgrade of #598/#599 (non-closure)",
        "principal_declaration": (
            "CollatzAnalytic.UnconditionalBlockCountWuFloorCore."
            "unconditional_blockcount_wu_floor_and_sublog_598_upgrade_core"
        ),
        "extends_milestones": [
            "#596 (wu_horizon_aperiodic_strict_ballot_collatz_reduction)",
            "#598 (SubspaceNonDegeneracyAndSuperlogZeroRunCore)",
            "#599 (IterShortcutRunPairExtractionBase, schlickewei_wu_horizon_superlog_zero_runs)",
            "#606 (unconditional_bugeaud_laurent_two_adic_ratio_bound, epsRunBL = 1.5e-9)",
            "#607 (unconditional_bugeaud_laurent_three_adic_ratio_bound, C_BL3 = 345600)",
            "#611 (UnconditionalBiDirBugeaudLaurentRunPairBase Theorem 3A)",
        ],
        "removes_axiom_on_subclass": "SchlickeweiSAdicSubspaceProp (for R(w) <= c * log L, c < 2 / log gammaBi)",
        "collatz_conjecture_closed": False,
        "two_over_log_gamma_bi": two_over,
        "side_b_gamma_steady": ss.get("gamma_steady") if isinstance(ss, dict) else None,
        "modules": [
            {
                "file": "stern-brocot-delta2-cycles/lean4/CollatzAnalytic/ThreeAdicLteAndAllRBackwardCapBase.lean",
                "target_lines": 380,
                "imports": [
                    "Mathlib.Tactic",
                    "CollatzAnalytic.BugeaudLaurentThreeAdicRatioBase",
                ],
                "contents": [
                    "three_adic_lte_two_pow_sub_one_even (v_3(2^r - 1) = 1 + v_3(r) for even r >= 2)",
                    "run_pair_all_r_backward_three_adic_cap (forall r >= 1, odd and even, u_0 <= H_3 + C_BL3 * H_3 * (log max((r_0 + u_1)/H_3, 4))^2)",
                    "foil3_c9_breaks_three_adic_lte_witness (concrete witness on 3x + 9@9*703)",
                ],
            },
            {
                "file": "stern-brocot-delta2-cycles/lean4/CollatzAnalytic/BidirectionalTwoLogAltitudeContractionBase.lean",
                "target_lines": 480,
                "imports": [
                    "Mathlib.Tactic",
                    "CollatzAnalytic.BugeaudLaurentTwoAdicRatioBase",
                    "CollatzAnalytic.UnconditionalSubLog23RunPairAltitudeBase",
                    "CollatzAnalytic.ThreeAdicLteAndAllRBackwardCapBase",
                ],
                "contents": [
                    "etaFwdBi := 1 / 100000000, etaBwdBi := 1 / 160000000, epsRunBi := 14 / 1000000000, gammaBi := sqrt(alpha^2 - epsRunBi)",
                    "gammaBi_lt_gammaBL_lt_log2_3 (9.3333x larger saving than #606)",
                    "unconditional_bidir_two_step_altitude_contraction (4-case proof: Case 1 <= 5/4, Case 2 <= 9/10, Case 3a/3b >= 14e-9, add const <= 6)",
                    "unconditional_bidir_run_pair_chain_bounds (A_{2m} <= gammaBi^{2m} (A_0 + 12) and S_{2m} <= 12 * gammaBi^{2m} (A_0 + 12))",
                    "side_b_pairwise_two_log_steady_state_adversary_floor (exists eta > 0, gamma_steady > 1)",
                ],
            },
            {
                "file": "stern-brocot-delta2-cycles/lean4/CollatzAnalytic/UnconditionalBlockCountWuFloorCore.lean",
                "target_lines": 540,
                "imports": [
                    "Mathlib.Tactic",
                    "CollatzAnalytic.IterShortcutRunPairExtractionBase",
                    "CollatzAnalytic.AperiodicReductionAndArbitraryKTelescopingCore",
                    "CollatzAnalytic.BidirectionalTwoLogAltitudeContractionBase",
                ],
                "contents": [
                    "altRunCount (L : Nat) (w : Nat -> Bool) : Nat",
                    "run_pair_count_sandwich_altRunCount (2k <= R(w) <= 2k + 2 on actual iterShortcut orbits)",
                    "unconditional_wu_floor_alt_run_lower_bound (0 axioms, removes Schlickewei AND #599 lower annulus)",
                    "unconditional_bounded_alt_run_elimination_explicit_L0 (R(w) <= K, explicit L_0(K))",
                    "unconditional_sublog_alt_run_elimination_c0 (R(w) <= c_0 * log L / (log log L)^2)",
                    "unconditional_log_alt_run_elimination_below_2_over_log_gammaBi",
                    "unconditional_blockcount_wu_floor_and_sublog_598_upgrade_core (#622 bundle + collatz_conjecture_closed = false)",
                ],
            },
            {
                "file": "stern-brocot-delta2-cycles/lean4/KernelVerification/Part4.lean",
                "target_lines": 35,
                "contents": [
                    "Kernel axiom audit line for #622 (zero sorryAx, zero Lean.ofReduceBool)",
                ],
            },
        ],
    }


class UnconditionalBlockCount598Analyzer(BaseRoundTriageAnalyzer):
    """Overnight W08 analyser for unconditional `0`-axiom block-count `#598` upgrade."""

    @property
    def domain_name(self) -> str:
        return "unconditional_blockcount_598"

    def default_verdict(self) -> str:
        return "SIDE_A_UNCONDITIONAL_BLOCKCOUNT_598_READY_NON_CLOSURE"

    def _default_config(self) -> UnconditionalBlockCount598Config:
        return UnconditionalBlockCount598Config()

    def _run_engine(self, config: object) -> Dict[str, object]:
        cfg = config if isinstance(config, UnconditionalBlockCount598Config) else self._default_config()
        lte = verify_three_adic_lte_even(cfg.max_r_lte)
        sym = derive_sympy_bidirectional_contraction()
        thr = compute_explicit_elimination_thresholds()
        orb = extract_orbit_run_pairs_and_audit()
        h_filt = tuple(filter(lambda h: h <= cfg.max_l_tree, cfg.tree_horizons))
        eff_h = h_filt if h_filt else (cfg.max_l_tree,)
        tree = audit_exact_ballot_tree_min_alt_runs(eff_h)
        exact_viols = (
            int(lte["lte_viols"])
            + int(sym["exact_rat_viols"])
            + int(thr["threshold_viols"])
            + int(orb["sandwich_viols"])
            + int(orb["lte_viols_pos1"])
        )
        sympy_viols = int(sym["sympy_viols"])
        core: Dict[str, object] = {
            "verdict": self.default_verdict(),
            "exact_viols": exact_viols,
            "sympy_viols": sympy_viols,
            "lte_viols": int(lte["lte_viols"]),
            "sandwich_viols": int(orb["sandwich_viols"]),
            "collatz_conjecture_closed": False,
            "three_adic_lte_even": lte,
            "sympy_contraction": sym,
            "elimination_thresholds": thr,
            "orbit_run_pair_audit": orb,
            "ballot_tree_min_alt_runs": tree,
        }
        core["lean622_promotion_spec"] = build_lean622_promotion_spec(core)
        return core


__all__ = [
    "UnconditionalBlockCount598Analyzer",
    "UnconditionalBlockCount598Config",
    "build_lean622_promotion_spec",
]

# APAF Bioinformatics | unconditional_blockcount_598.py | Approved | 2026-12-23
