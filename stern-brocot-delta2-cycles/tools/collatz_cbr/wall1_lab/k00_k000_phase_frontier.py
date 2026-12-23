"""Overnight W06 analyser and `#621` modular Lean 4 promotion spec builder.

Composes `k00_k000_phase_frontier_ops.py` behind `BaseRoundTriageAnalyzer` to verify the
exact 2D `(k_00, k_000)` phase-transition frontier past `#620` across SymPy, exact DP
(`L <= 120`), and `3x+1`/`3x-1`/`Foil 3` slice and Fourier covariance audits.
Strictly AST zero-loop, Python 3.9.6-safe.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Tuple

from .k00_k000_phase_frontier_ops import (
    audit_foil_slices_and_fourier,
    compute_corner_thresholds,
    derive_sympy_2d_phase_frontier,
    dp_0000free_ballot_sweep,
    dp_000free_ballot_sweep,
    dp_2d_past_620_wedge_sweep,
    verify_vandermonde_and_bruteforce,
)
from .round_triage_common import BaseRoundTriageAnalyzer


@dataclass(frozen=True)
class K00K000PhaseFrontierConfig:
    """Immutable configuration for Overnight W06 2D `(k_00, k_000)` phase-boundary audit."""

    max_l: int = 120
    fourier_max_l: int = 14
    rho2_past620: float = 0.110
    bf_horizons: Tuple[int, ...] = (6, 8, 10, 12)


def build_lean621_promotion_spec(metrics: Dict[str, object]) -> Dict[str, object]:
    """Emit modular `< 700`-line Lean 4 promotion blueprint for Side-A milestone `#621`."""
    corners = metrics.get("corners", {})
    return {
        "milestone": "#621",
        "kind": "Side A unconditional 0-axiom subshift phase transition (non-closure)",
        "principal_declaration": (
            "CollatzAnalytic.Sharp2DK00K000PhaseTransitionCore."
            "sharp_2d_k00_k000_phase_transition_subcritical_and_converse"
        ),
        "extends_milestone": "#620 (SharpK00PhaseTransitionCore, rho* = 0.0956425305)",
        "collatz_conjecture_closed": False,
        "honest_entropy_ceiling_bits": corners.get("max_critical_entropy_bits") if isinstance(corners, dict) else None,
        "modules": [
            {
                "file": "stern-brocot-delta2-cycles/lean4/CollatzAnalytic/K00K000StarsAndBarsBase.lean",
                "target_lines": 550,
                "contents": [
                    "countZeroZeroZero and cycZeroZeroZero definitions and rotWord invariance",
                    "exact_k00_k000_slice_card_eq_three_choose (3-binomial identity)",
                    "exact_0000free_slice_card_eq_three_choose and exact_000free_slice_card_eq_two_choose",
                    "vandermonde_collapse_to_lean620 (summing over k_000 recovers #620)",
                    "Raney cyclic-shift lower bounds for 2D slices and pruned boundary",
                ],
            },
            {
                "file": "stern-brocot-delta2-cycles/lean4/CollatzAnalytic/Sharp2DK00K000PhaseTransitionBase.lean",
                "target_lines": 520,
                "contents": [
                    "sliceRate2D, gammaStar2D, rho3CritCurve, and gfVal2D definitions",
                    "Stirling-free upper bound card(k00k000Slice) <= (1 + x1) * exp(L * gfVal2D)",
                    "Universal a-slope lemma log(x1*(1 + x1)/(1 + x2)) = 0 iff gammaStar2D = 0",
                    "Closed-form decimal brackets for 000-free (0.08770024), 0000-free (0.09323653), and clumped ceiling (0.12807653)",
                ],
            },
            {
                "file": "stern-brocot-delta2-cycles/lean4/CollatzAnalytic/Sharp2DK00K000PhaseTransitionCore.lean",
                "target_lines": 580,
                "contents": [
                    "k00_k000_subcritical_band_and_fourier_exp_decay (gammaStar2D > 0)",
                    "k00_k000_supercritical_boundary_density_and_pruned_spike_converse (gammaStar2D <= 0)",
                    "zero_zero_zero_free_sharp_phase_transition_core (rho_3 = 0 slice)",
                    "sharp_2d_k00_k000_phase_transition_subcritical_and_converse (#621 bundle)",
                    "Explicit witness: exists collatz_conjecture_closed, collatz_conjecture_closed = false",
                ],
            },
            {
                "file": "stern-brocot-delta2-cycles/lean4/KernelVerification/Part4.lean",
                "target_lines": 35,
                "contents": ["Kernel axiom check line for #621 alongside #620 (zero sorryAx, zero ofReduceBool)"],
            },
        ],
    }


def _horizons_up_to(max_l: int, base: Tuple[int, ...]) -> Tuple[int, ...]:
    filt = tuple(filter(lambda h: h <= max_l, base))
    return filt if filt else (max_l,)


class K00K000PhaseFrontierAnalyzer(BaseRoundTriageAnalyzer):
    """Overnight W06 analyser for exact 2D `(k_00, k_000)` phase-transition frontier."""

    @property
    def domain_name(self) -> str:
        return "k00_k000_phase_frontier"

    def default_verdict(self) -> str:
        return "SIDE_A_2D_PHASE_BOUNDARY_READY_NON_CLOSURE"

    def _default_config(self) -> K00K000PhaseFrontierConfig:
        return K00K000PhaseFrontierConfig()

    def _run_engine(self, config: object) -> Dict[str, object]:
        cfg = config if isinstance(config, K00K000PhaseFrontierConfig) else self._default_config()
        bf = verify_vandermonde_and_bruteforce(cfg.bf_horizons)
        sym = derive_sympy_2d_phase_frontier()
        corners = compute_corner_thresholds()
        h120 = _horizons_up_to(cfg.max_l, (30, 60, 90, 120))
        h90 = _horizons_up_to(min(cfg.max_l, 90), (30, 60, 90))
        h_f = _horizons_up_to(cfg.fourier_max_l, (10, 12, 14))
        dp3 = dp_000free_ballot_sweep(horizons=h120)
        dp4 = dp_0000free_ballot_sweep(horizons=h120)
        wedge = dp_2d_past_620_wedge_sweep(horizons=h90, rho2_cap=cfg.rho2_past620)
        foil = audit_foil_slices_and_fourier(horizons=h_f)
        exact_viols = (
            int(bf["exact_viols"])
            + int(dp3["stars_and_bars_viols"])
            + int(foil["inv_slice_viols"])
        )
        sympy_viols = int(sym["sympy_viols"])
        core: Dict[str, object] = {
            "verdict": self.default_verdict(),
            "exact_viols": exact_viols,
            "sympy_viols": sympy_viols,
            "max_cov_err": float(foil["max_cov_err"]),
            "collatz_conjecture_closed": False,
            "bruteforce_and_vandermonde": bf,
            "sympy_derivation": sym,
            "corners": corners,
            "dp_000free": dp3,
            "dp_0000free": dp4,
            "dp_2d_past_620_wedge": wedge,
            "foil_and_fourier_audit": foil,
        }
        core["lean621_promotion_spec"] = build_lean621_promotion_spec(core)
        return core


__all__ = [
    "K00K000PhaseFrontierAnalyzer",
    "K00K000PhaseFrontierConfig",
    "build_lean621_promotion_spec",
]

# APAF Bioinformatics | k00_k000_phase_frontier.py | Approved | 2026-12-23
