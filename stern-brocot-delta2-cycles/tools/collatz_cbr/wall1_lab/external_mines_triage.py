"""External-mine zero-Lean rapid-triage facade (re-exporting `external_mines_engines`)."""

from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Dict, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree
from .adelic_tree_subwall_adapters import StratifiedBallotDAG
from .domain_base import BaseDomainAnalyzer
from .external_mines_engines import (
    CyclotomicRatioReport,
    CyclotomicTwoAdicRatioEngine,
    DualLatticeAndTreeCapacityEngine,
    DualLatticeCapacityReport,
    E_APER_FOILS,
    E_CHAMPIONS,
    SpectralHeightIntervalEngine,
    SpectralHeightReport,
    c4_cq_ratio_stats,
    evaluate_385d_chain,
    excised_pairs_neg_aper,
    excised_pairs_pos,
    integrate_i2_piecewise,
    multi_cut_dual_gaussian,
    random_mod4_pairs,
    rescaled_l3_capacity,
    v_one_plus_i,
)
from .models import Verdict
from .probes import Probe, ProbeResult
from .rapid_triage import TriageHypothesisSpec, TriageMetric
from .symbolic_triage import TransferMatrixResolvent

def _eval_e1(
    horizon_l: int,
    pos_t: ExactAdelicPrunedTree,
    neg_t: ExactAdelicPrunedTree,
    _null_z: Tuple[int, ...],
) -> TriageMetric:
    pos_p = excised_pairs_pos(pos_t)
    neg_p = excised_pairs_neg_aper(neg_t)
    null_p = random_mod4_pairs(len(pos_p), horizon_l, 42 + horizon_l * 17)
    ps = c4_cq_ratio_stats(pos_p, 15, (3, 5))
    ns = c4_cq_ratio_stats(neg_p, 15, (3, 5))
    rs = c4_cq_ratio_stats(null_p, 15, (3, 5))
    viol = 0 if (ps["mod4_g_eq_neg_ic_ok"] and ns["mod4_g_eq_neg_ic_ok"]) else 1
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=float(ps["delta_abs_err"]),
        neg_val=float(ns["delta_abs_err"]),
        null_val=float(rs["delta_abs_err"]),
        abs_collapsed_val=float(ps["delta_abs_err"]),
        detail={"exact_viols": viol, "pos_im": ps["g_over_c_im"], "neg_im": ns["g_over_c_im"]},
    )


def _eval_e2(
    horizon_l: int,
    _pos_t: ExactAdelicPrunedTree,
    _neg_t: ExactAdelicPrunedTree,
    _null_z: Tuple[int, ...],
) -> TriageMetric:
    pr, pv = evaluate_385d_chain(3, 1, 270271, max(30, horizon_l * 6))
    nr, nv = evaluate_385d_chain(3, -1, 11025, max(30, horizon_l * 6))
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=float(pr["lhs_over_rhs"]),
        neg_val=float(nr["lhs_over_rhs"]),
        null_val=1.0,
        abs_collapsed_val=abs(float(pr["lhs_over_rhs"])),
        detail={"exact_viols": pv + nv, "pos_k": pr["k_pairs"], "neg_k": nr["k_pairs"]},
    )


def _eval_e3a(
    horizon_l: int,
    _pos_t: ExactAdelicPrunedTree,
    _neg_t: ExactAdelicPrunedTree,
    _null_z: Tuple[int, ...],
) -> TriageMetric:
    pr, pv = multi_cut_dual_gaussian(3, 1, 270271, max(16, horizon_l * 4), 3)
    nr, nv = multi_cut_dual_gaussian(3, -1, 11025, max(16, horizon_l * 4), 3)
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=float(pr["sin_pos"]),
        neg_val=float(nr["sin_pos"]),
        null_val=0.0,
        abs_collapsed_val=abs(float(pr["cos_pos"])),
        detail={"exact_viols": pv + nv, "cos_sym_err": pr["cos_sym_err"]},
    )


def _eval_e3b(
    horizon_l: int,
    _pos_t: ExactAdelicPrunedTree,
    _neg_t: ExactAdelicPrunedTree,
    _null_z: Tuple[int, ...],
) -> TriageMetric:
    lv = max(20, horizon_l * 4)
    rho_star = TransferMatrixResolvent.analyse_trivariate_k00().critical_k00_density_rho_star
    dag_sub = StratifiedBallotDAG.build(lv, 3, 1, max_00_count=int(math.floor(rho_star * float(lv))))
    dag_full = StratifiedBallotDAG.build(lv, 3, 1, max_00_count=None)
    _sr, cap_sub, bd_sub = rescaled_l3_capacity(dag_sub, 0.78)
    _sf, cap_full, bd_full = rescaled_l3_capacity(dag_full, 0.78)
    return TriageMetric(
        horizon_l=horizon_l,
        pos_val=cap_sub,
        neg_val=cap_full,
        null_val=0.0,
        abs_collapsed_val=cap_sub,
        detail={"exact_viols": 0, "bd_sub": round(bd_sub, 6), "bd_full": round(bd_full, 6)},
    )


def external_mines_triage_specs() -> Tuple[TriageHypothesisSpec, ...]:
    """Return the 4 declarative external-mine triage specs for `RapidTriageRunner`."""
    return (
        TriageHypothesisSpec(
            hypothesis_id="EXT-E1",
            subwall="B",
            description="Family 179 (1+i)-adic C_4 x C_15 Delta(g)/Delta(c) on 1^K-excised tree",
            preserves_phase=True,
            target_direction="larger",
            eval_fn=_eval_e1,
        ),
        TriageHypothesisSpec(
            hypothesis_id="EXT-E2",
            subwall="A",
            description="Family 385d Theorem 2.1 two-layer spectral height LHS/RHS on Regime-B chains",
            preserves_phase=True,
            target_direction="larger",
            eval_fn=_eval_e2,
        ),
        TriageHypothesisSpec(
            hypothesis_id="EXT-E3A",
            subwall="C",
            description="Lattices P3 multi-cut inhomogeneous dual-basis Gaussian sin mass (+1 vs -1)",
            preserves_phase=True,
            target_direction="larger",
            eval_fn=_eval_e3a,
        ),
        TriageHypothesisSpec(
            hypothesis_id="EXT-E3B",
            subwall="A",
            description="Family 229b rescaled L^3 capacity at k_00 <= rho* L vs full C_L (lambda=0.78)",
            preserves_phase=True,
            target_direction="larger",
            eval_fn=_eval_e3b,
        ),
    )


@dataclass(frozen=True)
class ExternalMinesConfig:
    """Configuration for `ExternalMinesAnalyzer.run_all()`."""

    e1_horizons: Tuple[int, ...] = (6, 8, 10, 12, 14)
    e2_cap_l: int = 160
    e3a_horizons: Tuple[int, ...] = (24, 36, 48)
    e3b_horizons: Tuple[int, ...] = (40, 80, 120)
    e3b_lam: float = 0.78
    seed: int = 42


class ExternalMinesProbe(Probe):
    """Layer 7 probe running the three full-scale external-mine triage engines."""

    @property
    def name(self) -> str:
        return "external_mines_triage"

    def run(self, config: ExternalMinesConfig | None = None) -> ProbeResult:
        cfg = config if config is not None else ExternalMinesConfig()
        e1 = CyclotomicTwoAdicRatioEngine.run(horizons=cfg.e1_horizons, seed=cfg.seed)
        e2 = SpectralHeightIntervalEngine.run(cap_l=cfg.e2_cap_l)
        e3 = DualLatticeAndTreeCapacityEngine.run(
            e3a_horizons=cfg.e3a_horizons,
            e3b_horizons=cfg.e3b_horizons,
            lam=cfg.e3b_lam,
        )
        tot_viols = e1.exact_viols + e2.exact_viols + e3.exact_viols
        any_surv = e1.separates_pos_from_neg_and_null or e2.any_lhs_gt_rhs
        return ProbeResult(
            probe_name=self.name,
            verdict=Verdict.PASSED if any_surv else Verdict.KILLED,
            evidence_mode="external_mines_full_scale_triage",
            seed=cfg.seed,
            metrics={
                "exact_viols": tot_viols,
                "collatz_conjecture_closed": False,
                "e1_cyclotomic": e1.to_dict(),
                "e2_spectral_height": e2.to_dict(),
                "e3_dual_lattice_and_capacity": e3.to_dict(),
            },
        )


class ExternalMinesAnalyzer(BaseDomainAnalyzer):
    """Domain analyser facade orchestrating external-mine Tracks E1, E2, and E3."""

    def __init__(self, config: ExternalMinesConfig | None = None) -> None:
        self._config = config if config is not None else ExternalMinesConfig()

    @property
    def domain_name(self) -> str:
        return "external_mines_triage"

    def as_probe(self) -> ExternalMinesProbe:
        return ExternalMinesProbe()

    def run_all(self) -> Dict[str, object]:
        return ExternalMinesProbe().run(self._config).to_dict()


__all__ = [
    "CyclotomicRatioReport",
    "CyclotomicTwoAdicRatioEngine",
    "DualLatticeAndTreeCapacityEngine",
    "DualLatticeCapacityReport",
    "E_APER_FOILS",
    "E_CHAMPIONS",
    "ExternalMinesAnalyzer",
    "ExternalMinesConfig",
    "ExternalMinesProbe",
    "SpectralHeightIntervalEngine",
    "SpectralHeightReport",
    "external_mines_triage_specs",
    "integrate_i2_piecewise",
    "rescaled_l3_capacity",
    "v_one_plus_i",
]

# APAF Bioinformatics | external_mines_triage.py | Approved | 2026-12-21
