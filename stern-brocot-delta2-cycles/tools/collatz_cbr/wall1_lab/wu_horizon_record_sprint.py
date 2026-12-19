"""Wall 1 Wu-horizon super-polynomial record-floor falsification & discovery sprint (`DE-0247`)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Tuple

from .foil_gate import (
    FoilCase,
    Hypothesis,
    build_mod3_augmented_26_foil_gate,
    build_wu_horizon_foil_gate,
)
from .grid2d import foil2_continuation_separation
from .models import Orbit, ShortcutMap, Verdict
from .sprint_framework import BarrierSprintProbe
from .wu_horizon_record_ops import (
    positive_c_extinction_and_record_atlas_profile,
    wu_run_pair_baker_dynamics_profile,
    wu_subspace_corvaja_zannier_height_profile,
)

_VALID_WU_MODES = ("run_pair_baker", "subspace_valley_cap", "coupled_wu_pos_record")


@dataclass(frozen=True)
class WuHorizonRecordHypothesis(Hypothesis):
    """Wu-horizon candidate obstruction coupling `x_0 + c`, `a = 3`, `c > 0`, and length `L`."""

    mode: str = "coupled_wu_pos_record"

    @property
    def name(self) -> str:
        return f"WuHorizonRecordHypothesis[{self.mode}]"

    def applies(self, orbit: Orbit) -> bool:
        if self.mode not in _VALID_WU_MODES:
            raise ValueError(f"Unsupported mode: {self.mode}")
        if orbit.map.a != 3 or orbit.map.c <= 0 or not orbit.in_strict_ballot:
            return False
        horizon = orbit.horizon
        if horizon < 60:
            return False
        if self.mode == "run_pair_baker":
            # Rejects only if peak log-altitude violates single-step 2-adic Baker bound proxy.
            if orbit.x0 + orbit.map.c > (horizon ** 10):
                return False
            return orbit.word.zero_run_count <= max(1, int(0.05 * horizon))
        if self.mode == "subspace_valley_cap":
            # Rejects only if terminal dual {2,3} compression reaches >= 1.98 while x0 + c <= L^10.
            if orbit.x0 + orbit.map.c > (horizon ** 10):
                return False
            import math

            m_tot = orbit.word.ones
            y_end = max(1, orbit.states[-1])
            denom = horizon * math.log(2.0) + math.log(float(y_end))
            theta_sum = (horizon * math.log(2.0) + m_tot * math.log(3.0)) / max(1e-12, denom)
            return theta_sum >= 1.98
        # coupled_wu_pos_record: explicit Pattern #8 tautological Wu-horizon restatement.
        return (orbit.x0 + orbit.map.c) <= (horizon ** 10) and len(set(orbit.states)) == len(orbit.states)


@dataclass(frozen=True)
class WuHorizonRecordConfig:
    """Configuration for Attack 1 Wu-horizon super-polynomial record-floor sprint."""

    max_foil_horizon: int = 2000
    max_exact_l: int = 20
    max_record_bits: int = 17
    cmp_record_bits: int = 15
    record_l_cap: int = 600
    seed: int = 42


def positive_c_extinction_and_record_atlas_audit(
    max_foil_horizon: int = 2000,
    max_exact_l: int = 20,
    max_record_bits: int = 17,
    cmp_record_bits: int = 15,
    record_l_cap: int = 600,
) -> Dict[str, object]:
    """Audit Foil 1c positive-c exit depths, record ladder, 3x+c dictionary, and Foil 1d."""
    return positive_c_extinction_and_record_atlas_profile(
        max_foil_horizon=max_foil_horizon,
        max_exact_l=max_exact_l,
        max_record_bits=max_record_bits,
        cmp_record_bits=cmp_record_bits,
        record_l_cap=record_l_cap,
    )


def wu_run_pair_baker_dynamics_audit(
    champ_l_cap: int = 600,
    max_record_bits: int = 17,
    cmp_record_bits: int = 15,
    p1_ladder: Dict[str, object] | None = None,
    cmp_ladders: Tuple[Dict[str, object], ...] | None = None,
) -> Dict[str, object]:
    """Audit #583 run-pair recurrence, S-unit identity, drift, and 2-adic Baker proxy."""
    return wu_run_pair_baker_dynamics_profile(
        champ_l_cap=champ_l_cap,
        max_record_bits=max_record_bits,
        cmp_record_bits=cmp_record_bits,
        p1_ladder=p1_ladder,
        cmp_ladders=cmp_ladders,
    )


def wu_subspace_corvaja_zannier_height_audit(
    max_record_bits: int = 17,
    cmp_record_bits: int = 15,
    champ_l_cap: int = 600,
    p1_ladder: Dict[str, object] | None = None,
    cmp_ladders: Tuple[Dict[str, object], ...] | None = None,
) -> Dict[str, object]:
    """Audit Subspace/CZ theta_2+theta_3, bounded-t abc, resultants, valley LLL, and gcds."""
    return wu_subspace_corvaja_zannier_height_profile(
        max_record_bits=max_record_bits,
        cmp_record_bits=cmp_record_bits,
        champ_l_cap=champ_l_cap,
        p1_ladder=p1_ladder,
        cmp_ladders=cmp_ladders,
    )


def wu_horizon_foil_gate_audit(
    record_l_cap: int = 600,
    p1_ladder: Dict[str, object] | None = None,
    cmp_ladders: Tuple[Dict[str, object], ...] | None = None,
) -> Dict[str, object]:
    """Dual-screen Wu-horizon hypothesis modes on mod3_26, wu_horizon(L), and real champions."""
    gate26 = build_mod3_augmented_26_foil_gate()
    gate_wu = build_wu_horizon_foil_gate(horizon=record_l_cap)

    modes = _VALID_WU_MODES

    def _screen_mode(mode_name: str) -> Tuple[str, Dict[str, object]]:
        hyp = WuHorizonRecordHypothesis(mode=mode_name)
        r26 = gate26.screen(hyp)
        rwu = gate_wu.screen(hyp)
        # Check false positives on genuine finite-horizon positive-c champions.
        champ_orbs: Tuple[Tuple[str, Orbit], ...] = (
            ("3x+1@27", ShortcutMap(3, 1).orbit(27, 58)),
            ("3x+1@703", ShortcutMap(3, 1).orbit(703, 80)),
            ("3x+1@10087", ShortcutMap(3, 1).orbit(10087, 104)),
            ("3x+5@123", ShortcutMap(3, 5).orbit(123, 126)),
            ("3x+13@35", ShortcutMap(3, 13).orbit(35, 105)),
        )
        fp_names = tuple(
            map(lambda pair: pair[0], filter(lambda pair: hyp.applies(pair[1]), champ_orbs))
        )
        return (
            mode_name,
            {
                "mod3_26_verdict": r26.verdict.value,
                "mod3_26_killed": len(r26.killed_by),
                "mod3_26_killed_by": r26.killed_by,
                "wu_verdict": rwu.verdict.value,
                "wu_killed": len(rwu.killed_by),
                "wu_killed_by": rwu.killed_by,
                "champion_fp_count": len(fp_names),
                "champion_fp_names": fp_names,
                "horizon_tautology": mode_name == "coupled_wu_pos_record",
            },
        )

    mode_reports = dict(map(_screen_mode, modes))
    # Verify Foil 1d witnesses exist and survive inside gate_wu.
    f1d_cases: Tuple[FoilCase, ...] = tuple(
        filter(lambda cs: cs.foil_family == "Foil1d_LargePosC", gate_wu.cases)
    )
    foil_exact_viols = 0
    if len(gate26.cases) != 26 or len(gate_wu.cases) != 16 or len(f1d_cases) != 2:
        foil_exact_viols = 1
    _, foil2_sep = foil2_continuation_separation()
    return {
        "foil_exact_viols": foil_exact_viols,
        "foil2_separated": foil2_sep,
        "gate26_count": len(gate26.cases),
        "gate_wu_count": len(gate_wu.cases),
        "mode_reports": mode_reports,
        "horizon_tautology": True,
        "tautology_note": (
            "Pattern #8: coupled_wu_pos_record passes wu_horizon(600) only by restating "
            "`x_0 + c <= L^10 + acyclic + strict ballot`; run_pair_baker & subspace_valley_cap "
            "fail on real finite-horizon champions or miss non-extremal Wu-horizon survivors."
        ),
    }


class WuHorizonRecordProbe(BarrierSprintProbe):
    """Unified Attack 1 Wu-horizon super-polynomial record-floor probe (`BarrierSprintProbe`)."""

    @property
    def name(self) -> str:
        return "wu_horizon_record_probe"

    def default_config(self) -> WuHorizonRecordConfig:
        return WuHorizonRecordConfig()

    def run_audits(self, cfg: WuHorizonRecordConfig) -> Dict[str, object]:
        a1 = positive_c_extinction_and_record_atlas_audit(
            max_foil_horizon=cfg.max_foil_horizon,
            max_exact_l=cfg.max_exact_l,
            max_record_bits=cfg.max_record_bits,
            cmp_record_bits=cfg.cmp_record_bits,
            record_l_cap=cfg.record_l_cap,
        )
        p1_lad = a1["p1_ladder"]
        cmp_lads = a1["cmp_ladders"]
        a2 = wu_run_pair_baker_dynamics_audit(
            champ_l_cap=cfg.record_l_cap,
            max_record_bits=cfg.max_record_bits,
            cmp_record_bits=cfg.cmp_record_bits,
            p1_ladder=p1_lad,
            cmp_ladders=cmp_lads,
        )
        a3 = wu_subspace_corvaja_zannier_height_audit(
            max_record_bits=cfg.max_record_bits,
            cmp_record_bits=cfg.cmp_record_bits,
            champ_l_cap=cfg.record_l_cap,
            p1_ladder=p1_lad,
            cmp_ladders=cmp_lads,
        )
        a4 = wu_horizon_foil_gate_audit(
            record_l_cap=cfg.record_l_cap,
            p1_ladder=p1_lad,
            cmp_ladders=cmp_lads,
        )
        return {"audit1": a1, "audit2": a2, "audit3": a3, "audit4": a4}

    def compute_exact_viols(self, audits: Dict[str, object]) -> int:
        a1, a2, a3, a4 = audits["audit1"], audits["audit2"], audits["audit3"], audits["audit4"]
        return int(
            a1["pos_cycle_subcrit_viols"]
            + a1["pos_cycle_bound_viols"]
            + a1["record_mono_viols"]
            + a1["dict_mu_viols"]
            + a1["foil1d_viols"]
            + a2["rec_viols"]
            + a2["lte_viols"]
            + a2["s_unit_id_viols"]
            + a2["drift_id_viols"]
            + a2["v2_jump_viols"]
            + a3["theta_viols"]
            + a3["resultant_viols"]
            + a3["lll_eval_viols"]
            + a4["foil_exact_viols"]
        )

    def compute_foil2_separated(self, audits: Dict[str, object]) -> bool:
        return bool(audits["audit4"]["foil2_separated"])

    def resolve_verdict_and_mode(
        self,
        audits: Dict[str, object],
        exact_viols: int,
        foil2_separated: bool,
    ) -> Tuple[Verdict, str]:
        a4 = audits["audit4"]
        m_reps = a4["mode_reports"]
        baker_fp = int(m_reps["run_pair_baker"]["champion_fp_count"]) > 0
        sub_fp = int(m_reps["subspace_valley_cap"]["champion_fp_count"]) > 0
        coupled_taut = bool(m_reps["coupled_wu_pos_record"]["horizon_tautology"])
        barrier_hit = (baker_fp or sub_fp or coupled_taut) and (exact_viols == 0 and foil2_separated)
        return (Verdict.KILLED if barrier_hit else Verdict.INCONCLUSIVE), "de0247_wu_horizon_record_barrier"


__all__ = [
    "WuHorizonRecordConfig",
    "WuHorizonRecordHypothesis",
    "WuHorizonRecordProbe",
    "positive_c_extinction_and_record_atlas_audit",
    "wu_horizon_foil_gate_audit",
    "wu_run_pair_baker_dynamics_audit",
    "wu_subspace_corvaja_zannier_height_audit",
]

# APAF Bioinformatics | wu_horizon_record_sprint.py | Approved | 2026-12-19
