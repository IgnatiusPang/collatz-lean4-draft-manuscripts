"""Wall 1 real-Mellin Krasikov-Lagarias dual, zero-wrap tree, and backward-IFS sprint (`DE-0248`)."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Dict, Optional, Tuple

from .foil_gate import (
    Hypothesis,
    build_mod3_augmented_26_foil_gate,
    build_wu_horizon_foil_gate,
)
from .grid2d import foil2_continuation_separation
from .models import Orbit, ShortcutMap
from .real_mellin_krasikov_ops import (
    ALPHA_STAR,
    TERNARY_INJ_RATE,
    backward_ifs_pole_and_joint_entropy_profile,
    real_mellin_krasikov_dual_profile,
    zero_wrap_backward_tree_and_arch_profile,
)
from .sprint_framework import BarrierSprintProbe

_VALID_RMK_MODES = (
    "real_mellin_markov_cap",
    "zero_wrap_ternary_injection",
    "ifs_negative_pole_gap",
)


@dataclass(frozen=True)
class RealMellinKrasikovHypothesis(Hypothesis):
    """Candidate Wu-horizon obstruction built on real-Mellin, zero-wrap, or IFS pole gap."""

    mode: str = "real_mellin_markov_cap"

    @property
    def name(self) -> str:
        return f"RealMellinKrasikovHypothesis[{self.mode}]"

    def applies(self, orbit: Orbit) -> bool:
        if self.mode not in _VALID_RMK_MODES:
            raise ValueError(f"Unsupported mode: {self.mode}")
        if orbit.map.a != 3 or orbit.map.c <= 0 or not orbit.in_strict_ballot:
            return False
        horizon = orbit.horizon
        if horizon < 60:
            return False
        c_val = orbit.map.c
        if self.mode == "real_mellin_markov_cap":
            # Rejects if coupled weight (x0 + c)^(-alpha*) beats asymptotic Cramér M_L proxy.
            if orbit.x0 + c_val > (horizon ** 10):
                return False
            cramer_proxy = 2.665 * (2.0 ** (-0.050044 * float(horizon) * ALPHA_STAR))
            return ((float(orbit.x0) + float(c_val)) ** (-ALPHA_STAR)) > cramer_proxy
        if self.mode == "zero_wrap_ternary_injection":
            # Rejects if forced ternary digit-injection rate exceeds meander band substantially.
            if orbit.x0 + c_val > (horizon ** 10):
                return False
            import math

            m_end = orbit.word.ones
            y_end = max(1, orbit.states[-1])
            inj_rate = (float(m_end) - (math.log(float(y_end + c_val)) / math.log(3.0))) / float(horizon)
            return inj_rate > TERNARY_INJ_RATE + 0.08
        # ifs_negative_pole_gap: explicit positive-pole separation paired with coupled x0 + c <= L^10.
        pow3_m = 3 ** orbit.word.ones
        pow2_l = 1 << horizon
        if pow3_m <= pow2_l:
            return False
        denom = pow3_m - pow2_l
        num_c = c_val * orbit.word.word_c
        h_cap = horizon ** 10
        return num_c > 0 and (orbit.x0 + c_val) <= h_cap and (denom * orbit.x0 + num_c) <= (denom * h_cap)


@dataclass(frozen=True)
class RealMellinKrasikovConfig:
    """Configuration for real-Mellin Krasikov-Lagarias dual & zero-wrap backward-tree sprint."""

    max_exact_l: int = 20
    max_k_mod3: int = 5
    max_emp_k: int = 4
    max_record_bits: int = 17
    cmp_record_bits: int = 15
    record_l_cap: int = 600
    seed: int = 42


def real_mellin_krasikov_dual_audit(
    max_exact_l: int = 20,
    max_k_mod3: int = 5,
    max_emp_k: int = 4,
) -> Dict[str, object]:
    """Audit real-Mellin & Laplace sums, mod-`3^K` lifting defects, and Karp LP dual spectra."""
    return real_mellin_krasikov_dual_profile(
        max_exact_l=max_exact_l,
        max_k_mod3=max_k_mod3,
        max_emp_k=max_emp_k,
    )


def zero_wrap_backward_tree_and_arch_audit(
    max_record_bits: int = 17,
    cmp_record_bits: int = 15,
    record_l_cap: int = 600,
) -> Dict[str, object]:
    """Audit zero-wrap onset, suffix-ballot arches, ternary injection, and polynomial Foil 1c exit."""
    return zero_wrap_backward_tree_and_arch_profile(
        max_record_bits=max_record_bits,
        cmp_record_bits=cmp_record_bits,
        record_l_cap=record_l_cap,
    )


def backward_ifs_pole_and_joint_entropy_audit(
    max_exact_l: int = 14,
    champ_l_cap: int = 600,
    p1_champs: Optional[Tuple[Tuple[int, int], ...]] = None,
) -> Dict[str, object]:
    """Audit backward-IFS negative-pole exact identity and joint `(mod 2^a, mod 3^b)` entropy."""
    return backward_ifs_pole_and_joint_entropy_profile(
        max_exact_l=max_exact_l,
        champ_l_cap=champ_l_cap,
        p1_champs=p1_champs,
    )


def real_mellin_krasikov_foil_gate_audit(
    record_l_cap: int = 600,
) -> Dict[str, object]:
    """Dual-screen real-Mellin/zero-wrap/IFS hypothesis modes on mod3_26, wu_horizon(L), & champions."""
    gate26 = build_mod3_augmented_26_foil_gate()
    gate_wu = build_wu_horizon_foil_gate(horizon=record_l_cap)
    champ_orbs: Tuple[Tuple[str, Orbit], ...] = (
        ("3x+1@27", ShortcutMap(3, 1).orbit(27, 58)),
        ("3x+1@703", ShortcutMap(3, 1).orbit(703, 80)),
        ("3x+1@10087", ShortcutMap(3, 1).orbit(10087, 104)),
        ("3x+5@123", ShortcutMap(3, 5).orbit(123, 126)),
        ("3x+13@35", ShortcutMap(3, 13).orbit(35, 105)),
    )

    def _screen_mode(mode_name: str) -> Tuple[str, Dict[str, object]]:
        hyp = RealMellinKrasikovHypothesis(mode=mode_name)
        r26 = gate26.screen(hyp)
        rwu = gate_wu.screen(hyp)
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
                "horizon_tautology": mode_name in ("real_mellin_markov_cap", "ifs_negative_pole_gap"),
            },
        )

    mode_reports = dict(map(_screen_mode, _VALID_RMK_MODES))
    foil_exact_viols = 0 if (len(gate26.cases) == 26 and len(gate_wu.cases) == 16) else 1
    _, foil2_sep = foil2_continuation_separation()
    return {
        "foil_exact_viols": foil_exact_viols,
        "foil2_separated": foil2_sep,
        "gate26_count": len(gate26.cases),
        "gate_wu_count": len(gate_wu.cases),
        "mode_reports": mode_reports,
        "horizon_tautology": True,
    }


class RealMellinKrasikovProbe(BarrierSprintProbe):
    """Unified real-Mellin Krasikov-Lagarias dual & zero-wrap probe (`BarrierSprintProbe`)."""

    @property
    def name(self) -> str:
        return "real_mellin_krasikov_probe"

    def default_config(self) -> RealMellinKrasikovConfig:
        return RealMellinKrasikovConfig()

    def run_audits(self, cfg: RealMellinKrasikovConfig) -> Dict[str, object]:
        a1 = real_mellin_krasikov_dual_audit(
            max_exact_l=cfg.max_exact_l,
            max_k_mod3=cfg.max_k_mod3,
            max_emp_k=cfg.max_emp_k,
        )
        a2 = zero_wrap_backward_tree_and_arch_audit(
            max_record_bits=cfg.max_record_bits,
            cmp_record_bits=cfg.cmp_record_bits,
            record_l_cap=cfg.record_l_cap,
        )
        a3 = backward_ifs_pole_and_joint_entropy_audit(
            max_exact_l=min(14, cfg.max_exact_l),
            champ_l_cap=cfg.record_l_cap,
            p1_champs=a2["p1_champs"],
        )
        a4 = real_mellin_krasikov_foil_gate_audit(record_l_cap=cfg.record_l_cap)
        return {"audit1": a1, "audit2": a2, "audit3": a3, "audit4": a4}

    def compute_exact_viols(self, audits: Dict[str, object]) -> int:
        a1, a2, a3, a4 = audits["audit1"], audits["audit2"], audits["audit3"], audits["audit4"]
        return int(
            a1["prepend_viols"]
            + a1["dict_viols"]
            + a1["markov_viols"]
            + a1["unif_viols"]
            + a1["karp_viols"]
            + a2["zero_wrap_viols"]
            + a2["arch_ballot_viols"]
            + a2["poly_exit_viols"]
            + a3["ifs_id_viols"]
            + a3["pole_sign_viols"]
            + a3["ent_viols"]
            + a4["foil_exact_viols"]
        )


__all__ = [
    "RealMellinKrasikovConfig",
    "RealMellinKrasikovHypothesis",
    "RealMellinKrasikovProbe",
    "backward_ifs_pole_and_joint_entropy_audit",
    "real_mellin_krasikov_dual_audit",
    "real_mellin_krasikov_foil_gate_audit",
    "zero_wrap_backward_tree_and_arch_audit",
]

# APAF Bioinformatics | real_mellin_krasikov_sprint.py | Approved | 2026-12-19
