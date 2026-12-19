"""Wall 1 Multi-Horizon {2, 3} Convergent-Chord & Monotone Shifted-Defect Lyapunov Sprint (DE-0223)."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
import math
from typing import Dict, Optional, Sequence, Tuple

from .foil_gate import (
    FoilCase,
    FoilGate,
    FoilReport,
    Hypothesis,
    build_extended_24_foil_gate,
)
from .grid2d import LOG2_3
from .models import Orbit, ShortcutMap, Verdict
from .orbit_census import (
    best_2_3_convergent_chords,
    monotone_lyapunov_prefix_table,
    shell_ballot_and_upward_exit_census,
    two_checkpoint_chord_metrics,
)
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe

_CHORD_TARGET_LENGTHS: Tuple[int, ...] = (3, 5, 8, 11, 16, 19, 27, 38, 46, 65, 84)


def _first_repeat_chord(
    states: Sequence[int],
    prefix_tbl: Sequence[Tuple[int, int, int, int, float]],
    limit_t: int,
) -> Optional[Tuple[int, int, int, int]]:
    """Return first `(t0, t1, dt, dm)` with `states[t1] == states[t0]` and `states[t0] >= 2`."""
    cap = min(limit_t + 1, len(states), len(prefix_tbl))

    def _step(
        acc: Tuple[Dict[int, int], Optional[Tuple[int, int, int, int]]],
        t_idx: int,
    ) -> Tuple[Dict[int, int], Optional[Tuple[int, int, int, int]]]:
        seen, found = acc
        if found is not None:
            return (seen, found)
        st_val = states[t_idx]
        if st_val in seen and seen[st_val] < t_idx and states[seen[st_val]] >= 2:
            t0 = seen[st_val]
            dm = prefix_tbl[t_idx][1] - prefix_tbl[t0][1]
            return (seen, (t0, t_idx, t_idx - t0, dm))
        seen[st_val] = t_idx
        return (seen, None)

    _, match = reduce(_step, range(cap), ({}, None))
    return match


def _convergent_chord_pairs(max_dt: int = 84) -> Tuple[Tuple[int, int], ...]:
    """Return matching near-convergent `{2, 3}` `(dt, dm)` pairs with `dt >= 8`."""
    tbl = best_2_3_convergent_chords(max_dt=max_dt, gap_cap=0.22)
    filtered = tuple(filter(lambda row: row[0] >= 8 and row[0] in _CHORD_TARGET_LENGTHS, tbl))
    return tuple(map(lambda row: (int(row[0]), int(row[1])), filtered))


def _max_convergent_defect_over_gap(
    prefix_tbl: Sequence[Tuple[int, int, int, int, float]],
    states: Sequence[int],
    c_off: int,
    active_len: int,
) -> float:
    """Compute max `|c * Z_chord / (y_{t1} + c)| / |3^dm/2^dt - 1|` across matching convergent chords."""
    pairs = _convergent_chord_pairs(max_dt=min(84, active_len))
    if active_len < 8 or not pairs:
        return 0.0

    def _pair_max(best_so_far: float, pair: Tuple[int, int]) -> float:
        dt, dm = pair
        if active_len < dt:
            return best_so_far
        upper_t1 = active_len - dt + 1

        def _scan_t1(cur_best: float, t1: int) -> float:
            t2 = t1 + dt
            if (prefix_tbl[t2][1] - prefix_tbl[t1][1]) != dm:
                return cur_best
            met = two_checkpoint_chord_metrics(prefix_tbl, states, c_off, t1, t2)
            val = float(met["defect_over_gap"])
            return val if val > cur_best else cur_best

        return reduce(_scan_t1, range(upper_t1), best_so_far)

    return reduce(_pair_max, pairs, 0.0)


class PositiveSupercriticalAndUnitCycleChordHypothesis(Hypothesis):
    """Exact Side A periodic separation: forbids c>0 supercritical or c=1 repeating strict-ballot chords."""

    @property
    def name(self) -> str:
        return "PositiveSupercriticalAndUnitCycleChordHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or not orbit.in_strict_ballot or orbit.horizon <= 0:
            return False
        prefix_tbl = monotone_lyapunov_prefix_table(orbit.word.as_tuple, a_mult=3)
        rep = _first_repeat_chord(orbit.states, prefix_tbl, orbit.horizon)
        if rep is None:
            return False
        _, _, dt, dm = rep
        if orbit.map.c > 0 and (3 ** dm) >= (1 << dt):
            return True
        return orbit.map.c == 1


class ConvergentChordCaptureBanHypothesis(Hypothesis):
    """Falsified multi-horizon ansatz: claims c>0 strict-ballot orbits require convergent balance >= 0.5."""

    @property
    def name(self) -> str:
        return "ConvergentChordCaptureBanHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or orbit.map.c <= 0 or orbit.horizon < 63 or not orbit.in_strict_ballot:
            return False
        prefix_tbl = monotone_lyapunov_prefix_table(orbit.word.as_tuple, a_mult=3)
        max_dog = _max_convergent_defect_over_gap(prefix_tbl, orbit.states, orbit.map.c, orbit.horizon)
        return max_dog < 0.5


class BoundedLyapunovShiftBanHypothesis(Hypothesis):
    """Falsified Lyapunov ansatz: claims strict-ballot orbits cannot have small relative shift < 0.15."""

    @property
    def name(self) -> str:
        return "BoundedLyapunovShiftBanHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or orbit.horizon < 63 or not orbit.in_strict_ballot:
            return False
        prefix_tbl = monotone_lyapunov_prefix_table(orbit.word.as_tuple, a_mult=3)
        _, m_h, _, zwc_h, _ = prefix_tbl[orbit.horizon]
        denom = orbit.x0 + orbit.map.c
        if denom == 0:
            return False
        z_h = float(Fraction(zwc_h, 3 ** m_h))
        return abs(float(orbit.map.c) * z_h / float(denom)) < 0.15


def monotone_lyapunov_and_chord_determinant_audit() -> Dict[str, object]:
    """Audit 1: Verify U(t), Z(t) monotonicity, chord identity, and c-eliminated cross-determinant."""
    gate = build_extended_24_foil_gate()
    chord_pairs = ((2, 5), (5, 16), (8, 19), (8, 27), (19, 46), (19, 84))

    def _audit_case(case: FoilCase) -> Dict[str, object]:
        orb = case.build_orbit()
        if orb.map.a != 3:
            return {
                "name": case.name,
                "u_viols": 0,
                "mono_viols": 0,
                "chord_viols": 0,
                "det_viols": 0,
            }
        c_off = orb.map.c
        bits = orb.word.as_tuple
        states = orb.states
        prefix_tbl = monotone_lyapunov_prefix_table(bits, a_mult=3)

        def _chk_step(acc: Tuple[int, int, Fraction], t_idx: int) -> Tuple[int, int, Fraction]:
            u_v, m_v, z_prev = acc
            _, m_cur, _, zwc_cur, _ = prefix_tbl[t_idx + 1]
            m_prev = prefix_tbl[t_idx][1]
            lhs_u = (1 << (t_idx + 1)) * (states[t_idx + 1] + c_off)
            rhs_u = (3 ** m_cur) * (orb.x0 + c_off) + c_off * zwc_cur
            u_nxt = u_v if lhs_u == rhs_u else u_v + 1
            z_cur = Fraction(zwc_cur, 3 ** m_cur)
            exp_delta = Fraction(0) if bits[t_idx] == 1 else Fraction(1 << t_idx, 3 ** m_prev)
            mono_ok = (z_cur >= z_prev) and ((z_cur - z_prev) == exp_delta)
            m_nxt = m_v if mono_ok else m_v + 1
            return (u_nxt, m_nxt, z_cur)

        u_viols, mono_viols, _ = reduce(_chk_step, range(len(bits)), (0, 0, Fraction(0, 1)))

        def _chk_pair(acc: Tuple[int, int], pair: Tuple[int, int]) -> Tuple[int, int]:
            c_v, d_v = acc
            t1, t2 = pair
            if t2 >= len(states):
                return acc
            met = two_checkpoint_chord_metrics(prefix_tbl, states, c_off, t1, t2)
            c_nxt = c_v if int(met["chord_eq_err"]) == 0 else c_v + 1
            d_nxt = d_v if int(met["det_c_elim_err"]) == 0 else d_v + 1
            return (c_nxt, d_nxt)

        chord_viols, det_viols = reduce(_chk_pair, chord_pairs, (0, 0))
        return {
            "name": case.name,
            "u_viols": u_viols,
            "mono_viols": mono_viols,
            "chord_viols": chord_viols,
            "det_viols": det_viols,
        }

    rows = tuple(map(_audit_case, gate.cases))
    return {
        "cases_checked": len(rows),
        "u_viols": sum(int(r["u_viols"]) for r in rows),
        "mono_viols": sum(int(r["mono_viols"]) for r in rows),
        "chord_viols": sum(int(r["chord_viols"]) for r in rows),
        "det_viols": sum(int(r["det_viols"]) for r in rows),
    }


def periodic_chord_capture_and_winding_ceiling_audit() -> Dict[str, object]:
    """Audit 2: Target-shell 21B capture anatomy, subcritical winding ceiling, & periodic separation."""
    gate = build_extended_24_foil_gate()

    def _inspect(case: FoilCase) -> Dict[str, object]:
        orb = case.build_orbit()
        b_eff = case.shell_B if case.shell_B is not None else max(1, orb.x0.bit_length() - 1)
        in_target_shell = (1 << b_eff) <= orb.x0 < (1 << (b_eff + 1))
        prefix_tbl = monotone_lyapunov_prefix_table(orb.word.as_tuple, a_mult=orb.map.a)
        ballot_cap = min(orb.horizon, orb.ballot_depth)
        rep = _first_repeat_chord(orb.states, prefix_tbl, ballot_cap)
        n_loops = 0
        winding_ceil = 0
        winding_viol = 0
        if rep is not None and orb.map.a == 3:
            t0, t1, dt, dm = rep
            if (1 << dt) > (3 ** dm):
                loop_len = t1 - t0
                y_cycle = orb.states[t0]

                def _count_loop(cnt: int, idx: int) -> int:
                    t_chk = t0 + (idx + 1) * loop_len
                    if t_chk <= ballot_cap and orb.states[t_chk] == y_cycle:
                        return cnt + 1
                    return cnt

                n_loops = reduce(_count_loop, range(max(0, (ballot_cap - t0) // max(1, loop_len))), 0)
                s_entry = float(prefix_tbl[t0][4])
                gap_bits = float(dt) - float(dm) * LOG2_3
                winding_ceil = int(math.floor(s_entry / gap_bits)) + 1 if gap_bits > 0.0 else 0
                if n_loops > winding_ceil:
                    winding_viol = 1
        return {
            "name": case.name,
            "a": orb.map.a,
            "c": orb.map.c,
            "in_target_shell": in_target_shell,
            "in_strict_ballot": orb.in_strict_ballot,
            "has_repeat": rep is not None,
            "repeat": rep,
            "n_loops": n_loops,
            "winding_ceil": winding_ceil,
            "winding_viol": winding_viol,
        }

    rows = tuple(map(_inspect, gate.cases))
    target_ballot_a3 = tuple(
        filter(
            lambda r: int(r["a"]) == 3 and bool(r["in_target_shell"]) and bool(r["in_strict_ballot"]),
            rows,
        )
    )
    all_target_captured = all(bool(r["has_repeat"]) for r in target_ballot_a3)
    winding_viols = sum(int(r["winding_viol"]) for r in rows)
    foil1c_rows = tuple(filter(lambda r: str(r["name"]).startswith("foil1c_"), rows))
    periodic_rep = gate.screen(PositiveSupercriticalAndUnitCycleChordHypothesis())
    return {
        "rows": rows,
        "target_ballot_a3_count": len(target_ballot_a3),
        "all_target_a3_captured_by_repeat": all_target_captured,
        "winding_viols": winding_viols,
        "foil1c_rows": foil1c_rows,
        "periodic_hyp_verdict": periodic_rep.verdict.value,
        "periodic_hyp_killed_by": list(periodic_rep.killed_by),
    }


def nonperiodic_convergent_dilution_and_champion_audit(
    max_bits: int = 14,
) -> Dict[str, object]:
    """Audit 3: B=6..max_bits strict-ballot champions showing Baker-gap vs O(2^-B) chord dilution."""
    top_b = max(8, min(14, max_bits))
    b_vals = tuple(b_v for b_v in (6, 8, 10, 12, 14) if b_v <= top_b)

    def _eval_map_b(b_len: int, map_label: str, c_val: int) -> Dict[str, object]:
        census = shell_ballot_and_upward_exit_census(
            b_len=b_len,
            map_a=3,
            map_c=c_val,
            shell_mult=1,
            max_steps=21 * b_len,
        )
        champ_x0 = int(census["max_seed"])
        bd = int(census["max_ballot_L"])
        orb = ShortcutMap(3, c_val).orbit(champ_x0, max(1, bd))
        prefix_tbl = monotone_lyapunov_prefix_table(orb.word.as_tuple, a_mult=3)
        rep = _first_repeat_chord(orb.states, prefix_tbl, bd)
        peak_s = max(float(prefix_tbl[t_i][4]) for t_i in range(1, bd + 1)) if bd > 0 else 0.0
        _, m_bd, _, zwc_bd, _ = prefix_tbl[bd]
        z_tot = float(Fraction(zwc_bd, 3 ** m_bd)) if bd > 0 else 0.0
        cz_ratio = (float(c_val) * z_tot) / float(champ_x0 + c_val) if (champ_x0 + c_val) != 0 else 0.0
        max_dog = _max_convergent_defect_over_gap(prefix_tbl, orb.states, c_val, bd)
        return {
            "B": b_len,
            "map": map_label,
            "c": c_val,
            "champ_x0": champ_x0,
            "bd": bd,
            "horizon_21B": 21 * b_len,
            "has_repeat": rep is not None,
            "peak_surplus_bits": peak_s,
            "z_total": z_tot,
            "cz_over_x0c": cz_ratio,
            "max_conv_defect_over_gap": max_dog,
        }

    def _rows_for_b(b_len: int) -> Tuple[Dict[str, object], ...]:
        return (
            _eval_map_b(b_len, "3x+1", 1),
            _eval_map_b(b_len, "3x-1", -1),
            _eval_map_b(b_len, "3x+5", 5),
        )

    all_rows = reduce(lambda acc, b_v: acc + _rows_for_b(b_v), b_vals, ())
    high_b_rows = tuple(filter(lambda r: int(r["B"]) >= 10, all_rows))
    all_high_nonrep = all(not bool(r["has_repeat"]) for r in high_b_rows)
    max_high_dog = max(float(r["max_conv_defect_over_gap"]) for r in high_b_rows) if high_b_rows else 0.0
    max_top_dog = max(
        float(r["max_conv_defect_over_gap"])
        for r in filter(lambda r: int(r["B"]) == top_b, all_rows)
    )
    max_high_z = max(float(r["z_total"]) for r in high_b_rows) if high_b_rows else 0.0
    return {
        "rows": all_rows,
        "all_b_ge_10_nonperiodic": all_high_nonrep,
        "max_b_ge_10_defect_over_gap": max_high_dog,
        "max_top_b_defect_over_gap": max_top_dog,
        "max_b_ge_10_z_hover": max_high_z,
        "dilution_confirmed": all_high_nonrep and (max_high_dog < 0.30) and (max_top_dog < 0.15),
    }


def _eval_foil_report_summary(gate: FoilGate, hyp: Hypothesis) -> Dict[str, object]:
    return gate.screen(hyp).to_summary_dict()


def extended_24_foil_multi_horizon_falsification_audit() -> Dict[str, object]:
    """Audit 4: Screen periodic and non-periodic multi-horizon hypotheses against 24-case FoilGate."""
    gate = build_extended_24_foil_gate()
    periodic_rep = _eval_foil_report_summary(gate, PositiveSupercriticalAndUnitCycleChordHypothesis())
    chord_rep = _eval_foil_report_summary(gate, ConvergentChordCaptureBanHypothesis())
    lyap_rep = _eval_foil_report_summary(gate, BoundedLyapunovShiftBanHypothesis())
    both_nonperiodic_killed = (
        chord_rep["verdict"] == "KILLED"
        and lyap_rep["verdict"] == "KILLED"
        and "foil1b_primitive_3x_minus_23_B10_x1671" in lyap_rep["killed_by"]
    )
    return {
        "foil_count": len(gate.cases),
        "periodic_report": periodic_rep,
        "chord_capture_report": chord_rep,
        "bounded_lyapunov_report": lyap_rep,
        "both_nonperiodic_killed": both_nonperiodic_killed,
    }


@dataclass(frozen=True)
class ConvergentLyapunovSprintConfig:
    """Configuration for the zero-Lean multi-horizon convergent-chord & Lyapunov sprint (DE-0223)."""

    max_bits: int = 14
    seed: int = 42


class ConvergentLyapunovSprintProbe(BarrierSprintProbe):
    """Wall 1 Multi-Horizon {2, 3} Convergent-Chord & Monotone Lyapunov Falsification Probe."""

    name = "multi_horizon_convergent_lyapunov_sprint"

    def run(self, config: object = None) -> ProbeResult:
        cfg = (
            config
            if isinstance(config, ConvergentLyapunovSprintConfig)
            else ConvergentLyapunovSprintConfig()
        )
        a1 = monotone_lyapunov_and_chord_determinant_audit()
        a2 = periodic_chord_capture_and_winding_ceiling_audit()
        a3 = nonperiodic_convergent_dilution_and_champion_audit(max_bits=cfg.max_bits)
        a4 = extended_24_foil_multi_horizon_falsification_audit()

        exact_viols = (
            int(a1["u_viols"])
            + int(a1["mono_viols"])
            + int(a1["chord_viols"])
            + int(a1["det_viols"])
            + int(a2["winding_viols"])
        )
        periodic_ok = (
            bool(a2["all_target_a3_captured_by_repeat"])
            and a4["periodic_report"]["verdict"] == "PASSED"
        )
        de0223_killed = bool(a3["dilution_confirmed"]) and bool(a4["both_nonperiodic_killed"])

        if exact_viols != 0:
            verdict = Verdict.KILLED
            mode = "convergent_lyapunov_algebraic_violation"
        elif de0223_killed and periodic_ok:
            verdict = Verdict.KILLED
            mode = "de0223_killed_convergent_dilution_and_lyapunov_hover_sprint"
        elif periodic_ok:
            verdict = Verdict.PASSED
            mode = "de0223_candidate_survived"
        else:
            verdict = Verdict.INCONCLUSIVE
            mode = "convergent_lyapunov_sprint_inconclusive"

        witnesses = (
            {
                "audit": "DE-0223_nonperiodic_dilution",
                "max_b_ge_10_defect_over_gap": a3["max_b_ge_10_defect_over_gap"],
                "max_top_b_defect_over_gap": a3["max_top_b_defect_over_gap"],
                "max_b_ge_10_z_hover": a3["max_b_ge_10_z_hover"],
            },
            {
                "audit": "DE-0223_24_foil_kills",
                "periodic_verdict": a4["periodic_report"]["verdict"],
                "chord_killed_by": a4["chord_capture_report"]["killed_by"],
                "lyap_killed_by": a4["bounded_lyapunov_report"]["killed_by"],
            },
        )
        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "u_viols": a1["u_viols"],
            "mono_viols": a1["mono_viols"],
            "chord_viols": a1["chord_viols"],
            "det_viols": a1["det_viols"],
            "winding_viols": a2["winding_viols"],
            "foil_count": a4["foil_count"],
            "all_target_a3_captured_by_repeat": a2["all_target_a3_captured_by_repeat"],
            "periodic_foil_verdict": a4["periodic_report"]["verdict"],
            "chord_foil_verdict": a4["chord_capture_report"]["verdict"],
            "chord_killed_count": len(a4["chord_capture_report"]["killed_by"]),
            "lyap_foil_verdict": a4["bounded_lyapunov_report"]["verdict"],
            "lyap_killed_count": len(a4["bounded_lyapunov_report"]["killed_by"]),
            "all_b_ge_10_nonperiodic": a3["all_b_ge_10_nonperiodic"],
            "max_b_ge_10_defect_over_gap": a3["max_b_ge_10_defect_over_gap"],
            "max_top_b_defect_over_gap": a3["max_top_b_defect_over_gap"],
            "max_b_ge_10_z_hover": a3["max_b_ge_10_z_hover"],
            "audit1_lyapunov": a1,
            "audit2_periodic": a2,
            "audit3_champions": a3,
            "audit4_foils": a4,
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=mode,
            seed=cfg.seed,
            metrics=metrics,
            witnesses=witnesses,
        )


# APAF Bioinformatics | convergent_lyapunov_sprint.py | Approved | 2026-12-19