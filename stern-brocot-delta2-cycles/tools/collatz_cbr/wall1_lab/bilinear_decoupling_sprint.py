"""Wall 1 Bilinear Decoupling, Strict-Ballot Multi-Shell Conductor, & Extinction Sprint (DE-0221+)."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import combinations
import math
from typing import Dict, Sequence, Tuple

from .foil_gate import FoilGate, FoilReport, Hypothesis
from .fourier_2adic import (
    interval_fourier_coeff,
    match_odd_multiple_spike,
    strict_ballot_conductor_spectrum,
    two_block_yz_fourier_pair,
)
from .grid2d import (
    CRAMER_TILT,
    LOG2_DIV_LOG3,
    foil2_continuation_separation,
)
from .models import Orbit, Verdict
from .orbit_census import shell_ballot_and_upward_exit_census
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe

_P_TILT = CRAMER_TILT.p


def two_block_bilinear_spike_disjointness_audit(
    max_bilin_n: int = 16,
) -> Dict[str, object]:
    """Audit 1: Exact zero-carry 2-block identity, Fourier pairing, spike overlap, & bilinear L1 ratio."""
    # 1. Exhaustive zero-carry 2-block identity verification on (N1, N2) = (6, 6) and (7, 7).
    def _chk_zero_carry(n1: int, n2: int, m1: int, m2: int) -> int:
        mod1 = 1 << n1
        mask1 = mod1 - 1
        mod2 = 1 << n2
        mask2 = mod2 - 1
        mod_tot = 1 << (n1 + n2)
        mask_tot = mod_tot - 1
        mod3_m1 = 3 ** m1
        inv2_n1 = pow(mod1 % mod3_m1, -1, mod3_m1) if m1 > 0 else 1
        inv3_m1_n2 = pow(pow(3, m1, mod2), -1, mod2) if m1 > 0 else 1
        inv3_m2_n2 = pow(pow(3, m2, mod2), -1, mod2) if m2 > 0 else 1
        inv3_tot = pow(pow(3, m1 + m2, mod_tot), -1, mod_tot)
        w1_list = tuple(combinations(range(n1), m1))
        w2_list = tuple(combinations(range(n2), m2))

        def _mask_c(pos_tuple: Tuple[int, ...], offset: int = 0) -> Tuple[int, int]:
            def _step(acc: Tuple[int, int], pos: int) -> Tuple[int, int]:
                mk, wc = acc
                bit_p = pos + offset
                return (mk | (1 << bit_p), 3 * wc + (1 << bit_p))

            return reduce(_step, pos_tuple, (0, 0))

        w1_data = tuple(
            (pos, _mask_c(pos, 0)) for pos in w1_list
        )
        w2_data = tuple(
            (pos, _mask_c(pos, 0), _mask_c(pos, n1)) for pos in w2_list
        )
        p3_m2 = 3 ** m2

        def _chk_w1(acc: int, item1: Tuple[Tuple[int, ...], Tuple[int, int]]) -> int:
            _, (mk1, c1) = item1
            inv3_m1_1 = pow(pow(3, m1, mod1), -1, mod1) if m1 > 0 else 1
            z1 = (-inv3_m1_1 * c1) & mask1
            y1 = (inv2_n1 * c1) % mod3_m1 if m1 > 0 else 0

            def _chk_w2(sub_acc: int, item2: Tuple[Tuple[int, ...], Tuple[int, int], Tuple[int, int]]) -> int:
                _, (mk2_loc, c2_loc), (mk2_hi, c2_hi) = item2
                z2 = (-inv3_m2_n2 * c2_loc) & mask2
                u_pred = (inv3_m1_n2 * (z2 - y1)) & mask2
                c_tot = p3_m2 * c1 + c2_hi
                z_tot = (-inv3_tot * c_tot) & mask_tot
                if z_tot != (z1 + (u_pred << n1)):
                    return sub_acc + 1
                return sub_acc

            return acc + reduce(_chk_w2, w2_data, 0)

        return reduce(_chk_w1, w1_data, 0)

    zero_carry_viols = _chk_zero_carry(6, 6, 4, 4) + _chk_zero_carry(7, 7, 4, 5)

    # 2. Fourier pairing & spike-disjointness measurements across 2-block splits (N, N1, N2, k).
    base_splits = (
        (12, 6, 6, 2),
        (14, 8, 6, 2),
        (16, 8, 8, 2),
        (16, 10, 6, 2),
        (16, 8, 8, 4),
        (16, 8, 8, 5),
        (18, 10, 8, 3),
        (18, 10, 8, 4),
        (18, 10, 8, 5),
        (18, 10, 8, 6),
    )
    splits = tuple(filter(lambda sp: sp[0] <= max_bilin_n, base_splits))

    def _eval_split(split: Tuple[int, int, int, int]) -> Dict[str, object]:
        n_tot, n1, n2, k_bits = split
        b_shell = n_tot - k_bits
        w_shift = b_shell - n1
        m1 = math.ceil(float(n1) * LOG2_DIV_LOG3)
        m2 = math.ceil(float(n2) * LOG2_DIV_LOG3)
        mod2 = 1 << n2
        mask2 = mod2 - 1
        win_start = 1 << w_shift
        win_width = 1 << w_shift
        main_mass = float(win_width) / float(mod2)

        hat_y, hat_z, cnt1, cnt2 = two_block_yz_fourier_pair(n1, n2, m1, m2)
        hat_y_tilted, hat_z_tilted, _, _ = two_block_yz_fourier_pair(n1, n2, m1, None)

        # Exact combinatorial count of u in [win_start, 2*win_start) on slice W_{n1, m1} x W_{n2, m2}.
        mod3_m1 = 3 ** m1
        inv2_n1 = pow((1 << n1) % mod3_m1, -1, mod3_m1) if m1 > 0 else 1
        inv3_m1_n2 = pow(pow(3, m1, mod2), -1, mod2) if m1 > 0 else 1
        inv3_m2_n2 = pow(pow(3, m2, mod2), -1, mod2) if m2 > 0 else 1

        def _c_from_pos(pos_tuple: Tuple[int, ...]) -> int:
            return reduce(lambda acc, p: acc * 3 + (1 << p), pos_tuple, 0)

        y1_vals = tuple(
            ((inv2_n1 * _c_from_pos(pos)) % mod3_m1) & mask2
            for pos in combinations(range(n1), m1)
        )
        z2_vals = tuple(
            (-inv3_m2_n2 * _c_from_pos(pos)) & mask2
            for pos in combinations(range(n2), m2)
        )
        win_end = win_start + win_width

        def _cnt_w1(acc: int, y_v: int) -> int:
            return acc + sum(
                1 for z_v in z2_vals if win_start <= ((inv3_m1_n2 * (z_v - y_v)) & mask2) < win_end
            )

        exact_hits = reduce(_cnt_w1, y1_vals, 0)
        exact_prob = float(exact_hits) / float(cnt1 * cnt2)

        inv3_m1_for_r = pow(pow(3, m1, mod2), -1, mod2) if m1 > 0 else 1

        def _acc_fourier(acc: Tuple[float, float, float], r_val: int) -> Tuple[float, float, float]:
            f_signed, f_abs, f_abs_tilt = acc
            hat_p = interval_fourier_coeff(mod2, win_start, win_width, r_val)
            s_val = (inv3_m1_for_r * r_val) & mask2
            term = hat_p * hat_y[s_val] * hat_z[s_val].conjugate()
            term_abs = abs(hat_p) * abs(hat_y[s_val]) * abs(hat_z[s_val])
            term_tilt = abs(hat_p) * abs(hat_y_tilted[s_val]) * abs(hat_z_tilted[s_val])
            return (f_signed + term.real, f_abs + term_abs, f_abs_tilt + term_tilt)

        err_signed, bilin_abs_err, bilin_abs_tilt = reduce(_acc_fourier, range(1, mod2), (0.0, 0.0, 0.0))
        fourier_id_err = abs(exact_prob - (main_mass + err_signed))

        # Spike-disjointness correlation ratio rho_overlap and top spike frequencies.
        ey_tot = sum(abs(hat_y[s]) ** 2 for s in range(1, mod2))
        ez_tot = sum(abs(hat_z[s]) ** 2 for s in range(1, mod2))
        ey_ez_overlap = sum((abs(hat_y[s]) ** 2) * (abs(hat_z[s]) ** 2) for s in range(1, mod2))
        rho_overlap = (float(mod2) * ey_ez_overlap) / (ey_tot * ez_tot) if (ey_tot > 0.0 and ez_tot > 0.0) else 0.0
        ez_tilt_tot = sum(abs(hat_z_tilted[s]) ** 2 for s in range(1, mod2))
        ey_eztilt_overlap = sum((abs(hat_y[s]) ** 2) * (abs(hat_z_tilted[s]) ** 2) for s in range(1, mod2))
        rho_overlap_tilted = (
            (float(mod2) * ey_eztilt_overlap) / (ey_tot * ez_tilt_tot)
            if (ey_tot > 0.0 and ez_tilt_tot > 0.0)
            else 0.0
        )

        cs_unweighted_over_main = math.sqrt(ey_tot * ez_tot) / main_mass if main_mass > 0.0 else 0.0
        top_y_s = max(range(1, mod2), key=lambda s_idx: abs(hat_y[s_idx]))
        top_z_s = max(range(1, mod2), key=lambda s_idx: abs(hat_z[s_idx]))
        return {
            "N": n_tot,
            "N1": n1,
            "N2": n2,
            "B": b_shell,
            "k": k_bits,
            "m1": m1,
            "m2": m2,
            "exact_prob": round(exact_prob, 6),
            "main": round(main_mass, 6),
            "fourier_id_err": float(f"{fourier_id_err:.3e}"),
            "bilin_abs_over_main": round(bilin_abs_err / main_mass, 4) if main_mass > 0.0 else 0.0,
            "bilin_abs_tilted_over_main": round(bilin_abs_tilt / main_mass, 4) if main_mass > 0.0 else 0.0,
            "cs_over_main": round(cs_unweighted_over_main, 4),
            "rho_overlap": round(rho_overlap, 4),
            "rho_overlap_tilted": round(rho_overlap_tilted, 4),
            "top_y_s": top_y_s,
            "top_y_abs": round(abs(hat_y[top_y_s]), 4),
            "top_z_s": top_z_s,
            "top_z_abs": round(abs(hat_z[top_z_s]), 4),
        }

    split_rows = tuple(map(_eval_split, splits))
    max_fourier_err = max(float(r["fourier_id_err"]) for r in split_rows) if split_rows else 0.0
    min_bilin_over_main = min(float(r["bilin_abs_over_main"]) for r in split_rows) if split_rows else 0.0
    max_bilin_over_main = max(float(r["bilin_abs_over_main"]) for r in split_rows) if split_rows else 0.0
    max_rho_overlap = max(float(r["rho_overlap"]) for r in split_rows) if split_rows else 0.0
    return {
        "zero_carry_viols": zero_carry_viols,
        "max_fourier_id_err": float(f"{max_fourier_err:.3e}"),
        "min_bilin_abs_over_main": min_bilin_over_main,
        "max_bilin_abs_over_main": max_bilin_over_main,
        "max_rho_overlap": max_rho_overlap,
        "splits": list(split_rows),
    }


def strict_ballot_multi_shell_conductor_audit(
    max_ballot_bits: int = 14,
) -> Dict[str, object]:
    """Audit 2: Multi-shell Dirichlet conductor spectrum S4_diff(L+2) across L=1..B-2 for C_B."""
    top_b = max(10, min(16, max_ballot_bits))
    b_list = tuple(b for b in (8, 10, 12, 14, 16) if b <= top_b)

    def _eval_b(b_len: int) -> Dict[str, object]:
        spec = strict_ballot_conductor_spectrum(b_len)
        rows = spec["shell_rows"]
        top_diff = float(spec["top_s4_diff"])
        sec_diff = float(spec["second_s4_diff"])
        third_diff = float(spec["third_s4_diff"])
        third_cs = float(rows[-3]["cs_val_l"]) if len(rows) >= 3 else 0.0
        fourth_diff = float(rows[-4]["s4_diff_l"]) if len(rows) >= 4 else 0.0
        fourth_cs = float(rows[-4]["cs_val_l"]) if len(rows) >= 4 else 0.0
        s4_odd = float(spec["s4_odd"])
        upper_half_s4 = sum(
            float(r["s4_diff_l"]) for r in filter(lambda row: int(row["shell_l"]) > (b_len // 2), rows)
        )
        argmax_r = int(spec["argmax_r"])
        return {
            "B": b_len,
            "ballot_count": int(spec["ballot_count"]),
            "mod4_all_three": bool(spec["mod4_all_three"]),
            "top_s4_diff": float(f"{top_diff:.3e}"),
            "second_s4_diff": float(f"{sec_diff:.3e}"),
            "third_s4_diff_B_sub4": float(f"{third_diff:.5e}"),
            "third_ratio_s4_odd": round(third_diff / s4_odd, 4) if s4_odd > 0.0 else 0.0,
            "third_cs_val": float(f"{third_cs:.5e}"),
            "fourth_s4_diff_B_sub5": float(f"{fourth_diff:.5e}"),
            "fourth_cs_val": float(f"{fourth_cs:.5e}"),
            "upper_half_share": round(upper_half_s4 / (2.0 * s4_odd), 4) if s4_odd > 0.0 else 0.0,
            "max_f_sq": float(f"{float(spec['max_f_sq']):.5e}"),
            "argmax_r": argmax_r,
            "spike_decomp": match_odd_multiple_spike(argmax_r, b_len),
        }

    rows = tuple(map(_eval_b, b_list))
    mod4_viols = sum(0 if bool(r["mod4_all_three"]) else 1 for r in rows)
    top2_annihil_viols = sum(
        0 if (float(r["top_s4_diff"]) <= 1e-18 and float(r["second_s4_diff"]) <= 1e-18) else 1
        for r in rows
    )
    sep_rows, foil2_sep = foil2_continuation_separation((6, 8, 10))
    third_ratios = tuple(float(r["third_ratio_s4_odd"]) for r in rows)
    third_cs_vals = tuple(float(r["third_cs_val"]) for r in rows)
    return {
        "mod4_viols": mod4_viols,
        "top2_annihil_viols": top2_annihil_viols,
        "max_third_ratio_B_sub4": max(third_ratios) if third_ratios else 0.0,
        "last_third_cs_val": third_cs_vals[-1] if third_cs_vals else 0.0,
        "foil2_separated": foil2_sep,
        "rows": list(rows),
        "sep_rows": list(sep_rows),
    }


def high_shell_extinction_and_upward_exit_audit(
    max_census_bits: int = 16,
) -> Dict[str, object]:
    """Audit 3: Exhaustive strict-ballot & #579 upward-exit extinction across B=6..max_census_bits."""
    top_b = max(10, min(18, max_census_bits))
    b_list = tuple(b for b in (6, 8, 10, 12, 14, 16, 18) if b <= top_b)

    def _eval_b(b_len: int) -> Dict[str, object]:
        step_cap = max(180, 21 * b_len)
        c_p1 = shell_ballot_and_upward_exit_census(b_len, map_a=3, map_c=1, shell_mult=1, max_steps=step_cap)
        c_m1 = shell_ballot_and_upward_exit_census(b_len, map_a=3, map_c=-1, shell_mult=1, max_steps=step_cap)
        c_p5 = shell_ballot_and_upward_exit_census(b_len, map_a=3, map_c=5, shell_mult=1, max_steps=step_cap)
        k5_lo = (1 << b_len) // 5 + 1
        k5_odd = next(filter(lambda kv: (kv & 1) == 1 and (kv % 3) != 0, range(k5_lo, k5_lo + 24)))
        c_mk = shell_ballot_and_upward_exit_census(b_len, map_a=3, map_c=-k5_odd, shell_mult=1, max_steps=step_cap)
        c_5p1 = shell_ballot_and_upward_exit_census(b_len, map_a=5, map_c=1, shell_mult=1, max_steps=step_cap)
        c_f3 = shell_ballot_and_upward_exit_census(b_len, map_a=3, map_c=1, shell_mult=3, max_steps=step_cap)
        ghost_viols = sum(
            int(row["ghost_sign_viol"]) for row in (c_p1, c_m1, c_p5, c_mk, c_5p1, c_f3)
        )
        return {
            "B": b_len,
            "ghost_viols": ghost_viols,
            "L_star_3x_p1": int(c_p1["extinct_L"]),
            "L_star_over_B": round(float(c_p1["extinct_L"]) / float(b_len), 3),
            "L_up_3x_p1": int(c_p1["extinct_L_up"]),
            "L_up_over_B": round(float(c_p1["extinct_L_up"]) / float(b_len), 3),
            "L_star_3x_m1": int(c_m1["extinct_L"]),
            "L_up_3x_m1": int(c_m1["extinct_L_up"]),
            "L_star_3x_p5": int(c_p5["extinct_L"]),
            "L_star_3x_mk": int(c_mk["extinct_L"]),
            "L_star_5x_p1": int(c_5p1["extinct_L"]),
            "L_up_5x_p1": int(c_5p1["extinct_L_up"]),
            "L_star_foil3": int(c_f3["extinct_L"]),
            "surv_2B_3x_p1": int(c_p1["ballot_surv_B_2B_3B_4B"][1]),
            "up_2B_3x_p1": int(c_p1["up_surv_B1_2B_3B_4B"][1]),
            "up_B1_3x_p1": int(c_p1["up_surv_B1_2B_3B_4B"][0]),
            "max_seed_3x_p1": int(c_p1["max_seed"]),
            "delta_plus_3x_p1": float(f"{float(c_p1['delta_plus']):.4e}"),
            "dioph_gap_3x_p1": round(float(c_p1["dioph_gap"]), 4),
            "min_ratio_3x_p1": round(float(c_p1["min_ratio_y_over_2B"]), 4),
            "max_log2_3x_p1": round(float(c_p1["max_log2_ratio"]), 4),
        }

    rows = tuple(map(_eval_b, b_list))
    total_ghost_viols = sum(int(r["ghost_viols"]) for r in rows)
    delta_first = float(rows[0]["delta_plus_3x_p1"]) if rows else 0.0
    delta_last = float(rows[-1]["delta_plus_3x_p1"]) if rows else 0.0
    dioph_last = float(rows[-1]["dioph_gap_3x_p1"]) if rows else 0.0
    # Pattern #14 Filter 1: delta_plus shrinks rapidly as O(B / 2^B) as B increases.
    filter1_collapse = (len(rows) >= 3) and (delta_last < 0.25 * delta_first) and (delta_last < 0.05)
    return {
        "ghost_sign_viols": total_ghost_viols,
        "filter1_delta_plus_collapse": filter1_collapse,
        "delta_plus_first": delta_first,
        "delta_plus_last": delta_last,
        "dioph_gap_last": dioph_last,
        "max_L_star_over_B": max(float(r["L_star_over_B"]) for r in rows) if rows else 0.0,
        "max_L_up_over_B": max(float(r["L_up_over_B"]) for r in rows) if rows else 0.0,
        "rows": list(rows),
    }


class StrictBallotUnitDefectAnchorHypothesis(Hypothesis):
    """Test predicate-anchored (c=+1, x0 in [2^B, 2^(B+1))) unit carry defect hypothesis."""

    @property
    def name(self) -> str:
        return "StrictBallotUnitDefectAnchorHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or orbit.map.c != 1 or orbit.horizon < 42:
            return False
        bits = orbit.horizon // 21
        if orbit.horizon != 21 * bits or bits < 2:
            return False
        if not ((1 << bits) <= orbit.x0 < (1 << (bits + 1))):
            return False
        if not orbit.in_strict_ballot:
            return False
        cp = orbit.checkpoints
        defect_lhs = cp["y_L1"] * (1 << cp["L1"]) - cp["pow3_m1"] * orbit.x0
        return defect_lhs == cp["c_L1"] and cp["c_L1"] > 0


class UpwardExitTopSixthContractionHypothesis(Hypothesis):
    """Test #579 upward-exit channel uncoupled from Foil 1/3 translation & offset traps."""

    @property
    def name(self) -> str:
        return "UpwardExitTopSixthContractionHypothesis"

    def applies(self, orbit: Orbit) -> bool:
        if orbit.map.a != 3 or orbit.horizon < 42:
            return False
        bits = orbit.horizon // 21
        if orbit.horizon != 21 * bits or bits < 2:
            return False
        hi_shell = 1 << (bits + 1)
        if orbit.x0 >= hi_shell:
            return False
        if (3 * orbit.x0 + orbit.map.c) < (hi_shell << 1):
            return False
        cp = orbit.checkpoints
        return (cp["y_L1"] >= hi_shell) and (cp["y_L2"] >= hi_shell)


def multi_horizon_coupled_foil_gate_audit() -> Dict[str, object]:
    """Audit 4: Screen coupled predicate-anchor & uncoupled upward-exit hypotheses via FoilGate."""
    gate = FoilGate.default()
    rep_anchor: FoilReport = gate.screen(StrictBallotUnitDefectAnchorHypothesis())
    rep_upward: FoilReport = gate.screen(UpwardExitTopSixthContractionHypothesis())

    # Pattern #14 Filter 1 test at high B: verify defect_gap O(1 / 2^B) vs Diophantine slack O(1/B).
    # For largest strict-ballot words starting at x0 in [2^B, 2^(B+1)), carry defect ~ 3^m_1 / 2^{L} * (C / x0) -> 0.
    def _anchor_slack_ratio(b_len: int) -> Dict[str, object]:
        cen = shell_ballot_and_upward_exit_census(b_len, map_a=3, map_c=1, shell_mult=1)
        d_plus = float(cen["delta_plus"])
        g_dioph = float(cen["dioph_gap"])
        return {
            "B": b_len,
            "delta_plus": d_plus,
            "dioph_gap": g_dioph,
            "delta_over_gap": round(d_plus / g_dioph, 5) if g_dioph > 0.0 else 0.0,
        }

    slack_rows = tuple(map(_anchor_slack_ratio, (6, 8, 10, 12)))
    anchor_collapses_filter1 = (
        float(slack_rows[-1]["delta_plus"]) < 0.05
        and float(slack_rows[-1]["delta_over_gap"]) < float(slack_rows[0]["delta_over_gap"])
    )
    return {
        "anchor_foil_report": rep_anchor.to_dict(),
        "upward_foil_report": rep_upward.to_dict(),
        "anchor_foil_verdict": rep_anchor.verdict.value,
        "upward_foil_verdict": rep_upward.verdict.value,
        "upward_killed_count": len(rep_upward.killed_by),
        "anchor_filter1_collapses": anchor_collapses_filter1,
        "anchor_slack_rows": list(slack_rows),
    }


@dataclass(frozen=True)
class BilinearDecouplingSprintConfig:
    """Configuration for Wall 1 Bilinear Decoupling & Strict-Ballot Conductor Sprint."""

    max_bilin_n: int = 16
    max_ballot_bits: int = 14
    max_census_bits: int = 16
    seed: int = 42


class BilinearDecouplingSprintProbe(BarrierSprintProbe):
    """Falsification sprint testing 2-block bilinear spike disjointness, multi-shell C_B Mellin, & extinction."""

    name = "bilinear_decoupling_and_ballot_conductor_sprint"

    def run(self, config: object = None) -> ProbeResult:
        cfg = (
            config
            if isinstance(config, BilinearDecouplingSprintConfig)
            else BilinearDecouplingSprintConfig()
        )
        a1 = two_block_bilinear_spike_disjointness_audit(max_bilin_n=cfg.max_bilin_n)
        a2 = strict_ballot_multi_shell_conductor_audit(max_ballot_bits=cfg.max_ballot_bits)
        a3 = high_shell_extinction_and_upward_exit_audit(max_census_bits=cfg.max_census_bits)
        a4 = multi_horizon_coupled_foil_gate_audit()

        exact_viols = (
            int(a1["zero_carry_viols"])
            + (0 if float(a1["max_fourier_id_err"]) <= 1e-11 else 1)
            + int(a2["mod4_viols"])
            + int(a2["top2_annihil_viols"])
            + int(a3["ghost_sign_viols"])
        )

        # Assess honestly whether bilinear decoupling or strict-ballot multi-shell Mellin clears Wall 1A.
        bilin_last = a1["splits"][-1] if a1["splits"] else {}
        bilin_clears = (
            float(a1["max_bilin_abs_over_main"]) < 1.0
            and float(bilin_last.get("bilin_abs_over_main", 99.0)) < 0.8
        )
        cond_rows = a2["rows"]
        cond_clears = (
            len(cond_rows) >= 3
            and float(cond_rows[-1]["third_cs_val"]) < 0.25 * float(cond_rows[0]["third_cs_val"])
            and float(a2["max_third_ratio_B_sub4"]) < 0.05
        )
        foil_anchor_genuine = not bool(a4["anchor_filter1_collapses"])
        foil_upward_passed = str(a4["upward_foil_verdict"]) == "PASSED"

        if exact_viols == 0 and (bilin_clears or cond_clears):
            verdict = Verdict.PASSED
            evidence_mode = "bilinear_or_conductor_cleared_wall1a_gate"
            notes = "At least one Wall 1A mechanism cleared scaling and Foil barriers cleanly."
            kill_reason = None
        elif exact_viols == 0:
            verdict = Verdict.KILLED
            evidence_mode = "de0221_de0222_bilinear_overlap_and_ballot_subshell_spike_sprint"
            notes = (
                "Exact zero-carry 2-block identity, top-2 strict-ballot conductor annihilation (L=B-2,B-3), "
                "and ghost-sign identities hold with zero violations, while unsigned 2-block bilinear L1 "
                "exceeds main (rho_overlap + L1 inflation), partial-unwrapping spikes re-emerge at L=B-4 "
                "on C_B, and high-B carry defect collapses as O(B/2^B) under Pattern #14 Filter 1."
            )
            kill_reason = (
                f"bilin_abs/main={a1['min_bilin_abs_over_main']}..{a1['max_bilin_abs_over_main']} "
                f"(rho_overlap<={a1['max_rho_overlap']}); "
                f"C_B L=B-4 max_ratio={a2['max_third_ratio_B_sub4']} cs={a2['last_third_cs_val']}; "
                f"Filter1_collapse={a3['filter1_delta_plus_collapse']}, "
                f"upward_foil={a4['upward_foil_verdict']} ({a4['upward_killed_count']} killed)."
            )
        else:
            verdict = Verdict.KILLED
            evidence_mode = "exact_identity_violation"
            notes = "Exact algebraic check failed."
            kill_reason = f"exact_viols={exact_viols}"

        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=evidence_mode,
            seed=cfg.seed,
            metrics={
                "exact_viols": exact_viols,
                "bilin_clears": bilin_clears,
                "cond_clears": cond_clears,
                "foil_anchor_genuine": foil_anchor_genuine,
                "foil_upward_passed": foil_upward_passed,
                "zero_carry_viols": a1["zero_carry_viols"],
                "max_fourier_id_err": a1["max_fourier_id_err"],
                "min_bilin_abs_over_main": a1["min_bilin_abs_over_main"],
                "max_bilin_abs_over_main": a1["max_bilin_abs_over_main"],
                "max_rho_overlap": a1["max_rho_overlap"],
                "mod4_viols": a2["mod4_viols"],
                "top2_annihil_viols": a2["top2_annihil_viols"],
                "max_third_ratio_B_sub4": a2["max_third_ratio_B_sub4"],
                "last_third_cs_val": a2["last_third_cs_val"],
                "foil2_separated": a2["foil2_separated"],
                "ghost_sign_viols": a3["ghost_sign_viols"],
                "filter1_delta_plus_collapse": a3["filter1_delta_plus_collapse"],
                "delta_plus_last": a3["delta_plus_last"],
                "max_L_star_over_B": a3["max_L_star_over_B"],
                "max_L_up_over_B": a3["max_L_up_over_B"],
                "anchor_foil_verdict": a4["anchor_foil_verdict"],
                "upward_foil_verdict": a4["upward_foil_verdict"],
                "upward_killed_count": a4["upward_killed_count"],
                "notes": notes,
                "kill_reason": kill_reason,
                "dead_end_tag": "DE-0221" if verdict == Verdict.KILLED else None,
                "audit1_bilinear": a1,
                "audit2_conductor": a2,
                "audit3_extinction": a3,
                "audit4_foil_gate": a4,
            },
            witnesses=tuple(a1["splits"][:2]),
        )


# APAF Bioinformatics | bilinear_decoupling_sprint.py | Approved | 2026-12-19
