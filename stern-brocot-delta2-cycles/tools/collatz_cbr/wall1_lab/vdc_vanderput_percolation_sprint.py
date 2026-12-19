"""Wall 1 Van der Corput / Vaughan Top Shell, Van der Put / KL Optimal Transport, & Percolation / Resultant Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain, product
import math
from typing import Dict, Optional, Tuple

from .foil_gate import (
    FoilCase,
    FoilGate,
    FoilReport,
    Hypothesis,
    build_mod3_augmented_26_foil_gate,
)
from .grid2d import CRAMER_TILT, foil2_continuation_separation
from .harmonic_barriers import (
    vanderput_kl_transport_profile,
    vdc_vaughan_top_shell_profile,
)
from .models import Orbit, ShortcutMap, Verdict
from .orbit_census import (
    branching_percolation_and_resultant_profile,
    dual_compression_and_v3_shift_profile,
)
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe

_P_TILT = CRAMER_TILT.p


def _orbit_two_window_stats(
    orbit: Orbit,
) -> Tuple[int, int, int, int, int, int, int, bool, float]:
    """Extract two-window `(L1, m1, wc1, yL1, mL, wcL, yL, resultant_ok, sim_def)` loop-free."""
    l_tot = orbit.horizon
    l1 = max(1, l_tot // 2)
    l2 = l_tot - l1
    a_val = orbit.map.a
    c_val = orbit.map.c
    word_bits = orbit.word.bits
    pow_2 = tuple(1 << t for t in range(l_tot + 1))

    def _step(acc: Tuple[int, int, int, int], t_idx: int) -> Tuple[int, int, int, int]:
        m_cur, wc_cur, m1_sav, wc1_sav = acc
        bit = (word_bits >> t_idx) & 1
        nxt_m = m_cur + bit
        nxt_wc = (a_val * wc_cur + pow_2[t_idx]) if bit == 1 else wc_cur
        t1 = t_idx + 1
        return (
            nxt_m,
            nxt_wc,
            nxt_m if t1 == l1 else m1_sav,
            nxt_wc if t1 == l1 else wc1_sav,
        )

    m_l, wc_l, m_1, wc_1 = reduce(_step, range(l_tot), (0, 0, 0, 0))
    y_l1 = orbit.states[l1]
    y_l = orbit.states[l_tot]
    m_2 = m_l - m_1
    rem = wc_l - (a_val ** m_2) * wc_1
    wc_2 = (rem >> l1) if (rem >= 0 and (rem % pow_2[l1]) == 0) else -1
    res_ok = (wc_2 >= 0) and (
        wc_l * y_l1 == (a_val ** m_1) * wc_2 * orbit.x0 + pow_2[l2] * wc_1 * y_l
    )
    sim_def = float(abs(c_val) * wc_l) / float(pow_2[l_tot])
    return (l1, m_1, wc_1, y_l1, m_l, wc_l, y_l, res_ok, sim_def)


@dataclass(frozen=True)
class ResultantPercolationHypothesis(Hypothesis):
    """Falsifiable hypothesis pairing `#564` dual compression, signed non-return, & two-window resultant."""

    require_sub_unit_defect: bool = False

    @property
    def name(self) -> str:
        return "ResultantPercolationHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or orbit.horizon < 21 or not orbit.in_strict_ballot:
            return False
        prof = dual_compression_and_v3_shift_profile(
            orbit.x0,
            orbit.horizon,
            a_val=orbit.map.a,
            c_val=orbit.map.c,
            shell_b=max(1, shell_b),
        )
        if int(prof["exact_eq_viol"]) != 0 or not bool(prof["dual_compressed"]):
            return False
        if not all(y_val > orbit.x0 for y_val in orbit.states[1:]):
            return False
        _l1, _m1, _wc1, _yl1, _ml, wc_l, _yl, res_ok, sim_def = _orbit_two_window_stats(orbit)
        if not res_ok or wc_l <= 0:
            return False
        if self.require_sub_unit_defect:
            return sim_def < 1.0
        return sim_def >= 1.0

    def applies(self, orbit: Orbit) -> bool:
        return self.applies_at_shell(orbit, max(1, orbit.horizon // 21))


def vdc_vaughan_top_shell_audit(
    max_bits: int = 14,
) -> Dict[str, object]:
    """Audit 1: Van der Corput A-process & multiplicative Type-II split on `#593` top conductor shell."""
    top_b = max(8, min(15, max_bits))
    b_list = tuple(range(8, top_b + 1, 2))
    pairs = tuple(
        chain(
            map(lambda b_v: (b_v, b_v // 2, "half"), b_list),
            map(lambda b_v: (b_v, max(2, b_v // 4), "qtr"), b_list),
        )
    )

    def _eval_pair(pair: Tuple[int, int, str]) -> Dict[str, object]:
        b_len, k_bits, mode_k = pair
        pp = vdc_vaughan_top_shell_profile(b_len, k_bits, a_val=3, c_val=1, p_val=_P_TILT)
        pm = vdc_vaughan_top_shell_profile(b_len, k_bits, a_val=3, c_val=-1, p_val=_P_TILT)
        f1a_sym_viol = 0 if abs(float(pp["delta_top_phys"]) - float(pm["delta_top_phys"])) <= 1e-11 else 1
        top_id_viol = 0 if float(pp["top_id_err"]) <= 1e-11 else 1
        phase_fac_viol = 0 if float(pp["phase_fac_err"]) <= 1e-11 else 1
        mellin_top_viol = 0 if float(pp["mellin_top_err"]) <= 1e-11 else 1
        conv_viol = 0 if float(pp["max_conv_err"]) <= 1e-11 else 1
        return {
            "B": b_len,
            "k": k_bits,
            "mode_k": mode_k,
            "top_id_viol": top_id_viol,
            "phase_fac_viol": phase_fac_viol,
            "mellin_top_viol": mellin_top_viol,
            "vdc_ineq_viol": int(pp["vdc_ineq_viols"]),
            "conv_viol": conv_viol,
            "f1a_sym_viol": f1a_sym_viol,
            "delta_over_main": round(
                abs(float(pp["delta_top_phys"])) / float(pp["main_ik"]), 5
            )
            if float(pp["main_ik"]) > 0.0
            else 0.0,
            "cs_over_main": round(
                float(pp["cs_top"]) / float(pp["main_ik"]), 5
            )
            if float(pp["main_ik"]) > 0.0
            else 0.0,
            "best_h": int(pp["best_h"]),
            "vdc_over_cs": round(float(pp["vdc_best_over_cs"]), 5),
            "vdc_over_main": round(float(pp["vdc_best_over_main"]), 5),
            "vdc_hmax_over_main": round(float(pp["vdc_hmax_over_main"]), 5),
            "r_mod3_ratio": round(float(pp["r_mod3_ratio"]), 5),
            "type2_l4_over_cs": round(float(pp["type2_l4_over_cs_box"]), 5),
            "type2_l4_over_main": round(float(pp["type2_l4_over_box_main"]), 5),
            "type2_linf_over_main": round(float(pp["type2_linf_over_box_main"]), 5),
        }

    rows = tuple(map(_eval_pair, pairs))
    half_rows = tuple(r for r in rows if r["mode_k"] == "half")
    qtr_rows = tuple(r for r in rows if r["mode_k"] == "qtr")
    last_half = half_rows[-1]
    last_qtr = qtr_rows[-1]
    f5_b = min(10, top_b)
    p5 = vdc_vaughan_top_shell_profile(f5_b, max(2, f5_b // 2), a_val=5, c_val=1)
    top_id_viols = sum(int(r["top_id_viol"]) for r in rows)
    phase_fac_viols = sum(int(r["phase_fac_viol"]) for r in rows)
    mellin_top_viols = sum(int(r["mellin_top_viol"]) for r in rows)
    vdc_ineq_viols = sum(int(r["vdc_ineq_viol"]) for r in rows)
    conv_viols = sum(int(r["conv_viol"]) for r in rows)
    f1a_sym_viols = sum(int(r["f1a_sym_viol"]) for r in rows)
    vdc_closes = (
        float(last_half["vdc_over_main"]) < 0.25 and float(last_qtr["vdc_over_main"]) < 0.25
    )
    type2_closes = (
        float(last_half["type2_l4_over_main"]) < 0.25
        and float(last_qtr["type2_l4_over_main"]) < 0.25
    )
    return {
        "top_id_viols": top_id_viols,
        "phase_fac_viols": phase_fac_viols,
        "mellin_top_viols": mellin_top_viols,
        "vdc_ineq_viols": vdc_ineq_viols,
        "conv_viols": conv_viols,
        "f1a_sym_viols": f1a_sym_viols,
        "last_b": int(last_half["B"]),
        "last_half_vdc_over_cs": last_half["vdc_over_cs"],
        "last_half_vdc_over_main": last_half["vdc_over_main"],
        "last_half_type2_l4_over_main": last_half["type2_l4_over_main"],
        "last_half_type2_linf_over_main": last_half["type2_linf_over_main"],
        "last_half_r_mod3_ratio": last_half["r_mod3_ratio"],
        "last_qtr_vdc_over_main": last_qtr["vdc_over_main"],
        "last_qtr_type2_l4_over_main": last_qtr["type2_l4_over_main"],
        "f5_top_id_viol": 0 if float(p5["top_id_err"]) <= 1e-11 else 1,
        "vdc_or_type2_closes": vdc_closes or type2_closes,
        "rows": list(rows),
    }


def vanderput_kl_transport_audit(
    max_bits: int = 14,
) -> Dict[str, object]:
    """Audit 2: Physical-space `2`-adic van der Put Haar Parseval, KL chain rule, & Wasserstein-1."""
    top_b = max(6, min(15, max_bits))
    b_list = tuple(range(6, top_b + 1, 2))

    def _eval_b(b_len: int) -> Dict[str, object]:
        k_bits = b_len // 2
        tp = vanderput_kl_transport_profile(b_len, k_bits, a_val=3, c_val=1, p_val=_P_TILT)
        tm = vanderput_kl_transport_profile(b_len, k_bits, a_val=3, c_val=-1, p_val=_P_TILT)
        f1a_chi2_viol = 0 if abs(float(tp["chi2_direct"]) - float(tm["chi2_direct"])) <= 1e-9 else 1
        f1a_kl_viol = 0 if abs(float(tp["kl_direct"]) - float(tm["kl_direct"])) <= 1e-9 else 1
        f1a_w1_2adic_viol = 0 if abs(float(tp["w1_2adic"]) - float(tm["w1_2adic"])) <= 1e-9 else 1
        return {
            "B": b_len,
            "k": k_bits,
            "mass_viol": 0 if float(tp["mass_err"]) <= 1e-11 else 1,
            "fft_viol": 0 if float(tp["fft_err"]) <= 1e-11 else 1,
            "flow_viols": int(tp["flow_viols"]),
            "haar_viol": 0 if float(tp["haar_parseval_err"]) <= 1e-9 else 1,
            "kl_viol": 0 if float(tp["kl_chain_err"]) <= 1e-9 else 1,
            "pinsker_viol": int(tp["pinsker_viol"]),
            "f1a_sym_viol": f1a_chi2_viol + f1a_kl_viol + f1a_w1_2adic_viol,
            "chi2": round(float(tp["chi2_direct"]), 5),
            "kl": round(float(tp["kl_direct"]), 5),
            "tv": round(float(tp["tv_dist"]), 5),
            "pinsker_tv": round(float(tp["pinsker_tv"]), 5),
            "w1_2adic": round(float(tp["w1_2adic"]), 5),
            "w1_arch": round(float(tp["w1_arch"]), 5),
            "star_disc_over_box": round(float(tp["star_disc_over_box"]), 5),
            "max_box_ratio": round(float(tp["max_box_ratio"]), 5),
            "box_plus_sc": round(float(tp["box_plus_scaled"]), 5),
            "box_minus_sc": round(float(tp["box_minus_scaled"]), 5),
        }

    rows = tuple(map(_eval_b, b_list))
    last = rows[-1]
    t5 = vanderput_kl_transport_profile(min(10, top_b), max(2, min(10, top_b) // 2), a_val=5, c_val=1)
    transport_closes = (
        float(last["star_disc_over_box"]) < 0.25
        and float(last["max_box_ratio"]) < 1.25
        and float(last["pinsker_tv"]) * (1 << int(last["k"])) < 0.5
    )
    return {
        "mass_viols": sum(int(r["mass_viol"]) for r in rows),
        "fft_viols": sum(int(r["fft_viol"]) for r in rows),
        "flow_viols": sum(int(r["flow_viols"]) for r in rows),
        "haar_viols": sum(int(r["haar_viol"]) for r in rows),
        "kl_viols": sum(int(r["kl_viol"]) for r in rows),
        "pinsker_viols": sum(int(r["pinsker_viol"]) for r in rows),
        "f1a_sym_viols": sum(int(r["f1a_sym_viol"]) for r in rows),
        "f5_haar_viol": 0 if float(t5["haar_parseval_err"]) <= 1e-9 else 1,
        "last_b": int(last["B"]),
        "last_chi2": last["chi2"],
        "last_kl": last["kl"],
        "last_tv": last["tv"],
        "last_w1_2adic": last["w1_2adic"],
        "last_w1_arch": last["w1_arch"],
        "last_star_disc_over_box": last["star_disc_over_box"],
        "last_max_box_ratio": last["max_box_ratio"],
        "last_box_plus_sc": last["box_plus_sc"],
        "last_box_minus_sc": last["box_minus_sc"],
        "transport_closes": transport_closes,
        "rows": list(rows),
    }


def branching_percolation_and_mirror_break_audit(
    max_bits: int = 14,
) -> Dict[str, object]:
    """Audit 3: Everett-Terras shifts, `#568` mirror-break decorrelation, Cramér percolation, & Fano factors."""
    top_b = max(6, min(14, max_bits))
    b_list = tuple(range(6, top_b + 1, 2))
    maps = (
        ("3x+1", 3, 1),
        ("3x-1", 3, -1),
        ("3x+5", 3, 5),
        ("3x+13", 3, 13),
        ("5x+1", 5, 1),
    )

    def _eval_case(b_len: int, map_info: Tuple[str, int, int]) -> Dict[str, object]:
        label, a_v, c_v = map_info
        l_hor = 4 * b_len
        prof = branching_percolation_and_resultant_profile(b_len, l_hor, a_val=a_v, c_val=c_v, max_check_l=4)
        prows = prof["percolation_rows"]
        r_b = prows[0]
        r_2b = prows[1]
        r_4b = prows[3]
        return {
            "B": b_len,
            "map": label,
            "a": a_v,
            "c": c_v,
            "everett_shift_viols": int(prof["everett_shift_viols"]),
            "mirror_sum_viols": int(prof["mirror_sum_viols"]),
            "resultant_id_viols": int(prof["resultant_id_viols"]),
            "defect_cap_viols": int(prof["defect_cap_viols"]),
            "surv_b": int(prof["surv_b_cnt"]),
            "surv_2b": int(prof["surv_2b_cnt"]),
            "surv_4b": int(r_4b["emp_cnt"]),
            "emp_cram_b": round(float(r_b["emp_over_cramer"]), 4),
            "emp_cram_2b": round(float(r_2b["emp_over_cramer"]), 4),
            "emp_cram_4b": round(float(r_4b["emp_over_cramer"]), 4),
            "p_pos_2b": round(float(prof["p_pos_2b_given_b"]), 4),
            "p_neg_2b": round(float(prof["p_neg_2b_given_b"]), 4),
            "joint_indep": round(float(prof["joint_over_indep"]), 4),
            "fano_msb_2b": round(float(prof["fano_msb_2b"]), 4),
            "fano_lsb_2b": round(float(prof["fano_lsb_2b"]), 4),
            "min_sim_def_2b": round(float(prof["min_sim_def_2b"]), 5),
            "frac_sim_gt1": round(float(prof["frac_sim_def_gt1"]), 4),
            "frac_gcd_gt1": round(float(prof["frac_gcd_gt1"]), 4),
        }

    cases = tuple(product(b_list, maps))
    rows = tuple(map(lambda item: _eval_case(item[0], item[1]), cases))
    top_3p1 = tuple(r for r in rows if int(r["B"]) == top_b and r["map"] == "3x+1")[0]
    top_3m1 = tuple(r for r in rows if int(r["B"]) == top_b and r["map"] == "3x-1")[0]
    top_3p13 = tuple(r for r in rows if int(r["B"]) == top_b and r["map"] == "3x+13")[0]
    top_5p1 = tuple(r for r in rows if int(r["B"]) == top_b and r["map"] == "5x+1")[0]
    return {
        "everett_shift_viols": sum(int(r["everett_shift_viols"]) for r in rows),
        "mirror_sum_viols": sum(int(r["mirror_sum_viols"]) for r in rows),
        "resultant_id_viols": sum(int(r["resultant_id_viols"]) for r in rows),
        "defect_cap_viols": sum(int(r["defect_cap_viols"]) for r in rows),
        "last_b": top_b,
        "last_3p1_emp_cram_4b": top_3p1["emp_cram_4b"],
        "last_3m1_emp_cram_4b": top_3m1["emp_cram_4b"],
        "last_3p1_joint_indep": top_3p1["joint_over_indep" if False else "joint_indep"],
        "last_3p1_fano_msb": top_3p1["fano_msb_2b"],
        "last_3p1_fano_lsb": top_3p1["fano_lsb_2b"],
        "last_5p1_surv_4b": top_5p1["surv_4b"],
        "last_3p1_min_sim_def": top_3p1["min_sim_def_2b"],
        "last_3p13_frac_gcd_gt1": top_3p13["frac_gcd_gt1"],
        "rows": list(rows),
    }


def two_window_resultant_and_foil26_audit(
    max_foil_bits: int = 12,
) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & mandatory `Pattern #13` non-periodic multi-horizon check."""
    gate_26 = build_mod3_augmented_26_foil_gate()
    hyp_ge1 = ResultantPercolationHypothesis(require_sub_unit_defect=False)
    hyp_lt1 = ResultantPercolationHypothesis(require_sub_unit_defect=True)
    rep_ge1: FoilReport = gate_26.screen(hyp_ge1)
    rep_lt1: FoilReport = gate_26.screen(hyp_lt1)

    def _chk_foil_res(fc: FoilCase) -> Tuple[int, float]:
        orb = fc.build_orbit()
        if not orb.in_strict_ballot:
            return (0, 0.0)
        _l1, _m1, _wc1, _yl1, _ml, wc_l, _yl, res_ok, sim_def = _orbit_two_window_stats(orb)
        return (0 if res_ok else 1, sim_def)

    foil_res_rows = tuple(map(_chk_foil_res, gate_26.cases))
    foil_res_viols = sum(r[0] for r in foil_res_rows)

    top_b = max(8, min(12, max_foil_bits))
    lo_b = 1 << top_b
    hi_b = 1 << (top_b + 1)
    maps = (
        ("3x+1", ShortcutMap(3, 1)),
        ("3x-1", ShortcutMap(3, -1)),
        ("3x+5", ShortcutMap(3, 5)),
        ("3x+13", ShortcutMap(3, 13)),
    )
    horizons = (2 * top_b, 4 * top_b, 6 * top_b, 8 * top_b)

    def _scan_nonper(pair: Tuple[Tuple[str, ShortcutMap], int]) -> Dict[str, object]:
        (label, sm), l_hor = pair

        def _eval_seed(x0: int) -> Optional[Tuple[bool, bool, bool, float, int]]:
            orb = Orbit(sm, x0, l_hor)
            if not orb.in_strict_ballot:
                return None
            states = orb.states
            is_per = len(set(states)) < len(states)
            pass_ge1 = hyp_ge1.applies_at_shell(orb, top_b)
            pass_lt1 = hyp_lt1.applies_at_shell(orb, top_b)
            l1, _m1, wc_1, _yl1, _ml, wc_l, _yl, res_ok, sim_def = _orbit_two_window_stats(orb)
            wc_2_rem = wc_l - (sm.a ** (_ml - _m1)) * wc_1
            wc_2 = wc_2_rem >> l1
            g_12 = math.gcd(wc_1, wc_2)
            return (is_per, pass_ge1, pass_lt1, sim_def, g_12)

        all_res = tuple(filter(None, map(_eval_seed, range(lo_b + 1, hi_b, 2))))
        nonper = tuple(r for r in all_res if not r[0])
        np_cnt = len(nonper)
        np_pass_ge1 = sum(1 for r in nonper if r[1])
        np_pass_lt1 = sum(1 for r in nonper if r[2])
        min_sim = min((r[3] for r in nonper), default=0.0)
        frac_gcd_gt1 = (
            float(sum(1 for r in nonper if r[4] > 1)) / float(np_cnt) if np_cnt > 0 else 0.0
        )
        return {
            "B": top_b,
            "L": l_hor,
            "map": label,
            "ballot_surv": len(all_res),
            "nonper_cnt": np_cnt,
            "np_pass_ge1": np_pass_ge1,
            "np_pass_lt1": np_pass_lt1,
            "np_pass_frac": round(float(np_pass_ge1) / float(np_cnt), 5) if np_cnt > 0 else 0.0,
            "min_sim_def": round(min_sim, 5),
            "frac_gcd_gt1": round(frac_gcd_gt1, 4),
        }

    nonper_rows = tuple(map(_scan_nonper, product(maps, horizons)))
    l2b_3p1 = tuple(r for r in nonper_rows if int(r["L"]) == 2 * top_b and r["map"] == "3x+1")[0]
    l2b_3m1 = tuple(r for r in nonper_rows if int(r["L"]) == 2 * top_b and r["map"] == "3x-1")[0]
    l2b_3p5 = tuple(r for r in nonper_rows if int(r["L"]) == 2 * top_b and r["map"] == "3x+5")[0]
    l2b_3p13 = tuple(r for r in nonper_rows if int(r["L"]) == 2 * top_b and r["map"] == "3x+13")[0]

    # Mandatory `Pattern #13` honesty check: `rep_ge1` clears `26/26` periodic foils yet passes `100%` of non-periodic survivors;
    # `rep_lt1` passes zero non-periodic survivors AND also fails to exclude any actual `3x+1` orbit (`sim_def >= 1`).
    periodic_filter_only = (
        int(l2b_3p1["np_pass_ge1"]) > 0
        and int(l2b_3m1["np_pass_ge1"]) > 0
        and int(l2b_3p13["np_pass_ge1"]) > 0
    )
    return {
        "foil_res_viols": foil_res_viols,
        "foil26_ge1_verdict": rep_ge1.verdict.value,
        "foil26_ge1_killed": len(rep_ge1.killed_by),
        "foil26_lt1_verdict": rep_lt1.verdict.value,
        "foil26_lt1_killed": len(rep_lt1.killed_by),
        "last_b": top_b,
        "l2b_np_3p1": l2b_3p1["nonper_cnt"],
        "l2b_np_3m1": l2b_3m1["nonper_cnt"],
        "l2b_np_3p5": l2b_3p5["nonper_cnt"],
        "l2b_np_3p13": l2b_3p13["nonper_cnt"],
        "l2b_lt1_3p1": l2b_3p1["np_pass_lt1"],
        "l2b_min_sim_3p1": l2b_3p1["min_sim_def"],
        "l2b_min_sim_3m1": l2b_3m1["min_sim_def"],
        "l2b_min_sim_3p13": l2b_3p13["min_sim_def"],
        "periodic_filter_only": periodic_filter_only,
        "nonper_rows": list(nonper_rows),
    }


@dataclass(frozen=True)
class VdcVanderputPercolationConfig:
    """Configuration for Zero-Lean `DE-0232` sprint probe."""

    max_bits: int = 14
    max_tp_bits: int = 14
    max_perc_bits: int = 14
    max_foil_bits: int = 12
    seed: int = 0


class VdcVanderputPercolationProbe(BarrierSprintProbe):
    """Zero-Lean falsification probe testing van der Corput/Type-II, van der Put/KL/W1, percolation, & resultants."""

    @property
    def name(self) -> str:
        return "vdc_vanderput_percolation_probe"

    def run(self, config: VdcVanderputPercolationConfig) -> ProbeResult:
        cfg = config if isinstance(config, VdcVanderputPercolationConfig) else VdcVanderputPercolationConfig()
        a1 = vdc_vaughan_top_shell_audit(max_bits=cfg.max_bits)
        a2 = vanderput_kl_transport_audit(max_bits=cfg.max_tp_bits)
        a3 = branching_percolation_and_mirror_break_audit(max_bits=cfg.max_perc_bits)
        a4 = two_window_resultant_and_foil26_audit(max_foil_bits=cfg.max_foil_bits)
        _, foil2_sep = foil2_continuation_separation((6, 8, 10))

        exact_viols = (
            int(a1["top_id_viols"])
            + int(a1["phase_fac_viols"])
            + int(a1["mellin_top_viols"])
            + int(a1["vdc_ineq_viols"])
            + int(a1["conv_viols"])
            + int(a1["f1a_sym_viols"])
            + int(a1["f5_top_id_viol"])
            + int(a2["mass_viols"])
            + int(a2["fft_viols"])
            + int(a2["flow_viols"])
            + int(a2["haar_viols"])
            + int(a2["kl_viols"])
            + int(a2["pinsker_viols"])
            + int(a2["f1a_sym_viols"])
            + int(a2["f5_haar_viol"])
            + int(a3["everett_shift_viols"])
            + int(a3["mirror_sum_viols"])
            + int(a3["resultant_id_viols"])
            + int(a3["defect_cap_viols"])
            + int(a4["foil_res_viols"])
        )

        closes_front_i = bool(a1["vdc_or_type2_closes"]) or bool(a2["transport_closes"])
        closes_front_ii = (
            str(a4["foil26_ge1_verdict"]) == Verdict.PASSED.value
            and (not bool(a4["periodic_filter_only"]))
        )
        if exact_viols == 0 and foil2_sep and closes_front_i and closes_front_ii:
            verdict = Verdict.PASSED
            evidence_mode = "vdc_vanderput_and_percolation_cleared_wall1"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0232_vdc_type2_vanderput_fano_and_resultant_simdef_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "a1_top_id_viols": a1["top_id_viols"],
            "a1_phase_fac_viols": a1["phase_fac_viols"],
            "a1_mellin_top_viols": a1["mellin_top_viols"],
            "a1_vdc_ineq_viols": a1["vdc_ineq_viols"],
            "a1_conv_viols": a1["conv_viols"],
            "a1_f1a_sym_viols": a1["f1a_sym_viols"],
            "a1_last_b": a1["last_b"],
            "a1_last_half_vdc_over_cs": a1["last_half_vdc_over_cs"],
            "a1_last_half_vdc_over_main": a1["last_half_vdc_over_main"],
            "a1_last_half_type2_l4_over_main": a1["last_half_type2_l4_over_main"],
            "a1_last_half_type2_linf_over_main": a1["last_half_type2_linf_over_main"],
            "a1_last_half_r_mod3_ratio": a1["last_half_r_mod3_ratio"],
            "a1_last_qtr_vdc_over_main": a1["last_qtr_vdc_over_main"],
            "a2_mass_viols": a2["mass_viols"],
            "a2_fft_viols": a2["fft_viols"],
            "a2_flow_viols": a2["flow_viols"],
            "a2_haar_viols": a2["haar_viols"],
            "a2_kl_viols": a2["kl_viols"],
            "a2_pinsker_viols": a2["pinsker_viols"],
            "a2_f1a_sym_viols": a2["f1a_sym_viols"],
            "a2_last_b": a2["last_b"],
            "a2_last_chi2": a2["last_chi2"],
            "a2_last_kl": a2["last_kl"],
            "a2_last_tv": a2["last_tv"],
            "a2_last_w1_2adic": a2["last_w1_2adic"],
            "a2_last_w1_arch": a2["last_w1_arch"],
            "a2_last_star_disc_over_box": a2["last_star_disc_over_box"],
            "a2_last_max_box_ratio": a2["last_max_box_ratio"],
            "a2_last_box_plus_sc": a2["last_box_plus_sc"],
            "a2_last_box_minus_sc": a2["last_box_minus_sc"],
            "a3_everett_shift_viols": a3["everett_shift_viols"],
            "a3_mirror_sum_viols": a3["mirror_sum_viols"],
            "a3_resultant_id_viols": a3["resultant_id_viols"],
            "a3_defect_cap_viols": a3["defect_cap_viols"],
            "a3_last_b": a3["last_b"],
            "a3_last_3p1_emp_cram_4b": a3["last_3p1_emp_cram_4b"],
            "a3_last_3m1_emp_cram_4b": a3["last_3m1_emp_cram_4b"],
            "a3_last_3p1_joint_indep": a3["last_3p1_joint_indep"],
            "a3_last_3p1_fano_msb": a3["last_3p1_fano_msb"],
            "a3_last_3p1_fano_lsb": a3["last_3p1_fano_lsb"],
            "a3_last_3p1_min_sim_def": a3["last_3p1_min_sim_def"],
            "a4_foil_res_viols": a4["foil_res_viols"],
            "a4_foil26_ge1_verdict": a4["foil26_ge1_verdict"],
            "a4_foil26_ge1_killed": a4["foil26_ge1_killed"],
            "a4_foil26_lt1_verdict": a4["foil26_lt1_verdict"],
            "a4_foil26_lt1_killed": a4["foil26_lt1_killed"],
            "a4_last_b": a4["last_b"],
            "a4_l2b_np_3p1": a4["l2b_np_3p1"],
            "a4_l2b_np_3m1": a4["l2b_np_3m1"],
            "a4_l2b_np_3p5": a4["l2b_np_3p5"],
            "a4_l2b_np_3p13": a4["l2b_np_3p13"],
            "a4_l2b_lt1_3p1": a4["l2b_lt1_3p1"],
            "a4_l2b_min_sim_3p1": a4["l2b_min_sim_3p1"],
            "a4_l2b_min_sim_3m1": a4["l2b_min_sim_3m1"],
            "a4_l2b_min_sim_3p13": a4["l2b_min_sim_3p13"],
            "a4_periodic_filter_only": a4["periodic_filter_only"],
            "audit1": a1,
            "audit2": a2,
            "audit3": a3,
            "audit4": a4,
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=evidence_mode,
            seed=cfg.seed,
            metrics=metrics,
            witnesses=(
                (
                    {
                        "id": "DE-0232",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_last_half_vdc_over_main": a1["last_half_vdc_over_main"],
                        "a2_last_star_disc_over_box": a2["last_star_disc_over_box"],
                        "a4_foil26_ge1_verdict": a4["foil26_ge1_verdict"],
                        "a4_periodic_filter_only": a4["periodic_filter_only"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "ResultantPercolationHypothesis",
    "VdcVanderputPercolationConfig",
    "VdcVanderputPercolationProbe",
    "branching_percolation_and_mirror_break_audit",
    "two_window_resultant_and_foil26_audit",
    "vanderput_kl_transport_audit",
    "vdc_vaughan_top_shell_audit",
]


# APAF Bioinformatics | vdc_vanderput_percolation_sprint.py | Approved | 2026-12-19
