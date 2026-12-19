"""Wall 1 Mod-6 / A^2 Van der Corput, MSB KL/JS Tripling, & 3-Adic Shadow No-Wrap Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import chain, product
from typing import Dict, Optional, Tuple

from .foil_gate import (
    FoilCase,
    FoilReport,
    Hypothesis,
    build_mod3_augmented_26_foil_gate,
)
from .grid2d import CRAMER_TILT, foil2_continuation_separation
from .models import Orbit, ShortcutMap, Verdict
from .msb_shadow_ops import (
    mod6_vdc_a2_and_branch_overlap_profile,
    msb_kl_js_tripling_profile,
    three_adic_shadow_nowrap_profile,
)
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe

_P_TILT = CRAMER_TILT.p


def _orbit_shadow_stats(orbit: Orbit, shell_b: int) -> Tuple[int, int, int, int]:
    """Return `(qt0_viols, cap_viols, m_L, wc_L)` for `orbit` beyond horizon `shell_b + 2` loop-free."""
    l_tot = orbit.horizon
    a_val = orbit.map.a
    c_val = orbit.map.c
    word_bits = orbit.word.bits

    def _step(acc: Tuple[int, int, int, int], t_idx: int) -> Tuple[int, int, int, int]:
        m_cur, wc_cur, qt_v, cap_v = acc
        bit = (word_bits >> t_idx) & 1
        nxt_m = m_cur + bit
        nxt_wc = a_val * wc_cur + (1 << t_idx) if bit == 1 else wc_cur
        t1 = t_idx + 1
        if t1 >= shell_b + 2 and nxt_m >= 1:
            a_m = a_val ** nxt_m
            r_dir = (c_val * pow(2, -t1, a_m) * nxt_wc) % a_m
            qt_add = 1 if (abs(c_val) == 1 and orbit.states[t1] != r_dir) else 0
            cap_add = 1 if (2 * nxt_wc >= nxt_m * a_m) else 0
        else:
            qt_add = 0
            cap_add = 0
        return (nxt_m, nxt_wc, qt_v + qt_add, cap_v + cap_add)

    m_l, wc_l, qt0_viols, cap_viols = reduce(_step, range(l_tot), (0, 0, 0, 0))
    return qt0_viols, cap_viols, m_l, wc_l


@dataclass(frozen=True)
class AdelicShadowNoWrapHypothesis(Hypothesis):
    """Falsifiable hypothesis coupling `q_t = 0` shadow-lock with fixed-offset shell capacity."""

    require_non_return: bool = False

    @property
    def name(self) -> str:
        return "AdelicShadowNoWrapHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or orbit.horizon < max(21, shell_b + 3) or not orbit.in_strict_ballot:
            return False
        qt0_v, cap_v, m_l, wc_l = _orbit_shadow_stats(orbit, max(1, shell_b))
        if qt0_v != 0 or cap_v != 0 or wc_l <= 0:
            return False
        if self.require_non_return and not all(y_v > orbit.x0 for y_v in orbit.states[1:]):
            return False
        # For y_L < 3^{m_L} across x_0 >= 2^B and y_L = (3^{m_L} x_0 + c C_L)/2^L:
        # check non-homogeneous positive-c headroom abs(c) * C_L < (2^L - 2^{B+1}) * 3^{m_L}
        rhs = ((1 << orbit.horizon) - (1 << (max(1, shell_b) + 1))) * (3 ** m_l)
        return abs(orbit.map.c) * wc_l < max(0, rhs)

    def applies(self, orbit: Orbit) -> bool:
        return self.applies_at_shell(orbit, max(1, orbit.horizon // 21))


def mod6_vdc_a2_and_branch_overlap_audit(max_bits: int = 14) -> Dict[str, object]:
    """Audit 1: Mod-6 decimated Weyl differencing, iterated VdC `A^2`, & `T_0`/`T_1` overlap."""
    top_b = max(8, min(15, max_bits))
    b_list = tuple(range(8, top_b + 1, 2))
    pairs = tuple(
        chain(
            map(lambda b_v: (b_v, b_v // 2, "half"), b_list),
            map(lambda b_v: (b_v, max(2, min(b_v - 1, int(round(0.75 * b_v)))), "q3"), b_list),
        )
    )

    def _eval_pair(pair: Tuple[int, int, str]) -> Dict[str, object]:
        b_len, k_bits, mode_k = pair
        pp = mod6_vdc_a2_and_branch_overlap_profile(b_len, k_bits, a_val=3, c_val=1, p_val=_P_TILT)
        pm = mod6_vdc_a2_and_branch_overlap_profile(b_len, k_bits, a_val=3, c_val=-1, p_val=_P_TILT)
        top_id_viol = 0 if float(pp["top_id_err"]) <= 1e-11 else 1
        mod6_split_viol = 0 if float(pp["mod6_split_err"]) <= 1e-11 else 1
        f0_id_viol = 0 if float(pp["f0_id_err"]) <= 1e-11 else 1
        msb_conv_viol = 0 if float(pp["msb_conv_err"]) <= 1e-11 else 1
        branch_cross_viol = 0 if float(pp["branch_cross_err"]) <= 1e-11 else 1
        f1a_mod6_sym_viol = (
            0
            if abs(float(pp["vdc_mod6_over_main"]) - float(pm["vdc_mod6_over_main"])) <= 1e-11
            and abs(float(pp["vdc_a2_mod6_over_main"]) - float(pm["vdc_a2_mod6_over_main"])) <= 1e-11
            else 1
        )
        main_ik = float(pp["main_ik"])
        return {
            "B": b_len,
            "k": k_bits,
            "mode_k": mode_k,
            "top_id_viol": top_id_viol,
            "mod6_split_viol": mod6_split_viol,
            "f0_id_viol": f0_id_viol,
            "msb_conv_viol": msb_conv_viol,
            "branch_cross_viol": branch_cross_viol,
            "vdc_viol": int(pp["vdc_viols"]),
            "f1a_mod6_sym_viol": f1a_mod6_sym_viol,
            "full_r_mod3": round(float(pp["full_r_mod3"]), 5),
            "bare_r_mod3": round(float(pp["bare_r_mod3"]), 5),
            "delta_over_main": round(abs(float(pp["delta_top_phys"])) / main_ik, 5) if main_ik > 0.0 else 0.0,
            "cs_over_main": round(float(pp["cs_top"]) / main_ik, 5) if main_ik > 0.0 else 0.0,
            "vdc_a1_over_main": round(float(pp["vdc_a1_full_over_main"]), 5),
            "vdc_mod6_over_main": round(float(pp["vdc_mod6_over_main"]), 5),
            "vdc_mod6_over_cs": round(float(pp["vdc_mod6_over_cs"]), 5),
            "vdc_a2_full_over_main": round(float(pp["vdc_a2_full_over_main"]), 5),
            "vdc_a2_mod6_over_main": round(float(pp["vdc_a2_mod6_over_main"]), 5),
            "vdc_a2_sgn_mod6_over_main": round(float(pp["vdc_a2_sgn_mod6_over_main"]), 5),
            "branch_inner": round(float(pp["branch_inner"]), 5),
            "chi2_cur_msb": round(float(pp["chi2_cur_msb"]), 5),
        }

    rows = tuple(map(_eval_pair, pairs))
    half_rows = tuple(r for r in rows if r["mode_k"] == "half")
    q3_rows = tuple(r for r in rows if r["mode_k"] == "q3")
    last_half = half_rows[-1]
    last_q3 = q3_rows[-1]
    f5_b = min(10, top_b)
    p5 = mod6_vdc_a2_and_branch_overlap_profile(f5_b, max(2, f5_b // 2), a_val=5, c_val=1)
    closes_front_i_vdc = (
        float(last_q3["vdc_mod6_over_main"]) < 0.5
        or float(last_q3["vdc_a2_mod6_over_main"]) < 0.5
        or float(last_q3["vdc_a2_full_over_main"]) < 0.5
    )
    return {
        "top_id_viols": sum(int(r["top_id_viol"]) for r in rows),
        "mod6_split_viols": sum(int(r["mod6_split_viol"]) for r in rows),
        "f0_id_viols": sum(int(r["f0_id_viol"]) for r in rows),
        "msb_conv_viols": sum(int(r["msb_conv_viol"]) for r in rows),
        "branch_cross_viols": sum(int(r["branch_cross_viol"]) for r in rows),
        "vdc_viols": sum(int(r["vdc_viol"]) for r in rows),
        "f1a_mod6_sym_viols": sum(int(r["f1a_mod6_sym_viol"]) for r in rows),
        "f5_id_viol": 0 if float(p5["top_id_err"]) <= 1e-11 and float(p5["branch_cross_err"]) <= 1e-11 else 1,
        "last_b": int(last_half["B"]),
        "last_half_full_r_mod3": last_half["full_r_mod3"],
        "last_half_bare_r_mod3": last_half["bare_r_mod3"],
        "last_half_vdc_mod6_over_main": last_half["vdc_mod6_over_main"],
        "last_half_vdc_a2_mod6_over_main": last_half["vdc_a2_mod6_over_main"],
        "last_half_vdc_a2_full_over_main": last_half["vdc_a2_full_over_main"],
        "last_q3_vdc_mod6_over_main": last_q3["vdc_mod6_over_main"],
        "last_q3_vdc_a2_mod6_over_main": last_q3["vdc_a2_mod6_over_main"],
        "last_q3_vdc_a2_sgn_over_main": last_q3["vdc_a2_sgn_mod6_over_main"],
        "closes_front_i_vdc": closes_front_i_vdc,
        "rows": list(rows),
    }


def msb_kl_js_tripling_contraction_audit(max_msb_bits: int = 14) -> Dict[str, object]:
    """Audit 2: High-Bit MSB `KL`, Jensen-Shannon gain vs `x3` tripling cost, & `chi2` defect."""
    top_b = max(8, min(15, max_msb_bits))
    b_list = tuple(range(8, top_b + 1, 2))
    alphas = (0.50, 0.75, 0.85, 0.90)
    combos = tuple(product(b_list, alphas))

    def _eval_row(pair: Tuple[int, float]) -> Dict[str, object]:
        b_len, alpha = pair
        k_bits = max(2, min(b_len - 1, int(round(alpha * float(b_len)))))
        pp = msb_kl_js_tripling_profile(b_len, k_bits, a_val=3, c_val=1, p_val=_P_TILT)
        pm = msb_kl_js_tripling_profile(b_len, k_bits, a_val=3, c_val=-1, p_val=_P_TILT)
        return {
            "B": b_len,
            "alpha": round(alpha, 2),
            "k": k_bits,
            "f0_viol": 0 if float(pp["f0_id_err"]) <= 1e-11 else 1,
            "kl_js_viol": 0 if float(pp["kl_js_id_err"]) <= 1e-11 else 1,
            "chi2_viol": 0 if float(pp["chi2_id_err"]) <= 1e-11 else 1,
            "parseval_viol": 0 if float(pp["msb_parseval_err"]) <= 1e-10 else 1,
            "pinsker_viol": int(pp["msb_pinsker_viol"]),
            "kl_f0": round(float(pp["kl_f0"]), 5),
            "kl_f1": round(float(pp["kl_f1"]), 5),
            "kl_cur": round(float(pp["kl_cur"]), 5),
            "js_p": round(float(pp["js_p"]), 5),
            "tripling_cost": round(float(pp["tripling_cost"]), 5),
            "net_kl_delta": round(float(pp["net_kl_delta"]), 5),
            "js_over_cost": round(float(pp["js_over_cost"]), 5),
            "chi2_cur": round(float(pp["chi2_cur"]), 5),
            "l2_defect": round(float(pp["l2_defect"]), 5),
            "net_chi2_delta": round(float(pp["net_chi2_delta"]), 5),
            "int_kl": round(float(pp["int_kl"]), 5),
            "int_chi2": round(float(pp["int_chi2"]), 5),
            "max_box_ratio": round(float(pp["max_box_ratio"]), 4),
            "int_max_ratio": round(float(pp["int_max_ratio"]), 4),
            "box0_plus": round(float(pp["box0_ratio"]), 4),
            "boxlast_plus": round(float(pp["box_last_ratio"]), 4),
            "box0_minus": round(float(pm["box0_ratio"]), 4),
            "boxlast_minus": round(float(pm["box_last_ratio"]), 4),
        }

    rows = tuple(map(_eval_row, combos))
    a50 = tuple(r for r in rows if abs(float(r["alpha"]) - 0.50) < 1e-6)
    a75 = tuple(r for r in rows if abs(float(r["alpha"]) - 0.75) < 1e-6)
    a90 = tuple(r for r in rows if abs(float(r["alpha"]) - 0.90) < 1e-6)

    f5_b = min(10, top_b)
    p5 = msb_kl_js_tripling_profile(f5_b, max(2, f5_b // 2), a_val=5, c_val=1)
    f5_viol = (
        0
        if float(p5["kl_js_id_err"]) <= 1e-11 and float(p5["chi2_id_err"]) <= 1e-11 and int(p5["msb_pinsker_viol"]) == 0
        else 1
    )
    a90_chi2_decays = len(a90) >= 2 and all(
        float(a90[i + 1]["chi2_cur"]) < float(a90[i]["chi2_cur"]) for i in range(len(a90) - 1)
    )
    a90_net_kl_contraction = all(float(r["net_kl_delta"]) <= 0.0 for r in a90)
    return {
        "f0_viols": sum(int(r["f0_viol"]) for r in rows),
        "kl_js_viols": sum(int(r["kl_js_viol"]) for r in rows),
        "chi2_viols": sum(int(r["chi2_viol"]) for r in rows),
        "parseval_viols": sum(int(r["parseval_viol"]) for r in rows),
        "pinsker_viols": sum(int(r["pinsker_viol"]) for r in rows),
        "f5_viol": f5_viol,
        "last_b": int(a90[-1]["B"]),
        "a50_last_kl": a50[-1]["kl_cur"],
        "a50_last_chi2": a50[-1]["chi2_cur"],
        "a50_last_net_kl": a50[-1]["net_kl_delta"],
        "a75_last_kl": a75[-1]["kl_cur"],
        "a75_last_chi2": a75[-1]["chi2_cur"],
        "a75_last_net_kl": a75[-1]["net_kl_delta"],
        "a90_last_kl": a90[-1]["kl_cur"],
        "a90_last_chi2": a90[-1]["chi2_cur"],
        "a90_last_net_kl": a90[-1]["net_kl_delta"],
        "a90_last_js_over_cost": a90[-1]["js_over_cost"],
        "a90_last_int_kl": a90[-1]["int_kl"],
        "a90_last_int_chi2": a90[-1]["int_chi2"],
        "a90_last_box0_plus": a90[-1]["box0_plus"],
        "a90_last_box0_minus": a90[-1]["box0_minus"],
        "a90_last_boxlast_minus": a90[-1]["boxlast_minus"],
        "a90_chi2_decays": a90_chi2_decays,
        "a90_net_kl_contraction": a90_net_kl_contraction,
        "msb_closes": a90_chi2_decays and a90_net_kl_contraction,
        "rows": list(rows),
    }


def three_adic_shadow_nowrap_and_msb3_audit(max_shadow_bits: int = 12) -> Dict[str, object]:
    """Audit 3: `q_t = 0` shadow recurrence, `+1`/`-1` anti-correlation, & `C_L` MSB-3 lock."""
    top_b = max(6, min(13, max_shadow_bits))
    b_list = tuple(range(6, top_b + 1, 2))
    word_l = max(8, min(12, max_shadow_bits))

    def _eval_b(b_len: int) -> Dict[str, object]:
        l_len = 2 * b_len
        pp = three_adic_shadow_nowrap_profile(b_len, l_len, a_val=3, c_val=1, max_word_l=word_l)
        pm = three_adic_shadow_nowrap_profile(b_len, l_len, a_val=3, c_val=-1, max_word_l=word_l)
        p5 = three_adic_shadow_nowrap_profile(b_len, l_len, a_val=5, c_val=1, max_word_l=min(10, word_l))
        return {
            "B": b_len,
            "L": l_len,
            "word_l": word_l,
            "surv_p1": int(pp["survivor_count"]),
            "surv_m1": int(pm["survivor_count"]),
            "surv_5p1": int(p5["survivor_count"]),
            "qt0_viols": int(pp["qt0_viols"]) + int(pm["qt0_viols"]),
            "cap_viols": int(pp["ct_cap_viols"]) + int(pm["ct_cap_viols"]) + int(p5["ct_cap_viols"]),
            "step_viols": int(pp["shadow_step_viols"]) + int(pm["shadow_step_viols"]) + int(p5["shadow_step_viols"]),
            "ac_viols": int(pp["anticorr_viols"]) + int(pm["anticorr_viols"]),
            "n_words": int(pp["n_words"]),
            "p1_lock_d1": round(float(pp["lock_d1"]), 5),
            "p1_lock_d2": round(float(pp["lock_d2"]), 5),
            "p1_lock_d4": round(float(pp["lock_d4"]), 5),
            "m1_lock_d2": round(float(pm["lock_d2"]), 5),
            "m1_lock_d4": round(float(pm["lock_d4"]), 5),
            "p1_d4_over_16th": round(float(pp["lock_d4_over_16th"]), 4),
            "p1_msb3_kl": round(float(pp["msb3_kl"]), 5),
            "m1_msb3_kl": round(float(pm["msb3_kl"]), 5),
            "f5_msb3_kl": round(float(p5["msb3_kl"]), 5),
            "p1_msb3_chi2": round(float(pp["msb3_chi2"]), 5),
            "m1_msb3_chi2": round(float(pm["msb3_chi2"]), 5),
        }

    rows = tuple(map(_eval_b, b_list))
    last = rows[-1]
    return {
        "qt0_viols": sum(int(r["qt0_viols"]) for r in rows),
        "cap_viols": sum(int(r["cap_viols"]) for r in rows),
        "step_viols": sum(int(r["step_viols"]) for r in rows),
        "ac_viols": sum(int(r["ac_viols"]) for r in rows),
        "last_b": int(last["B"]),
        "word_l": word_l,
        "last_surv_p1": int(last["surv_p1"]),
        "last_surv_m1": int(last["surv_m1"]),
        "last_p1_lock_d1": last["p1_lock_d1"],
        "last_p1_lock_d2": last["p1_lock_d2"],
        "last_p1_lock_d4": last["p1_lock_d4"],
        "last_m1_lock_d4": last["m1_lock_d4"],
        "last_p1_d4_over_16th": last["p1_d4_over_16th"],
        "last_p1_msb3_kl": last["p1_msb3_kl"],
        "last_m1_msb3_kl": last["m1_msb3_kl"],
        "last_f5_msb3_kl": last["f5_msb3_kl"],
        "last_p1_msb3_chi2": last["p1_msb3_chi2"],
        "last_m1_msb3_chi2": last["m1_msb3_chi2"],
        "rows": list(rows),
    }


def _nonperiodic_shell_overlap(b_len: int) -> Tuple[Dict[str, object], ...]:
    """Scan `[2^B, 2^{B+1})` at `L = 2B..8B` for genuine non-periodic strict-ballot survivors."""
    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    horizons = (2 * b_len, 4 * b_len, 6 * b_len, 8 * b_len)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    h_bare = AdelicShadowNoWrapHypothesis(require_non_return=False)
    h_ret = AdelicShadowNoWrapHypothesis(require_non_return=True)

    def _eval_sys(sys_spec: Tuple[int, int, str]) -> Dict[str, object]:
        a_val, c_val, label = sys_spec
        smap = ShortcutMap(a_val, c_val)

        def _eval_h(l_tot: int) -> Tuple[int, int, int, int]:
            def _check_x(x_val: int) -> Tuple[int, int, int, int]:
                orb = Orbit(map=smap, x0=x_val, horizon=l_tot)
                if not orb.in_strict_ballot:
                    return (0, 0, 0, 0)
                is_per = 1 if (orb.states[-1] == x_val) else 0
                is_np = 1 - is_per
                pass_b = 1 if (is_np and h_bare.applies_at_shell(orb, b_len)) else 0
                pass_r = 1 if (is_np and h_ret.applies_at_shell(orb, b_len)) else 0
                return (is_np, is_per, pass_b, pass_r)

            res = tuple(map(_check_x, range(lo_seed, hi_seed, 2)))
            return (
                sum(r[0] for r in res),
                sum(r[1] for r in res),
                sum(r[2] for r in res),
                sum(r[3] for r in res),
            )

        h_rows = tuple(map(_eval_h, horizons))
        return {
            "system": label,
            "a": a_val,
            "c": c_val,
            "np_counts": [r[0] for r in h_rows],
            "per_counts": [r[1] for r in h_rows],
            "bare_np_pass": [r[2] for r in h_rows],
            "ret_np_pass": [r[3] for r in h_rows],
        }

    return tuple(map(_eval_sys, systems))


def adelic_shadow_foil26_and_nonperiodic_audit(max_foil_bits: int = 12) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & mandatory `Pattern #13` non-periodic honesty check."""
    gate = build_mod3_augmented_26_foil_gate()
    h_bare = AdelicShadowNoWrapHypothesis(require_non_return=False)
    h_ret = AdelicShadowNoWrapHypothesis(require_non_return=True)
    rep_bare = gate.screen(h_bare)
    rep_ret = gate.screen(h_ret)

    def _foil_qt_viol(fc: FoilCase) -> int:
        orb = fc.build_orbit()
        sh_b = fc.shell_B if fc.shell_B is not None else max(1, orb.x0.bit_length() - 1)
        qt0_v, cap_v, _ml, _wcl = _orbit_shadow_stats(orb, sh_b)
        qt_check = (qt0_v != 0) and (orb.x0 < (1 << (sh_b + 1)))
        return 1 if (orb.in_strict_ballot and orb.map.a == 3 and (qt_check or cap_v != 0)) else 0

    foil_shadow_viols = sum(map(_foil_qt_viol, gate.cases))

    scan_b = max(6, min(12, max_foil_bits))
    np_rows = _nonperiodic_shell_overlap(scan_b)
    row_3p1 = np_rows[0]
    row_3m1 = np_rows[1]
    row_3p5 = np_rows[2]
    row_3p13 = np_rows[3]

    # Pattern #13 honesty: does AdelicShadowNoWrapHypothesis kill periodic foils while still passing 100% of non-periodic survivors?
    per_only_bare = (
        rep_bare.verdict == Verdict.PASSED
        and int(row_3p1["np_counts"][0]) > 0
        and int(row_3p1["bare_np_pass"][0]) == int(row_3p1["np_counts"][0])
    )
    per_only_ret = (
        rep_ret.verdict == Verdict.PASSED
        and int(row_3p1["np_counts"][0]) > 0
        and int(row_3p1["ret_np_pass"][0]) == int(row_3p1["np_counts"][0])
    )
    _, foil2_sep = foil2_continuation_separation((6, 8))
    return {
        "foil_shadow_viols": foil_shadow_viols,
        "foil2_separated": foil2_sep,
        "bare_verdict": rep_bare.verdict.value,
        "bare_killed_count": len(rep_bare.killed_by),
        "bare_killed_ids": list(rep_bare.killed_by),
        "ret_verdict": rep_ret.verdict.value,
        "ret_killed_count": len(rep_ret.killed_by),
        "ret_killed_ids": list(rep_ret.killed_by),
        "scan_b": scan_b,
        "l2b_np_3p1": int(row_3p1["np_counts"][0]),
        "l2b_np_3m1": int(row_3m1["np_counts"][0]),
        "l2b_np_3p5": int(row_3p5["np_counts"][0]),
        "l2b_np_3p13": int(row_3p13["np_counts"][0]),
        "l2b_bare_pass_3p1": int(row_3p1["bare_np_pass"][0]),
        "l2b_ret_pass_3p1": int(row_3p1["ret_np_pass"][0]),
        "l4b_ret_pass_3p1": int(row_3p1["ret_np_pass"][1]),
        "periodic_filter_only": per_only_bare or per_only_ret,
        "nonperiodic_rows": list(np_rows),
    }


@dataclass(frozen=True)
class MsbVdcShadowConfig:
    """Configuration for Wall 1 Mod-6/A^2 VdC, MSB KL/JS, & 3-Adic Shadow Sprint."""

    max_bits: int = 14
    max_msb_bits: int = 14
    max_shadow_bits: int = 12
    max_foil_bits: int = 12
    seed: int = 42


class MsbVdcShadowProbe(BarrierSprintProbe):
    """Run all 4 Mod-6/A^2 VdC, High-Bit MSB KL/JS, & 3-adic Shadow No-Wrap audits."""

    name = "MsbVdcShadowProbe"

    def run(self, config: Optional[MsbVdcShadowConfig] = None) -> ProbeResult:
        cfg = config or MsbVdcShadowConfig()
        a1 = mod6_vdc_a2_and_branch_overlap_audit(max_bits=cfg.max_bits)
        a2 = msb_kl_js_tripling_contraction_audit(max_msb_bits=cfg.max_msb_bits)
        a3 = three_adic_shadow_nowrap_and_msb3_audit(max_shadow_bits=cfg.max_shadow_bits)
        a4 = adelic_shadow_foil26_and_nonperiodic_audit(max_foil_bits=cfg.max_foil_bits)

        exact_viols = (
            int(a1["top_id_viols"])
            + int(a1["mod6_split_viols"])
            + int(a1["f0_id_viols"])
            + int(a1["msb_conv_viols"])
            + int(a1["branch_cross_viols"])
            + int(a1["vdc_viols"])
            + int(a1["f1a_mod6_sym_viols"])
            + int(a1["f5_id_viol"])
            + int(a2["f0_viols"])
            + int(a2["kl_js_viols"])
            + int(a2["chi2_viols"])
            + int(a2["parseval_viols"])
            + int(a2["pinsker_viols"])
            + int(a2["f5_viol"])
            + int(a3["qt0_viols"])
            + int(a3["cap_viols"])
            + int(a3["step_viols"])
            + int(a3["ac_viols"])
            + int(a4["foil_shadow_viols"])
        )
        foil2_sep = bool(a4["foil2_separated"])
        closes_front_i = bool(a1["closes_front_i_vdc"]) or bool(a2["msb_closes"])
        closes_front_ii = (
            str(a4["ret_verdict"]) == Verdict.PASSED.value
            and (not bool(a4["periodic_filter_only"]))
        )

        if exact_viols == 0 and foil2_sep and (closes_front_i or closes_front_ii):
            verdict = Verdict.PASSED
            evidence_mode = "msb_kl_vdc_a2_or_shadow_cleared_wall1_gate"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0233_mod6_vdc_a2_msb_tripling_and_shadow_nonperiodic_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "a1_top_id_viols": a1["top_id_viols"],
            "a1_mod6_split_viols": a1["mod6_split_viols"],
            "a1_f0_id_viols": a1["f0_id_viols"],
            "a1_msb_conv_viols": a1["msb_conv_viols"],
            "a1_branch_cross_viols": a1["branch_cross_viols"],
            "a1_vdc_viols": a1["vdc_viols"],
            "a1_f1a_mod6_sym_viols": a1["f1a_mod6_sym_viols"],
            "a1_last_b": a1["last_b"],
            "a1_last_half_full_r_mod3": a1["last_half_full_r_mod3"],
            "a1_last_half_bare_r_mod3": a1["last_half_bare_r_mod3"],
            "a1_last_half_vdc_mod6_over_main": a1["last_half_vdc_mod6_over_main"],
            "a1_last_half_vdc_a2_mod6_over_main": a1["last_half_vdc_a2_mod6_over_main"],
            "a1_last_q3_vdc_mod6_over_main": a1["last_q3_vdc_mod6_over_main"],
            "a1_last_q3_vdc_a2_mod6_over_main": a1["last_q3_vdc_a2_mod6_over_main"],
            "a1_last_q3_vdc_a2_sgn_over_main": a1["last_q3_vdc_a2_sgn_over_main"],
            "a2_f0_viols": a2["f0_viols"],
            "a2_kl_js_viols": a2["kl_js_viols"],
            "a2_chi2_viols": a2["chi2_viols"],
            "a2_parseval_viols": a2["parseval_viols"],
            "a2_pinsker_viols": a2["pinsker_viols"],
            "a2_last_b": a2["last_b"],
            "a2_a50_last_kl": a2["a50_last_kl"],
            "a2_a50_last_chi2": a2["a50_last_chi2"],
            "a2_a75_last_kl": a2["a75_last_kl"],
            "a2_a90_last_kl": a2["a90_last_kl"],
            "a2_a90_last_chi2": a2["a90_last_chi2"],
            "a2_a90_last_net_kl": a2["a90_last_net_kl"],
            "a2_a90_last_js_over_cost": a2["a90_last_js_over_cost"],
            "a2_a90_last_int_kl": a2["a90_last_int_kl"],
            "a2_a90_last_box0_plus": a2["a90_last_box0_plus"],
            "a2_a90_last_box0_minus": a2["a90_last_box0_minus"],
            "a2_a90_last_boxlast_minus": a2["a90_last_boxlast_minus"],
            "a3_qt0_viols": a3["qt0_viols"],
            "a3_cap_viols": a3["cap_viols"],
            "a3_step_viols": a3["step_viols"],
            "a3_ac_viols": a3["ac_viols"],
            "a3_last_b": a3["last_b"],
            "a3_last_surv_p1": a3["last_surv_p1"],
            "a3_last_surv_m1": a3["last_surv_m1"],
            "a3_last_p1_lock_d2": a3["last_p1_lock_d2"],
            "a3_last_p1_lock_d4": a3["last_p1_lock_d4"],
            "a3_last_m1_lock_d4": a3["last_m1_lock_d4"],
            "a3_last_p1_d4_over_16th": a3["last_p1_d4_over_16th"],
            "a3_last_p1_msb3_kl": a3["last_p1_msb3_kl"],
            "a3_last_m1_msb3_kl": a3["last_m1_msb3_kl"],
            "a3_last_f5_msb3_kl": a3["last_f5_msb3_kl"],
            "a4_foil_shadow_viols": a4["foil_shadow_viols"],
            "a4_bare_verdict": a4["bare_verdict"],
            "a4_bare_killed_count": a4["bare_killed_count"],
            "a4_ret_verdict": a4["ret_verdict"],
            "a4_ret_killed_count": a4["ret_killed_count"],
            "a4_scan_b": a4["scan_b"],
            "a4_l2b_np_3p1": a4["l2b_np_3p1"],
            "a4_l2b_np_3m1": a4["l2b_np_3m1"],
            "a4_l2b_np_3p5": a4["l2b_np_3p5"],
            "a4_l2b_np_3p13": a4["l2b_np_3p13"],
            "a4_l2b_bare_pass_3p1": a4["l2b_bare_pass_3p1"],
            "a4_l2b_ret_pass_3p1": a4["l2b_ret_pass_3p1"],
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
                        "id": "DE-0233",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_last_q3_vdc_a2_mod6_over_main": a1["last_q3_vdc_a2_mod6_over_main"],
                        "a2_a90_last_net_kl": a2["a90_last_net_kl"],
                        "a4_ret_verdict": a4["ret_verdict"],
                        "a4_periodic_filter_only": a4["periodic_filter_only"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "AdelicShadowNoWrapHypothesis",
    "MsbVdcShadowConfig",
    "MsbVdcShadowProbe",
    "adelic_shadow_foil26_and_nonperiodic_audit",
    "mod6_vdc_a2_and_branch_overlap_audit",
    "msb_kl_js_tripling_contraction_audit",
    "three_adic_shadow_nowrap_and_msb3_audit",
]


# APAF Bioinformatics | msb_vdc_shadow_sprint.py | Approved | 2026-12-19
