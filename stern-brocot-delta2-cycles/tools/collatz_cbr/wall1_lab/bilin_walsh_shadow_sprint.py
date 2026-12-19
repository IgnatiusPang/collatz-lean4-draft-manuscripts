"""Wall 1 D-Step Bilinear Top-Shell, Pure-MSB Walsh-Hadamard, & X_t Shadow-Preimage Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import product
from typing import Dict, Optional, Tuple

from .bilin_walsh_ops import (
    dstep_bilinear_top_shell_profile,
    msb_walsh_hadamard_ballot_profile,
    shadow_preimage_stationarity_profile,
)
from .foil_gate import (
    FoilCase,
    Hypothesis,
    build_mod3_augmented_26_foil_gate,
)
from .grid2d import CRAMER_TILT, foil2_continuation_separation
from .models import Orbit, ShortcutMap, Verdict
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe

_P_TILT = CRAMER_TILT.p


def _orbit_shadow_preimage_stats(orbit: Orbit, shell_b: int) -> Tuple[int, int, int, int]:
    """Return `(div_viols, stat_viols, m_L, max_syr_v2)` beyond `shell_b + 2` loop-free."""
    l_tot = orbit.horizon
    a_val = orbit.map.a
    c_val = orbit.map.c
    word_bits = orbit.word.bits

    def _step(acc: Tuple[int, int, int, int, int], t_idx: int) -> Tuple[int, int, int, int, int]:
        m_cur, wc_cur, dv_v, st_v, max_v2 = acc
        bit = (word_bits >> t_idx) & 1
        nxt_m = m_cur + bit
        nxt_wc = (a_val * wc_cur + (1 << t_idx)) if bit == 1 else wc_cur
        y_cur = orbit.states[t_idx]
        if bit == 1:
            raw = a_val * y_cur + c_val
            v2_cur = ((raw & -raw).bit_length() - 1) if raw != 0 else max_v2
            nxt_v2 = max(max_v2, v2_cur)
        else:
            nxt_v2 = max_v2
        t1 = t_idx + 1
        if t1 >= shell_b + 2 and nxt_m >= 1:
            a_m = a_val ** nxt_m
            r_dir = (c_val * pow(2, -t1, a_m) * nxt_wc) % a_m
            num = (r_dir << t1) - (c_val * nxt_wc)
            dv_add = 0 if (num % a_m) == 0 else 1
            x_pre = num // a_m
            st_add = 0 if (x_pre == orbit.x0) else 1
        else:
            dv_add = 0
            st_add = 0
        return (nxt_m, nxt_wc, dv_v + dv_add, st_v + st_add, nxt_v2)

    m_l, _, div_viols, stat_viols, max_syr_v2 = reduce(_step, range(l_tot), (0, 0, 0, 0, 0))
    return div_viols, stat_viols, m_l, max_syr_v2


@dataclass(frozen=True)
class ShadowPreimageStationarityHypothesis(Hypothesis):
    """Falsifiable hypothesis coupling `X_t^(c)` stationarity with subcriticality & small `|c|`."""

    require_small_offset: bool = False
    max_offset_ratio: float = 0.5

    @property
    def name(self) -> str:
        return "ShadowPreimageStationarityHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or orbit.horizon < max(21, shell_b + 3) or not orbit.in_strict_ballot:
            return False
        if self.require_small_offset and float(abs(orbit.map.c)) >= self.max_offset_ratio * float(orbit.x0):
            return False
        div_v, stat_v, _m_l, _max_v2 = _orbit_shadow_preimage_stats(orbit, max(1, shell_b))
        return div_v == 0 and stat_v == 0

    def applies(self, orbit: Orbit) -> bool:
        return self.applies_at_shell(orbit, max(1, orbit.horizon // 21))


def dstep_bilinear_top_shell_audit(
    max_bits: int = 14,
    max_d: int = 4,
) -> Dict[str, object]:
    """Audit 1: `D`-step bilinear unrolling of `#593` `X_B(I_k)`, odd-phase parity, & op norm."""
    top_b = max(10, min(14, max_bits))
    b_vals = tuple(b for b in (10, 12, 14) if b <= top_b)
    if not b_vals:
        b_vals = (10,)
    d_lim = max(1, min(4, max_d))
    d_vals = tuple(range(1, d_lim + 1))
    k_specs = ("half", "q3", "bsub2")
    combos = tuple(product(b_vals, d_vals, k_specs))

    def _k_for(b_len: int, mode_k: str) -> int:
        if mode_k == "half":
            return b_len // 2
        if mode_k == "q3":
            return max(2, min(b_len - 1, (3 * b_len) // 4))
        return b_len - 2

    def _eval_combo(spec: Tuple[int, int, str]) -> Dict[str, object]:
        b_len, d_steps, mode_k = spec
        k_bits = _k_for(b_len, mode_k)
        pp = dstep_bilinear_top_shell_profile(b_len, k_bits, d_steps, a_val=3, c_val=1, p_val=_P_TILT)
        top_v = 0 if float(pp["top_id_err"]) <= 1e-11 else 1
        bil_v = 0 if float(pp["bilin_id_err"]) <= 1e-11 else 1
        odd_v = int(pp["odd_phase_viols"])
        f1a_v = 0
        if d_steps == d_lim and mode_k == "bsub2":
            pm = dstep_bilinear_top_shell_profile(b_len, k_bits, d_steps, a_val=3, c_val=-1, p_val=_P_TILT)
            if abs(float(pp["w_op_over_main"]) - float(pm["w_op_over_main"])) > 1e-11:
                f1a_v = 1
        return {
            "B": b_len,
            "D": d_steps,
            "k": k_bits,
            "mode_k": mode_k,
            "top_id_viol": top_v,
            "bilin_id_viol": bil_v,
            "odd_phase_viol": odd_v,
            "f1a_sym_viol": f1a_v,
            "tri_over_main": round(float(pp["tri_over_main"]), 5),
            "op_over_main": round(float(pp["op_over_main"]), 5),
            "w_op_over_main": round(float(pp["w_op_over_main"]), 5),
            "w_op_over_cs": round(float(pp["w_op_over_cs"]), 5),
            "diag_over_total": round(float(pp["diag_over_total"]), 5),
            "diag_cxl": round(float(pp["diag_cxl"]), 5),
            "offdiag_cxl": round(float(pp["offdiag_cxl"]), 5),
            "distinct_phi_ratio": round(float(pp["distinct_phi_ratio"]), 4),
            "max_phi_mult": int(pp["max_phi_mult"]),
        }

    rows = tuple(map(_eval_combo, combos))
    f5_b = min(10, top_b)
    p5 = dstep_bilinear_top_shell_profile(f5_b, f5_b - 2, min(2, d_lim), a_val=5, c_val=1)
    f5_id_viol = (
        0
        if float(p5["top_id_err"]) <= 1e-11
        and float(p5["bilin_id_err"]) <= 1e-11
        and int(p5["odd_phase_viols"]) == 0
        else 1
    )
    q3_last = [r for r in rows if r["B"] == b_vals[-1] and r["D"] == d_lim and r["mode_k"] == "q3"][0]
    b2_last = [r for r in rows if r["B"] == b_vals[-1] and r["D"] == d_lim and r["mode_k"] == "bsub2"][0]
    closes_front_i_bilin = float(b2_last["w_op_over_main"]) < 0.85 or float(b2_last["op_over_main"]) < 0.85
    return {
        "top_id_viols": sum(int(r["top_id_viol"]) for r in rows),
        "bilin_id_viols": sum(int(r["bilin_id_viol"]) for r in rows),
        "odd_phase_viols": sum(int(r["odd_phase_viol"]) for r in rows),
        "f1a_sym_viols": sum(int(r["f1a_sym_viol"]) for r in rows),
        "f5_id_viol": f5_id_viol,
        "last_b": int(b2_last["B"]),
        "last_d": int(b2_last["D"]),
        "last_q3_wop_over_main": q3_last["w_op_over_main"],
        "last_b2_wop_over_main": b2_last["w_op_over_main"],
        "last_b2_tri_over_main": b2_last["tri_over_main"],
        "last_b2_op_over_main": b2_last["op_over_main"],
        "last_b2_diag_over_total": b2_last["diag_over_total"],
        "last_b2_diag_cxl": b2_last["diag_cxl"],
        "last_b2_offdiag_cxl": b2_last["offdiag_cxl"],
        "last_b2_distinct_phi": b2_last["distinct_phi_ratio"],
        "last_b2_max_phi_mult": b2_last["max_phi_mult"],
        "closes_front_i_bilin": closes_front_i_bilin,
        "rows": [r for r in rows if r["D"] == d_lim or (r["B"] == b_vals[-1] and r["mode_k"] == "bsub2")],
    }


def msb_walsh_hadamard_ballot_audit(max_walsh_bits: int = 14) -> Dict[str, object]:
    """Audit 2: Pure-MSB Walsh-Hadamard spectrum & `DE-0187` reflection on Cramér + `C_B`."""
    top_b = max(8, min(14, max_walsh_bits))
    b_list = tuple(range(8, top_b + 1, 2))
    alphas = (0.50, 0.75, 0.90)
    combos = tuple(product(b_list, alphas))

    def _eval_row(pair: Tuple[int, float]) -> Dict[str, object]:
        b_len, alpha = pair
        k_bits = max(2, min(b_len - 1, int(round(alpha * float(b_len)))))
        pr = msb_walsh_hadamard_ballot_profile(
            b_len, k_bits, a_val=3, c_val=1, p_val=_P_TILT, include_ballot=True
        )
        cram_refl_v = 0 if float(pr["cram_refl_err"]) <= 1e-11 else 1
        bal_refl_v = 0 if float(pr["bal_refl_err"]) <= 1e-11 else 1
        ind_v = 0 if (float(pr["cram_ind_err"]) <= 1e-11 and float(pr["bal_ind_err"]) <= 1e-11) else 1
        par_v = 0 if (float(pr["cram_parseval_err"]) <= 1e-11 and float(pr["bal_parseval_err"]) <= 1e-11) else 1
        return {
            "B": b_len,
            "k": k_bits,
            "alpha": alpha,
            "n_bal": int(pr["n_bal"]),
            "bal_word_viol": int(pr["bal_word_viols"]),
            "cram_refl_viol": cram_refl_v,
            "bal_refl_viol": bal_refl_v,
            "ind_viol": ind_v,
            "parseval_viol": par_v,
            "cram_chi2": round(float(pr["cram_chi2_msb"]), 5),
            "bal_chi2": round(float(pr["bal_chi2_msb"]), 5),
            "cram_wh_l1": round(float(pr["cram_wh_l1_nz"]), 5),
            "bal_wh_l1": round(float(pr["bal_wh_l1_nz"]), 5),
            "cram_wh_max": round(float(pr["cram_wh_max_nz"]), 5),
            "bal_wh_max": round(float(pr["bal_wh_max_nz"]), 5),
            "arch_max": round(float(pr["arch_max_nz"]), 5),
            "bal_cxl": round(float(pr["bal_wh_cxl_ratio"]), 4),
            "bal_box0": round(float(pr["bal_box0"]), 4),
            "bal_boxlast_neg": round(float(pr["bal_boxlast_neg"]), 4),
            "bal_max_int": round(float(pr["bal_max_int"]), 4),
        }

    rows = tuple(map(_eval_row, combos))
    f5_b = min(10, top_b)
    p5 = msb_walsh_hadamard_ballot_profile(f5_b, max(2, int(round(0.75 * f5_b))), a_val=5, c_val=1, include_ballot=True)
    f5_viol = (
        0
        if int(p5["bal_word_viols"]) == 0
        and float(p5["bal_ind_err"]) <= 1e-11
        and float(p5["bal_parseval_err"]) <= 1e-11
        and float(p5["bal_refl_err"]) <= 1e-11
        else 1
    )
    a90_rows = [r for r in rows if abs(float(r["alpha"]) - 0.90) < 1e-9]
    last_a90 = a90_rows[-1]
    walsh_closes = (float(last_a90["bal_wh_l1"]) < 0.5) and (float(last_a90["bal_chi2"]) < float(a90_rows[0]["bal_chi2"]))
    return {
        "bal_word_viols": sum(int(r["bal_word_viol"]) for r in rows),
        "cram_refl_viols": sum(int(r["cram_refl_viol"]) for r in rows),
        "bal_refl_viols": sum(int(r["bal_refl_viol"]) for r in rows),
        "ind_viols": sum(int(r["ind_viol"]) for r in rows),
        "parseval_viols": sum(int(r["parseval_viol"]) for r in rows),
        "f5_viol": f5_viol,
        "last_b": int(last_a90["B"]),
        "last_a90_cram_chi2": last_a90["cram_chi2"],
        "last_a90_bal_chi2": last_a90["bal_chi2"],
        "last_a90_cram_wh_l1": last_a90["cram_wh_l1"],
        "last_a90_bal_wh_l1": last_a90["bal_wh_l1"],
        "last_a90_cram_wh_max": last_a90["cram_wh_max"],
        "last_a90_bal_wh_max": last_a90["bal_wh_max"],
        "last_a90_arch_max": last_a90["arch_max"],
        "last_a90_bal_cxl": last_a90["bal_cxl"],
        "last_a90_bal_box0": last_a90["bal_box0"],
        "last_a90_bal_boxlast_neg": last_a90["bal_boxlast_neg"],
        "last_a90_bal_max_int": last_a90["bal_max_int"],
        "walsh_closes": walsh_closes,
        "rows": list(rows),
    }


def shadow_preimage_stationarity_audit(max_shadow_bits: int = 12) -> Dict[str, object]:
    """Audit 3: Exact `X_t^(c)` Wall 1 equivalence, reflection, `+2^t` ejection, & Foil 3 escape."""
    top_b = max(6, min(12, max_shadow_bits))
    b_list = tuple(range(6, top_b + 1, 2))
    word_l = max(8, min(12, max_shadow_bits))

    def _eval_b(b_len: int) -> Dict[str, object]:
        l_hor = 2 * b_len
        pp = shadow_preimage_stationarity_profile(b_len, l_hor, a_val=3, c_val=1, max_tree_l=word_l)
        pm = shadow_preimage_stationarity_profile(b_len, l_hor, a_val=3, c_val=-1, max_tree_l=word_l)
        p5 = shadow_preimage_stationarity_profile(b_len, l_hor, a_val=5, c_val=1, max_tree_l=min(10, word_l))
        return {
            "B": b_len,
            "L": l_hor,
            "tree_l": int(pp["tree_l"]),
            "stat_viol": int(pp["stat_viols"]) + int(pm["stat_viols"]) + int(p5["stat_viols"]),
            "div_viol": int(pp["div_viols"]) + int(pm["div_viols"]) + int(p5["div_viols"]),
            "equiv_viol": int(pp["equiv_viols"]) + int(pm["equiv_viols"]) + int(p5["equiv_viols"]),
            "refl_viol": int(pp["refl_viols"]) + int(pm["refl_viols"]),
            "nz_r_viol": int(pp["nz_r_viols"]) + int(pm["nz_r_viols"]),
            "eject_viol": int(pp["eject_viols"]) + int(pm["eject_viols"]),
            "ghost_viol": int(pp["ghost_escape_viols"]) + int(pm["ghost_escape_viols"]) + int(p5["ghost_escape_viols"]),
            "p1_surv": int(pp["survivor_count"]),
            "m1_surv": int(pm["survivor_count"]),
            "f5_surv": int(p5["survivor_count"]),
            "p1_max_v2": int(pp["max_syr_v2"]),
            "p1_min_log2_l": round(float(pp["min_pos_log2_over_l"]), 5),
            "m1_min_log2_l": round(float(pm["min_pos_log2_over_l"]), 5),
            "p1_nonpos": int(pp["nonpos_count"]),
            "p1_hit_frac": round(float(pp["shell_hit_frac"]), 5),
            "p1_ghost_jump": round(float(pp["ghost_jump_frac"]), 4),
        }

    rows = tuple(map(_eval_b, b_list))
    last = rows[-1]
    return {
        "stat_viols": sum(int(r["stat_viol"]) for r in rows),
        "div_viols": sum(int(r["div_viol"]) for r in rows),
        "equiv_viols": sum(int(r["equiv_viol"]) for r in rows),
        "refl_viols": sum(int(r["refl_viol"]) for r in rows),
        "nz_r_viols": sum(int(r["nz_r_viol"]) for r in rows),
        "eject_viols": sum(int(r["eject_viol"]) for r in rows),
        "ghost_escape_viols": sum(int(r["ghost_viol"]) for r in rows),
        "last_b": int(last["B"]),
        "word_l": word_l,
        "last_p1_surv": int(last["p1_surv"]),
        "last_m1_surv": int(last["m1_surv"]),
        "last_f5_surv": int(last["f5_surv"]),
        "last_p1_max_v2": int(last["p1_max_v2"]),
        "last_p1_min_log2_l": last["p1_min_log2_l"],
        "last_m1_min_log2_l": last["m1_min_log2_l"],
        "last_p1_hit_frac": last["p1_hit_frac"],
        "last_p1_ghost_jump": last["p1_ghost_jump"],
        "rows": list(rows),
    }


def _nonperiodic_shell_scan(b_len: int) -> Tuple[Dict[str, object], ...]:
    """Scan `[2^B, 2^{B+1})` at `L = 2B..8B` for genuine non-periodic strict-ballot survivors."""
    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    horizons = (2 * b_len, 4 * b_len, 6 * b_len, 8 * b_len)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    h_bare = ShadowPreimageStationarityHypothesis(require_small_offset=False)
    h_small = ShadowPreimageStationarityHypothesis(require_small_offset=True)

    def _eval_sys(sys_spec: Tuple[int, int, str]) -> Dict[str, object]:
        a_val, c_val, label = sys_spec
        smap = ShortcutMap(a_val, c_val)

        def _eval_h(l_tot: int) -> Tuple[int, int, int, int, int]:
            def _check_x(x_val: int) -> Tuple[int, int, int, int, int]:
                orb = Orbit(map=smap, x0=x_val, horizon=l_tot)
                if not orb.in_strict_ballot:
                    return (0, 0, 0, 0, 0)
                is_per = 1 if (orb.states[-1] == x_val) else 0
                is_np = 1 - is_per
                pass_b = 1 if (is_np and h_bare.applies_at_shell(orb, b_len)) else 0
                pass_s = 1 if (is_np and h_small.applies_at_shell(orb, b_len)) else 0
                _, _, _, mv2 = _orbit_shadow_preimage_stats(orb, b_len)
                return (is_np, is_per, pass_b, pass_s, mv2 if is_np else 0)

            res = tuple(map(_check_x, range(lo_seed, hi_seed, 2)))
            return (
                sum(r[0] for r in res),
                sum(r[1] for r in res),
                sum(r[2] for r in res),
                sum(r[3] for r in res),
                max((r[4] for r in res), default=0),
            )

        h_rows = tuple(map(_eval_h, horizons))
        return {
            "system": label,
            "a": a_val,
            "c": c_val,
            "np_counts": [r[0] for r in h_rows],
            "per_counts": [r[1] for r in h_rows],
            "bare_np_pass": [r[2] for r in h_rows],
            "small_c_np_pass": [r[3] for r in h_rows],
            "max_syr_v2": max((r[4] for r in h_rows), default=0),
        }

    return tuple(map(_eval_sys, systems))


def shadow_preimage_foil26_and_syracuse_audit(max_foil_bits: int = 12) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & `Pattern #13`/`#14` non-periodic Syracuse audit."""
    gate = build_mod3_augmented_26_foil_gate()
    h_bare = ShadowPreimageStationarityHypothesis(require_small_offset=False)
    h_small = ShadowPreimageStationarityHypothesis(require_small_offset=True)
    rep_bare = gate.screen(h_bare)
    rep_small = gate.screen(h_small)

    def _foil_div_viol(fc: FoilCase) -> int:
        orb = fc.build_orbit()
        sh_b = fc.shell_B if fc.shell_B is not None else max(1, orb.x0.bit_length() - 1)
        div_v, _stat_v, _ml, _mv2 = _orbit_shadow_preimage_stats(orb, sh_b)
        return 1 if div_v != 0 else 0

    foil_div_viols = sum(map(_foil_div_viol, gate.cases))

    scan_b = max(6, min(12, max_foil_bits))
    np_rows = _nonperiodic_shell_scan(scan_b)
    row_3p1 = np_rows[0]
    row_3m1 = np_rows[1]
    row_3p5 = np_rows[2]
    row_3p13 = np_rows[3]

    per_only_bare = (
        rep_bare.verdict == Verdict.PASSED
        and int(row_3p1["np_counts"][0]) > 0
        and int(row_3p1["bare_np_pass"][0]) == int(row_3p1["np_counts"][0])
    )
    per_only_small = (
        rep_small.verdict == Verdict.PASSED
        and int(row_3p1["np_counts"][0]) > 0
        and int(row_3p1["small_c_np_pass"][0]) == int(row_3p1["np_counts"][0])
    )
    _, foil2_sep = foil2_continuation_separation((6, 8))
    return {
        "foil_div_viols": foil_div_viols,
        "foil2_separated": foil2_sep,
        "bare_verdict": rep_bare.verdict.value,
        "bare_killed_count": len(rep_bare.killed_by),
        "bare_killed_ids": list(rep_bare.killed_by),
        "small_c_verdict": rep_small.verdict.value,
        "small_c_killed_count": len(rep_small.killed_by),
        "small_c_killed_ids": list(rep_small.killed_by),
        "scan_b": scan_b,
        "l2b_np_3p1": int(row_3p1["np_counts"][0]),
        "l2b_np_3m1": int(row_3m1["np_counts"][0]),
        "l2b_np_3p5": int(row_3p5["np_counts"][0]),
        "l2b_np_3p13": int(row_3p13["np_counts"][0]),
        "l2b_bare_pass_3p1": int(row_3p1["bare_np_pass"][0]),
        "l2b_small_c_pass_3p1": int(row_3p1["small_c_np_pass"][0]),
        "syr_v2_3p1": int(row_3p1["max_syr_v2"]),
        "syr_v2_3m1": int(row_3m1["max_syr_v2"]),
        "periodic_filter_only": per_only_bare or per_only_small,
        "nonperiodic_rows": list(np_rows),
    }


@dataclass(frozen=True)
class BilinWalshShadowConfig:
    """Configuration for D-step Bilinear, MSB Walsh-Hadamard, & X_t Shadow-Preimage Sprint."""

    max_bits: int = 14
    max_d: int = 4
    max_walsh_bits: int = 14
    max_shadow_bits: int = 12
    max_foil_bits: int = 12
    seed: int = 20261219


class BilinWalshShadowProbe(BarrierSprintProbe):
    """Run all 4 D-step Bilinear, MSB Walsh-Hadamard, & X_t Shadow-Preimage audits."""

    name = "BilinWalshShadowProbe"

    def run(self, config: Optional[BilinWalshShadowConfig] = None) -> ProbeResult:
        cfg = config or BilinWalshShadowConfig()
        a1 = dstep_bilinear_top_shell_audit(max_bits=cfg.max_bits, max_d=cfg.max_d)
        a2 = msb_walsh_hadamard_ballot_audit(max_walsh_bits=cfg.max_walsh_bits)
        a3 = shadow_preimage_stationarity_audit(max_shadow_bits=cfg.max_shadow_bits)
        a4 = shadow_preimage_foil26_and_syracuse_audit(max_foil_bits=cfg.max_foil_bits)

        exact_viols = (
            int(a1["top_id_viols"])
            + int(a1["bilin_id_viols"])
            + int(a1["odd_phase_viols"])
            + int(a1["f1a_sym_viols"])
            + int(a1["f5_id_viol"])
            + int(a2["bal_word_viols"])
            + int(a2["cram_refl_viols"])
            + int(a2["bal_refl_viols"])
            + int(a2["ind_viols"])
            + int(a2["parseval_viols"])
            + int(a2["f5_viol"])
            + int(a3["stat_viols"])
            + int(a3["div_viols"])
            + int(a3["equiv_viols"])
            + int(a3["refl_viols"])
            + int(a3["nz_r_viols"])
            + int(a3["eject_viols"])
            + int(a3["ghost_escape_viols"])
            + int(a4["foil_div_viols"])
        )
        foil2_sep = bool(a4["foil2_separated"])
        closes_front_i = bool(a1["closes_front_i_bilin"]) or bool(a2["walsh_closes"])
        closes_front_ii = (
            str(a4["small_c_verdict"]) == Verdict.PASSED.value
            and (not bool(a4["periodic_filter_only"]))
        )

        if exact_viols == 0 and foil2_sep and (closes_front_i or closes_front_ii):
            verdict = Verdict.PASSED
            evidence_mode = "bilin_walsh_or_shadow_preimage_cleared_wall1_gate"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0234_dstep_bilinear_walsh_l1_and_shadow_preimage_foil_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "a1_top_id_viols": a1["top_id_viols"],
            "a1_bilin_id_viols": a1["bilin_id_viols"],
            "a1_odd_phase_viols": a1["odd_phase_viols"],
            "a1_f1a_sym_viols": a1["f1a_sym_viols"],
            "a1_last_b": a1["last_b"],
            "a1_last_d": a1["last_d"],
            "a1_last_q3_wop_over_main": a1["last_q3_wop_over_main"],
            "a1_last_b2_wop_over_main": a1["last_b2_wop_over_main"],
            "a1_last_b2_tri_over_main": a1["last_b2_tri_over_main"],
            "a1_last_b2_op_over_main": a1["last_b2_op_over_main"],
            "a1_last_b2_diag_over_total": a1["last_b2_diag_over_total"],
            "a1_last_b2_diag_cxl": a1["last_b2_diag_cxl"],
            "a1_last_b2_offdiag_cxl": a1["last_b2_offdiag_cxl"],
            "a1_last_b2_distinct_phi": a1["last_b2_distinct_phi"],
            "a1_last_b2_max_phi_mult": a1["last_b2_max_phi_mult"],
            "a2_bal_word_viols": a2["bal_word_viols"],
            "a2_cram_refl_viols": a2["cram_refl_viols"],
            "a2_bal_refl_viols": a2["bal_refl_viols"],
            "a2_ind_viols": a2["ind_viols"],
            "a2_parseval_viols": a2["parseval_viols"],
            "a2_last_b": a2["last_b"],
            "a2_last_a90_cram_chi2": a2["last_a90_cram_chi2"],
            "a2_last_a90_bal_chi2": a2["last_a90_bal_chi2"],
            "a2_last_a90_cram_wh_l1": a2["last_a90_cram_wh_l1"],
            "a2_last_a90_bal_wh_l1": a2["last_a90_bal_wh_l1"],
            "a2_last_a90_cram_wh_max": a2["last_a90_cram_wh_max"],
            "a2_last_a90_bal_wh_max": a2["last_a90_bal_wh_max"],
            "a2_last_a90_arch_max": a2["last_a90_arch_max"],
            "a2_last_a90_bal_cxl": a2["last_a90_bal_cxl"],
            "a2_last_a90_bal_box0": a2["last_a90_bal_box0"],
            "a2_last_a90_bal_boxlast_neg": a2["last_a90_bal_boxlast_neg"],
            "a2_last_a90_bal_max_int": a2["last_a90_bal_max_int"],
            "a3_stat_viols": a3["stat_viols"],
            "a3_div_viols": a3["div_viols"],
            "a3_equiv_viols": a3["equiv_viols"],
            "a3_refl_viols": a3["refl_viols"],
            "a3_nz_r_viols": a3["nz_r_viols"],
            "a3_eject_viols": a3["eject_viols"],
            "a3_ghost_escape_viols": a3["ghost_escape_viols"],
            "a3_last_b": a3["last_b"],
            "a3_word_l": a3["word_l"],
            "a3_last_p1_surv": a3["last_p1_surv"],
            "a3_last_p1_max_v2": a3["last_p1_max_v2"],
            "a3_last_p1_min_log2_l": a3["last_p1_min_log2_l"],
            "a3_last_m1_min_log2_l": a3["last_m1_min_log2_l"],
            "a3_last_p1_hit_frac": a3["last_p1_hit_frac"],
            "a3_last_p1_ghost_jump": a3["last_p1_ghost_jump"],
            "a4_foil_div_viols": a4["foil_div_viols"],
            "a4_bare_verdict": a4["bare_verdict"],
            "a4_bare_killed_count": a4["bare_killed_count"],
            "a4_small_c_verdict": a4["small_c_verdict"],
            "a4_small_c_killed_count": a4["small_c_killed_count"],
            "a4_scan_b": a4["scan_b"],
            "a4_l2b_np_3p1": a4["l2b_np_3p1"],
            "a4_l2b_np_3m1": a4["l2b_np_3m1"],
            "a4_l2b_np_3p5": a4["l2b_np_3p5"],
            "a4_l2b_np_3p13": a4["l2b_np_3p13"],
            "a4_syr_v2_3p1": a4["syr_v2_3p1"],
            "a4_syr_v2_3m1": a4["syr_v2_3m1"],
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
                        "id": "DE-0234",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_last_b2_wop_over_main": a1["last_b2_wop_over_main"],
                        "a2_last_a90_bal_wh_l1": a2["last_a90_bal_wh_l1"],
                        "a3_last_p1_min_log2_l": a3["last_p1_min_log2_l"],
                        "a4_small_c_verdict": a4["small_c_verdict"],
                        "a4_periodic_filter_only": a4["periodic_filter_only"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "BilinWalshShadowConfig",
    "BilinWalshShadowProbe",
    "ShadowPreimageStationarityHypothesis",
    "dstep_bilinear_top_shell_audit",
    "msb_walsh_hadamard_ballot_audit",
    "shadow_preimage_foil26_and_syracuse_audit",
    "shadow_preimage_stationarity_audit",
]


# APAF Bioinformatics | bilin_walsh_shadow_sprint.py | Approved | 2026-12-19
