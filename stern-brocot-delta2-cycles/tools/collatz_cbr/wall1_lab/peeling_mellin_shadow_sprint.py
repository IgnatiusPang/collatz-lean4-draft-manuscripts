"""Wall 1 1-Branch Peeling, Top-Mellin Holder/Burgess, & Shadow Record-Floor Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import product
import math
from typing import Dict, Optional, Tuple

from .foil_gate import (
    FoilCase,
    Hypothesis,
    build_mod3_augmented_26_foil_gate,
)
from .grid2d import LOG2_DIV_LOG3, foil2_continuation_separation
from .models import Orbit, ShortcutMap, Verdict
from .peeling_mellin_ops import (
    mellin_top_holder_burgess_profile,
    shadow_record_floor_and_boundary_profile,
    top_conductor_peeling_profile,
)
from .probes import Probe, ProbeResult
from .sprint_framework import BarrierSprintProbe, mode_k_selector


def _digits_base3(n_val: int) -> int:
    """Return exact base-3 digit count of non-negative integer `n_val` loop-free."""
    if n_val <= 0:
        return 0
    mant, exp_2 = math.frexp(float(n_val))
    log_n = (float(exp_2) * math.log(2.0)) + math.log(mant)
    est = max(1, int(log_n / math.log(3.0)) + 1)
    if n_val < (3 ** (est - 1)):
        return est - 1
    if n_val >= (3 ** est):
        return est + 1
    return est


def _orbit_shadow_leading_zero_stats(orbit: Orbit, shell_b: int) -> Tuple[int, int, int, int, int, int]:
    """Return `(div_viols, stat_viols, m_L, r_last, z3_last, max_syr_v2)` beyond `shell_b + 2`."""
    l_tot = orbit.horizon
    a_val = orbit.map.a
    c_val = orbit.map.c
    word_bits = orbit.word.bits

    def _step(acc: Tuple[int, int, int, int, int, int], t_idx: int) -> Tuple[int, int, int, int, int, int]:
        m_cur, wc_cur, dv_v, st_v, r_prev, max_v2 = acc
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
        if nxt_m >= 1:
            a_m = a_val ** nxt_m
            r_dir = (c_val * pow(2, -t1, a_m) * nxt_wc) % a_m
            if t1 >= shell_b + 2:
                num = (r_dir << t1) - (c_val * nxt_wc)
                dv_add = 0 if (num % a_m) == 0 else 1
                x_pre = num // a_m
                st_add = 0 if (x_pre == orbit.x0) else 1
            else:
                dv_add = 0
                st_add = 0
        else:
            r_dir = 0
            dv_add = 0
            st_add = 0
        return nxt_m, nxt_wc, dv_v + dv_add, st_v + st_add, r_dir, nxt_v2

    m_l, _, div_viols, stat_viols, r_last, max_syr_v2 = reduce(
        _step, range(l_tot), (0, 0, 0, 0, 0, 0)
    )
    z3_last = m_l - _digits_base3(r_last)
    return div_viols, stat_viols, m_l, r_last, z3_last, max_syr_v2


@dataclass(frozen=True)
class ShadowLeadingZeroFloorHypothesis(Hypothesis):
    """Falsifiable hypothesis coupling `X_t^(c)` stationarity, base-3 leading zeros, & non-attractor floor."""

    require_unit_pos_c: bool = False
    min_leading_zero_slack: int = 2

    @property
    def name(self) -> str:
        return "ShadowLeadingZeroFloorHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or orbit.horizon < max(21, shell_b + 3) or not orbit.in_strict_ballot:
            return False
        if self.require_unit_pos_c and orbit.map.c != 1:
            return False
        eff_b = max(1, shell_b)
        div_v, stat_v, m_l, r_last, z3_last, _ = _orbit_shadow_leading_zero_stats(orbit, eff_b)
        if div_v != 0 or stat_v != 0:
            return False
        theory_z = max(
            0,
            int(math.floor(float(max(0, orbit.horizon - eff_b - self.min_leading_zero_slack)) * LOG2_DIV_LOG3)),
        )
        if z3_last < theory_z:
            return False
        if orbit.x0 < (1 << eff_b) and r_last <= (abs(orbit.map.c) * m_l):
            return False
        return True

    def applies(self, orbit: Orbit) -> bool:
        return self.applies_at_shell(orbit, max(1, orbit.horizon // 21))



def _k_for_mode(b_len: int, mode_k: str) -> int:
    """Map target-window mode (`half`, `q3`, `bsub2`) to window bit-width `k < b_len`."""
    return mode_k_selector(b_len, mode_k, clamp=True)


def top_conductor_peeling_audit(
    max_bits: int = 14,
    max_d: int = 6,
) -> Dict[str, object]:
    """Audit 1: 1-branch `D`-term peeling of `delta_B`, mod-`a^j` phase freeze, & `#593` comparison."""
    top_b = max(10, min(14, max_bits))
    b_vals = tuple(b for b in (10, 12, 14) if b <= top_b)
    if not b_vals:
        b_vals = (10,)
    d_lim = max(1, min(6, max_d))
    d_vals = tuple(range(1, d_lim + 1))
    k_specs = ("half", "q3", "bsub2")
    combos = tuple(product(b_vals, d_vals, k_specs))

    def _eval_combo(triple: Tuple[int, int, str]) -> Tuple[Tuple[int, int, str], Dict[str, object]]:
        b_len, d_val, k_mode = triple
        d_use = min(d_val, b_len - 2)
        prof = top_conductor_peeling_profile(b_len, d_use, _k_for_mode(b_len, k_mode), a_val=3, c_val=1)
        return triple, prof

    rows = dict(map(_eval_combo, combos))
    peel_id_viols = sum(1 for row in rows.values() if float(row["peel_id_err"]) > 1e-10)
    f1a_sym_viols = sum(1 for row in rows.values() if float(row["f1a_sym_err"]) > 1e-10)
    mod_aj_cap_viols = sum(int(row["mod_aj_cap_viol"]) for row in rows.values())

    f2_b = b_vals[0]
    f2_prof = top_conductor_peeling_profile(f2_b, min(d_lim, 3), _k_for_mode(f2_b, "bsub2"), a_val=5, c_val=1)
    f5_id_viol = 1 if (float(f2_prof["peel_id_err"]) > 1e-10 or int(f2_prof["mod_aj_cap_viol"]) != 0) else 0

    last_b = b_vals[-1]
    last_d = min(d_lim, last_b - 2)
    rep_bsub2 = rows[(last_b, last_d, "bsub2")]
    rep_q3 = rows[(last_b, last_d, "q3")]
    rep_half = rows[(last_b, last_d, "half")]
    rep_d1 = rows[(last_b, 1, "bsub2")]
    d_ladder = {
        str(d_v): float(rows[(last_b, d_v, "bsub2")]["peel_tri_over_main"])
        for d_v in d_vals
        if (last_b, d_v, "bsub2") in rows
    }
    peeling_closes = (
        float(rep_bsub2["peel_tri_over_main"]) < 1.0
        and float(rep_bsub2["peel_tri_over_main"]) < float(rep_bsub2["top_cs_over_main"])
    )

    return {
        "b_vals": list(b_vals),
        "d_vals": list(d_vals),
        "peel_id_viols": peel_id_viols,
        "f1a_sym_viols": f1a_sym_viols,
        "mod_aj_cap_viols": mod_aj_cap_viols,
        "f5_id_viol": f5_id_viol,
        "last_b": last_b,
        "last_d": last_d,
        "d_ladder_bsub2": d_ladder,
        "last_d1_peel_over_main": float(rep_d1["peel_tri_over_main"]),
        "last_half_peel_over_main": float(rep_half["peel_tri_over_main"]),
        "last_q3_peel_over_main": float(rep_q3["peel_tri_over_main"]),
        "last_b2_peel_over_main": float(rep_bsub2["peel_tri_over_main"]),
        "last_b2_signed_over_main": float(rep_bsub2["signed_over_main"]),
        "last_b2_top_cs_over_main": float(rep_bsub2["top_cs_over_main"]),
        "last_b2_peel_over_cs": float(rep_bsub2["peel_tri_over_cs"]),
        "last_b2_tail_over_main": float(rep_bsub2["tail_over_main"]),
        "last_b2_u0_share_t1": float(rep_bsub2["u0_share_t1"]),
        "last_b2_mod3_cancel": float(rep_bsub2["mod_a_class_cancel_ratio"]),
        "last_b2_mod_aj_phase_err": float(rep_bsub2["mod_aj_max_phase_err"]),
        "f5_peel_over_main": float(f2_prof["peel_tri_over_main"]),
        "peeling_closes": peeling_closes,
    }


def mellin_top_holder_burgess_audit(
    max_bits: int = 14,
    max_ballot_bits: int = 12,
) -> Dict[str, object]:
    """Audit 2: Multiplicative `Top_B` Mellin `L^p x L^{p'}` Hölder ladder & Gauss-sum delocalisation."""
    top_b = max(8, min(14, max_bits))
    b_vals = tuple(b for b in (8, 10, 12, 14) if b <= top_b)
    if not b_vals:
        b_vals = (8,)
    k_specs = ("half", "q3", "bsub2")
    combos = tuple(product(b_vals, k_specs))
    bal_cap = max(8, min(12, max_ballot_bits))

    def _eval_combo(pair: Tuple[int, str]) -> Tuple[Tuple[int, str], Dict[str, object]]:
        b_len, k_mode = pair
        inc_bal = (k_mode == "bsub2") and (b_len <= bal_cap)
        prof = mellin_top_holder_burgess_profile(
            b_len, _k_for_mode(b_len, k_mode), a_val=3, c_val=1, include_ballot=inc_bal
        )
        return pair, prof

    rows = dict(map(_eval_combo, combos))
    parseval_viols = sum(1 for row in rows.values() if float(row["mellin_top_parseval_err"]) > 1e-10)
    inner_viols = sum(1 for row in rows.values() if float(row["mellin_inner_err"]) > 1e-10)
    gauss_mod_viols = sum(1 for row in rows.values() if float(row["gauss_mod_err"]) > 1e-10)
    gauss_trans_viols = sum(1 for row in rows.values() if float(row["gauss_transfer_err"]) > 1e-9)
    f1a_mellin_viols = sum(1 for row in rows.values() if float(row["f1a_mellin_sym_err"]) > 1e-10)
    bal_viols = sum(int(row["bal_viols"]) for row in rows.values())

    f2_prof = mellin_top_holder_burgess_profile(
        10, _k_for_mode(10, "bsub2"), a_val=5, c_val=1, include_ballot=False
    )
    f5_mellin_viol = 1 if (
        float(f2_prof["mellin_top_parseval_err"]) > 1e-10
        or float(f2_prof["gauss_transfer_err"]) > 1e-9
    ) else 0

    last_b = b_vals[-1]
    rep_bsub2 = rows[(last_b, "bsub2")]
    rep_q3 = rows[(last_b, "q3")]
    rep_half = rows[(last_b, "half")]
    bal_b = max(b for b in b_vals if b <= bal_cap)
    rep_bal = rows[(bal_b, "bsub2")]

    best_non_h2 = min(
        float(rep_bsub2["h1_over_main"]),
        float(rep_bsub2["h43_over_main"]),
        float(rep_bsub2["h4_over_main"]),
        float(rep_bsub2["hinf_over_main"]),
    )
    holder_closes = best_non_h2 < 1.0 and best_non_h2 < float(rep_bsub2["h2_over_main"])

    return {
        "b_vals": list(b_vals),
        "parseval_viols": parseval_viols,
        "inner_viols": inner_viols,
        "gauss_mod_viols": gauss_mod_viols,
        "gauss_trans_viols": gauss_trans_viols,
        "f1a_mellin_viols": f1a_mellin_viols,
        "bal_viols": bal_viols,
        "f5_mellin_viol": f5_mellin_viol,
        "last_b": last_b,
        "last_half_h2": float(rep_half["h2_over_main"]),
        "last_q3_h2": float(rep_q3["h2_over_main"]),
        "last_b2_signed": float(rep_bsub2["signed_over_main"]),
        "last_b2_h1": float(rep_bsub2["h1_over_main"]),
        "last_b2_h43": float(rep_bsub2["h43_over_main"]),
        "last_b2_h2": float(rep_bsub2["h2_over_main"]),
        "last_b2_h4": float(rep_bsub2["h4_over_main"]),
        "last_b2_hinf": float(rep_bsub2["hinf_over_main"]),
        "last_b2_burgess": float(rep_bsub2["burgess_ratio"]),
        "last_b2_mellin_loc": float(rep_bsub2["mellin_loc_l1_l2"]),
        "last_b2_mellin_ipr": float(rep_bsub2["mellin_ipr"]),
        "bal_b": bal_b,
        "bal_n_words": int(rep_bal["n_bal"]),
        "bal_signed": float(rep_bal["bal_signed_over_main"]),
        "bal_h2": float(rep_bal["bal_h2_over_main"]),
        "bal_h4": float(rep_bal["bal_h4_over_main"]),
        "bal_hinf": float(rep_bal["bal_hinf_over_main"]),
        "bal_mellin_loc": float(rep_bal["bal_mellin_loc"]),
        "bal_mellin_ipr": float(rep_bal["bal_mellin_ipr"]),
        "f5_h2": float(f2_prof["h2_over_main"]),
        "f5_mellin_loc": float(f2_prof["mellin_loc_l1_l2"]),
        "holder_closes": holder_closes,
    }


def shadow_record_floor_and_boundary_audit(
    max_shadow_bits: int = 12,
) -> Dict[str, object]:
    """Audit 3: Carry-ratio cap, leading-zero tower, `0^+`/`1^-`/`j/|c|` density, & record floor."""
    top_b = max(6, min(12, max_shadow_bits))
    b_vals = tuple(b for b in (6, 8, 10, 12) if b <= top_b)
    if not b_vals:
        b_vals = (6,)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    last_b = b_vals[-1]

    def _eval_sys(spec: Tuple[int, int, str]) -> Tuple[str, Dict[str, object]]:
        a_val, c_val, label = spec

        def _eval_b(b_len: int) -> Dict[str, object]:
            rec_cap = 16384 if b_len == last_b else 128
            return shadow_record_floor_and_boundary_profile(
                b_len=b_len,
                l_horizon=2 * b_len,
                a_val=a_val,
                c_val=c_val,
                max_tree_l=last_b,
                record_search_cap=rec_cap,
            )

        profs = tuple(map(_eval_b, b_vals))
        last_p = profs[-1]
        return label, {
            "carry_cap_viols": sum(int(p["carry_cap_viols"]) for p in profs),
            "shadow_win_viols": sum(int(p["shadow_win_viols"]) for p in profs),
            "leading_zero_viols": sum(int(p["leading_zero_viols"]) for p in profs),
            "refl_boundary_viols": sum(int(p["refl_boundary_viols"]) for p in profs),
            "last_surv": int(last_p["survivor_count"]),
            "last_min_z_a": int(last_p["min_z_a"]),
            "last_theory_z": int(last_p["theory_z_a_floor"]),
            "mass_0plus": float(last_p["mass_0plus"]),
            "mass_1minus": float(last_p["mass_1minus"]),
            "mass_j5": float(last_p["mass_j5"]),
            "mass_j13": float(last_p["mass_j13"]),
            "mean_tau0": float(last_p["mean_tau0"]),
            "frac_tau0_half": float(last_p["frac_tau0_ge_half"]),
            "tau0_decay_exp": float(last_p["tau0_decay_exp"]),
            "mu_record_by_l": last_p["mu_record_by_l"],
            "mu_record_12": int(last_p["mu_record_12"]),
            "mu_record_40": int(last_p["mu_record_40"]),
            "mu_record_60": int(last_p["mu_record_60"]),
            "mu_log2_over_l_60": float(last_p["mu_log2_over_l_60"]),
        }

    sys_map = dict(map(_eval_sys, systems))
    p1 = sys_map["3x+1"]
    m1 = sys_map["3x-1"]
    p5 = sys_map["3x+5"]
    f2 = sys_map["5x+1"]

    return {
        "b_vals": list(b_vals),
        "last_b": last_b,
        "carry_cap_viols": sum(int(v["carry_cap_viols"]) for v in sys_map.values()),
        "shadow_win_viols": sum(int(v["shadow_win_viols"]) for v in sys_map.values()),
        "leading_zero_viols": sum(int(v["leading_zero_viols"]) for v in sys_map.values()),
        "refl_boundary_viols": sum(int(v["refl_boundary_viols"]) for v in sys_map.values()),
        "p1_surv": p1["last_surv"],
        "p1_min_z3": p1["last_min_z_a"],
        "p1_theory_z3": p1["last_theory_z"],
        "p1_mass_0plus": p1["mass_0plus"],
        "p1_mass_1minus": p1["mass_1minus"],
        "m1_mass_0plus": m1["mass_0plus"],
        "m1_mass_1minus": m1["mass_1minus"],
        "p5_mass_j5": p5["mass_j5"],
        "p13_mass_j13": sys_map["3x+13"]["mass_j13"],
        "p1_mean_tau0": p1["mean_tau0"],
        "p1_frac_tau0_half": p1["frac_tau0_half"],
        "p1_tau0_decay_exp": p1["tau0_decay_exp"],
        "p1_mu_record_12": p1["mu_record_12"],
        "p1_mu_record_40": p1["mu_record_40"],
        "p1_mu_record_60": p1["mu_record_60"],
        "p1_mu_log2_over_l_60": p1["mu_log2_over_l_60"],
        "p1_mu_record_by_l": p1["mu_record_by_l"],
        "m1_mu_record_60": m1["mu_record_60"],
        "f5_mu_record_60": f2["mu_record_60"],
        "system_rows": sys_map,
    }


def _nonperiodic_leading_zero_scan(b_len: int) -> Tuple[Dict[str, object], ...]:
    """Scan `[2^B, 2^{B+1})` at `L = 2B..8B` for genuine non-periodic strict-ballot survivors."""
    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    horizons = (2 * b_len, 4 * b_len, 6 * b_len, 8 * b_len)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    h_bare = ShadowLeadingZeroFloorHypothesis(require_unit_pos_c=False)
    h_unit = ShadowLeadingZeroFloorHypothesis(require_unit_pos_c=True)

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
                pass_u = 1 if (is_np and h_unit.applies_at_shell(orb, b_len)) else 0
                _, _, _, _, _, mv2 = _orbit_shadow_leading_zero_stats(orb, b_len)
                return is_np, is_per, pass_b, pass_u, mv2 if is_np else 0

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
            "unit_pos_np_pass": [r[3] for r in h_rows],
            "max_syr_v2": max((r[4] for r in h_rows), default=0),
        }

    return tuple(map(_eval_sys, systems))


def shadow_leading_zero_foil26_audit(max_foil_bits: int = 12) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & `Pattern #13`/`#14` non-periodic honesty audit."""
    gate = build_mod3_augmented_26_foil_gate()
    h_bare = ShadowLeadingZeroFloorHypothesis(require_unit_pos_c=False)
    h_unit = ShadowLeadingZeroFloorHypothesis(require_unit_pos_c=True)
    rep_bare = gate.screen(h_bare)
    rep_unit = gate.screen(h_unit)

    def _foil_div_viol(fc: FoilCase) -> int:
        orb = fc.build_orbit()
        sh_b = fc.shell_B if fc.shell_B is not None else max(1, orb.x0.bit_length() - 1)
        div_v, _stat_v, _ml, _rl, _z3, _mv2 = _orbit_shadow_leading_zero_stats(orb, sh_b)
        return 1 if div_v != 0 else 0

    foil_div_viols = sum(map(_foil_div_viol, gate.cases))

    scan_b = max(6, min(12, max_foil_bits))
    np_rows = _nonperiodic_leading_zero_scan(scan_b)
    row_3p1 = np_rows[0]
    row_3m1 = np_rows[1]
    row_3p5 = np_rows[2]
    row_3p13 = np_rows[3]

    bare_per_only = (
        rep_bare.verdict == Verdict.PASSED
        and int(row_3p1["np_counts"][0]) > 0
        and int(row_3p1["bare_np_pass"][0]) == int(row_3p1["np_counts"][0])
    )
    unit_pos_per_only = (
        rep_unit.verdict == Verdict.PASSED
        and int(row_3p1["np_counts"][0]) > 0
        and int(row_3p1["unit_pos_np_pass"][0]) == int(row_3p1["np_counts"][0])
    )
    _, foil2_sep = foil2_continuation_separation((6, 8))

    return {
        "foil_div_viols": foil_div_viols,
        "foil2_separated": foil2_sep,
        "bare_verdict": rep_bare.verdict.value,
        "bare_killed_count": len(rep_bare.killed_by),
        "bare_killed_ids": list(rep_bare.killed_by),
        "unit_pos_verdict": rep_unit.verdict.value,
        "unit_pos_killed_count": len(rep_unit.killed_by),
        "unit_pos_killed_ids": list(rep_unit.killed_by),
        "scan_b": scan_b,
        "l2b_np_3p1": int(row_3p1["np_counts"][0]),
        "l2b_np_3m1": int(row_3m1["np_counts"][0]),
        "l2b_np_3p5": int(row_3p5["np_counts"][0]),
        "l2b_np_3p13": int(row_3p13["np_counts"][0]),
        "l2b_bare_pass_3p1": int(row_3p1["bare_np_pass"][0]),
        "l2b_unit_pos_pass_3p1": int(row_3p1["unit_pos_np_pass"][0]),
        "syr_v2_3p1": int(row_3p1["max_syr_v2"]),
        "syr_v2_3m1": int(row_3m1["max_syr_v2"]),
        "bare_per_only": bare_per_only,
        "unit_pos_per_only": unit_pos_per_only,
        "periodic_filter_only": bare_per_only or unit_pos_per_only,
        "nonperiodic_rows": list(np_rows),
    }


@dataclass(frozen=True)
class PeelingMellinShadowConfig:
    """Configuration for 1-Branch Peeling, Top-Mellin Holder, & Shadow Record-Floor Sprint."""

    max_bits: int = 14
    max_d: int = 6
    max_ballot_bits: int = 12
    max_shadow_bits: int = 12
    max_foil_bits: int = 12
    seed: int = 42


class PeelingMellinShadowProbe(BarrierSprintProbe):
    """Run all 4 1-Branch Peeling, Top-Mellin Holder, & Shadow Record-Floor audits."""

    name = "PeelingMellinShadowProbe"

    def run(self, config: Optional[PeelingMellinShadowConfig] = None) -> ProbeResult:
        cfg = config or PeelingMellinShadowConfig()
        a1 = top_conductor_peeling_audit(max_bits=cfg.max_bits, max_d=cfg.max_d)
        a2 = mellin_top_holder_burgess_audit(
            max_bits=cfg.max_bits, max_ballot_bits=cfg.max_ballot_bits
        )
        a3 = shadow_record_floor_and_boundary_audit(max_shadow_bits=cfg.max_shadow_bits)
        a4 = shadow_leading_zero_foil26_audit(max_foil_bits=cfg.max_foil_bits)

        exact_viols = (
            int(a1["peel_id_viols"])
            + int(a1["f1a_sym_viols"])
            + int(a1["mod_aj_cap_viols"])
            + int(a1["f5_id_viol"])
            + int(a2["parseval_viols"])
            + int(a2["inner_viols"])
            + int(a2["gauss_mod_viols"])
            + int(a2["gauss_trans_viols"])
            + int(a2["f1a_mellin_viols"])
            + int(a2["bal_viols"])
            + int(a2["f5_mellin_viol"])
            + int(a3["carry_cap_viols"])
            + int(a3["shadow_win_viols"])
            + int(a3["leading_zero_viols"])
            + int(a3["refl_boundary_viols"])
            + int(a4["foil_div_viols"])
        )
        foil2_sep = bool(a4["foil2_separated"])
        closes_front_i = bool(a1["peeling_closes"]) or bool(a2["holder_closes"])
        closes_front_ii = (
            int(a4["bare_killed_count"]) == 0 and (not bool(a4["bare_per_only"]))
        )

        if exact_viols == 0 and foil2_sep and (closes_front_i or closes_front_ii):
            verdict = Verdict.PASSED
            evidence_mode = "peeling_mellin_or_shadow_floor_cleared_wall1_gate"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0235_peeling_mellin_delocalisation_and_shadow_floor_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "a1_peel_id_viols": a1["peel_id_viols"],
            "a1_f1a_sym_viols": a1["f1a_sym_viols"],
            "a1_mod_aj_cap_viols": a1["mod_aj_cap_viols"],
            "a1_f5_id_viol": a1["f5_id_viol"],
            "a1_last_b": a1["last_b"],
            "a1_last_d": a1["last_d"],
            "a1_last_b2_peel_over_main": a1["last_b2_peel_over_main"],
            "a1_last_b2_top_cs_over_main": a1["last_b2_top_cs_over_main"],
            "a1_last_b2_peel_over_cs": a1["last_b2_peel_over_cs"],
            "a1_last_b2_signed_over_main": a1["last_b2_signed_over_main"],
            "a1_last_b2_u0_share_t1": a1["last_b2_u0_share_t1"],
            "a1_last_b2_mod3_cancel": a1["last_b2_mod3_cancel"],
            "a2_parseval_viols": a2["parseval_viols"],
            "a2_inner_viols": a2["inner_viols"],
            "a2_gauss_mod_viols": a2["gauss_mod_viols"],
            "a2_gauss_trans_viols": a2["gauss_trans_viols"],
            "a2_f1a_mellin_viols": a2["f1a_mellin_viols"],
            "a2_last_b": a2["last_b"],
            "a2_last_b2_h1": a2["last_b2_h1"],
            "a2_last_b2_h43": a2["last_b2_h43"],
            "a2_last_b2_h2": a2["last_b2_h2"],
            "a2_last_b2_h4": a2["last_b2_h4"],
            "a2_last_b2_hinf": a2["last_b2_hinf"],
            "a2_last_b2_burgess": a2["last_b2_burgess"],
            "a2_last_b2_mellin_loc": a2["last_b2_mellin_loc"],
            "a2_last_b2_mellin_ipr": a2["last_b2_mellin_ipr"],
            "a2_bal_b": a2["bal_b"],
            "a2_bal_h2": a2["bal_h2"],
            "a2_bal_mellin_loc": a2["bal_mellin_loc"],
            "a2_bal_mellin_ipr": a2["bal_mellin_ipr"],
            "a3_carry_cap_viols": a3["carry_cap_viols"],
            "a3_shadow_win_viols": a3["shadow_win_viols"],
            "a3_leading_zero_viols": a3["leading_zero_viols"],
            "a3_refl_boundary_viols": a3["refl_boundary_viols"],
            "a3_last_b": a3["last_b"],
            "a3_p1_surv": a3["p1_surv"],
            "a3_p1_min_z3": a3["p1_min_z3"],
            "a3_p1_mass_0plus": a3["p1_mass_0plus"],
            "a3_p1_mass_1minus": a3["p1_mass_1minus"],
            "a3_p1_tau0_decay_exp": a3["p1_tau0_decay_exp"],
            "a3_p1_mu_record_60": a3["p1_mu_record_60"],
            "a4_foil_div_viols": a4["foil_div_viols"],
            "a4_bare_verdict": a4["bare_verdict"],
            "a4_bare_killed_count": a4["bare_killed_count"],
            "a4_unit_pos_verdict": a4["unit_pos_verdict"],
            "a4_unit_pos_killed_count": a4["unit_pos_killed_count"],
            "a4_bare_per_only": a4["bare_per_only"],
            "a4_unit_pos_per_only": a4["unit_pos_per_only"],
            "a4_l2b_np_3p1": a4["l2b_np_3p1"],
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
                        "id": "DE-0235",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_last_b2_peel_over_main": a1["last_b2_peel_over_main"],
                        "a2_last_b2_mellin_loc": a2["last_b2_mellin_loc"],
                        "a3_p1_mu_record_60": a3["p1_mu_record_60"],
                        "a4_bare_verdict": a4["bare_verdict"],
                        "a4_unit_pos_verdict": a4["unit_pos_verdict"],
                        "a4_unit_pos_per_only": a4["unit_pos_per_only"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "PeelingMellinShadowConfig",
    "PeelingMellinShadowProbe",
    "ShadowLeadingZeroFloorHypothesis",
    "mellin_top_holder_burgess_audit",
    "shadow_leading_zero_foil26_audit",
    "shadow_record_floor_and_boundary_audit",
    "top_conductor_peeling_audit",
]


# APAF Bioinformatics | peeling_mellin_shadow_sprint.py | Approved | 2026-12-19
