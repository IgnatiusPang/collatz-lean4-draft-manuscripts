"""Wall 1 v_3-Renorm Peeling, Dyadic Erdos-Turan Discrepancy, & Stopping/Repulsion Sprint."""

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
from .probes import Probe, ProbeResult
from .renorm_discrepancy_ops import (
    ballot_survivor_gap_and_repulsion_profile,
    dyadic_et_discrepancy_and_maximal_profile,
    v3_renorm_peeling_and_shifted_phys_profile,
)
from .sprint_framework import BarrierSprintProbe, mode_k_selector


def _orbit_stopping_dominance_stats(orbit: Orbit) -> Tuple[int, int, int, int, int]:
    """Return `(div_viols, dom_viols, cycle_hits, m_L, c_L)` over `t = 1..L` loop-free."""
    l_tot = orbit.horizon
    a_val = orbit.map.a
    c_val = orbit.map.c
    word_bits = orbit.word.bits

    def _step(acc: Tuple[int, int, int, int, int], t_idx: int) -> Tuple[int, int, int, int, int]:
        m_cur, wc_cur, dv_v, dom_v, cyc_v = acc
        bit = (word_bits >> t_idx) & 1
        nxt_m = m_cur + bit
        nxt_wc = (a_val * wc_cur + (1 << t_idx)) if bit == 1 else wc_cur
        t1 = t_idx + 1
        x_nxt = orbit.states[t1]
        lhs = x_nxt << t1
        rhs = (a_val ** nxt_m) * orbit.x0 + c_val * nxt_wc
        dv_add = 0 if lhs == rhs else 1
        dom_add = 0 if x_nxt > orbit.x0 else 1
        cyc_add = 1 if x_nxt == orbit.x0 else 0
        return nxt_m, nxt_wc, dv_v + dv_add, dom_v + dom_add, cyc_v + cyc_add

    m_l, wc_l, div_viols, dom_viols, cycle_hits = reduce(_step, range(l_tot), (0, 0, 0, 0, 0))
    return div_viols, dom_viols, cycle_hits, m_l, wc_l


@dataclass(frozen=True)
class PositiveStoppingBallotAnchorHypothesis(Hypothesis):
    """Falsifiable hypothesis coupling `c > 0` stopping-vs-ballot dominance & shell scale."""

    require_scale_anchor: bool = False

    @property
    def name(self) -> str:
        return "PositiveStoppingBallotAnchorHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or orbit.map.c <= 0:
            return False
        eff_b = max(1, shell_b)
        if orbit.horizon < max(21, eff_b + 3) or not orbit.in_strict_ballot:
            return False
        if self.require_scale_anchor:
            if abs(orbit.map.c) >= max(2, 1 << (eff_b // 2)):
                return False
            if orbit.x0 < (1 << eff_b) or orbit.x0 >= (1 << (eff_b + 1)):
                return False
        div_v, dom_v, cycle_hits, _ml, _cl = _orbit_stopping_dominance_stats(orbit)
        if div_v != 0 or dom_v != 0 or cycle_hits != 0:
            return False
        return True

    def applies(self, orbit: Orbit) -> bool:
        eff_b = max(1, orbit.horizon // 21)
        return self.applies_at_shell(orbit, eff_b)



def _k_for_mode(b_len: int, mode_k: str) -> int:
    """Map target-window mode (`half`, `q3`, `bsub2`) to window bit-width `k < b_len`."""
    return mode_k_selector(b_len, mode_k, clamp=False)


def v3_renorm_peeling_and_shifted_phys_audit(
    max_bits: int = 14,
    max_ballot_bits: int = 12,
) -> Dict[str, object]:
    """Audit 1: v_3-stratified peeling, a|r renorm, & shifted physical window Delta_B(x0; W)."""
    bits_list = tuple(b for b in (8, 10, 12, 14) if b <= max_bits) or (max(6, min(max_bits, 10)),)
    bal_b = max(6, min(max_ballot_bits, max(bits_list), 12))
    pairs = tuple(product(bits_list, ("half", "q3", "bsub2")))

    def _run_pair(item: Tuple[int, str]) -> Dict[str, object]:
        b_len, mode_k = item
        k_bits = _k_for_mode(b_len, mode_k)
        inc_bal = (b_len == bal_b) and (mode_k == "bsub2")
        prof = v3_renorm_peeling_and_shifted_phys_profile(
            b_len=b_len, k_bits=k_bits, a_val=3, c_val=1, include_ballot=inc_bal
        )
        prof["mode_k"] = mode_k
        return prof

    rows = tuple(map(_run_pair, pairs))
    v_peel_viols = sum(1 for r in rows if float(r["v_peel_id_err"]) > 1e-11)
    nonwrap_viols = sum(int(r["nonwrap_viols"]) for r in rows)
    renorm_viols = sum(1 for r in rows if float(r["renorm_id_err"]) > 1e-11)
    phys_id_viols = sum(1 for r in rows if float(r["phys_id_err"]) > 1e-11)
    refl_viols = sum(1 for r in rows if float(r["refl_win_err"]) > 1e-11)
    global_f1a_viols = sum(1 for r in rows if float(r["global_max_f1a_diff"]) > 1e-11)

    bsub2_rows = tuple(r for r in rows if r["mode_k"] == "bsub2")
    last_b2 = bsub2_rows[-1]
    bal_rows = tuple(r for r in rows if "bal_phys_id_err" in r)
    bal_row = bal_rows[-1]
    bal_viols = (
        (1 if float(bal_row["bal_phys_id_err"]) > 1e-11 else 0)
        + (1 if float(bal_row["bal_refl_err"]) > 1e-11 else 0)
    )

    f5_b = min(bits_list[-1], 12)
    f5_prof = v3_renorm_peeling_and_shifted_phys_profile(
        b_len=f5_b, k_bits=f5_b - 2, a_val=5, c_val=1, include_ballot=False
    )
    f5_viols = (
        (1 if float(f5_prof["v_peel_id_err"]) > 1e-11 else 0)
        + int(f5_prof["nonwrap_viols"])
        + (1 if float(f5_prof["renorm_id_err"]) > 1e-11 else 0)
        + (1 if float(f5_prof["phys_id_err"]) > 1e-11 else 0)
        + (1 if float(f5_prof["refl_win_err"]) > 1e-11 else 0)
    )

    peeling_closes = (
        float(last_b2["v_strat_tri"]) < 1.0 or float(last_b2["max_phys_nz"]) < 1.0
    )

    def _row_summary(r: Dict[str, object]) -> Dict[str, object]:
        return {
            "b": r["b_len"],
            "k": r["k_bits"],
            "mode_k": r["mode_k"],
            "v0_abs": r["v0_abs"],
            "vge1_abs": r["vge1_abs"],
            "v_strat_tri": r["v_strat_tri"],
            "signed_unshifted": r["signed_unshifted_abs"],
            "top_cs": r["top_cs"],
            "max_phys_all": r["max_phys_all"],
            "max_phys_nz": r["max_phys_nz"],
            "delta_x0_0": r["delta_x0_0"],
            "delta_x0_1": r["delta_x0_1"],
            "single_win_f1a_diff": r["single_window_f1a_diff"],
        }

    return {
        "v_peel_viols": v_peel_viols,
        "nonwrap_viols": nonwrap_viols,
        "renorm_viols": renorm_viols,
        "phys_id_viols": phys_id_viols,
        "refl_viols": refl_viols,
        "global_f1a_viols": global_f1a_viols,
        "bal_viols": bal_viols,
        "f5_viols": f5_viols,
        "peeling_closes": peeling_closes,
        "last_b": int(last_b2["b_len"]),
        "last_k": int(last_b2["k_bits"]),
        "last_b2_v0_abs": float(last_b2["v0_abs"]),
        "last_b2_vge1_abs": float(last_b2["vge1_abs"]),
        "last_b2_v_strat_tri": float(last_b2["v_strat_tri"]),
        "last_b2_signed_unshifted": float(last_b2["signed_unshifted_abs"]),
        "last_b2_top_cs": float(last_b2["top_cs"]),
        "last_b2_max_phys_all": float(last_b2["max_phys_all"]),
        "last_b2_max_phys_nz": float(last_b2["max_phys_nz"]),
        "last_b2_argmax_all": int(last_b2["argmax_x0_all"]),
        "last_b2_argmax_nz": int(last_b2["argmax_x0_nz"]),
        "last_b2_delta_x0_0": float(last_b2["delta_x0_0"]),
        "last_b2_delta_x0_1": float(last_b2["delta_x0_1"]),
        "last_b2_single_win_f1a": float(last_b2["single_window_f1a_diff"]),
        "bal_b": int(bal_row["b_len"]),
        "bal_n_words": int(bal_row["bal_n_words"]),
        "bal_max_phys_all": float(bal_row["bal_max_phys_all"]),
        "bal_max_phys_nz": float(bal_row["bal_max_phys_nz"]),
        "bal_delta_x0_0": float(bal_row["bal_delta_x0_0"]),
        "bal_delta_x0_1": float(bal_row["bal_delta_x0_1"]),
        "f5_b": f5_b,
        "f5_v_strat_tri": float(f5_prof["v_strat_tri"]),
        "f5_max_phys_nz": float(f5_prof["max_phys_nz"]),
        "bsub2_rows": list(map(_row_summary, bsub2_rows)),
    }


def dyadic_et_discrepancy_and_maximal_audit(
    max_bits: int = 14,
    max_ballot_bits: int = 12,
) -> Dict[str, object]:
    """Audit 2: Physical discrepancy D_top, interval-kernel L^1, dyadic CS, ET sum, & M_max."""
    bits_list = tuple(b for b in (8, 10, 12, 14) if b <= max_bits) or (max(6, min(max_bits, 10)),)
    bal_b = max(6, min(max_ballot_bits, max(bits_list), 12))

    def _run_b(b_len: int) -> Dict[str, object]:
        return dyadic_et_discrepancy_and_maximal_profile(
            b_len=b_len,
            k_bits=b_len - 2,
            a_val=3,
            c_val=1,
            include_ballot=(b_len == bal_b),
        )

    rows = tuple(map(_run_b, bits_list))
    ker_dom_viols = sum(int(r["ker_dom_viol"]) for r in rows)
    f1a_disc_viols = sum(1 for r in rows if float(r["f1a_disc_err"]) > 1e-11)
    f1a_l1ker_viols = sum(1 for r in rows if float(r["f1a_l1ker_err"]) > 1e-11)

    bal_rows = tuple(r for r in rows if "bal_ker_dom_viol" in r)
    bal_row = bal_rows[-1]
    bal_viols = int(bal_row["bal_ker_dom_viol"])

    f5_b = min(bits_list[-1], 12)
    f5_prof = dyadic_et_discrepancy_and_maximal_profile(
        b_len=f5_b, k_bits=f5_b - 2, a_val=5, c_val=1, include_ballot=False
    )
    f5_viols = int(f5_prof["ker_dom_viol"])

    last = rows[-1]
    discrepancy_closes = float(last["l1_ker"]) < 1.0 or float(last["cs_dyad"]) < 1.0

    def _compact_row(r: Dict[str, object]) -> Dict[str, object]:
        return {
            "b": r["b_len"],
            "k": r["k_bits"],
            "d_top": r["d_top"],
            "d_top_box": r["d_top_box"],
            "max_phys_all": r["max_phys_all"],
            "l1_ker": r["l1_ker"],
            "cs_dyad": r["cs_dyad"],
            "e_et": r["e_et"],
            "top_cs": r["top_cs"],
            "m_max": r["m_max"],
            "top_shell_share": r["top_shell_share"],
        }

    return {
        "ker_dom_viols": ker_dom_viols,
        "f1a_disc_viols": f1a_disc_viols,
        "f1a_l1ker_viols": f1a_l1ker_viols,
        "bal_viols": bal_viols,
        "f5_viols": f5_viols,
        "discrepancy_closes": discrepancy_closes,
        "last_b": int(last["b_len"]),
        "last_k": int(last["k_bits"]),
        "last_d_top": float(last["d_top"]),
        "last_d_top_box": float(last["d_top_box"]),
        "last_max_phys_all": float(last["max_phys_all"]),
        "last_l1_ker": float(last["l1_ker"]),
        "last_cs_dyad": float(last["cs_dyad"]),
        "last_e_et": float(last["e_et"]),
        "last_top_cs": float(last["top_cs"]),
        "last_m_max": float(last["m_max"]),
        "last_signed_unshifted": float(last["signed_unshifted"]),
        "last_top_shell_share": float(last["top_shell_share"]),
        "bal_b": int(bal_row["b_len"]),
        "bal_d_top_box": float(bal_row["bal_d_top_box"]),
        "bal_l1_ker": float(bal_row["bal_l1_ker"]),
        "bal_cs_dyad": float(bal_row["bal_cs_dyad"]),
        "bal_top_cs": float(bal_row["bal_top_cs"]),
        "bal_m_max": float(bal_row["bal_m_max"]),
        "f5_l1_ker": float(f5_prof["l1_ker"]),
        "f5_d_top_box": float(f5_prof["d_top_box"]),
        "rows": list(map(_compact_row, rows)),
    }


def ballot_survivor_gap_and_repulsion_audit(max_census_bits: int = 14) -> Dict[str, object]:
    """Audit 3: Exact stopping dominance, Poisson overdispersion, & pair repulsion across 5 maps."""
    census_b = max(6, min(max_census_bits, 14))
    bits_3p1 = tuple(b for b in (6, 8, 10, 12, 14) if b <= census_b) or (census_b,)
    horizons_fn = lambda b: (b, 2 * b, 3 * b, 4 * b, 6 * b, 8 * b)

    rows_3p1 = tuple(
        ballot_survivor_gap_and_repulsion_profile(b_len=b, horizons=horizons_fn(b), a_val=3, c_val=1)
        for b in bits_3p1
    )

    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    cmp_b = min(census_b, 12)

    def _run_sys(sys_spec: Tuple[int, int, str]) -> Tuple[str, Dict[str, object]]:
        a_val, c_val, label = sys_spec
        prof = (
            rows_3p1[bits_3p1.index(cmp_b)]
            if (a_val, c_val) == (3, 1) and cmp_b in bits_3p1
            else ballot_survivor_gap_and_repulsion_profile(
                b_len=cmp_b, horizons=horizons_fn(cmp_b), a_val=a_val, c_val=c_val
            )
        )
        return label, prof

    sys_profiles = dict(map(_run_sys, systems))
    all_profs = rows_3p1 + tuple(sys_profiles.values())

    alg_viols = sum(int(p["alg_viols"]) for p in all_profs)
    pos_stop_viols = sum(int(p["pos_stop_viols"]) for p in all_profs)
    v2_bound_viols = sum(int(p["v2_bound_viols"]) for p in all_profs)

    early_3p1 = int(sys_profiles["3x+1"]["early_subballot_stops"])
    early_3m1 = int(sys_profiles["3x-1"]["early_subballot_stops"])
    early_3p5 = int(sys_profiles["3x+5"]["early_subballot_stops"])
    early_3p13 = int(sys_profiles["3x+13"]["early_subballot_stops"])
    early_5p1 = int(sys_profiles["5x+1"]["early_subballot_stops"])
    f1a_early_stop_sep = (early_3m1 > 0) and (early_3p1 == 0) and (early_3p5 == 0) and (early_3p13 == 0) and (early_5p1 == 0)

    _, foil2_sep = foil2_continuation_separation((6, 8))
    last_3p1 = rows_3p1[-1]

    def _sys_row(item: Tuple[str, Dict[str, object]]) -> Tuple[str, Dict[str, object]]:
        label, prof = item
        l2b = dict(prof["l2b_row"])
        last_h = dict(prof["last_row"])
        return label, {
            "early_stops": int(prof["early_subballot_stops"]),
            "max_exit_t": int(prof["max_exit_t"]),
            "l2b_surv": int(l2b["n_surv"]),
            "l2b_obs_over_exp": float(l2b["obs_over_exp"]),
            "l2b_fano_8": float(l2b["fano_8"]),
            "l2b_min_gap": int(l2b["min_arch_gap"]),
            "l2b_max_v2": int(l2b["max_pair_v2"]),
            "l2b_defect_margin": float(l2b["max_defect_margin"]),
            "last_surv": int(last_h["n_surv"]),
            "last_obs_over_exp": float(last_h["obs_over_exp"]),
        }

    return {
        "census_b_max": int(last_3p1["b_len"]),
        "cmp_b": cmp_b,
        "alg_viols": alg_viols,
        "pos_stop_viols": pos_stop_viols,
        "v2_bound_viols": v2_bound_viols,
        "f1a_early_stop_sep": f1a_early_stop_sep,
        "foil2_separated": foil2_sep,
        "early_3p1": early_3p1,
        "early_3m1": early_3m1,
        "last_3p1_l2b_surv": int(last_3p1["l2b_row"]["n_surv"]),
        "last_3p1_l2b_obs_over_exp": float(last_3p1["l2b_row"]["obs_over_exp"]),
        "last_3p1_l2b_fano": float(last_3p1["l2b_row"]["fano_8"]),
        "last_3p1_l2b_min_gap": int(last_3p1["l2b_row"]["min_arch_gap"]),
        "last_3p1_l2b_max_v2": int(last_3p1["l2b_row"]["max_pair_v2"]),
        "last_3p1_l2b_def_margin": float(last_3p1["l2b_row"]["max_defect_margin"]),
        "last_3p1_l8b_surv": int(last_3p1["last_row"]["n_surv"]),
        "b_curve_3p1": [
            {
                "b": int(p["b_len"]),
                "l2b_surv": int(p["l2b_row"]["n_surv"]),
                "l2b_obs_over_exp": float(p["l2b_row"]["obs_over_exp"]),
                "l2b_fano_8": float(p["l2b_row"]["fano_8"]),
                "l2b_min_gap": int(p["l2b_row"]["min_arch_gap"]),
                "l2b_max_v2": int(p["l2b_row"]["max_pair_v2"]),
                "l2b_defect_margin": float(p["l2b_row"]["max_defect_margin"]),
            }
            for p in rows_3p1
        ],
        "system_rows": dict(map(_sys_row, sys_profiles.items())),
    }


def _nonperiodic_stopping_anchor_scan(b_len: int) -> Tuple[Dict[str, object], ...]:
    """Scan `[2^B, 2^{B+1})` at `L = 2B..8B` for genuine non-periodic strict-ballot survivors."""
    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    horizons = (2 * b_len, 4 * b_len, 6 * b_len, 8 * b_len)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    h_bare = PositiveStoppingBallotAnchorHypothesis(require_scale_anchor=False)
    h_anch = PositiveStoppingBallotAnchorHypothesis(require_scale_anchor=True)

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
                pass_a = 1 if (is_np and h_anch.applies_at_shell(orb, b_len)) else 0
                return is_np, is_per, pass_b, pass_a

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
            "anchored_np_pass": [r[3] for r in h_rows],
        }

    return tuple(map(_eval_sys, systems))


def stopping_ballot_anchor_foil26_audit(max_foil_bits: int = 12) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & `Pattern #13`/`#14` non-periodic honesty audit."""
    gate = build_mod3_augmented_26_foil_gate()
    h_bare = PositiveStoppingBallotAnchorHypothesis(require_scale_anchor=False)
    h_anch = PositiveStoppingBallotAnchorHypothesis(require_scale_anchor=True)
    rep_bare = gate.screen(h_bare)
    rep_anch = gate.screen(h_anch)

    def _foil_div_viol(fc: FoilCase) -> int:
        orb = fc.build_orbit()
        div_v, _dom_v, _cyc_h, _ml, _cl = _orbit_stopping_dominance_stats(orb)
        return 1 if div_v != 0 else 0

    foil_div_viols = sum(map(_foil_div_viol, gate.cases))

    scan_b = max(6, min(12, max_foil_bits))
    np_rows = _nonperiodic_stopping_anchor_scan(scan_b)
    row_3p1 = np_rows[0]
    row_3m1 = np_rows[1]
    row_3p5 = np_rows[2]
    row_3p13 = np_rows[3]

    bare_per_only = (
        rep_bare.verdict == Verdict.PASSED
        and int(row_3p1["np_counts"][0]) > 0
        and int(row_3p1["bare_np_pass"][0]) == int(row_3p1["np_counts"][0])
    )
    anchored_per_only = (
        rep_anch.verdict == Verdict.PASSED
        and int(row_3p1["np_counts"][0]) > 0
        and int(row_3p1["anchored_np_pass"][0]) == int(row_3p1["np_counts"][0])
    )
    _, foil2_sep = foil2_continuation_separation((6, 8))

    return {
        "foil_div_viols": foil_div_viols,
        "foil2_separated": foil2_sep,
        "bare_verdict": rep_bare.verdict.value,
        "bare_killed_count": len(rep_bare.killed_by),
        "bare_killed_ids": list(rep_bare.killed_by),
        "anchored_verdict": rep_anch.verdict.value,
        "anchored_killed_count": len(rep_anch.killed_by),
        "anchored_killed_ids": list(rep_anch.killed_by),
        "scan_b": scan_b,
        "l2b_np_3p1": int(row_3p1["np_counts"][0]),
        "l2b_np_3m1": int(row_3m1["np_counts"][0]),
        "l2b_np_3p5": int(row_3p5["np_counts"][0]),
        "l2b_np_3p13": int(row_3p13["np_counts"][0]),
        "l2b_bare_pass_3p1": int(row_3p1["bare_np_pass"][0]),
        "l2b_anchored_pass_3p1": int(row_3p1["anchored_np_pass"][0]),
        "bare_per_only": bare_per_only,
        "anchored_per_only": anchored_per_only,
        "periodic_filter_only": bare_per_only or anchored_per_only,
        "nonperiodic_rows": list(np_rows),
    }


@dataclass(frozen=True)
class RenormDiscrepancyConfig:
    """Configuration for v_3-Renorm Peeling, Dyadic ET Discrepancy, & Stopping/Repulsion Sprint."""

    max_bits: int = 14
    max_ballot_bits: int = 12
    max_census_bits: int = 14
    max_foil_bits: int = 12
    seed: int = 20261219


class RenormDiscrepancyProbe(BarrierSprintProbe):
    """Run all 4 v_3-Renorm Peeling, Dyadic ET Discrepancy, & Stopping/Repulsion audits."""

    name = "RenormDiscrepancyProbe"

    def run(self, config: Optional[RenormDiscrepancyConfig] = None) -> ProbeResult:
        cfg = config or RenormDiscrepancyConfig()
        a1 = v3_renorm_peeling_and_shifted_phys_audit(
            max_bits=cfg.max_bits, max_ballot_bits=cfg.max_ballot_bits
        )
        a2 = dyadic_et_discrepancy_and_maximal_audit(
            max_bits=cfg.max_bits, max_ballot_bits=cfg.max_ballot_bits
        )
        a3 = ballot_survivor_gap_and_repulsion_audit(max_census_bits=cfg.max_census_bits)
        a4 = stopping_ballot_anchor_foil26_audit(max_foil_bits=cfg.max_foil_bits)

        exact_viols = (
            int(a1["v_peel_viols"])
            + int(a1["nonwrap_viols"])
            + int(a1["renorm_viols"])
            + int(a1["phys_id_viols"])
            + int(a1["refl_viols"])
            + int(a1["global_f1a_viols"])
            + int(a1["bal_viols"])
            + int(a1["f5_viols"])
            + int(a2["ker_dom_viols"])
            + int(a2["f1a_disc_viols"])
            + int(a2["f1a_l1ker_viols"])
            + int(a2["bal_viols"])
            + int(a2["f5_viols"])
            + int(a3["alg_viols"])
            + int(a3["pos_stop_viols"])
            + int(a3["v2_bound_viols"])
            + int(a4["foil_div_viols"])
        )
        foil2_sep = bool(a4["foil2_separated"]) and bool(a3["foil2_separated"])
        closes_front_i = bool(a1["peeling_closes"]) or bool(a2["discrepancy_closes"])
        closes_front_ii = (
            (int(a4["bare_killed_count"]) == 0 and (not bool(a4["bare_per_only"])))
            or (int(a4["anchored_killed_count"]) == 0 and (not bool(a4["anchored_per_only"])))
        )

        if exact_viols == 0 and foil2_sep and (closes_front_i or closes_front_ii):
            verdict = Verdict.PASSED
            evidence_mode = "renorm_peeling_et_or_stopping_anchor_cleared_wall1_gate"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0236_v3_renorm_dyadic_et_and_stopping_repulsion_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "a1_v_peel_viols": a1["v_peel_viols"],
            "a1_nonwrap_viols": a1["nonwrap_viols"],
            "a1_renorm_viols": a1["renorm_viols"],
            "a1_phys_id_viols": a1["phys_id_viols"],
            "a1_refl_viols": a1["refl_viols"],
            "a1_global_f1a_viols": a1["global_f1a_viols"],
            "a1_bal_viols": a1["bal_viols"],
            "a1_f5_viols": a1["f5_viols"],
            "a1_last_b": a1["last_b"],
            "a1_last_b2_v_strat_tri": a1["last_b2_v_strat_tri"],
            "a1_last_b2_v0_abs": a1["last_b2_v0_abs"],
            "a1_last_b2_vge1_abs": a1["last_b2_vge1_abs"],
            "a1_last_b2_top_cs": a1["last_b2_top_cs"],
            "a1_last_b2_max_phys_all": a1["last_b2_max_phys_all"],
            "a1_last_b2_max_phys_nz": a1["last_b2_max_phys_nz"],
            "a1_last_b2_single_win_f1a": a1["last_b2_single_win_f1a"],
            "a1_bal_max_phys_all": a1["bal_max_phys_all"],
            "a1_bal_max_phys_nz": a1["bal_max_phys_nz"],
            "a2_ker_dom_viols": a2["ker_dom_viols"],
            "a2_f1a_disc_viols": a2["f1a_disc_viols"],
            "a2_f1a_l1ker_viols": a2["f1a_l1ker_viols"],
            "a2_last_b": a2["last_b"],
            "a2_last_d_top": a2["last_d_top"],
            "a2_last_d_top_box": a2["last_d_top_box"],
            "a2_last_l1_ker": a2["last_l1_ker"],
            "a2_last_cs_dyad": a2["last_cs_dyad"],
            "a2_last_e_et": a2["last_e_et"],
            "a2_last_top_cs": a2["last_top_cs"],
            "a2_last_m_max": a2["last_m_max"],
            "a2_last_top_shell_share": a2["last_top_shell_share"],
            "a2_bal_l1_ker": a2["bal_l1_ker"],
            "a2_bal_cs_dyad": a2["bal_cs_dyad"],
            "a3_alg_viols": a3["alg_viols"],
            "a3_pos_stop_viols": a3["pos_stop_viols"],
            "a3_v2_bound_viols": a3["v2_bound_viols"],
            "a3_f1a_early_stop_sep": a3["f1a_early_stop_sep"],
            "a3_early_3m1": a3["early_3m1"],
            "a3_census_b_max": a3["census_b_max"],
            "a3_last_l2b_surv": a3["last_3p1_l2b_surv"],
            "a3_last_l2b_obs_over_exp": a3["last_3p1_l2b_obs_over_exp"],
            "a3_last_l2b_fano": a3["last_3p1_l2b_fano"],
            "a3_last_l2b_min_gap": a3["last_3p1_l2b_min_gap"],
            "a3_last_l2b_max_v2": a3["last_3p1_l2b_max_v2"],
            "a3_last_l2b_def_margin": a3["last_3p1_l2b_def_margin"],
            "a4_foil_div_viols": a4["foil_div_viols"],
            "a4_bare_verdict": a4["bare_verdict"],
            "a4_bare_killed_count": a4["bare_killed_count"],
            "a4_anchored_verdict": a4["anchored_verdict"],
            "a4_anchored_killed_count": a4["anchored_killed_count"],
            "a4_bare_per_only": a4["bare_per_only"],
            "a4_anchored_per_only": a4["anchored_per_only"],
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
                        "id": "DE-0236",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_v_strat_tri": a1["last_b2_v_strat_tri"],
                        "a1_max_phys_nz": a1["last_b2_max_phys_nz"],
                        "a2_l1_ker": a2["last_l1_ker"],
                        "a2_cs_dyad": a2["last_cs_dyad"],
                        "a3_obs_over_exp": a3["last_3p1_l2b_obs_over_exp"],
                        "a4_bare_verdict": a4["bare_verdict"],
                        "a4_anchored_verdict": a4["anchored_verdict"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "PositiveStoppingBallotAnchorHypothesis",
    "RenormDiscrepancyConfig",
    "RenormDiscrepancyProbe",
    "ballot_survivor_gap_and_repulsion_audit",
    "dyadic_et_discrepancy_and_maximal_audit",
    "stopping_ballot_anchor_foil26_audit",
    "v3_renorm_peeling_and_shifted_phys_audit",
]

# APAF Bioinformatics | renorm_discrepancy_sprint.py | Approved | 2026-12-19
