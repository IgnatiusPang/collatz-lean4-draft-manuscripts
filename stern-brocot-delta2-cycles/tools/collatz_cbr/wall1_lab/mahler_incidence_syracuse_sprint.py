"""Wall 1 Mahler Interpolation, Boolean KKL, 2D Bipartite Incidence, & Syracuse Renewal Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from typing import Dict, Optional, Tuple

from .foil_gate import FoilCase, Hypothesis, build_mod3_augmented_26_foil_gate
from .grid2d import foil2_continuation_separation, v2
from .mahler_incidence_syracuse_ops import (
    bipartite_incidence_schatten_profile,
    mahler_kkl_influence_profile,
    syracuse_renewal_headroom_profile,
)
from .models import Orbit, ShortcutMap, Verdict
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe


def _orbit_syracuse_anchor_stats(orbit: Orbit) -> Tuple[int, int, int, float, int]:
    """Return `(syr_eq_bad, head_bad, mod3_bad, max_rel_def, ret_hits)` loop-free."""
    a_val = orbit.map.a
    c_val = orbit.map.c
    l_tot = orbit.horizon
    states = orbit.states
    ret_hits = sum(1 for s in states[1:] if s == orbit.x0)

    def _step(
        acc: Tuple[bool, int, int, int, int, int, int, int, float, int],
        _idx: int,
    ) -> Tuple[bool, int, int, int, int, int, int, int, float, int]:
        active, m_step, s_tot, n_cur, c_syr, syr_bad, head_bad, m3_bad, max_rel, syr_ret = acc
        if (not active) or s_tot >= l_tot:
            return (False, m_step, s_tot, n_cur, c_syr, syr_bad, head_bad, m3_bad, max_rel, syr_ret)
        raw_val = a_val * n_cur + c_val
        if raw_val == 0:
            return (False, m_step, s_tot, n_cur, c_syr, syr_bad, head_bad, m3_bad, max_rel, syr_ret)
        a_j = v2(raw_val)
        n_nxt = raw_val >> a_j
        s_nxt = s_tot + a_j
        m_nxt = m_step + 1
        c_nxt = a_val * c_syr + (1 << s_tot)
        pow_a = a_val ** m_nxt
        eq_b = 1 if ((n_nxt << s_nxt) != (pow_a * orbit.x0 + c_val * c_nxt)) else 0
        hb = 1 if (s_nxt <= l_tot and (1 << s_nxt) >= pow_a) else 0
        m3_b = 1 if (a_val == 3 and (c_val % 3) != 0 and (n_nxt % 3) == 0) else 0
        den = abs(pow_a * orbit.x0)
        hi_bit = max(abs(c_val * c_nxt), den, 1).bit_length()
        sh = max(0, hi_bit - 900)
        rel_d = (float(abs(c_val * c_nxt) >> sh) / float(den >> sh)) if den > 0 else 1.0
        r_inc = 1 if (s_nxt <= l_tot and n_nxt == orbit.x0) else 0
        return (
            s_nxt < l_tot,
            m_nxt,
            s_nxt,
            n_nxt,
            c_nxt,
            syr_bad + eq_b,
            head_bad + hb,
            m3_bad + m3_b,
            max(max_rel, rel_d),
            syr_ret + r_inc,
        )

    init = (True, 0, 0, orbit.x0, 0, 0, 0, 0, 0.0, 0)
    res = reduce(_step, range(l_tot + 1), init)
    return res[5], res[6], res[7], res[8], ret_hits + res[9]


@dataclass(frozen=True)
class SyracuseHeadroomAndBipartiteAnchorHypothesis(Hypothesis):
    """Falsifiable Wall 1 hypothesis coupling Syracuse headroom, `3 !| n_j` lock, & `[2^B, 2^(B+1))`."""

    require_unit_nonreturn: bool = False

    @property
    def name(self) -> str:
        return "SyracuseHeadroomAndBipartiteAnchorHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or (orbit.map.c % 3) == 0 or not orbit.in_strict_ballot:
            return False
        eff_b = max(1, shell_b)
        if orbit.horizon < max(21, eff_b + 3):
            return False
        if orbit.x0 < (1 << eff_b) or orbit.x0 >= (1 << (eff_b + 1)):
            return False
        if orbit.map.c <= 0:
            return False
        syr_bad, head_bad, m3_bad, max_rel, ret_hits = _orbit_syracuse_anchor_stats(orbit)
        if syr_bad != 0 or head_bad != 0 or m3_bad != 0 or max_rel >= 0.5:
            return False
        if self.require_unit_nonreturn and (orbit.map.c != 1 or ret_hits != 0):
            return False
        return True

    def applies(self, orbit: Orbit) -> bool:
        eff_b = max(1, orbit.horizon // 21)
        return self.applies_at_shell(orbit, eff_b)


def mahler_kkl_influence_audit(
    max_bits: int = 14,
    max_mahler_k: int = 8,
) -> Dict[str, object]:
    """Audit 1: 2-adic Mahler expansion of `Phi_{a,c}^{-1}` & Boolean KKL influence spectrum."""
    prof = mahler_kkl_influence_profile(max_bits=max_bits, max_mahler_k=max_mahler_k)
    rows = tuple(prof["rows"])
    mah_rows = tuple(prof["mahler_rows"])
    sys_profs: Dict[str, Dict[str, object]] = prof["sys_rows"]

    def _compact_kkl(r: Dict[str, object]) -> Dict[str, object]:
        return {
            "b": int(r["b_len"]),
            "l": int(r["l_len"]),
            "surv": int(r["surv_cnt"]),
            "mu": float(r["mu"]),
            "total_inf": float(r["total_inf"]),
            "norm_total_inf": float(r["norm_total_inf"]),
            "poincare_ratio": float(r["poincare_ratio"]),
            "lsb_inf": float(r["lsb_inf"]),
            "msb_inf": float(r["msb_inf"]),
            "msb_over_lsb": float(r["msb_over_lsb"]),
            "stab_05": float(r["stab_05"]),
            "stab_09": float(r["stab_09"]),
            "low_deg_w2": float(r["low_deg_w2"]),
        }

    def _compact_mah(r: Dict[str, object]) -> Dict[str, object]:
        return {
            "system": str(r["system"]),
            "n_terms": int(r["n_terms"]),
            "v2_a1": int(r["v2_a1"]),
            "mean_v2_lo": float(r["mean_v2_lo"]),
            "mean_v2_hi": float(r["mean_v2_hi"]),
            "min_v2_hi": int(r["min_v2_hi"]),
            "min_amice_ratio": float(r["min_amice_ratio"]),
        }

    def _sys_row(kv: Tuple[str, Dict[str, object]]) -> Tuple[str, Dict[str, object]]:
        lbl, sp = kv
        return lbl, {
            "surv": int(sp["surv_cnt"]),
            "norm_total_inf": float(sp["norm_total_inf"]),
            "lsb_inf": float(sp["lsb_inf"]),
            "msb_inf": float(sp["msb_inf"]),
            "msb_over_lsb": float(sp["msb_over_lsb"]),
            "stab_05": float(sp["stab_05"]),
            "stab_09": float(sp["stab_09"]),
            "low_deg_w2": float(sp["low_deg_w2"]),
        }

    return {
        "series_viols": int(prof["series_viols"]),
        "scale_viols": int(prof["scale_viols"]),
        "flip_viols": int(prof["flip_viols"]),
        "flip_v2_viols": int(prof["flip_v2_viols"]),
        "mahler_recon_viols": int(prof["mahler_recon_viols"]),
        "parseval_viols": int(prof["parseval_viols"]),
        "inf_id_viols": int(prof["inf_id_viols"]),
        "poincare_viols": int(prof["poincare_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "last_b": int(prof["last_b"]),
        "last_surv": int(prof["last_surv"]),
        "last_total_inf": float(prof["last_total_inf"]),
        "last_norm_total_inf": float(prof["last_norm_total_inf"]),
        "last_lsb_inf": float(prof["last_lsb_inf"]),
        "last_msb_inf": float(prof["last_msb_inf"]),
        "last_msb_over_lsb": float(prof["last_msb_over_lsb"]),
        "last_stab_05": float(prof["last_stab_05"]),
        "last_stab_09": float(prof["last_stab_09"]),
        "last_low_deg_w2": float(prof["last_low_deg_w2"]),
        "mahler_min_amice": float(prof["mahler_min_amice"]),
        "mahler_mean_v2_hi": float(prof["mahler_mean_v2_hi"]),
        "cmp_b": int(prof["cmp_b"]),
        "mahler_rows": list(map(_compact_mah, mah_rows)),
        "rows": list(map(_compact_kkl, rows)),
        "system_rows": dict(map(_sys_row, sys_profs.items())),
    }


def bipartite_incidence_schatten_audit(max_bits: int = 14) -> Dict[str, object]:
    """Audit 2: 2D high/low-bit bipartite incidence, Schatten-4 rectangles, & Expander Mixing."""
    prof = bipartite_incidence_schatten_profile(max_bits=max_bits)
    bal_rows = tuple(prof["bal_rows"])
    top_rows = tuple(prof["top_rows"])
    sys_profs: Dict[str, Dict[str, object]] = prof["sys_rows"]

    def _compact(r: Dict[str, object]) -> Dict[str, object]:
        return {
            "b": int(r["b_len"]),
            "k": int(r["k_split"]),
            "n_h": int(r["n_h"]),
            "n_l": int(r["n_l"]),
            "n_act": int(r["n_act_cols"]),
            "surv": int(r["surv_cnt"]),
            "sigma_1": float(r["sigma_1"]),
            "sigma_2": float(r["sigma_2"]),
            "gap_ratio": float(r["gap_ratio"]),
            "stable_rank": float(r["stable_rank"]),
            "rect_count": int(r["rect_count"]),
            "rect_excess": float(r["rect_excess_all"]),
            "exp_mix_ratio": float(r["exp_mix_rhs_over_row"]),
            "max_m_share": float(r["max_m_slice_share"]),
        }

    def _sys_row(kv: Tuple[str, Dict[str, object]]) -> Tuple[str, Dict[str, object]]:
        lbl, sp = kv
        return lbl, {
            "surv": int(sp["surv_cnt"]),
            "sigma_1": float(sp["sigma_1"]),
            "sigma_2": float(sp["sigma_2"]),
            "gap_ratio": float(sp["gap_ratio"]),
            "stable_rank": float(sp["stable_rank"]),
            "rect_count": int(sp["rect_count"]),
            "rect_excess": float(sp["rect_excess_all"]),
        }

    return {
        "prefix_zero_viols": int(prof["prefix_zero_viols"]),
        "affine_step_viols": int(prof["affine_step_viols"]),
        "trace_viols": int(prof["trace_viols"]),
        "rect_id_viols": int(prof["rect_id_viols"]),
        "gram_ref_viols": int(prof["gram_ref_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "last_b": int(prof["last_b"]),
        "last_surv": int(prof["last_surv"]),
        "last_bal_sigma1": float(prof["last_bal_sigma1"]),
        "last_bal_sigma2": float(prof["last_bal_sigma2"]),
        "last_bal_gap_ratio": float(prof["last_bal_gap_ratio"]),
        "last_bal_stable_rank": float(prof["last_bal_stable_rank"]),
        "last_bal_rect_count": int(prof["last_bal_rect_count"]),
        "last_bal_rect_excess": float(prof["last_bal_rect_excess"]),
        "last_top_gap_ratio": float(prof["last_top_gap_ratio"]),
        "last_top_stable_rank": float(prof["last_top_stable_rank"]),
        "last_diff_ratio": float(prof["last_diff_ratio"]),
        "cmp_b": int(prof["cmp_b"]),
        "bal_rows": list(map(_compact, bal_rows)),
        "top_rows": list(map(_compact, top_rows)),
        "f1a_diff_rows": list(prof["f1a_diff_rows"]),
        "system_rows": dict(map(_sys_row, sys_profs.items())),
    }


def syracuse_renewal_headroom_audit(max_bits: int = 14) -> Dict[str, object]:
    """Audit 3: Tao renewal time `tau_R`, ballot headroom bounds, & `(Z/3^K Z)^x` mixing."""
    prof = syracuse_renewal_headroom_profile(max_bits=max_bits)
    rows = tuple(prof["rows"])
    sys_profs: Dict[str, Dict[str, object]] = prof["sys_rows"]

    def _compact(r: Dict[str, object]) -> Dict[str, object]:
        return {
            "b": int(r["b_len"]),
            "l": int(r["l_len"]),
            "surv": int(r["surv_cnt"]),
            "mean_val": float(r["mean_val"]),
            "max_val": int(r["max_val"]),
            "lag1_corr": float(r["lag1_corr"]),
            "mean_tau_r": float(r["mean_tau_r"]),
            "mean_overshoot": float(r["mean_overshoot"]),
            "max_overshoot": int(r["max_overshoot"]),
            "min_log_margin": float(r["min_log_margin"]),
            "max_rel_def": float(r["max_rel_def"]),
            "tv_mod9": float(r["tv_mod9"]),
            "chi2_df_mod27": float(r["chi2_df_mod27"]),
        }

    def _sys_row(kv: Tuple[str, Dict[str, object]]) -> Tuple[str, Dict[str, object]]:
        lbl, sp = kv
        return lbl, {
            "surv": int(sp["surv_cnt"]),
            "mean_val": float(sp["mean_val"]),
            "lag1_corr": float(sp["lag1_corr"]),
            "mean_overshoot": float(sp["mean_overshoot"]),
            "mod3_div_frac": float(sp["mod3_div_frac"]),
            "tv_mod9": float(sp["tv_mod9"]),
            "chi2_df_mod27": float(sp["chi2_df_mod27"]),
        }

    return {
        "syr_eq_viols": int(prof["syr_eq_viols"]),
        "headroom_viols": int(prof["headroom_viols"]),
        "overshoot_viols": int(prof["overshoot_viols"]),
        "mod3_lock_viols": int(prof["mod3_lock_viols"]),
        "foil2_v3_sep": bool(prof["foil2_v3_sep"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "last_b": int(prof["last_b"]),
        "last_surv": int(prof["last_surv"]),
        "last_mean_val": float(prof["last_mean_val"]),
        "last_max_val": int(prof["last_max_val"]),
        "last_lag1_corr": float(prof["last_lag1_corr"]),
        "last_mean_overshoot": float(prof["last_mean_overshoot"]),
        "last_max_overshoot": int(prof["last_max_overshoot"]),
        "last_min_log_margin": float(prof["last_min_log_margin"]),
        "last_max_rel_def": float(prof["last_max_rel_def"]),
        "last_tv_mod9": float(prof["last_tv_mod9"]),
        "last_chi2_mod27": float(prof["last_chi2_mod27"]),
        "f5_mod3_div_frac": float(prof["f5_mod3_div_frac"]),
        "cmp_b": int(prof["cmp_b"]),
        "rows": list(map(_compact, rows)),
        "system_rows": dict(map(_sys_row, sys_profs.items())),
    }


def _nonperiodic_syracuse_anchor_scan(b_len: int) -> Tuple[Dict[str, object], ...]:
    """Scan `[2^B, 2^(B+1))` across `L = 2B..8B` for `SyracuseHeadroomAndBipartiteAnchorHypothesis`."""
    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    horizons = (2 * b_len, 4 * b_len, 6 * b_len, 8 * b_len)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    h_bare = SyracuseHeadroomAndBipartiteAnchorHypothesis(require_unit_nonreturn=False)
    h_unit = SyracuseHeadroomAndBipartiteAnchorHypothesis(require_unit_nonreturn=True)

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
                pass_u = 1 if (is_np and h_unit.applies_at_shell(orb, b_len)) else 0
                return is_np, is_per, pass_b, pass_u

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
            "unit_np_pass": [r[3] for r in h_rows],
        }

    return tuple(map(_eval_sys, systems))


def syracuse_headroom_foil26_audit(max_foil_bits: int = 12) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & `Pattern #13`/`#14` non-periodic honesty audit."""
    gate = build_mod3_augmented_26_foil_gate()
    h_bare = SyracuseHeadroomAndBipartiteAnchorHypothesis(require_unit_nonreturn=False)
    h_unit = SyracuseHeadroomAndBipartiteAnchorHypothesis(require_unit_nonreturn=True)
    rep_bare = gate.screen(h_bare)
    rep_unit = gate.screen(h_unit)

    def _foil_syr(fc: FoilCase) -> int:
        orb = fc.build_orbit()
        syr_bad, head_bad, m3_bad, _rel, _rh = _orbit_syracuse_anchor_stats(orb)
        return 1 if (syr_bad != 0 or (orb.in_strict_ballot and head_bad != 0) or (orb.map.a == 3 and (orb.map.c % 3) != 0 and m3_bad != 0)) else 0

    foil_syr_viols = sum(map(_foil_syr, gate.cases))

    scan_b = max(6, min(12, max_foil_bits))
    np_rows = _nonperiodic_syracuse_anchor_scan(scan_b)
    row_3p1 = np_rows[0]
    row_3m1 = np_rows[1]
    row_3p5 = np_rows[2]
    row_3p13 = np_rows[3]

    min_h = max(21, scan_b + 3)
    scan_horizons = (2 * scan_b, 4 * scan_b, 6 * scan_b, 8 * scan_b)
    np_ge_min = sum(c for h, c in zip(scan_horizons, row_3p1["np_counts"]) if h >= min_h)
    bare_ge_min = sum(p for h, p in zip(scan_horizons, row_3p1["bare_np_pass"]) if h >= min_h)
    unit_ge_min = sum(p for h, p in zip(scan_horizons, row_3p1["unit_np_pass"]) if h >= min_h)

    bare_per_only = (
        rep_bare.verdict == Verdict.PASSED
        and np_ge_min > 0
        and bare_ge_min == np_ge_min
    )
    unit_per_only = (
        rep_unit.verdict == Verdict.PASSED
        and np_ge_min > 0
        and unit_ge_min == np_ge_min
    )
    _, foil2_sep = foil2_continuation_separation((6, 8))

    return {
        "foil_syr_viols": foil_syr_viols,
        "foil2_separated": foil2_sep,
        "bare_verdict": rep_bare.verdict.value,
        "bare_killed_count": len(rep_bare.killed_by),
        "bare_killed_ids": list(rep_bare.killed_by),
        "unit_verdict": rep_unit.verdict.value,
        "unit_killed_count": len(rep_unit.killed_by),
        "unit_killed_ids": list(rep_unit.killed_by),
        "scan_b": scan_b,
        "l2b_np_3p1": int(row_3p1["np_counts"][0]),
        "l2b_np_3m1": int(row_3m1["np_counts"][0]),
        "l2b_np_3p5": int(row_3p5["np_counts"][0]),
        "l2b_np_3p13": int(row_3p13["np_counts"][0]),
        "l2b_bare_pass_3p1": int(row_3p1["bare_np_pass"][0]),
        "l2b_unit_pass_3p1": int(row_3p1["unit_np_pass"][0]),
        "bare_per_only": bare_per_only,
        "unit_per_only": unit_per_only,
        "periodic_filter_only": bare_per_only or unit_per_only,
        "nonperiodic_rows": list(np_rows),
    }


@dataclass(frozen=True)
class MahlerIncidenceSyracuseConfig:
    """Configuration for 2-Adic Mahler, Boolean KKL, 2D Incidence, & Syracuse Renewal Sprint."""

    max_bits: int = 14
    max_mahler_k: int = 8
    max_foil_bits: int = 12
    seed: int = 20261219


class MahlerIncidenceSyracuseProbe(BarrierSprintProbe):
    """Run all 4 Mahler/KKL, Bipartite Incidence, Syracuse Renewal, & 26-Foil audits."""

    name = "MahlerIncidenceSyracuseProbe"

    def run(self, config: Optional[MahlerIncidenceSyracuseConfig] = None) -> ProbeResult:
        cfg = config or MahlerIncidenceSyracuseConfig()
        a1 = mahler_kkl_influence_audit(max_bits=cfg.max_bits, max_mahler_k=cfg.max_mahler_k)
        a2 = bipartite_incidence_schatten_audit(max_bits=cfg.max_bits)
        a3 = syracuse_renewal_headroom_audit(max_bits=cfg.max_bits)
        a4 = syracuse_headroom_foil26_audit(max_foil_bits=cfg.max_foil_bits)

        exact_viols = (
            int(a1["series_viols"])
            + int(a1["scale_viols"])
            + int(a1["flip_viols"])
            + int(a1["flip_v2_viols"])
            + int(a1["mahler_recon_viols"])
            + int(a1["parseval_viols"])
            + int(a1["inf_id_viols"])
            + int(a1["poincare_viols"])
            + int(a2["prefix_zero_viols"])
            + int(a2["affine_step_viols"])
            + int(a2["trace_viols"])
            + int(a2["rect_id_viols"])
            + int(a2["gram_ref_viols"])
            + int(a3["syr_eq_viols"])
            + int(a3["headroom_viols"])
            + int(a3["overshoot_viols"])
            + int(a3["mod3_lock_viols"])
            + int(a4["foil_syr_viols"])
        )
        foil2_sep = (
            bool(a1["foil2_separated"])
            and bool(a2["foil2_separated"])
            and bool(a3["foil2_separated"])
            and bool(a4["foil2_separated"])
        )
        closes_front_ii = (
            (int(a4["bare_killed_count"]) == 0 and (not bool(a4["bare_per_only"])))
            or (int(a4["unit_killed_count"]) == 0 and (not bool(a4["unit_per_only"])))
        )

        if exact_viols == 0 and foil2_sep and closes_front_ii:
            verdict = Verdict.PASSED
            evidence_mode = "mahler_incidence_or_syracuse_cleared_wall1_gate"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0240_mahler_kkl_incidence_and_syracuse_renewal_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "a1_last_b": a1["last_b"],
            "a1_last_norm_total_inf": a1["last_norm_total_inf"],
            "a1_last_msb_over_lsb": a1["last_msb_over_lsb"],
            "a1_last_stab_05": a1["last_stab_05"],
            "a1_mahler_min_amice": a1["mahler_min_amice"],
            "a2_last_b": a2["last_b"],
            "a2_last_bal_gap_ratio": a2["last_bal_gap_ratio"],
            "a2_last_bal_stable_rank": a2["last_bal_stable_rank"],
            "a2_last_bal_rect_excess": a2["last_bal_rect_excess"],
            "a2_last_diff_ratio": a2["last_diff_ratio"],
            "a3_last_b": a3["last_b"],
            "a3_last_mean_val": a3["last_mean_val"],
            "a3_last_lag1_corr": a3["last_lag1_corr"],
            "a3_last_mean_overshoot": a3["last_mean_overshoot"],
            "a3_last_tv_mod9": a3["last_tv_mod9"],
            "a3_last_chi2_mod27": a3["last_chi2_mod27"],
            "a4_bare_verdict": a4["bare_verdict"],
            "a4_bare_killed_count": a4["bare_killed_count"],
            "a4_unit_verdict": a4["unit_verdict"],
            "a4_unit_killed_count": a4["unit_killed_count"],
            "a4_bare_per_only": a4["bare_per_only"],
            "a4_unit_per_only": a4["unit_per_only"],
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
                        "id": "DE-0240",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_msb_over_lsb": a1["last_msb_over_lsb"],
                        "a2_bal_gap_ratio": a2["last_bal_gap_ratio"],
                        "a3_mean_val": a3["last_mean_val"],
                        "a4_bare_verdict": a4["bare_verdict"],
                        "a4_unit_verdict": a4["unit_verdict"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "MahlerIncidenceSyracuseConfig",
    "MahlerIncidenceSyracuseProbe",
    "SyracuseHeadroomAndBipartiteAnchorHypothesis",
    "bipartite_incidence_schatten_audit",
    "mahler_kkl_influence_audit",
    "syracuse_headroom_foil26_audit",
    "syracuse_renewal_headroom_audit",
]

# APAF Bioinformatics | mahler_incidence_syracuse_sprint.py | Approved | 2026-12-19