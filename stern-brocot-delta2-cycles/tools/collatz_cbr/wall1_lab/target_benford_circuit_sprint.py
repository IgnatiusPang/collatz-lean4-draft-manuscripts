"""Wall 1 Multi-Horizon Target-Shell, Benford-Furstenberg, & Kappa-Circuit LTE Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from typing import Dict, Optional, Tuple

from .foil_gate import FoilCase, Hypothesis, build_mod3_augmented_26_foil_gate
from .grid2d import foil2_continuation_separation, v2
from .models import Orbit, ShortcutMap, Verdict
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe
from .target_benford_circuit_ops import (
    benford_furstenberg_convergent_profile,
    kappa_circuit_cofactor_lte_profile,
    target_shell_conductor_spectrum_profile,
)


def _orbit_circuit_excess_stats(orbit: Orbit) -> Tuple[int, int, float, int]:
    """Return `(coupling_or_tel_viols, sign_viols, exc_lambda, ret_hits)` loop-free."""
    a_val = orbit.map.a
    c_val = orbit.map.c
    alpha = a_val - 2
    l_tot = orbit.horizon
    states = orbit.states
    ret_hits = sum(1 for s in states[1:] if s == orbit.x0)

    def _step(
        acc: Tuple[bool, int, int, int, int, Tuple[Tuple[int, int, int, int, int], ...]],
        _idx: int,
    ) -> Tuple[bool, int, int, int, int, Tuple[Tuple[int, int, int, int, int], ...]]:
        active, steps_used, u_cur, num_p, den_p, circs = acc
        if (not active) or steps_used >= l_tot:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        lin_val = alpha * u_cur + c_val
        if lin_val == 0:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        r_j = v2(lin_val)
        if r_j <= 0 or (steps_used + r_j) >= l_tot:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        q_j = lin_val >> r_j
        a_rj = a_val ** r_j
        p_num = a_rj * q_j - c_val
        if p_num % alpha != 0:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        p_j = p_num // alpha
        if p_j == 0:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        s_j = v2(p_j)
        if s_j <= 0 or (steps_used + r_j + s_j) > l_tot:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        u_nxt = p_j >> s_j
        nxt_lin = alpha * u_nxt + c_val
        if nxt_lin == 0:
            return (False, steps_used, u_cur, num_p, den_p, circs)
        r_nxt = v2(nxt_lin)
        q_nxt = nxt_lin >> r_nxt
        term_num = a_rj * q_j + c_val * ((1 << s_j) - 1)
        term_den = a_rj * q_j
        return (
            True,
            steps_used + r_j + s_j,
            u_nxt,
            num_p * term_num,
            den_p * term_den,
            circs + ((r_j, s_j, q_j, r_nxt, q_nxt),),
        )

    _act, steps_tot, u_end, num_prod, den_prod, circs = reduce(
        _step,
        range(l_tot),
        (True, 0, orbit.x0, 1, 1, ()),
    )
    m_tot = sum(c[0] for c in circs)
    lin_u1 = alpha * orbit.x0 + c_val
    lin_uend = alpha * u_end + c_val
    tel_bad = 0 if (num_prod * (a_val ** m_tot) * lin_u1 == den_prod * (1 << steps_tot) * lin_uend) else 1

    def _chk(circ: Tuple[int, int, int, int, int]) -> Tuple[int, int]:
        r_j, s_j, q_j, r_nxt, q_nxt = circ
        lhs = ((1 << (s_j + r_nxt)) * q_nxt) - ((a_val ** r_j) * q_j)
        rhs = c_val * ((1 << s_j) - 1)
        coup_bad = 0 if lhs == rhs else 1
        sign_bad = 1 if (c_val <= 0 or lhs <= 0) else 0
        return coup_bad, sign_bad

    chk_rows = tuple(map(_chk, circs))
    tot_bad = tel_bad + sum(r[0] for r in chk_rows)
    sign_viols = sum(r[1] for r in chk_rows) + (1 if len(circs) == 0 else 0)
    diff_nd = num_prod - den_prod
    hi_nd = max(abs(diff_nd), abs(den_prod), 1).bit_length()
    sh_nd = max(0, hi_nd - 900)
    exc_lambda = (float(diff_nd >> sh_nd) / float(den_prod >> sh_nd)) if den_prod > 0 else 1.0
    return tot_bad, sign_viols, exc_lambda, ret_hits


@dataclass(frozen=True)
class CircuitPositiveExcessAndTargetAnchorHypothesis(Hypothesis):
    """Falsifiable Wall 1 hypothesis coupling `c = 1 (mod 3)` polarity, positive circuit excess, & `[2^B, 2^(B+1))`."""

    require_unit_nonreturn: bool = False

    @property
    def name(self) -> str:
        return "CircuitPositiveExcessAndTargetAnchorHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or not orbit.in_strict_ballot:
            return False
        eff_b = max(1, shell_b)
        if orbit.horizon < max(21, eff_b + 3):
            return False
        if orbit.x0 < (1 << eff_b) or orbit.x0 >= (1 << (eff_b + 1)):
            return False
        if (orbit.map.c % 3) != 1:
            return False
        tot_bad, sign_viols, exc_lambda, ret_hits = _orbit_circuit_excess_stats(orbit)
        if tot_bad != 0 or sign_viols != 0 or exc_lambda >= 0.5:
            return False
        if self.require_unit_nonreturn and (orbit.map.c != 1 or ret_hits != 0):
            return False
        return True

    def applies(self, orbit: Orbit) -> bool:
        eff_b = max(1, orbit.horizon // 21)
        return self.applies_at_shell(orbit, eff_b)


def target_shell_conductor_spectrum_audit(max_horizon_l: int = 14) -> Dict[str, object]:
    """Audit 1: Multi-horizon shifted `[2^B, 2^(B+1))` inside `Z/2^L Z` conductor spectrum."""
    prof = target_shell_conductor_spectrum_profile(max_horizon_l=max_horizon_l)
    rows = tuple(prof["rows"])

    def _compact(r: Dict[str, object]) -> Dict[str, object]:
        return {
            "b": int(r["b_len"]),
            "l": int(r["l_len"]),
            "gap": int(r["gap"]),
            "surv_pos": int(r["surv_pos"]),
            "surv_neg": int(r["surv_neg"]),
            "main": float(r["main_term"]),
            "tgt_cs_ratio": float(r["tgt_cs_over_main"]),
            "tgt_l1_ratio": float(r["tgt_l1_over_main"]),
            "cram_cs_ratio": float(r["cram_tgt_cs_over_main"]),
            "signed_ratio": float(r["signed_delta_over_main"]),
            "f1a_gap_ratio": float(r["f1a_gap_over_main"]),
            "im_share": float(r["im_energy_share"]),
        }

    return {
        "low_cond_viols": int(prof["low_cond_viols"]),
        "iv_viols": int(prof["iv_viols"]),
        "shift_viols": int(prof["shift_viols"]),
        "conj_viols": int(prof["conj_viols"]),
        "parseval_viols": int(prof["parseval_viols"]),
        "f1a_im_viols": int(prof["f1a_im_viols"]),
        "f1a_re_viols": int(prof["f1a_re_viols"]),
        "f5_viols": int(prof["f5_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "cs_sub_unit": bool(prof["cs_sub_unit"]),
        "last_b": int(prof["last_b"]),
        "last_l": int(prof["last_l"]),
        "l2b_first_tgt_cs_ratio": float(prof["l2b_first_tgt_cs_ratio"]),
        "l2b_last_tgt_cs_ratio": float(prof["l2b_last_tgt_cs_ratio"]),
        "l2b_last_cram_cs_ratio": float(prof["l2b_last_cram_cs_ratio"]),
        "b5_growth_ratios": list(prof["b5_growth_ratios"]),
        "last_tgt_cs_ratio": float(prof["last_tgt_cs_ratio"]),
        "last_tgt_l1_ratio": float(prof["last_tgt_l1_ratio"]),
        "last_f1a_gap_ratio": float(prof["last_f1a_gap_ratio"]),
        "last_im_share": float(prof["last_im_share"]),
        "f5_tgt_cs_ratio": float(prof["f5_row"]["tgt_cs_over_main"]),
        "f5_surv_pos": int(prof["f5_row"]["surv_pos"]),
        "rows": list(map(_compact, rows)),
    }


def benford_furstenberg_convergent_audit(max_bits: int = 14) -> Dict[str, object]:
    """Audit 2: Benford log-space discrepancy, Furstenberg foliation, & CF convergent valleys."""
    prof = benford_furstenberg_convergent_profile(max_bits=max_bits)
    rows = tuple(prof["rows"])
    sys_profs: Dict[str, Dict[str, object]] = prof["sys_rows"]

    def _compact(r: Dict[str, object]) -> Dict[str, object]:
        return {
            "b": int(r["b_len"]),
            "l": int(r["horizon_l"]),
            "surv": int(r["surv_cnt"]),
            "d_unif_0": float(r["d_unif_0"]),
            "d_benf_0": float(r["d_benf_0"]),
            "d_unif_l": float(r["d_unif_l"]),
            "d_benf_l": float(r["d_benf_l"]),
            "mean_birkhoff_d1": float(r["mean_birkhoff_d1"]),
            "max_birkhoff_d1": float(r["max_birkhoff_d1"]),
            "mean_drift_l": float(r["mean_drift_l"]),
            "max_drift_l": float(r["max_drift_l"]),
            "convergents": list(r["convergent_valleys"]),
        }

    def _sys_row(kv: Tuple[str, Dict[str, object]]) -> Tuple[str, Dict[str, object]]:
        lbl, sp = kv
        return lbl, {
            "surv": int(sp["surv_cnt"]),
            "d_unif_l": float(sp["d_unif_l"]),
            "d_benf_l": float(sp["d_benf_l"]),
            "mean_birkhoff_d1": float(sp["mean_birkhoff_d1"]),
            "mean_drift_l": float(sp["mean_drift_l"]),
            "max_drift_l": float(sp["max_drift_l"]),
        }

    return {
        "drift_id_viols": int(prof["drift_id_viols"]),
        "drift_sign_viols": int(prof["drift_sign_viols"]),
        "foliation_viols": int(prof["foliation_viols"]),
        "benford_base_viols": int(prof["benford_base_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "last_b": int(prof["last_b"]),
        "last_surv": int(prof["last_surv"]),
        "last_d_benf_0": float(prof["last_d_benf_0"]),
        "last_d_benf_l": float(prof["last_d_benf_l"]),
        "last_d_unif_l": float(prof["last_d_unif_l"]),
        "last_mean_birkhoff_d1": float(prof["last_mean_birkhoff_d1"]),
        "last_max_drift_l": float(prof["last_max_drift_l"]),
        "cmp_b": int(prof["cmp_b"]),
        "rows": list(map(_compact, rows)),
        "system_rows": dict(map(_sys_row, sys_profs.items())),
    }


def kappa_circuit_cofactor_lte_audit(max_bits: int = 14) -> Dict[str, object]:
    """Audit 3: Universal kappa-circuit cofactor coupling & valley 3-adic LTE law."""
    prof = kappa_circuit_cofactor_lte_profile(max_bits=max_bits)
    rows = tuple(prof["rows"])
    sys_profs: Dict[str, Dict[str, object]] = prof["sys_rows"]

    def _compact(r: Dict[str, object]) -> Dict[str, object]:
        return {
            "b": int(r["b_len"]),
            "l": int(r["horizon_l"]),
            "surv": int(r["surv_cnt"]),
            "min_kappa": int(r["min_kappa"]),
            "mean_kappa": float(r["mean_kappa"]),
            "max_kappa": int(r["max_kappa"]),
            "even_s_frac": float(r["even_s_frac"]),
            "v3_pos_frac": float(r["v3_pos_frac"]),
            "mean_v3_q": float(r["mean_v3_q"]),
            "max_v3_q": int(r["max_v3_q"]),
            "min_log2_q": float(r["min_log2_q"]),
            "mean_excess_lambda": float(r["mean_excess_lambda"]),
            "max_excess_lambda": float(r["max_excess_lambda"]),
        }

    def _sys_row(kv: Tuple[str, Dict[str, object]]) -> Tuple[str, Dict[str, object]]:
        lbl, sp = kv
        return lbl, {
            "surv": int(sp["surv_cnt"]),
            "mean_kappa": float(sp["mean_kappa"]),
            "max_kappa": int(sp["max_kappa"]),
            "v3_pos_frac": float(sp["v3_pos_frac"]),
            "min_log2_q": float(sp["min_log2_q"]),
            "mean_excess_lambda": float(sp["mean_excess_lambda"]),
        }

    return {
        "cofactor_odd_viols": int(prof["cofactor_odd_viols"]),
        "coupling_viols": int(prof["coupling_viols"]),
        "sign_viols": int(prof["sign_viols"]),
        "telescope_viols": int(prof["telescope_viols"]),
        "lte_odd_s_viols": int(prof["lte_odd_s_viols"]),
        "lte_even_s_viols": int(prof["lte_even_s_viols"]),
        "foil2_v3_zero_viols": int(prof["foil2_v3_zero_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "last_b": int(prof["last_b"]),
        "last_surv": int(prof["last_surv"]),
        "last_mean_kappa": float(prof["last_mean_kappa"]),
        "last_max_kappa": int(prof["last_max_kappa"]),
        "last_even_s_frac": float(prof["last_even_s_frac"]),
        "last_v3_pos_frac": float(prof["last_v3_pos_frac"]),
        "last_max_v3_q": int(prof["last_max_v3_q"]),
        "last_min_log2_q": float(prof["last_min_log2_q"]),
        "last_mean_excess_lambda": float(prof["last_mean_excess_lambda"]),
        "last_max_excess_lambda": float(prof["last_max_excess_lambda"]),
        "cmp_b": int(prof["cmp_b"]),
        "rows": list(map(_compact, rows)),
        "system_rows": dict(map(_sys_row, sys_profs.items())),
    }


def _nonperiodic_circuit_anchor_scan(b_len: int) -> Tuple[Dict[str, object], ...]:
    """Scan `[2^B, 2^(B+1))` across `L = 2B..8B` for `CircuitPositiveExcessAndTargetAnchorHypothesis`."""
    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    horizons = (2 * b_len, 4 * b_len, 6 * b_len, 8 * b_len)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    h_bare = CircuitPositiveExcessAndTargetAnchorHypothesis(require_unit_nonreturn=False)
    h_unit = CircuitPositiveExcessAndTargetAnchorHypothesis(require_unit_nonreturn=True)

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


def circuit_positive_excess_foil26_audit(max_foil_bits: int = 12) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & `Pattern #13`/`#14` non-periodic honesty audit."""
    gate = build_mod3_augmented_26_foil_gate()
    h_bare = CircuitPositiveExcessAndTargetAnchorHypothesis(require_unit_nonreturn=False)
    h_unit = CircuitPositiveExcessAndTargetAnchorHypothesis(require_unit_nonreturn=True)
    rep_bare = gate.screen(h_bare)
    rep_unit = gate.screen(h_unit)

    def _foil_tel(fc: FoilCase) -> int:
        orb = fc.build_orbit()
        tot_bad, _sgn, _lam, _rh = _orbit_circuit_excess_stats(orb)
        return 1 if tot_bad != 0 else 0

    foil_tel_viols = sum(map(_foil_tel, gate.cases))

    scan_b = max(6, min(12, max_foil_bits))
    np_rows = _nonperiodic_circuit_anchor_scan(scan_b)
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
        "foil_tel_viols": foil_tel_viols,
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
class TargetBenfordCircuitConfig:
    """Configuration for Target-Shell Conductor, Benford-Furstenberg, & Kappa-Circuit LTE Sprint."""

    max_horizon_l: int = 14
    max_bits: int = 14
    max_foil_bits: int = 12
    seed: int = 20261219


class TargetBenfordCircuitProbe(BarrierSprintProbe):
    """Run all 4 Target-Shell, Benford-Furstenberg, Kappa-Circuit LTE, & 26-Foil audits."""

    name = "TargetBenfordCircuitProbe"

    def run(self, config: Optional[TargetBenfordCircuitConfig] = None) -> ProbeResult:
        cfg = config or TargetBenfordCircuitConfig()
        a1 = target_shell_conductor_spectrum_audit(max_horizon_l=cfg.max_horizon_l)
        a2 = benford_furstenberg_convergent_audit(max_bits=cfg.max_bits)
        a3 = kappa_circuit_cofactor_lte_audit(max_bits=cfg.max_bits)
        a4 = circuit_positive_excess_foil26_audit(max_foil_bits=cfg.max_foil_bits)

        exact_viols = (
            int(a1["low_cond_viols"])
            + int(a1["iv_viols"])
            + int(a1["shift_viols"])
            + int(a1["conj_viols"])
            + int(a1["parseval_viols"])
            + int(a1["f1a_im_viols"])
            + int(a1["f1a_re_viols"])
            + int(a1["f5_viols"])
            + int(a2["drift_id_viols"])
            + int(a2["drift_sign_viols"])
            + int(a2["foliation_viols"])
            + int(a2["benford_base_viols"])
            + int(a3["cofactor_odd_viols"])
            + int(a3["coupling_viols"])
            + int(a3["sign_viols"])
            + int(a3["telescope_viols"])
            + int(a3["lte_odd_s_viols"])
            + int(a3["lte_even_s_viols"])
            + int(a3["foil2_v3_zero_viols"])
            + int(a4["foil_tel_viols"])
        )
        foil2_sep = (
            bool(a1["foil2_separated"])
            and bool(a2["foil2_separated"])
            and bool(a3["foil2_separated"])
            and bool(a4["foil2_separated"])
        )
        closes_front_i = bool(a1["cs_sub_unit"])
        closes_front_ii = (
            (int(a4["bare_killed_count"]) == 0 and (not bool(a4["bare_per_only"])))
            or (int(a4["unit_killed_count"]) == 0 and (not bool(a4["unit_per_only"])))
        )

        if exact_viols == 0 and foil2_sep and (closes_front_i or closes_front_ii):
            verdict = Verdict.PASSED
            evidence_mode = "target_benford_or_circuit_cleared_wall1_gate"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0239_target_shell_benford_and_kappa_circuit_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "a1_last_b": a1["last_b"],
            "a1_last_l": a1["last_l"],
            "a1_last_tgt_cs_ratio": a1["last_tgt_cs_ratio"],
            "a1_last_tgt_l1_ratio": a1["last_tgt_l1_ratio"],
            "a1_last_f1a_gap_ratio": a1["last_f1a_gap_ratio"],
            "a1_last_im_share": a1["last_im_share"],
            "a2_last_b": a2["last_b"],
            "a2_last_d_benf_0": a2["last_d_benf_0"],
            "a2_last_d_benf_l": a2["last_d_benf_l"],
            "a2_last_d_unif_l": a2["last_d_unif_l"],
            "a2_last_mean_birkhoff_d1": a2["last_mean_birkhoff_d1"],
            "a2_last_max_drift_l": a2["last_max_drift_l"],
            "a3_last_b": a3["last_b"],
            "a3_last_mean_kappa": a3["last_mean_kappa"],
            "a3_last_max_kappa": a3["last_max_kappa"],
            "a3_last_even_s_frac": a3["last_even_s_frac"],
            "a3_last_v3_pos_frac": a3["last_v3_pos_frac"],
            "a3_last_min_log2_q": a3["last_min_log2_q"],
            "a3_last_max_excess_lambda": a3["last_max_excess_lambda"],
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
                        "id": "DE-0239",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_tgt_cs_ratio": a1["last_tgt_cs_ratio"],
                        "a2_d_benf_l": a2["last_d_benf_l"],
                        "a3_v3_pos_frac": a3["last_v3_pos_frac"],
                        "a4_bare_verdict": a4["bare_verdict"],
                        "a4_unit_verdict": a4["unit_verdict"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "CircuitPositiveExcessAndTargetAnchorHypothesis",
    "TargetBenfordCircuitConfig",
    "TargetBenfordCircuitProbe",
    "benford_furstenberg_convergent_audit",
    "circuit_positive_excess_foil26_audit",
    "kappa_circuit_cofactor_lte_audit",
    "target_shell_conductor_spectrum_audit",
]

# APAF Bioinformatics | target_benford_circuit_sprint.py | Approved | 2026-12-19
