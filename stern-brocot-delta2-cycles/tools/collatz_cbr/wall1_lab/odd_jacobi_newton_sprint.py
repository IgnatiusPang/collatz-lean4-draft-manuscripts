"""Wall 1 Odd-Character, Syracuse Jacobi/Smoothness, & Hensel-Newton Carry Poly Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
import math
from typing import Dict, Optional, Tuple

from .foil_gate import FoilCase, Hypothesis, build_mod3_augmented_26_foil_gate
from .grid2d import foil2_continuation_separation, v2
from .models import Orbit, ShortcutMap, Verdict
from .odd_jacobi_newton_ops import (
    carry_polynomial_newton_profile,
    jacobi_smoothness_orbit_profile,
    jacobi_symbol,
    odd_char_sign_asymmetry_profile,
)
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe


def _orbit_jacobi_hensel_stats(orbit: Orbit) -> Tuple[int, int, int, int, int]:
    """Return `(j3p1_bad, alg_bad, hensel_bad, v_diff, ret_hits)` along `orbit` loop-free."""
    a_val = orbit.map.a
    c_val = orbit.map.c
    states = orbit.states
    l_len = orbit.horizon
    ret_hits = sum(1 for st in states[1:] if st == orbit.x0)

    def _collect_ones(acc: list, t_idx: int) -> list:
        if (states[t_idx] & 1) == 1:
            acc.append(t_idx)
        return acc

    ones_pos = tuple(reduce(_collect_ones, range(l_len), []))
    m_deg = len(ones_pos)

    def _syr_step(acc: Tuple[int, int, int, int], _j: int) -> Tuple[int, int, int, int]:
        x_cur, j3p1_bad, alg_bad, ok_flag = acc
        if ok_flag == 0 or x_cur <= 0 or (x_cur & 1) == 0:
            return (x_cur, j3p1_bad, alg_bad, 0)
        raw_val = a_val * x_cur + c_val
        if raw_val <= 0:
            return (x_cur, j3p1_bad + 1, alg_bad, 0)
        v_t = v2(raw_val)
        x_nxt = raw_val >> v_t
        if x_nxt <= 0 or (x_nxt & 1) == 0:
            return (x_nxt, j3p1_bad + 1, alg_bad, 0)
        j_xy = jacobi_symbol(x_cur, x_nxt)
        j_yx = jacobi_symbol(x_nxt, x_cur)
        law_xy = -1 if (v_t & 1) == 1 else 1
        law_yx = -1 if ((v_t & 1) == 1 and ((x_cur * x_cur - 1) >> 3) % 2 == 1) else 1
        bad_3p1 = 0 if (j_xy == law_xy and j_yx == law_yx) else 1
        bad_gen = 0 if j_xy == jacobi_symbol(-a_val * c_val, x_nxt) else 1
        return (x_nxt, j3p1_bad + bad_3p1, alg_bad + bad_gen, 1)

    _x_last, j3p1_bad, alg_bad, _ok = reduce(_syr_step, range(m_deg), (orbit.x0, 0, 0, 1))

    y_end = states[-1]
    if m_deg == 0 or (a_val & 1) == 0 or not ones_pos or ones_pos[0] != 0:
        return (j3p1_bad, alg_bad, 1, 0, ret_hits)

    vy = v2(y_end) if y_end != 0 else 0
    k_target = l_len + vy
    k_prec = k_target + 2
    mod_k = 1 << k_prec
    mask_k = mod_k - 1
    coeffs = (orbit.x0,) + tuple((1 << ones_pos[j_idx]) * c_val for j_idx in range(m_deg))

    def _eval_and_deriv(x_mod: int) -> Tuple[int, int]:
        def _horner(acc: Tuple[int, int], k_idx: int) -> Tuple[int, int]:
            val_p, val_dp = acc
            val_dp_nxt = (val_dp * x_mod + val_p) & mask_k
            val_p_nxt = (val_p * x_mod + coeffs[k_idx]) & mask_k
            return (val_p_nxt, val_dp_nxt)

        return reduce(_horner, range(m_deg + 1), (0, 0))

    n_hensel = max(3, int(math.ceil(math.log2(max(4, k_prec)))) + 1)

    def _lift(alpha_cur: int, _step: int) -> int:
        p_val, dp_val = _eval_and_deriv(alpha_cur)
        if p_val == 0 or (dp_val & 1) == 0:
            return alpha_cur
        return (alpha_cur - p_val * pow(dp_val, -1, mod_k)) & mask_k

    alpha_root = reduce(_lift, range(n_hensel), a_val & mask_k)
    p_res, dp_end = _eval_and_deriv(alpha_root)
    diff_a = (alpha_root - a_val) & mask_k
    v_diff = v2(diff_a) if diff_a != 0 else k_prec
    hensel_bad = 0 if ((dp_end & 1) == 1 and (p_res % (1 << k_target)) == 0 and v_diff >= l_len) else 1
    return (j3p1_bad, alg_bad, hensel_bad, v_diff, ret_hits)


@dataclass(frozen=True)
class JacobiHenselPolynomialAnchorHypothesis(Hypothesis):
    """Falsifiable Wall 1 hypothesis coupling `3x+1` Jacobi law, Descartes `c>0`, & Hensel lift."""

    require_unit_nonreturn: bool = False

    @property
    def name(self) -> str:
        return "JacobiHenselPolynomialAnchorHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or (orbit.map.c % 3) == 0 or not orbit.in_strict_ballot:
            return False
        eff_b = max(1, shell_b)
        if orbit.horizon < max(21, eff_b + 3):
            return False
        if orbit.map.c <= 0:
            return False
        j3p1_bad, _alg_bad, hensel_bad, v_diff, ret_hits = _orbit_jacobi_hensel_stats(orbit)
        if j3p1_bad != 0 or hensel_bad != 0 or v_diff < orbit.horizon:
            return False
        if self.require_unit_nonreturn:
            if orbit.x0 < (1 << eff_b) or orbit.x0 >= (1 << (eff_b + 1)):
                return False
            if orbit.map.c != 1 or ret_hits != 0:
                return False
        return True

    def applies(self, orbit: Orbit) -> bool:
        eff_b = max(1, orbit.horizon // 21)
        return self.applies_at_shell(orbit, eff_b)


def odd_char_sign_asymmetry_audit(
    max_bits: int = 14,
    max_ballot_bits: int = 12,
) -> Dict[str, object]:
    """Audit 1: Even/odd Dirichlet character decomposition & skew `M_B(u; chi_{-4})`."""
    prof = odd_char_sign_asymmetry_profile(
        max_bits=max_bits,
        max_ballot_bits=max_ballot_bits,
    )
    cram_b2 = tuple(prof["cramer_bsub2_rows"])
    cram_half = tuple(prof["cramer_half_rows"])
    bal_b2 = tuple(prof["ballot_bsub2_rows"])
    last_b2 = cram_b2[-1]
    last_half = cram_half[-1]
    last_bal = bal_b2[-1]
    return {
        "re_zero_viols": int(prof["re_zero_viols"]),
        "mellin_id_viols": int(prof["mellin_id_viols"]),
        "f1a_flip_viols": int(prof["f1a_flip_viols"]),
        "eo_parseval_viols": int(prof["eo_parseval_viols"]),
        "win_odd_viols": int(prof["win_odd_viols"]),
        "phys_split_viols": int(prof["phys_split_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "last_b": int(last_b2["b"]),
        "last_b2_im_share": float(last_b2["im_share"]),
        "last_b2_max_im_m": float(last_b2["max_im_m_ratio"]),
        "last_b2_top_cs": float(last_b2["top_cs"]),
        "last_b2_cs_even": float(last_b2["cs_even"]),
        "last_b2_cs_odd": float(last_b2["cs_odd"]),
        "last_b2_abs_win_odd": float(last_b2["abs_win_odd"]),
        "last_b2_p_box_odd": float(last_b2["p_box_odd"]),
        "last_half_im_share": float(last_half["im_share"]),
        "last_half_cs_odd": float(last_half["cs_odd"]),
        "last_bal_b": int(last_bal["b"]),
        "last_bal_im_share": float(last_bal["im_share"]),
        "last_bal_cs_odd": float(last_bal["cs_odd"]),
        "cramer_bsub2_rows": list(cram_b2),
        "cramer_half_rows": list(cram_half),
        "ballot_bsub2_rows": list(bal_b2),
        "f5_row": dict(prof["f5_row"]),
    }


def jacobi_smoothness_orbit_audit(max_bits: int = 14) -> Dict[str, object]:
    """Audit 2: Exact Syracuse quadratic reciprocity laws & multiplicative smoothness."""
    prof = jacobi_smoothness_orbit_profile(max_bits=max_bits)
    b_rows = tuple(prof["b_rows"])
    last_r = b_rows[-1]
    return {
        "jacobi_3p1_viols": int(prof["jacobi_3p1_viols"]),
        "jacobi_3m1_viols": int(prof["jacobi_3m1_viols"]),
        "jacobi_gen_viols": int(prof["jacobi_gen_viols"]),
        "jacobi_global_viols": int(prof["jacobi_global_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "cmp_bits": int(prof["cmp_bits"]),
        "last_b": int(last_r["b"]),
        "last_surv": int(last_r["surv"]),
        "last_mean_liou": float(last_r["mean_liou"]),
        "last_mean_chowla": float(last_r["mean_chowla"]),
        "last_mean_sqf": float(last_r["mean_sqf"]),
        "last_mean_smooth": float(last_r["mean_smooth"]),
        "b_rows": list(b_rows),
        "system_rows": dict(prof["system_rows"]),
    }


def carry_polynomial_newton_audit(max_bits: int = 14, fft_size: int = 128) -> Dict[str, object]:
    """Audit 3: Target-shell carry polynomials, Hensel lifting, Descartes, `NP_2`, & Mahler."""
    prof = carry_polynomial_newton_profile(max_bits=max_bits, fft_size=fft_size)
    b_rows = tuple(prof["b_rows"])
    last_r = b_rows[-1]
    return {
        "eval_viols": int(prof["eval_viols"]),
        "hensel_odd_viols": int(prof["hensel_odd_viols"]),
        "hensel_lift_viols": int(prof["hensel_lift_viols"]),
        "descartes_viols": int(prof["descartes_viols"]),
        "jensen_viols": int(prof["jensen_viols"]),
        "np2_slope_viols": int(prof["np2_slope_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "cmp_bits": int(prof["cmp_bits"]),
        "fft_size": int(prof["fft_size"]),
        "last_b": int(last_r["b"]),
        "last_count": int(last_r["count"]),
        "last_mean_verts": float(last_r["mean_verts"]),
        "last_mean_area": float(last_r["mean_area"]),
        "last_mean_max_slope": float(last_r["mean_max_slope"]),
        "last_mean_mahler_ex": float(last_r["mean_mahler_ex"]),
        "b_rows": list(b_rows),
        "unif_c12_row": dict(prof["unif_c12_row"]),
        "system_rows": dict(prof["system_rows"]),
    }


def _nonperiodic_jacobi_anchor_scan(b_len: int) -> Tuple[Dict[str, object], ...]:
    """Scan `[2^B, 2^(B+1))` across `L = 2B..8B` for `JacobiHenselPolynomialAnchorHypothesis`."""
    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    horizons = (2 * b_len, 4 * b_len, 6 * b_len, 8 * b_len)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    h_bare = JacobiHenselPolynomialAnchorHypothesis(require_unit_nonreturn=False)
    h_unit = JacobiHenselPolynomialAnchorHypothesis(require_unit_nonreturn=True)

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
                return (is_np, is_per, pass_b, pass_u)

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


def jacobi_hensel_foil26_audit(max_foil_bits: int = 12) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & `Pattern #13`/`#14` non-periodic honesty audit."""
    gate = build_mod3_augmented_26_foil_gate()
    h_bare = JacobiHenselPolynomialAnchorHypothesis(require_unit_nonreturn=False)
    h_unit = JacobiHenselPolynomialAnchorHypothesis(require_unit_nonreturn=True)
    rep_bare = gate.screen(h_bare)
    rep_unit = gate.screen(h_unit)

    def _foil_exact_bad(fc: FoilCase) -> int:
        orb = fc.build_orbit()
        _j3p1, alg_bad, hensel_bad, _vd, _rh = _orbit_jacobi_hensel_stats(orb)
        return 1 if (alg_bad != 0 or hensel_bad != 0) else 0

    foil_exact_viols = sum(map(_foil_exact_bad, gate.cases))

    scan_b = max(6, min(12, max_foil_bits))
    np_rows = _nonperiodic_jacobi_anchor_scan(scan_b)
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
        "foil_exact_viols": foil_exact_viols,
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
class OddJacobiNewtonConfig:
    """Configuration for Odd-Char Sign-Asymmetry, Jacobi/Smoothness, & Hensel-Newton Sprint."""

    max_bits: int = 14
    max_ballot_bits: int = 12
    max_foil_bits: int = 12
    fft_size: int = 128
    seed: int = 20261219


class OddJacobiNewtonProbe(BarrierSprintProbe):
    """Run all 4 Odd-Character, Syracuse Jacobi/Smoothness, & Hensel-Newton audits."""

    name = "OddJacobiNewtonProbe"

    def run(self, config: Optional[OddJacobiNewtonConfig] = None) -> ProbeResult:
        cfg = config or OddJacobiNewtonConfig()
        a1 = odd_char_sign_asymmetry_audit(
            max_bits=cfg.max_bits,
            max_ballot_bits=cfg.max_ballot_bits,
        )
        a2 = jacobi_smoothness_orbit_audit(max_bits=cfg.max_bits)
        a3 = carry_polynomial_newton_audit(max_bits=cfg.max_bits, fft_size=cfg.fft_size)
        a4 = jacobi_hensel_foil26_audit(max_foil_bits=cfg.max_foil_bits)

        exact_viols = (
            int(a1["re_zero_viols"])
            + int(a1["mellin_id_viols"])
            + int(a1["f1a_flip_viols"])
            + int(a1["eo_parseval_viols"])
            + int(a1["win_odd_viols"])
            + int(a1["phys_split_viols"])
            + int(a2["jacobi_3p1_viols"])
            + int(a2["jacobi_3m1_viols"])
            + int(a2["jacobi_gen_viols"])
            + int(a2["jacobi_global_viols"])
            + int(a3["eval_viols"])
            + int(a3["hensel_odd_viols"])
            + int(a3["hensel_lift_viols"])
            + int(a3["descartes_viols"])
            + int(a3["jensen_viols"])
            + int(a3["np2_slope_viols"])
            + int(a4["foil_exact_viols"])
        )
        foil2_sep = (
            bool(a1["foil2_separated"])
            and bool(a2["foil2_separated"])
            and bool(a3["foil2_separated"])
            and bool(a4["foil2_separated"])
        )
        closes_front_i = (
            float(a1["last_b2_cs_odd"]) < 1.0
            and float(a1["last_bal_cs_odd"]) < 1.0
        )
        closes_front_ii = (
            (int(a4["bare_killed_count"]) == 0 and (not bool(a4["bare_per_only"])))
            or (int(a4["unit_killed_count"]) == 0 and (not bool(a4["unit_per_only"])))
        )

        if exact_viols == 0 and foil2_sep and (closes_front_i or closes_front_ii):
            verdict = Verdict.PASSED
            evidence_mode = "odd_jacobi_or_newton_cleared_wall1_gate"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0242_odd_char_jacobi_smoothness_and_newton_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "a1_last_b": a1["last_b"],
            "a1_last_b2_im_share": a1["last_b2_im_share"],
            "a1_last_b2_cs_odd": a1["last_b2_cs_odd"],
            "a1_last_b2_max_im_m": a1["last_b2_max_im_m"],
            "a1_last_bal_cs_odd": a1["last_bal_cs_odd"],
            "a2_last_b": a2["last_b"],
            "a2_last_mean_liou": a2["last_mean_liou"],
            "a2_last_mean_chowla": a2["last_mean_chowla"],
            "a2_last_mean_sqf": a2["last_mean_sqf"],
            "a2_last_mean_smooth": a2["last_mean_smooth"],
            "a3_last_b": a3["last_b"],
            "a3_last_mean_verts": a3["last_mean_verts"],
            "a3_last_mean_area": a3["last_mean_area"],
            "a3_last_mean_mahler_ex": a3["last_mean_mahler_ex"],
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
                        "id": "DE-0242",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_b2_cs_odd": a1["last_b2_cs_odd"],
                        "a2_mean_smooth": a2["last_mean_smooth"],
                        "a3_mean_area": a3["last_mean_area"],
                        "a4_bare_verdict": a4["bare_verdict"],
                        "a4_unit_verdict": a4["unit_verdict"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "JacobiHenselPolynomialAnchorHypothesis",
    "OddJacobiNewtonConfig",
    "OddJacobiNewtonProbe",
    "carry_polynomial_newton_audit",
    "jacobi_hensel_foil26_audit",
    "jacobi_smoothness_orbit_audit",
    "odd_char_sign_asymmetry_audit",
]

# APAF Bioinformatics | odd_jacobi_newton_sprint.py | Approved | 2026-12-19
