"""Wall 1 Multiplicative-Dilation Burgess, Dual-Base Kummer, & Symbolic Complexity Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from typing import Dict, Optional, Tuple

from .burgess_kummer_complexity_ops import (
    burgess_multiplicative_dilation_profile,
    dual_base_kummer_carry_profile,
    symbolic_complexity_sturmian_profile,
)
from .foil_gate import FoilCase, Hypothesis, build_mod3_augmented_26_foil_gate
from .grid2d import base3_digits, foil2_continuation_separation, v2, v3
from .models import Orbit, ShortcutMap, Verdict
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe


from .math_primitives import pop2 as _pop2, sum_digits_base3 as _sum3


def _tern_carries_add(u_val: int, v_val: int) -> int:
    """Return total base-3 carries in exact addition `u_val + v_val` loop-free."""
    n_trits = max(2, int(max(u_val, v_val, 1).bit_length() * 0.631) + 4)
    du = base3_digits(u_val, n_trits)
    dv = base3_digits(v_val, n_trits)

    def _step(acc: Tuple[int, int], idx: int) -> Tuple[int, int]:
        carry, total = acc
        c_nxt = 1 if (du[idx] + dv[idx] + carry) >= 3 else 0
        return (c_nxt, total + c_nxt)

    _, tot = reduce(_step, range(n_trits), (0, 0))
    return tot


def _bm_len_f2(bits: Tuple[int, ...]) -> Tuple[int, int]:
    """Return exact F_2 Berlekamp-Massey `(linear_complexity, poly_mask)` loop-free."""
    def _step(acc: Tuple[int, int, int, int, int], i_idx: int) -> Tuple[int, int, int, int, int]:
        c_poly, b_poly, l_cur, m_shift, s_rev = acc
        s_nxt = (s_rev << 1) | (bits[i_idx] & 1)
        if (_pop2(c_poly & s_nxt) & 1) == 0:
            return (c_poly, b_poly, l_cur, m_shift, s_nxt)
        t_poly = c_poly
        c_new = c_poly ^ (b_poly << (i_idx - m_shift))
        if (2 * l_cur) <= i_idx:
            return (c_new, t_poly, i_idx + 1 - l_cur, i_idx, s_nxt)
        return (c_new, b_poly, l_cur, m_shift, s_nxt)

    c_end, _b, l_end, _m, _s = reduce(_step, range(len(bits)), (1, 1, 0, -1, 0))
    return (l_end, c_end)


def _orbit_kummer_anchor_stats(orbit: Orbit) -> Tuple[int, int, int, int, int]:
    """Return `(k2_bad, k3_bad, foil_alg_bad, l_bm, ret_hits)` along `orbit` loop-free."""
    a_val = orbit.map.a
    c_val = orbit.map.c
    c_abs = abs(c_val)
    s3_c = _sum3(c_abs)
    states = orbit.states
    bits = tuple(st & 1 for st in states[:-1])
    ret_hits = sum(1 for st in states[1:] if st == orbit.x0)

    def _step(acc: Tuple[int, int, int], t_idx: int) -> Tuple[int, int, int]:
        k2_b, k3_b, alg_b = acc
        x_cur = states[t_idx]
        if (x_cur & 1) == 0:
            return acc
        raw_val = a_val * x_cur + c_val
        x_nxt = raw_val >> 1
        s2_ax = _pop2(a_val * x_cur)
        s2_nxt = _pop2(x_nxt)
        v2_r = v2(raw_val) if raw_val != 0 else 1
        ds2_eq = 1 if (s2_ax - s2_nxt) == (v2_r - 1) else 0
        k2_step_bad = 0 if ds2_eq == 1 else 1

        s3_x = _sum3(x_cur)
        s3_2nxt = _sum3(2 * x_nxt)
        k3_step_bad = 0 if (s3_2nxt - s3_x) == 1 else 1

        alg_step_bad = 0
        if a_val == 3 and c_val == 1:
            if k2_step_bad != 0 or k3_step_bad != 0:
                alg_step_bad += 1
        elif a_val == 3 and c_val == -1:
            if (s2_ax - s2_nxt) != 1 or (s3_2nxt - s3_x) != (1 + 2 * v3(x_cur)):
                alg_step_bad += 1
        elif a_val == 3 and c_val > 1:
            k3_add = _tern_carries_add(3 * x_cur, c_val)
            if s3_2nxt != (s3_x + s3_c - 2 * k3_add):
                alg_step_bad += 1

        return (k2_b + k2_step_bad, k3_b + k3_step_bad, alg_b + alg_step_bad)

    k2_bad, k3_bad, alg_bad = reduce(_step, range(orbit.horizon), (0, 0, 0))
    l_bm, c_poly = _bm_len_f2(bits)

    def _rec_bad_at(i_idx: int) -> int:
        val = sum(((c_poly >> k_idx) & 1) * bits[i_idx - k_idx] for k_idx in range(l_bm + 1)) & 1
        return 1 if val != 0 else 0

    rec_bad = sum(map(_rec_bad_at, range(l_bm, len(bits))))
    return (k2_bad, k3_bad, alg_bad + rec_bad, l_bm, ret_hits)


@dataclass(frozen=True)
class DualBaseCarryAndComplexityAnchorHypothesis(Hypothesis):
    """Falsifiable Wall 1 hypothesis coupling `(2, 3)` Kummer carry laws & non-periodic `L_BM`."""

    require_shell_nonreturn: bool = False

    @property
    def name(self) -> str:
        return "DualBaseCarryAndComplexityAnchorHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or (orbit.map.c % 3) == 0 or not orbit.in_strict_ballot:
            return False
        eff_b = max(1, shell_b)
        if orbit.horizon < max(21, eff_b + 3):
            return False
        if orbit.map.c <= 0:
            return False
        k2_bad, k3_bad, _alg_bad, l_bm, ret_hits = _orbit_kummer_anchor_stats(orbit)
        if k2_bad != 0 or k3_bad != 0 or l_bm <= max(2, orbit.horizon // 4):
            return False
        if self.require_shell_nonreturn:
            if orbit.x0 < (1 << eff_b) or orbit.x0 >= (1 << (eff_b + 1)):
                return False
            if orbit.map.c != 1 or ret_hits != 0:
                return False
        return True

    def applies(self, orbit: Orbit) -> bool:
        eff_b = max(1, orbit.horizon // 21)
        return self.applies_at_shell(orbit, eff_b)


def burgess_multiplicative_dilation_audit(
    max_bits: int = 14,
    max_ballot_bits: int = 12,
) -> Dict[str, object]:
    """Audit 1: Multiplicative-dilation Burgess differencing on `#593` Cramér & ballot spectra."""
    prof = burgess_multiplicative_dilation_profile(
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
        "hj_iso_viols": int(prof["hj_iso_viols"]),
        "wk_mellin_viols": int(prof["wk_mellin_viols"]),
        "f1a_conj_viols": int(prof["f1a_conj_viols"]),
        "burgess_ineq_viols": int(prof["burgess_ineq_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "last_b": int(last_b2["b"]),
        "last_b2_top_cs": float(last_b2["top_cs"]),
        "last_b2_abs_signed": float(last_b2["abs_signed"]),
        "last_b2_burgess_hj": float(last_b2["burgess_hj_exact"]),
        "last_b2_burgess_pr": float(last_b2["burgess_pr_exact"]),
        "last_b2_max_hj_off": float(last_b2["max_hj_off"]),
        "last_b2_max_pow3_off": float(last_b2["max_pow3_off"]),
        "last_b2_max_prime_off": float(last_b2["max_prime_off"]),
        "last_b2_max_im_ratio": float(last_b2["max_im_ratio"]),
        "last_half_top_cs": float(last_half["top_cs"]),
        "last_half_burgess_hj": float(last_half["burgess_hj_exact"]),
        "last_bal_b": int(last_bal["b"]),
        "last_bal_top_cs": float(last_bal["top_cs"]),
        "last_bal_burgess_hj": float(last_bal["burgess_hj_exact"]),
        "cramer_bsub2_rows": list(cram_b2),
        "cramer_half_rows": list(cram_half),
        "ballot_bsub2_rows": list(bal_b2),
        "f5_row": dict(prof["f5_row"]),
    }


def dual_base_kummer_carry_audit(max_bits: int = 14) -> Dict[str, object]:
    """Audit 2: Exact binary and ternary Kummer-Collatz carry conservation across `[2^B, 2^(B+1))`."""
    prof = dual_base_kummer_carry_profile(max_bits=max_bits)
    b_rows = tuple(prof["b_rows"])
    sys_rows: Dict[str, Dict[str, object]] = prof["system_rows"]
    last_r = b_rows[-1]
    return {
        "k2_kummer_viols": int(prof["k2_kummer_viols"]),
        "k2_tele_viols": int(prof["k2_tele_viols"]),
        "k3_kummer_viols": int(prof["k3_kummer_viols"]),
        "k3_tele_viols": int(prof["k3_tele_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "cmp_bits": int(prof["cmp_bits"]),
        "last_b": int(last_r["b"]),
        "last_surv": int(last_r["surv"]),
        "last_mean_ds2": float(last_r["mean_ds2"]),
        "last_k3_nz_frac": float(last_r["k3_nz_frac"]),
        "last_mean_s2_den": float(last_r["mean_s2_den"]),
        "last_mean_s3_den": float(last_r["mean_s3_den"]),
        "last_mean_s2_drift": float(last_r["mean_s2_drift"]),
        "last_mean_s3_drift": float(last_r["mean_s3_drift"]),
        "last_mean_k2_self": float(last_r["mean_k2_self"]),
        "b_rows": list(b_rows),
        "system_rows": sys_rows,
    }


def symbolic_complexity_sturmian_audit(max_bits: int = 14) -> Dict[str, object]:
    """Audit 3: F_2 Berlekamp-Massey linear complexity, Hankel rank, & Sturmian imbalance."""
    prof = symbolic_complexity_sturmian_profile(max_bits=max_bits)
    b_rows = tuple(prof["b_rows"])
    last_r = b_rows[-1]
    return {
        "bm_rec_viols": int(prof["bm_rec_viols"]),
        "hankel_bound_viols": int(prof["hankel_bound_viols"]),
        "periodic_bm_viols": int(prof["periodic_bm_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "cmp_bits": int(prof["cmp_bits"]),
        "last_b": int(last_r["b"]),
        "last_surv": int(last_r["count"]),
        "last_mean_lbm_ratio": float(last_r["mean_lbm_ratio"]),
        "last_min_lbm_ratio": float(last_r["min_lbm_ratio"]),
        "last_mean_hankel_ratio": float(last_r["mean_hankel_ratio"]),
        "last_mean_delta_sturm": float(last_r["mean_delta_sturm"]),
        "last_le2_sturm_frac": float(last_r["le2_sturm_frac"]),
        "last_mean_p4": float(last_r["mean_p4"]),
        "last_mean_xor_diff": float(last_r["mean_xor_diff"]),
        "b_rows": list(b_rows),
        "unif_c12_row": dict(prof["unif_c12_row"]),
        "system_rows": dict(prof["system_rows"]),
    }


def _nonperiodic_kummer_anchor_scan(b_len: int) -> Tuple[Dict[str, object], ...]:
    """Scan `[2^B, 2^(B+1))` across `L = 2B..8B` for `DualBaseCarryAndComplexityAnchorHypothesis`."""
    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    horizons = (2 * b_len, 4 * b_len, 6 * b_len, 8 * b_len)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    h_bare = DualBaseCarryAndComplexityAnchorHypothesis(require_shell_nonreturn=False)
    h_unit = DualBaseCarryAndComplexityAnchorHypothesis(require_shell_nonreturn=True)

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


def dual_base_carry_foil26_audit(max_foil_bits: int = 12) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & `Pattern #13`/`#14` non-periodic honesty audit."""
    gate = build_mod3_augmented_26_foil_gate()
    h_bare = DualBaseCarryAndComplexityAnchorHypothesis(require_shell_nonreturn=False)
    h_unit = DualBaseCarryAndComplexityAnchorHypothesis(require_shell_nonreturn=True)
    rep_bare = gate.screen(h_bare)
    rep_unit = gate.screen(h_unit)

    def _foil_kummer(fc: FoilCase) -> int:
        orb = fc.build_orbit()
        _k2b, _k3b, alg_bad, _lbm, _rh = _orbit_kummer_anchor_stats(orb)
        return 1 if alg_bad != 0 else 0

    foil_kummer_viols = sum(map(_foil_kummer, gate.cases))

    scan_b = max(6, min(12, max_foil_bits))
    np_rows = _nonperiodic_kummer_anchor_scan(scan_b)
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
        "foil_kummer_viols": foil_kummer_viols,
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
class BurgessKummerComplexityConfig:
    """Configuration for Burgess Multiplicative-Dilation, Dual-Base Kummer, & F_2 Complexity Sprint."""

    max_bits: int = 14
    max_ballot_bits: int = 12
    max_foil_bits: int = 12
    seed: int = 20261219


class BurgessKummerComplexityProbe(BarrierSprintProbe):
    """Run all 4 Burgess dilation, Dual-Base Kummer carry, F_2 complexity, & 26-Foil audits."""

    name = "BurgessKummerComplexityProbe"

    def run(self, config: Optional[BurgessKummerComplexityConfig] = None) -> ProbeResult:
        cfg = config or BurgessKummerComplexityConfig()
        a1 = burgess_multiplicative_dilation_audit(
            max_bits=cfg.max_bits,
            max_ballot_bits=cfg.max_ballot_bits,
        )
        a2 = dual_base_kummer_carry_audit(max_bits=cfg.max_bits)
        a3 = symbolic_complexity_sturmian_audit(max_bits=cfg.max_bits)
        a4 = dual_base_carry_foil26_audit(max_foil_bits=cfg.max_foil_bits)

        exact_viols = (
            int(a1["hj_iso_viols"])
            + int(a1["wk_mellin_viols"])
            + int(a1["f1a_conj_viols"])
            + int(a1["burgess_ineq_viols"])
            + int(a2["k2_kummer_viols"])
            + int(a2["k2_tele_viols"])
            + int(a2["k3_kummer_viols"])
            + int(a2["k3_tele_viols"])
            + int(a3["bm_rec_viols"])
            + int(a3["hankel_bound_viols"])
            + int(a3["periodic_bm_viols"])
            + int(a4["foil_kummer_viols"])
        )
        foil2_sep = (
            bool(a1["foil2_separated"])
            and bool(a2["foil2_separated"])
            and bool(a3["foil2_separated"])
            and bool(a4["foil2_separated"])
        )
        closes_front_i = (
            float(a1["last_b2_burgess_hj"]) < 1.0
            and float(a1["last_bal_burgess_hj"]) < 1.0
        )
        closes_front_ii = (
            (int(a4["bare_killed_count"]) == 0 and (not bool(a4["bare_per_only"])))
            or (int(a4["unit_killed_count"]) == 0 and (not bool(a4["unit_per_only"])))
        )

        if exact_viols == 0 and foil2_sep and (closes_front_i or closes_front_ii):
            verdict = Verdict.PASSED
            evidence_mode = "burgess_or_kummer_complexity_cleared_wall1_gate"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0241_burgess_dilation_kummer_carry_and_complexity_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "a1_last_b": a1["last_b"],
            "a1_last_b2_top_cs": a1["last_b2_top_cs"],
            "a1_last_b2_burgess_hj": a1["last_b2_burgess_hj"],
            "a1_last_b2_max_hj_off": a1["last_b2_max_hj_off"],
            "a1_last_bal_burgess_hj": a1["last_bal_burgess_hj"],
            "a2_last_b": a2["last_b"],
            "a2_last_mean_ds2": a2["last_mean_ds2"],
            "a2_last_mean_k2_self": a2["last_mean_k2_self"],
            "a2_last_mean_s2_drift": a2["last_mean_s2_drift"],
            "a2_last_mean_s3_drift": a2["last_mean_s3_drift"],
            "a3_last_b": a3["last_b"],
            "a3_last_mean_lbm_ratio": a3["last_mean_lbm_ratio"],
            "a3_last_mean_delta_sturm": a3["last_mean_delta_sturm"],
            "a3_last_le2_sturm_frac": a3["last_le2_sturm_frac"],
            "a3_last_mean_p4": a3["last_mean_p4"],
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
                        "id": "DE-0241",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_b2_burgess_hj": a1["last_b2_burgess_hj"],
                        "a2_mean_k2_self": a2["last_mean_k2_self"],
                        "a3_mean_lbm_ratio": a3["last_mean_lbm_ratio"],
                        "a4_bare_verdict": a4["bare_verdict"],
                        "a4_unit_verdict": a4["unit_verdict"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "BurgessKummerComplexityConfig",
    "BurgessKummerComplexityProbe",
    "DualBaseCarryAndComplexityAnchorHypothesis",
    "burgess_multiplicative_dilation_audit",
    "dual_base_carry_foil26_audit",
    "dual_base_kummer_carry_audit",
    "symbolic_complexity_sturmian_audit",
]

# APAF Bioinformatics | burgess_kummer_complexity_sprint.py | Approved | 2026-12-19
