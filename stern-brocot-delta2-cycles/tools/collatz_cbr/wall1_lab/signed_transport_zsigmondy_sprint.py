"""Wall 1 Signed Optimal Transport, Zsigmondy E_t Collisions, & Critical Extinction Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
import math
from typing import Dict, Optional, Tuple

from .foil_gate import FoilCase, Hypothesis, build_mod3_augmented_26_foil_gate
from .grid2d import foil2_continuation_separation
from .models import Orbit, ShortcutMap, Verdict
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe
from .signed_transport_zsigmondy_ops import (
    critical_horizon_extinction_profile,
    mult_order_mod_prime,
    signed_transport_even_odd_profile,
    zsigmondy_prime_collision_profile,
)


def _orbit_zsigmondy_stats(orbit: Orbit) -> Tuple[int, int, int, bool, int]:
    """Return `(diff_bad, pos_gap_bad, lock_bad, gcd_saturated, ret_hits)` along `orbit` loop-free."""
    a_val = orbit.map.a
    c_val = orbit.map.c
    states = orbit.states
    x0 = orbit.x0
    l_len = orbit.horizon
    ret_hits = sum(1 for st in states[1:] if st == x0)

    def _step(acc: Tuple[int, int, int, int], t_idx: int) -> Tuple[int, int, int, int]:
        m_cur, c_cur, diff_bad, gap_bad = acc
        x_cur = states[t_idx]
        if (x_cur & 1) == 1:
            m_nxt = m_cur + 1
            c_nxt = a_val * c_cur + (1 << t_idx)
        else:
            m_nxt = m_cur
            c_nxt = c_cur
        t_nxt = t_idx + 1
        x_nxt = states[t_nxt]
        pow2_nxt = 1 << t_nxt
        e_nxt = (a_val ** m_nxt) - pow2_nxt
        d_bad = 1 if (pow2_nxt * (x_nxt - x0) != e_nxt * x0 + c_val * c_nxt) else 0
        g_bad = 1 if (c_val > 0 and e_nxt > 0 and x_nxt <= x0) else 0
        return (m_nxt, c_nxt, diff_bad + d_bad, gap_bad + g_bad)

    m_end, c_end, diff_bad, pos_gap_bad = reduce(_step, range(l_len), (0, 0, 0, 0))
    pow2_end = 1 << l_len
    e_end = (a_val ** m_end) - pow2_end
    if e_end == 0:
        return (diff_bad, pos_gap_bad, 1, True, ret_hits)
    abs_e = abs(e_end)
    lhs = pow2_end * (states[-1] - x0)
    rhs = c_val * c_end
    lock_bad = 0 if (
        ((lhs - rhs) % abs_e) == 0
        and math.gcd(abs_e, lhs) == math.gcd(abs_e, rhs)
    ) else 1
    gcd_saturated = (e_end <= 0) or (math.gcd(abs_e, abs(c_val) * c_end) >= abs_e)
    return (diff_bad, pos_gap_bad, lock_bad, gcd_saturated, ret_hits)


@dataclass(frozen=True)
class ZsigmondyExtinctionAnchorHypothesis(Hypothesis):
    """Falsifiable Wall 1 hypothesis coupling positive Zsigmondy `E_L` non-saturation & extinction."""

    require_unit_extinction: bool = False

    @property
    def name(self) -> str:
        return "ZsigmondyExtinctionAnchorHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or (orbit.map.c % 3) == 0 or not orbit.in_strict_ballot:
            return False
        eff_b = max(1, shell_b)
        if orbit.horizon < max(21, eff_b + 3):
            return False
        if orbit.map.c <= 0:
            return False
        diff_bad, gap_bad, lock_bad, gcd_sat, ret_hits = _orbit_zsigmondy_stats(orbit)
        if diff_bad != 0 or gap_bad != 0 or lock_bad != 0 or gcd_sat:
            return False
        if self.require_unit_extinction:
            if orbit.x0 < (1 << eff_b) or orbit.x0 >= (1 << (eff_b + 1)):
                return False
            if orbit.map.c != 1 or ret_hits != 0:
                return False
        return True

    def applies(self, orbit: Orbit) -> bool:
        eff_b = max(1, orbit.horizon // 21)
        return self.applies_at_shell(orbit, eff_b)


def signed_transport_even_odd_audit(
    max_bits: int = 14,
    max_ballot_bits: int = 12,
    foil_bit: int = 10,
) -> Dict[str, object]:
    """Audit 1: Coupled even-odd 2x2 transfer & circular/2-adic `W_1` signed transport."""
    prof = signed_transport_even_odd_profile(
        max_bits=max_bits,
        max_ballot_bits=max_ballot_bits,
        foil_bit=foil_bit,
    )
    return {
        "ifft_prob_viols": int(prof["ifft_prob_viols"]),
        "eo_rec_viols": int(prof["eo_rec_viols"]),
        "f1a_antisym_viols": int(prof["f1a_antisym_viols"]),
        "tv_bound_viols": int(prof["tv_bound_viols"]),
        "w1_arch_dual_viols": int(prof["w1_arch_dual_viols"]),
        "w1_2adic_dual_viols": int(prof["w1_2adic_dual_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "last_b": int(prof["last_b"]),
        "last_b2_tv": float(prof["last_b2_tv"]),
        "last_b2_w1_arch": float(prof["last_b2_w1_arch"]),
        "last_b2_w1_2adic": float(prof["last_b2_w1_2adic"]),
        "last_b2_kr_arch_2k": float(prof["last_b2_kr_arch_2k"]),
        "last_b2_pump_share": float(prof["last_b2_pump_share"]),
        "last_bal_b": int(prof["last_bal_b"]),
        "last_bal_tv": float(prof["last_bal_tv"]),
        "last_bal_w1_arch": float(prof["last_bal_w1_arch"]),
        "last_bal_w1_2adic": float(prof["last_bal_w1_2adic"]),
        "last_bal_kr_arch_2k": float(prof["last_bal_kr_arch_2k"]),
        "cramer_bsub2_rows": list(prof["cramer_bsub2_rows"]),
        "cramer_half_rows": list(prof["cramer_half_rows"]),
        "ballot_bsub2_rows": list(prof["ballot_bsub2_rows"]),
        "f5_row": dict(prof["f5_row"]),
    }


def zsigmondy_prime_collision_audit(
    max_bits: int = 14,
    foil_bit: int = 10,
) -> Dict[str, object]:
    """Audit 2: Dynamic `E_t = a^{m_t} - 2^t` Zsigmondy prime-order & collision obstructions."""
    prof = zsigmondy_prime_collision_profile(max_bits=max_bits, foil_bit=foil_bit)
    return {
        "diff_eq_viols": int(prof["diff_eq_viols"]),
        "pos_gap_viols": int(prof["pos_gap_viols"]),
        "gcd_et_lock_viols": int(prof["gcd_et_lock_viols"]),
        "prime_return_div_viols": int(prof["prime_return_div_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "foil_bit": int(prof["foil_bit"]),
        "last_b": int(prof["last_b"]),
        "last_surv": int(prof["last_surv"]),
        "last_mean_gcd_sat": float(prof["last_mean_gcd_sat"]),
        "last_max_gcd_sat": float(prof["last_max_gcd_sat"]),
        "last_mean_ord_xL": float(prof["last_mean_ord_xL"]),
        "last_mean_idx_2a": float(prof["last_mean_idx_2a"]),
        "last_mean_ord_EL": float(prof["last_mean_ord_EL"]),
        "last_coll_rate": float(prof["last_coll_rate"]),
        "last_rand_coll": float(prof["last_rand_coll"]),
        "b_rows": list(prof["b_rows"]),
        "map_rows": list(prof["map_rows"]),
    }


def critical_horizon_extinction_audit(
    max_bits: int = 14,
    foil_bit: int = 10,
    max_mult: int = 21,
) -> Dict[str, object]:
    """Audit 3: Full `[2^B, 2^(B+1))` extinction geometry up to `L = 21 B`."""
    prof = critical_horizon_extinction_profile(
        max_bits=max_bits,
        foil_bit=foil_bit,
        max_mult=max_mult,
    )
    return {
        "pos_lag_viols": int(prof["pos_lag_viols"]),
        "overshoot_iff_viols": int(prof["overshoot_iff_viols"]),
        "dp_expect_viols": int(prof["dp_expect_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "foil_bit": int(prof["foil_bit"]),
        "last_b": int(prof["last_b"]),
        "last_l_ext": int(prof["last_l_ext"]),
        "last_l_ext_over_b": float(prof["last_l_ext_over_b"]),
        "last_surv_vec": list(prof["last_surv_vec"]),
        "last_obs_over_exp": list(prof["last_obs_over_exp"]),
        "last_lag_gt0_frac": float(prof["last_lag_gt0_frac"]),
        "last_coal_ratio": float(prof["last_coal_ratio"]),
        "b_rows": list(prof["b_rows"]),
        "map_rows": list(prof["map_rows"]),
    }


def _nonperiodic_extinction_scan(b_len: int, max_mult: int) -> Tuple[Dict[str, object], ...]:
    """Scan `[2^B, 2^(B+1))` across `L = [2B, 4B, 6B, 8B, max_mult*B]` for Zsigmondy anchor."""
    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    horizons = (2 * b_len, 4 * b_len, 6 * b_len, 8 * b_len, max_mult * b_len)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    h_bare = ZsigmondyExtinctionAnchorHypothesis(require_unit_extinction=False)
    h_unit = ZsigmondyExtinctionAnchorHypothesis(require_unit_extinction=True)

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


def zsigmondy_extinction_foil26_audit(
    max_foil_bits: int = 12,
    max_mult: int = 21,
) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & full-horizon `Pattern #13` honesty audit."""
    gate = build_mod3_augmented_26_foil_gate()
    h_bare = ZsigmondyExtinctionAnchorHypothesis(require_unit_extinction=False)
    h_unit = ZsigmondyExtinctionAnchorHypothesis(require_unit_extinction=True)
    rep_bare = gate.screen(h_bare)
    rep_unit = gate.screen(h_unit)

    def _foil_exact_bad(fc: FoilCase) -> int:
        orb = fc.build_orbit()
        diff_bad, _gap_bad, lock_bad, _gsat, _rh = _orbit_zsigmondy_stats(orb)
        return 1 if (diff_bad != 0 or lock_bad != 0) else 0

    foil_exact_viols = sum(map(_foil_exact_bad, gate.cases))

    scan_b = max(6, min(12, max_foil_bits))
    np_rows = _nonperiodic_extinction_scan(scan_b, max_mult)
    row_3p1 = np_rows[0]
    row_3m1 = np_rows[1]
    row_3p5 = np_rows[2]
    row_3p13 = np_rows[3]

    min_h = max(21, scan_b + 3)
    scan_horizons = (2 * scan_b, 4 * scan_b, 6 * scan_b, 8 * scan_b, max_mult * scan_b)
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
        "horizons": list(scan_horizons),
        "l2b_np_3p1": int(row_3p1["np_counts"][0]),
        "l2b_np_3m1": int(row_3m1["np_counts"][0]),
        "l2b_np_3p5": int(row_3p5["np_counts"][0]),
        "l2b_np_3p13": int(row_3p13["np_counts"][0]),
        "l21b_np_3p1": int(row_3p1["np_counts"][-1]),
        "bare_per_only": bare_per_only,
        "unit_per_only": unit_per_only,
        "nonperiodic_rows": list(np_rows),
    }


@dataclass(frozen=True)
class SignedTransportZsigmondyConfig:
    """Configuration for the zero-Lean Signed Transport, Zsigmondy, & Extinction sprint."""

    max_bits: int = 14
    max_ballot_bits: int = 12
    max_foil_bits: int = 12
    max_mult: int = 21
    seed: int = 20261219


class SignedTransportZsigmondyProbe(BarrierSprintProbe):
    """Unified Wall 1 zero-Lean probe testing signed optimal transport, `E_t` Zsigmondy, & extinction."""

    @property
    def name(self) -> str:
        return "signed_transport_zsigmondy_probe"

    def run(self, config: Optional[SignedTransportZsigmondyConfig] = None) -> ProbeResult:
        cfg = config if config is not None else SignedTransportZsigmondyConfig()
        foil_bit = min(cfg.max_bits, max(6, cfg.max_foil_bits))
        a1 = signed_transport_even_odd_audit(
            max_bits=cfg.max_bits,
            max_ballot_bits=cfg.max_ballot_bits,
            foil_bit=foil_bit,
        )
        a2 = zsigmondy_prime_collision_audit(max_bits=cfg.max_bits, foil_bit=foil_bit)
        a3 = critical_horizon_extinction_audit(
            max_bits=cfg.max_bits,
            foil_bit=foil_bit,
            max_mult=cfg.max_mult,
        )
        a4 = zsigmondy_extinction_foil26_audit(
            max_foil_bits=cfg.max_foil_bits,
            max_mult=cfg.max_mult,
        )

        exact_viols = (
            int(a1["ifft_prob_viols"])
            + int(a1["eo_rec_viols"])
            + int(a1["f1a_antisym_viols"])
            + int(a1["tv_bound_viols"])
            + int(a1["w1_arch_dual_viols"])
            + int(a1["w1_2adic_dual_viols"])
            + int(a2["diff_eq_viols"])
            + int(a2["pos_gap_viols"])
            + int(a2["gcd_et_lock_viols"])
            + int(a2["prime_return_div_viols"])
            + int(a3["pos_lag_viols"])
            + int(a3["overshoot_iff_viols"])
            + int(a3["dp_expect_viols"])
            + int(a4["foil_exact_viols"])
        )
        foil2_sep = (
            bool(a1["foil2_separated"])
            and bool(a2["foil2_separated"])
            and bool(a3["foil2_separated"])
            and bool(a4["foil2_separated"])
        )
        closes_front_i = (
            float(a1["last_b2_kr_arch_2k"]) < 1.0
            and float(a1["last_bal_kr_arch_2k"]) < 1.0
        )
        closes_front_ii = (
            (int(a4["bare_killed_count"]) == 0 and (not bool(a4["bare_per_only"])))
            or (int(a4["unit_killed_count"]) == 0 and (not bool(a4["unit_per_only"])))
        )

        if exact_viols == 0 and foil2_sep and (closes_front_i or closes_front_ii):
            verdict = Verdict.PASSED
            evidence_mode = "signed_transport_or_zsigmondy_cleared_wall1_gate"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0243_signed_transport_zsigmondy_and_extinction_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "ord_check_3_5": mult_order_mod_prime(3, 5),
            "a1_last_b": a1["last_b"],
            "a1_last_b2_tv": a1["last_b2_tv"],
            "a1_last_b2_w1_arch": a1["last_b2_w1_arch"],
            "a1_last_b2_w1_2adic": a1["last_b2_w1_2adic"],
            "a1_last_b2_kr_arch_2k": a1["last_b2_kr_arch_2k"],
            "a1_last_bal_tv": a1["last_bal_tv"],
            "a1_last_bal_w1_arch": a1["last_bal_w1_arch"],
            "a1_last_bal_kr_arch_2k": a1["last_bal_kr_arch_2k"],
            "a2_last_b": a2["last_b"],
            "a2_last_mean_gcd_sat": a2["last_mean_gcd_sat"],
            "a2_last_mean_ord_xL": a2["last_mean_ord_xL"],
            "a2_last_mean_ord_EL": a2["last_mean_ord_EL"],
            "a2_last_coll_rate": a2["last_coll_rate"],
            "a3_last_b": a3["last_b"],
            "a3_last_l_ext": a3["last_l_ext"],
            "a3_last_l_ext_over_b": a3["last_l_ext_over_b"],
            "a3_last_surv_vec": a3["last_surv_vec"],
            "a3_last_obs_over_exp": a3["last_obs_over_exp"],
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
                        "id": "DE-0243",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_kr_arch_2k": a1["last_b2_kr_arch_2k"],
                        "a2_mean_gcd_sat": a2["last_mean_gcd_sat"],
                        "a3_l_ext_over_b": a3["last_l_ext_over_b"],
                        "a4_bare_verdict": a4["bare_verdict"],
                        "a4_unit_verdict": a4["unit_verdict"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "SignedTransportZsigmondyConfig",
    "SignedTransportZsigmondyProbe",
    "ZsigmondyExtinctionAnchorHypothesis",
    "critical_horizon_extinction_audit",
    "signed_transport_even_odd_audit",
    "zsigmondy_extinction_foil26_audit",
    "zsigmondy_prime_collision_audit",
]

# APAF Bioinformatics | signed_transport_zsigmondy_sprint.py | Approved | 2026-12-19
