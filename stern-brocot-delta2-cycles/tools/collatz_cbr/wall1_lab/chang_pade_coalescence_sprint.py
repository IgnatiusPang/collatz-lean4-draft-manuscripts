"""Wall 1 Chang-Riesz Large-Spectrum/Croot-Sisask, 2-Adic Pade, & Coalescence Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
import math
from typing import Dict, Optional, Tuple

from .chang_pade_coalescence_ops import (
    coalescence_forest_preimage_profile,
    gauss_lagrange_reduce_2d,
    large_spectrum_chang_croot_profile,
    pade_lattice_cf_profile,
)
from .foil_gate import FoilCase, Hypothesis, build_mod3_augmented_26_foil_gate
from .grid2d import foil2_continuation_separation
from .models import Orbit, ShortcutMap, Verdict
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe


def _orbit_pade_coalescence_stats(
    orbit: Orbit,
    t_check: int,
) -> Tuple[int, int, int, int, int]:
    """Return `(cong_bad, odd_indeg_bad, p1, q1, ret_hits)` along `orbit` at horizon `t_check`."""
    a_val = orbit.map.a
    c_val = orbit.map.c
    states = orbit.states
    x0 = orbit.x0
    l_len = orbit.horizon
    eff_t = min(t_check, l_len)
    ret_hits = sum(1 for st in states[1:] if st == x0)

    def _step(acc: Tuple[int, int, int, int, int], t_idx: int) -> Tuple[int, int, int, int, int]:
        m_cur, c_cur, m_chk, c_chk, odd_bad = acc
        x_cur = states[t_idx]
        x_nxt = states[t_idx + 1]
        if (x_cur & 1) == 1:
            m_nxt = m_cur + 1
            c_nxt = a_val * c_cur + (1 << t_idx)
            num = 2 * x_nxt - c_val
            if num <= 0 or (num % a_val) != 0:
                odd_bad_inc = 1
            else:
                odd_bad_inc = 0
        else:
            m_nxt = m_cur
            c_nxt = c_cur
            odd_bad_inc = 0
        if (t_idx + 1) == eff_t:
            return (m_nxt, c_nxt, m_nxt, c_nxt, odd_bad + odd_bad_inc)
        return (m_nxt, c_nxt, m_chk, c_chk, odd_bad + odd_bad_inc)

    _me, _ce, m_chk, c_chk, odd_bad = reduce(_step, range(l_len), (0, 0, 0, 0, 0))
    mod_chk = 1 << eff_t
    inv_am = pow(pow(a_val, m_chk, mod_chk), -1, mod_chk)
    r_chk = (-c_val * c_chk * inv_am) & (mod_chk - 1)
    u1, u2 = gauss_lagrange_reduce_2d((mod_chk, 0), (r_chk, 1))
    det_u = abs(u1[0] * u2[1] - u1[1] * u2[0])
    cong_bad = 0 if (det_u == mod_chk and r_chk == (x0 & (mod_chk - 1))) else 1
    return (cong_bad, odd_bad, u1[0], u1[1], ret_hits)


@dataclass(frozen=True)
class PadeCoalescenceAnchorHypothesis(Hypothesis):
    """Falsifiable Wall 1 hypothesis coupling t=2B+3 Pade integer-pole lock & odd in-degree=2."""

    require_unit_acyclic: bool = False

    @property
    def name(self) -> str:
        return "PadeCoalescenceAnchorHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or (orbit.map.c % 3) == 0 or not orbit.in_strict_ballot:
            return False
        eff_b = max(1, shell_b)
        t_check = 2 * eff_b + 3
        if orbit.horizon < max(21, t_check):
            return False
        if orbit.map.c <= 0:
            return False
        cong_bad, odd_bad, p1, q1, ret_hits = _orbit_pade_coalescence_stats(orbit, t_check)
        if cong_bad != 0 or odd_bad != 0:
            return False
        in_target_pole = (
            abs(q1) == 1
            and (p1 * q1) > 0
            and (1 << eff_b) <= abs(p1) < (1 << (eff_b + 1))
        )
        if not in_target_pole:
            return False
        if self.require_unit_acyclic:
            if orbit.map.c != 1 or ret_hits != 0:
                return False
        return True

    def applies(self, orbit: Orbit) -> bool:
        eff_b = max(1, orbit.horizon // 21)
        return self.applies_at_shell(orbit, eff_b)


def large_spectrum_chang_croot_audit(
    max_bits: int = 14,
    max_ballot_bits: int = 12,
    foil_bit: int = 12,
) -> Dict[str, object]:
    """Audit 1: Chang-Riesz 3-dissociated rank, add/mult energies, & Croot-Sisask L2/L4 AP."""
    prof = large_spectrum_chang_croot_profile(
        max_bits=max_bits,
        max_ballot_bits=max_ballot_bits,
        foil_bit=foil_bit,
    )
    return {
        "riesz_norm_viols": int(prof["riesz_norm_viols"]),
        "chang_kl_viols": int(prof["chang_kl_viols"]),
        "add_energy_viols": int(prof["add_energy_viols"]),
        "mult_energy_viols": int(prof["mult_energy_viols"]),
        "conv_parseval_viols": int(prof["conv_parseval_viols"]),
        "cs_l4_fft_viols": int(prof["cs_l4_fft_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "last_b": int(prof["last_b"]),
        "last_cram_diss_dim": int(prof["last_cram_diss_dim"]),
        "last_cram_riesz_kl_ratio": float(prof["last_cram_riesz_kl_ratio"]),
        "last_cram_mult_add": float(prof["last_cram_mult_add"]),
        "last_cram_ap2": float(prof["last_cram_ap2"]),
        "last_cram_ap4": float(prof["last_cram_ap4"]),
        "last_cram_raw_max": float(prof["last_cram_raw_max"]),
        "last_cram_cs_max": float(prof["last_cram_cs_max"]),
        "last_half_cs_max": float(prof["last_half_cs_max"]),
        "last_bal_b": int(prof["last_bal_b"]),
        "last_bal_raw_max": float(prof["last_bal_raw_max"]),
        "last_bal_cs_max": float(prof["last_bal_cs_max"]),
        "last_bal_ap2": float(prof["last_bal_ap2"]),
        "cramer_b2_rows": list(prof["cramer_b2_rows"]),
        "cramer_half_rows": list(prof["cramer_half_rows"]),
        "ballot_b2_rows": list(prof["ballot_b2_rows"]),
        "f5_rows": list(prof["f5_rows"]),
    }


def pade_lattice_cf_audit(
    max_bits: int = 14,
    foil_bit: int = 12,
    uniform_max_bits: int = 6,
) -> Dict[str, object]:
    """Audit 2: 2-Adic Pade Gauss-Lagrange lattice lock, CF statistics, & Foil 3 separation."""
    prof = pade_lattice_cf_profile(
        max_bits=max_bits,
        foil_bit=foil_bit,
        uniform_max_bits=uniform_max_bits,
    )
    return {
        "det_viols": int(prof["det_viols"]),
        "cong_viols": int(prof["cong_viols"]),
        "mink_viols": int(prof["mink_viols"]),
        "lock_in_viols": int(prof["lock_in_viols"]),
        "cf_recon_viols": int(prof["cf_recon_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "foil_bit": int(prof["foil_bit"]),
        "last_b": int(prof["last_b"]),
        "last_surv": int(prof["last_surv"]),
        "last_t_lock_over_2b": float(prof["last_t_lock_over_2b"]),
        "last_lock_at_2b_frac": float(prof["last_lock_at_2b_frac"]),
        "last_mean_gap_2b": float(prof["last_mean_gap_2b"]),
        "last_mean_gap_2b4": float(prof["last_mean_gap_2b4"]),
        "last_khinchin_gm": float(prof["last_khinchin_gm"]),
        "last_gk_a1_frac": float(prof["last_gk_a1_frac"]),
        "foil3_ghost_q_gt_1_frac": float(prof["foil3_ghost_q_gt_1_frac"]),
        "uniform_int_pole_dens": list(prof["uniform_int_pole_dens"]),
        "ghost_rows": list(prof["ghost_rows"]),
        "b_rows": list(prof["b_rows"]),
        "map_rows": list(prof["map_rows"]),
    }


def coalescence_forest_preimage_audit(
    max_bits: int = 14,
    foil_bit: int = 12,
) -> Dict[str, object]:
    """Audit 3: Directed high-altitude coalescence forest & shortcut in-degree conservation."""
    prof = coalescence_forest_preimage_profile(max_bits=max_bits, foil_bit=foil_bit)
    return {
        "preimage_law_viols": int(prof["preimage_law_viols"]),
        "odd_step_indeg2_viols": int(prof["odd_step_indeg2_viols"]),
        "euler_forest_viols": int(prof["euler_forest_viols"]),
        "leaf_merge_viols": int(prof["leaf_merge_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "foil_bit": int(prof["foil_bit"]),
        "last_b": int(prof["last_b"]),
        "last_surv": int(prof["last_surv"]),
        "last_nodes": int(prof["last_nodes"]),
        "last_roots": int(prof["last_roots"]),
        "last_hi_merge_frac": float(prof["last_hi_merge_frac"]),
        "last_roots_per_surv": float(prof["last_roots_per_surv"]),
        "last_max_cluster": int(prof["last_max_cluster"]),
        "last_strahler": int(prof["last_strahler"]),
        "last_merge_alt_over_b": float(prof["last_merge_alt_over_b"]),
        "last_indeg2_frac": float(prof["last_indeg2_frac"]),
        "b_rows": list(prof["b_rows"]),
        "map_rows": list(prof["map_rows"]),
    }


def _nonperiodic_pade_scan(b_len: int, max_mult: int) -> Tuple[Dict[str, object], ...]:
    """Scan `[2^B, 2^(B+1))` across `L = [2B, 4B, 6B, 8B, 21B]` for Pade-coalescence anchor."""
    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    horizons = (2 * b_len, 4 * b_len, 6 * b_len, 8 * b_len, max_mult * b_len)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    h_bare = PadeCoalescenceAnchorHypothesis(require_unit_acyclic=False)
    h_unit = PadeCoalescenceAnchorHypothesis(require_unit_acyclic=True)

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


def pade_coalescence_foil26_audit(
    max_foil_bits: int = 12,
    max_mult: int = 21,
) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & full-horizon `Pattern #13` honesty audit."""
    gate = build_mod3_augmented_26_foil_gate()
    h_bare = PadeCoalescenceAnchorHypothesis(require_unit_acyclic=False)
    h_unit = PadeCoalescenceAnchorHypothesis(require_unit_acyclic=True)
    rep_bare = gate.screen(h_bare)
    rep_unit = gate.screen(h_unit)

    def _foil_exact_bad(fc: FoilCase) -> int:
        orb = fc.build_orbit()
        eff_b = fc.shell_B if fc.shell_B is not None else max(1, orb.horizon // 21)
        t_chk = min(orb.horizon, 2 * eff_b + 3)
        cong_bad, odd_bad, _p1, _q1, _rh = _orbit_pade_coalescence_stats(orb, t_chk)
        return 1 if (cong_bad != 0 or (fc.map.a == 3 and odd_bad != 0)) else 0

    foil_exact_viols = sum(map(_foil_exact_bad, gate.cases))

    scan_b = max(6, min(12, max_foil_bits))
    np_rows = _nonperiodic_pade_scan(scan_b, max_mult)
    row_3p1 = np_rows[0]
    row_3m1 = np_rows[1]
    row_3p5 = np_rows[2]
    row_3p13 = np_rows[3]

    min_h = max(21, 2 * scan_b + 3)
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
        "l4b_np_3p1": int(row_3p1["np_counts"][1]),
        "l4b_np_3m1": int(row_3m1["np_counts"][1]),
        "l4b_np_3p5": int(row_3p5["np_counts"][1]),
        "l4b_np_3p13": int(row_3p13["np_counts"][1]),
        "bare_per_only": bare_per_only,
        "unit_per_only": unit_per_only,
        "nonperiodic_rows": list(np_rows),
    }


@dataclass(frozen=True)
class ChangPadeCoalescenceConfig:
    """Configuration for Chang-Riesz, 2-Adic Pade Lattice, & Coalescence-Forest sprint."""

    max_bits: int = 14
    max_ballot_bits: int = 12
    max_foil_bits: int = 12
    seed: int = 20261219


class ChangPadeCoalescenceProbe(BarrierSprintProbe):
    """Unified zero-Lean probe for Chang-Riesz/Croot-Sisask, 2-adic Pade, & coalescence forest."""

    @property
    def name(self) -> str:
        return "chang_pade_coalescence_probe"

    def run(self, config: Optional[ChangPadeCoalescenceConfig] = None) -> ProbeResult:
        cfg = config if config is not None else ChangPadeCoalescenceConfig()
        foil_bit = min(cfg.max_bits, max(6, cfg.max_foil_bits))
        a1 = large_spectrum_chang_croot_audit(
            max_bits=cfg.max_bits,
            max_ballot_bits=cfg.max_ballot_bits,
            foil_bit=foil_bit,
        )
        a2 = pade_lattice_cf_audit(max_bits=cfg.max_bits, foil_bit=foil_bit)
        a3 = coalescence_forest_preimage_audit(max_bits=cfg.max_bits, foil_bit=foil_bit)
        a4 = pade_coalescence_foil26_audit(max_foil_bits=cfg.max_foil_bits)

        exact_viols = (
            int(a1["riesz_norm_viols"])
            + int(a1["chang_kl_viols"])
            + int(a1["add_energy_viols"])
            + int(a1["mult_energy_viols"])
            + int(a1["conv_parseval_viols"])
            + int(a1["cs_l4_fft_viols"])
            + int(a2["det_viols"])
            + int(a2["cong_viols"])
            + int(a2["mink_viols"])
            + int(a2["lock_in_viols"])
            + int(a2["cf_recon_viols"])
            + int(a3["preimage_law_viols"])
            + int(a3["odd_step_indeg2_viols"])
            + int(a3["euler_forest_viols"])
            + int(a3["leaf_merge_viols"])
            + int(a4["foil_exact_viols"])
        )
        foil2_sep = (
            bool(a1["foil2_separated"])
            and bool(a2["foil2_separated"])
            and bool(a3["foil2_separated"])
            and bool(a4["foil2_separated"])
        )
        closes_front_i = (
            float(a1["last_cram_cs_max"]) < 1.0
            and float(a1["last_bal_cs_max"]) < 1.0
        )
        closes_front_ii = (
            (int(a4["bare_killed_count"]) == 0 and (not bool(a4["bare_per_only"])))
            or (int(a4["unit_killed_count"]) == 0 and (not bool(a4["unit_per_only"])))
        )

        if exact_viols == 0 and foil2_sep and (closes_front_i or closes_front_ii):
            verdict = Verdict.PASSED
            evidence_mode = "chang_pade_or_coalescence_cleared_wall1_gate"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0244_chang_pade_and_coalescence_barrier"

        gl_check = gauss_lagrange_reduce_2d((256, 0), (171, 1))
        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "gl_check_256_171": [list(gl_check[0]), list(gl_check[1])],
            "a1_last_b": a1["last_b"],
            "a1_last_cram_diss_dim": a1["last_cram_diss_dim"],
            "a1_last_cram_mult_add": a1["last_cram_mult_add"],
            "a1_last_cram_ap2": a1["last_cram_ap2"],
            "a1_last_cram_ap4": a1["last_cram_ap4"],
            "a1_last_cram_raw_max": a1["last_cram_raw_max"],
            "a1_last_cram_cs_max": a1["last_cram_cs_max"],
            "a1_last_bal_cs_max": a1["last_bal_cs_max"],
            "a2_last_b": a2["last_b"],
            "a2_last_t_lock_over_2b": a2["last_t_lock_over_2b"],
            "a2_last_mean_gap_2b4": a2["last_mean_gap_2b4"],
            "a2_last_khinchin_gm": a2["last_khinchin_gm"],
            "a2_foil3_ghost_sep": a2["foil3_ghost_q_gt_1_frac"],
            "a3_last_b": a3["last_b"],
            "a3_last_hi_merge_frac": a3["last_hi_merge_frac"],
            "a3_last_roots_per_surv": a3["last_roots_per_surv"],
            "a3_last_strahler": a3["last_strahler"],
            "a3_last_indeg2_frac": a3["last_indeg2_frac"],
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
                        "id": "DE-0244",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_cram_cs_max": a1["last_cram_cs_max"],
                        "a2_t_lock_over_2b": a2["last_t_lock_over_2b"],
                        "a3_hi_merge_frac": a3["last_hi_merge_frac"],
                        "a4_bare_verdict": a4["bare_verdict"],
                        "a4_unit_verdict": a4["unit_verdict"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "ChangPadeCoalescenceConfig",
    "ChangPadeCoalescenceProbe",
    "PadeCoalescenceAnchorHypothesis",
    "coalescence_forest_preimage_audit",
    "large_spectrum_chang_croot_audit",
    "pade_coalescence_foil26_audit",
    "pade_lattice_cf_audit",
]

# APAF Bioinformatics | chang_pade_coalescence_sprint.py | Approved | 2026-12-19
