"""Wall 1 Haar/Zak Phase-Space, Word-Only Solution Lattice, & Mutual-Info/LZ76 Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from typing import Dict, Optional, Tuple

from .foil_gate import FoilCase, Hypothesis, build_mod3_augmented_26_foil_gate
from .grid2d import foil2_continuation_separation
from .haar_lattice_entropy_ops import (
    haar_zak_phasespace_profile,
    lz76_phrase_parse,
    weighted_gauss_lagrange_2d,
    word_mutual_info_lz_profile,
    word_solution_lattice_profile,
)
from .models import Orbit, ShortcutMap, Verdict
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe


def _orbit_word_lattice_stats(
    orbit: Orbit,
    t_early: int,
    t_late: int,
    shell_b: int,
) -> Tuple[int, Tuple[int, int], Tuple[int, int], int]:
    """Return `(cong_bad, b1_early, b1_late, ret_hits)` via parameter-free word lattice."""
    a_val = orbit.map.a
    c_val = orbit.map.c
    states = orbit.states
    x0 = orbit.x0
    l_len = orbit.horizon
    eff_early = min(t_early, l_len)
    eff_late = min(t_late, l_len)
    ret_hits = sum(1 for st in states[1:] if st == x0)

    def _step(
        acc: Tuple[int, int, int, int, int, int],
        t_idx: int,
    ) -> Tuple[int, int, int, int, int, int]:
        m_cur, c_cur, m_e, c_e, m_l, c_l = acc
        if (states[t_idx] & 1) == 1:
            m_nxt = m_cur + 1
            c_nxt = a_val * c_cur + (1 << t_idx)
        else:
            m_nxt = m_cur
            c_nxt = c_cur
        t_nxt = t_idx + 1
        out_me, out_ce = (m_nxt, c_nxt) if t_nxt == eff_early else (m_e, c_e)
        out_ml, out_cl = (m_nxt, c_nxt) if t_nxt == eff_late else (m_l, c_l)
        return (m_nxt, c_nxt, out_me, out_ce, out_ml, out_cl)

    _, _, m_early, c_early, m_late, c_late = reduce(
        _step, range(eff_late), (0, 0, 0, 0, 0, 0)
    )
    w_sq = 1 << (2 * max(1, shell_b))

    def _reduce_pair(t_v: int, m_v: int, c_w: int) -> Tuple[Tuple[int, int], int]:
        mod_t = 1 << t_v
        mask_t = mod_t - 1
        pow_am = pow(a_val, m_v, mod_t)
        inv_am = pow(pow_am, -1, mod_t)
        r_unit = (-c_w * inv_am) & mask_t
        b1, b2 = weighted_gauss_lagrange_2d((mod_t, 0), (r_unit, 1), w_sq)
        det_ok = abs(b1[0] * b2[1] - b1[1] * b2[0]) == mod_t
        c_ok = ((pow_am * x0 + c_val * c_w) & mask_t) == 0
        b1_ok = ((pow_am * b1[0] + c_w * b1[1]) & mask_t) == 0
        bad = 0 if (det_ok and c_ok and b1_ok) else 1
        return (b1, bad)

    b1_early, bad_e = _reduce_pair(eff_early, m_early, c_early)
    b1_late, bad_l = _reduce_pair(eff_late, m_late, c_late)
    return (bad_e + bad_l, b1_early, b1_late, ret_hits)


@dataclass(frozen=True)
class WordLatticeChannelAnchorHypothesis(Hypothesis):
    """Word-only weighted `(x0, c)` lattice Quadrant-I unit lock across `t=B+4..2B+4`."""

    require_unit_acyclic: bool = False

    @property
    def name(self) -> str:
        return "WordLatticeChannelAnchorHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or (orbit.map.c % 3) == 0 or not orbit.in_strict_ballot:
            return False
        eff_b = max(1, shell_b)
        if orbit.horizon < max(21, 2 * eff_b + 4):
            return False
        t1 = eff_b + 4
        t2 = min(orbit.horizon, 2 * eff_b + 4)
        cong_bad, b1_early, b1_late, ret_hits = _orbit_word_lattice_stats(
            orbit, t1, t2, eff_b
        )
        if cong_bad != 0:
            return False
        same_ray = (b1_early == b1_late) or (
            b1_early[0] == -b1_late[0] and b1_early[1] == -b1_late[1]
        )
        if not same_ray:
            return False
        w_sq = 1 << (2 * eff_b)
        n_sq = b1_late[0] * b1_late[0] + w_sq * b1_late[1] * b1_late[1]
        in_q1_unit_shell = (
            abs(b1_late[1]) == 1
            and (b1_late[0] * b1_late[1]) > 0
            and (1 << eff_b) <= abs(b1_late[0]) < (1 << (eff_b + 1))
            and n_sq < 5 * w_sq
        )
        if not in_q1_unit_shell:
            return False
        if self.require_unit_acyclic:
            if orbit.map.c != 1 or ret_hits != 0:
                return False
        return True

    def applies(self, orbit: Orbit) -> bool:
        eff_b = max(1, orbit.horizon // 21)
        return self.applies_at_shell(orbit, eff_b)


def haar_zak_phasespace_audit(
    max_bits: int = 14,
    max_ballot_bits: int = 12,
    foil_bit: int = 12,
) -> Dict[str, object]:
    """Audit 1: Archimedean Haar martingale Besov telescoping and discrete Zak phase-space."""
    prof = haar_zak_phasespace_profile(
        max_bits=max_bits,
        max_ballot_bits=max_ballot_bits,
        foil_bit=foil_bit,
    )
    return {
        "haar_parseval_viols": int(prof["haar_parseval_viols"]),
        "haar_telescope_viols": int(prof["haar_telescope_viols"]),
        "haar_besov_maj_viols": int(prof["haar_besov_maj_viols"]),
        "zak_plancherel_viols": int(prof["zak_plancherel_viols"]),
        "zak_f1a_refl_viols": int(prof["zak_f1a_refl_viols"]),
        "zak_poisson_viols": int(prof["zak_poisson_viols"]),
        "foil2_separated": bool(prof["foil2_separated"]),
        "last_b": int(prof["last_b"]),
        "last_k": int(prof["last_k"]),
        "last_haar_top_share": float(prof["last_haar_top_share"]),
        "last_besov_maj": float(prof["last_besov_maj"]),
        "last_raw_box_max": float(prof["last_raw_box_max"]),
        "last_sgn_besov_maj": float(prof["last_sgn_besov_maj"]),
        "last_sgn_box_max": float(prof["last_sgn_box_max"]),
        "last_zak_coh": float(prof["last_zak_coh"]),
        "last_zak_srank": float(prof["last_zak_srank"]),
        "last_sgn_zak_srank": float(prof["last_sgn_zak_srank"]),
        "half_besov_maj": float(prof["half_besov_maj"]),
        "bal_besov_maj": float(prof["bal_besov_maj"]),
        "bal_raw_box_max": float(prof["bal_raw_box_max"]),
        "bal_sgn_besov_maj": float(prof["bal_sgn_besov_maj"]),
        "bal_zak_srank": float(prof["bal_zak_srank"]),
        "cram_b2_rows": list(prof["cram_b2_rows"]),
        "cram_half_rows": list(prof["cram_half_rows"]),
        "bal_b2_rows": list(prof["bal_b2_rows"]),
        "f5_rows": list(prof["f5_rows"]),
    }


def word_solution_lattice_audit(
    max_bits: int = 14,
    foil_bit: int = 12,
    scan_uniform_b: Tuple[int, ...] = (4, 6),
) -> Dict[str, object]:
    """Audit 2: Word-only weighted `(x0, c)` Diophantine solution lattice & Foil 3 separation."""
    prof = word_solution_lattice_profile(
        max_bits=max_bits,
        foil_bit=foil_bit,
        scan_uniform_b=scan_uniform_b,
    )
    return {
        "det_viols": int(prof["det_viols"]),
        "cong_viols": int(prof["cong_viols"]),
        "mink_viols": int(prof["mink_viols"]),
        "early_lock_viols": int(prof["early_lock_viols"]),
        "index2_step_viols": int(prof["index2_step_viols"]),
        "foil_bit": int(prof["foil_bit"]),
        "last_b": int(prof["last_b"]),
        "last_surv": int(prof["last_surv"]),
        "last_mean_lam1_sq_2b": float(prof["last_mean_lam1_sq_2b"]),
        "last_mean_hermite_gap_2b": float(prof["last_mean_hermite_gap_2b"]),
        "last_early_lock_b4_frac": float(prof["last_early_lock_b4_frac"]),
        "last_q1_unit_lock_frac": float(prof["last_q1_unit_lock_frac"]),
        "foil3_ghost_sep_frac": float(prof["foil3_ghost_sep_frac"]),
        "uniform_lattice_dens": list(prof["uniform_lattice_dens"]),
        "ghost_rows": list(prof["ghost_rows"]),
        "b_rows": list(prof["b_rows"]),
        "map_rows": list(prof["map_rows"]),
    }


def word_mutual_info_lz_audit(
    max_bits: int = 14,
    foil_bit: int = 12,
    compare_uniform_b: int = 6,
) -> Dict[str, object]:
    """Audit 3: Prefix-suffix mutual information, LZ76 phrase complexity, & MSB headroom."""
    prof = word_mutual_info_lz_profile(
        max_bits=max_bits,
        foil_bit=foil_bit,
        compare_uniform_b=compare_uniform_b,
    )
    return {
        "prefix_bijection_viols": int(prof["prefix_bijection_viols"]),
        "info_id_viols": int(prof["info_id_viols"]),
        "lz76_recon_viols": int(prof["lz76_recon_viols"]),
        "msb_bin_sum_viols": int(prof["msb_bin_sum_viols"]),
        "foil_bit": int(prof["foil_bit"]),
        "last_b": int(prof["last_b"]),
        "last_surv": int(prof["last_surv"]),
        "last_h_w1": float(prof["last_h_w1"]),
        "last_h_w2": float(prof["last_h_w2"]),
        "last_i_w1_w2": float(prof["last_i_w1_w2"]),
        "last_h_w1_given_w2": float(prof["last_h_w1_given_w2"]),
        "last_w2_uniq_frac": float(prof["last_w2_uniq_frac"]),
        "last_mean_lz_norm": float(prof["last_mean_lz_norm"]),
        "last_h1": float(prof["last_h1"]),
        "last_h4": float(prof["last_h4"]),
        "last_hi_lo_msb_ratio": float(prof["last_hi_lo_msb_ratio"]),
        "last_mi_msb2_mL": float(prof["last_mi_msb2_mL"]),
        "last_mi_msb2_wB4": float(prof["last_mi_msb2_wB4"]),
        "last_mi_lsb2_wB4": float(prof["last_mi_lsb2_wB4"]),
        "unif_b": int(prof["unif_b"]),
        "unif_lz_norm": float(prof["unif_lz_norm"]),
        "unif_h1": float(prof["unif_h1"]),
        "unif_h4": float(prof["unif_h4"]),
        "b_rows": list(prof["b_rows"]),
        "map_rows": list(prof["map_rows"]),
    }


def _nonperiodic_lattice_scan(
    b_len: int,
    horizon_mults: Tuple[int, ...],
) -> Tuple[Dict[str, object], ...]:
    """Scan `[2^B, 2^(B+1))` across `L = [2B, 4B, 6B, 8B, 21B]` for word-lattice anchor."""
    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    horizons = tuple(m * b_len for m in horizon_mults)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    h_bare = WordLatticeChannelAnchorHypothesis(require_unit_acyclic=False)
    h_unit = WordLatticeChannelAnchorHypothesis(require_unit_acyclic=True)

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


def word_lattice_channel_foil26_audit(
    max_foil_bits: int = 12,
    foil_horizon_mults: Tuple[int, ...] = (2, 4, 6, 8, 21),
) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & full-horizon `Pattern #13` honesty audit."""
    gate = build_mod3_augmented_26_foil_gate()
    h_bare = WordLatticeChannelAnchorHypothesis(require_unit_acyclic=False)
    h_unit = WordLatticeChannelAnchorHypothesis(require_unit_acyclic=True)
    rep_bare = gate.screen(h_bare)
    rep_unit = gate.screen(h_unit)

    def _foil_exact_bad(fc: FoilCase) -> int:
        orb = fc.build_orbit()
        eff_b = fc.shell_B if fc.shell_B is not None else max(1, orb.horizon // 21)
        t1 = min(orb.horizon, eff_b + 4)
        t2 = min(orb.horizon, 2 * eff_b + 4)
        cong_bad, _b1e, _b1l, _rh = _orbit_word_lattice_stats(orb, t1, t2, eff_b)
        return 1 if cong_bad != 0 else 0

    foil_exact_viols = sum(map(_foil_exact_bad, gate.cases))

    scan_b = max(6, min(12, max_foil_bits))
    np_rows = _nonperiodic_lattice_scan(scan_b, foil_horizon_mults)
    row_3p1 = np_rows[0]
    row_3m1 = np_rows[1]
    row_3p5 = np_rows[2]
    row_3p13 = np_rows[3]

    min_h = max(21, 2 * scan_b + 4)
    scan_horizons = tuple(m * scan_b for m in foil_horizon_mults)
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
class HaarLatticeEntropyConfig:
    """Configuration for Haar/Zak, Word Solution Lattice, & Mutual-Info/LZ76 Sprint."""

    max_bits: int = 14
    max_ballot_bits: int = 12
    max_foil_bits: int = 12
    foil_horizon_mults: Tuple[int, ...] = (2, 4, 6, 8, 21)
    seed: int = 42


class HaarLatticeEntropyProbe(BarrierSprintProbe):
    """Unified zero-Lean probe for Haar/Zak, Word-Only Lattice, & Symbolic Channel."""

    @property
    def name(self) -> str:
        return "haar_lattice_entropy_probe"

    def run(self, config: Optional[HaarLatticeEntropyConfig] = None) -> ProbeResult:
        cfg = config if config is not None else HaarLatticeEntropyConfig()
        foil_bit = min(cfg.max_bits, max(6, cfg.max_foil_bits))
        a1 = haar_zak_phasespace_audit(
            max_bits=cfg.max_bits,
            max_ballot_bits=cfg.max_ballot_bits,
            foil_bit=foil_bit,
        )
        a2 = word_solution_lattice_audit(max_bits=cfg.max_bits, foil_bit=foil_bit)
        a3 = word_mutual_info_lz_audit(max_bits=cfg.max_bits, foil_bit=foil_bit)
        a4 = word_lattice_channel_foil26_audit(
            max_foil_bits=cfg.max_foil_bits,
            foil_horizon_mults=cfg.foil_horizon_mults,
        )

        exact_viols = (
            int(a1["haar_parseval_viols"])
            + int(a1["haar_telescope_viols"])
            + int(a1["haar_besov_maj_viols"])
            + int(a1["zak_plancherel_viols"])
            + int(a1["zak_f1a_refl_viols"])
            + int(a1["zak_poisson_viols"])
            + int(a2["det_viols"])
            + int(a2["cong_viols"])
            + int(a2["mink_viols"])
            + int(a2["early_lock_viols"])
            + int(a2["index2_step_viols"])
            + int(a3["prefix_bijection_viols"])
            + int(a3["info_id_viols"])
            + int(a3["lz76_recon_viols"])
            + int(a3["msb_bin_sum_viols"])
            + int(a4["foil_exact_viols"])
        )
        foil2_sep = bool(a1["foil2_separated"]) and bool(a4["foil2_separated"])
        closes_front_i = (
            float(a1["last_besov_maj"]) < 1.0
            and float(a1["bal_besov_maj"]) < 1.0
        )
        closes_front_ii = (
            (int(a4["bare_killed_count"]) == 0 and (not bool(a4["bare_per_only"])))
            or (int(a4["unit_killed_count"]) == 0 and (not bool(a4["unit_per_only"])))
        )

        if exact_viols == 0 and foil2_sep and (closes_front_i or closes_front_ii):
            verdict = Verdict.PASSED
            evidence_mode = "haar_zak_or_word_lattice_cleared_wall1_gate"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0245_haar_zak_word_lattice_and_entropy_barrier"

        lz_check = lz76_phrase_parse("10110010")
        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "lz_check_10110010": list(lz_check),
            "a1_last_b": a1["last_b"],
            "a1_last_besov_maj": a1["last_besov_maj"],
            "a1_last_raw_box_max": a1["last_raw_box_max"],
            "a1_last_sgn_besov_maj": a1["last_sgn_besov_maj"],
            "a1_last_zak_srank": a1["last_zak_srank"],
            "a1_bal_besov_maj": a1["bal_besov_maj"],
            "a2_last_b": a2["last_b"],
            "a2_last_mean_hermite_gap_2b": a2["last_mean_hermite_gap_2b"],
            "a2_last_early_lock_b4_frac": a2["last_early_lock_b4_frac"],
            "a2_foil3_ghost_sep": a2["foil3_ghost_sep_frac"],
            "a3_last_b": a3["last_b"],
            "a3_last_h_w1": a3["last_h_w1"],
            "a3_last_h_w2": a3["last_h_w2"],
            "a3_last_mean_lz_norm": a3["last_mean_lz_norm"],
            "a3_last_hi_lo_msb_ratio": a3["last_hi_lo_msb_ratio"],
            "a3_last_mi_msb2_mL": a3["last_mi_msb2_mL"],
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
                        "id": "DE-0245",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_besov_maj": a1["last_besov_maj"],
                        "a2_hermite_gap_2b": a2["last_mean_hermite_gap_2b"],
                        "a3_mean_lz_norm": a3["last_mean_lz_norm"],
                        "a4_bare_verdict": a4["bare_verdict"],
                        "a4_unit_verdict": a4["unit_verdict"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "HaarLatticeEntropyConfig",
    "HaarLatticeEntropyProbe",
    "WordLatticeChannelAnchorHypothesis",
    "haar_zak_phasespace_audit",
    "word_lattice_channel_foil26_audit",
    "word_mutual_info_lz_audit",
    "word_solution_lattice_audit",
]

# APAF Bioinformatics | haar_lattice_entropy_sprint.py | Approved | 2026-12-19
