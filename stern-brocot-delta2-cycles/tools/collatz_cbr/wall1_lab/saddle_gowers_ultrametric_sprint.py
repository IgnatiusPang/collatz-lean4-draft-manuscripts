"""Wall 1 Saddle-Circle Fixed-Hamming, Gowers U^3 Quadratic, & 2-Adic Ultrametric Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from typing import Dict, Optional, Tuple

from .foil_gate import FoilCase, Hypothesis, build_mod3_augmented_26_foil_gate
from .grid2d import foil2_continuation_separation
from .models import Orbit, ShortcutMap, Verdict
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe
from .saddle_gowers_ultrametric_ops import (
    gowers_u3_and_quadratic_bias_profile,
    saddle_circle_hamming_majorant_profile,
    ultrametric_branching_and_riesz_profile,
)


def _orbit_even_margin_stats(orbit: Orbit, shell_b: int) -> Tuple[int, int, int, int]:
    """Return `(div_viols, even_margin_viols, odd_mod3_bad, return_hits)` loop-free."""
    l_tot = orbit.horizon
    a_val = orbit.map.a
    c_val = orbit.map.c
    word_bits = orbit.word.bits

    def _step(acc: Tuple[int, int, int, int, int, int], t_idx: int) -> Tuple[int, int, int, int, int, int]:
        m_cur, wc_cur, dv_v, ev_bad, m3_bad, ret_hits = acc
        bit = (word_bits >> t_idx) & 1
        nxt_m = m_cur + bit
        nxt_wc = (a_val * wc_cur + (1 << t_idx)) if bit == 1 else wc_cur
        t1 = t_idx + 1
        x_nxt = orbit.states[t1]
        dv_add = 0 if (x_nxt << t1) == ((a_val ** nxt_m) * orbit.x0 + c_val * nxt_wc) else 1
        ev_add = 0
        if bit == 0:
            margin = ((a_val ** m_cur) - (1 << t1)) * orbit.x0 + c_val * wc_cur
            if margin < 0:
                ev_add = 1
        m3_add = 1 if (bit == 1 and (x_nxt % 3) != 2) else 0
        ret_add = 1 if x_nxt == orbit.x0 else 0
        return nxt_m, nxt_wc, dv_v + dv_add, ev_bad + ev_add, m3_bad + m3_add, ret_hits + ret_add

    _m, _wc, div_v, ev_viols, odd_m3_bad, ret_hits = reduce(
        _step, range(l_tot), (0, 0, 0, 0, 0, 0)
    )
    return div_v, ev_viols, odd_m3_bad, ret_hits


@dataclass(frozen=True)
class UltrametricBranchingAndQuadraticAnchorHypothesis(Hypothesis):
    """Falsifiable Wall 1 hypothesis coupling even-branch branching margins & `c = 1 (mod 3)` polarity."""

    require_unit_c: bool = False

    @property
    def name(self) -> str:
        return "UltrametricBranchingAndQuadraticAnchorHypothesis"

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
        div_v, ev_viols, odd_m3_bad, ret_hits = _orbit_even_margin_stats(orbit, eff_b)
        if div_v != 0 or ev_viols != 0 or odd_m3_bad != 0:
            return False
        if self.require_unit_c and (orbit.map.c != 1 or ret_hits != 0):
            return False
        return True

    def applies(self, orbit: Orbit) -> bool:
        eff_b = max(1, orbit.horizon // 21)
        return self.applies_at_shell(orbit, eff_b)


def saddle_circle_hamming_majorant_audit(
    max_bits: int = 12,
    max_toeplitz_bits: int = 10,
) -> Dict[str, object]:
    """Audit 1: Complex-z saddle-circle extraction `nu_{B, m0}` & Vaaler/Fejer-q/Toeplitz bounds."""
    bits_list = tuple(b for b in (6, 8, 10, 12) if b <= max_bits) or (max(6, min(max_bits, 10)),)
    toep_cap = max(6, min(max_toeplitz_bits, 10))

    def _run_b(b_len: int) -> Dict[str, object]:
        return saddle_circle_hamming_majorant_profile(
            b_len=b_len,
            k_bits=b_len - 2,
            a_val=3,
            c_val=1,
            include_toeplitz=(b_len <= toep_cap),
        )

    rows = tuple(map(_run_b, bits_list))
    parseval_viols = sum(1 for r in rows if float(r["parseval_circle_err"]) > 1e-10)
    slice_phys_viols = sum(1 for r in rows if float(r["slice_phys_err"]) > 1e-10)
    mersenne_viols = sum(1 for r in rows if float(r["mersenne_zero_err"]) > 1e-11)
    mass_viols = sum(1 for r in rows if float(r["nu_mass_err"]) > 1e-10)
    atom_mult_viols = sum(1 for r in rows if int(r["max_atom_mult"]) > 1)
    refl_viols = sum(1 for r in rows if float(r["refl_err"]) > 1e-10)
    maj_viols = sum(int(r["maj_viols"]) for r in rows)
    spec_id_viols = sum(1 for r in rows if float(r["spec_id_err"]) > 1e-9)

    toep_rows = tuple(r for r in rows if "toep_maj_viols" in r)
    toep_maj_viols = sum(int(r["toep_maj_viols"]) for r in toep_rows)
    toep_solve_viols = sum(1 for r in toep_rows if float(r["toep_solve_err"]) > 1e-8)
    toep_expect_viols = sum(1 for r in toep_rows if float(r["toep_expect_err"]) > 1e-8)
    toep_phi0_viols = sum(1 for r in toep_rows if float(r["toep_phi0_err"]) > 1e-8)
    toep_refl_viols = sum(1 for r in toep_rows if float(r["toep_refl_err"]) > 1e-9)

    f5_b = min(10, max(bits_list))
    f5_prof = saddle_circle_hamming_majorant_profile(
        b_len=f5_b, k_bits=f5_b - 2, a_val=5, c_val=1, include_toeplitz=True
    )
    f5_viols = (
        (1 if float(f5_prof["parseval_circle_err"]) > 1e-10 else 0)
        + (1 if float(f5_prof["slice_phys_err"]) > 1e-10 else 0)
        + (1 if float(f5_prof["mersenne_zero_err"]) > 1e-11 else 0)
        + int(f5_prof["maj_viols"])
        + int(f5_prof["toep_maj_viols"])
    )

    last = rows[-1]
    last_toep = toep_rows[-1]
    majorant_closes = (
        float(last["vaaler_min_odd_delta"]) < 1.0
        or float(last["fejer_min_odd_delta"]) < 1.0
        or float(last_toep["toep_odd_selberg_scaled"]) < 1.0
    )

    def _compact(r: Dict[str, object]) -> Dict[str, object]:
        return {
            "b": int(r["b_len"]),
            "k": int(r["k_bits"]),
            "m0": int(r["m0"]),
            "n_slice": int(r["n_slice"]),
            "top_cs": float(r["top_cs"]),
            "v_odd_l1": float(r["vaaler_min_odd_delta"]),
            "v_sgn_worst": float(r["vaaler_signed_worst"]),
            "f_odd_l1": float(r["fejer_min_odd_delta"]),
            "f_q_best": int(r["fejer_q_best"]),
            "toep_odd": float(r["toep_odd_selberg_scaled"]) if "toep_odd_selberg_scaled" in r else None,
            "toep_true": float(r["toep_odd_true_scaled"]) if "toep_odd_true_scaled" in r else None,
            "r_pow_cancel": float(r["r_pow_cancel"]),
            "r_prev_cancel": float(r["r_prev_cancel"]),
            "mean_odd_cancel": float(r["mean_odd_cancel"]),
        }

    return {
        "parseval_viols": parseval_viols,
        "slice_phys_viols": slice_phys_viols,
        "mersenne_viols": mersenne_viols,
        "mass_viols": mass_viols,
        "atom_mult_viols": atom_mult_viols,
        "refl_viols": refl_viols,
        "maj_viols": maj_viols,
        "spec_id_viols": spec_id_viols,
        "toep_maj_viols": toep_maj_viols,
        "toep_solve_viols": toep_solve_viols,
        "toep_expect_viols": toep_expect_viols,
        "toep_phi0_viols": toep_phi0_viols,
        "toep_refl_viols": toep_refl_viols,
        "f5_viols": f5_viols,
        "majorant_closes": majorant_closes,
        "last_b": int(last["b_len"]),
        "last_top_cs": float(last["top_cs"]),
        "last_v_odd_l1": float(last["vaaler_min_odd_delta"]),
        "last_f_odd_l1": float(last["fejer_min_odd_delta"]),
        "last_toep_b": int(last_toep["b_len"]),
        "last_toep_odd": float(last_toep["toep_odd_selberg_scaled"]),
        "last_toep_true": float(last_toep["toep_odd_true_scaled"]),
        "last_r_pow_cancel": float(last["r_pow_cancel"]),
        "last_mean_odd_cancel": float(last["mean_odd_cancel"]),
        "f5_v_odd_l1": float(f5_prof["vaaler_min_odd_delta"]),
        "f5_toep_odd": float(f5_prof["toep_odd_selberg_scaled"]),
        "rows": list(map(_compact, rows)),
    }


def gowers_u3_and_quadratic_bias_audit(
    max_census_bits: int = 14,
    max_direct_u3_bits: int = 8,
) -> Dict[str, object]:
    """Audit 2: Gowers `U^2`/`U^3`, cyclic & integer 3-APs, & quadratic Weyl bias on `W_B(L)`."""
    census_b = max(6, min(max_census_bits, 14))
    direct_cap = max(6, min(max_direct_u3_bits, 8))
    bits_3p1 = tuple(b for b in (6, 8, 10, 12, 14) if b <= census_b) or (census_b,)
    horizons_fn = lambda b: (2 * b, 3 * b, 4 * b, 6 * b)

    rows_3p1 = tuple(
        gowers_u3_and_quadratic_bias_profile(
            b_len=b,
            horizons=horizons_fn(b),
            a_val=3,
            c_val=1,
            check_direct_u3_fft=(b <= direct_cap),
        )
        for b in bits_3p1
    )

    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    cmp_b = min(census_b, 10)

    def _run_sys(sys_spec: Tuple[int, int, str]) -> Tuple[str, Dict[str, object]]:
        a_val, c_val, label = sys_spec
        prof = (
            rows_3p1[bits_3p1.index(cmp_b)]
            if (a_val, c_val) == (3, 1) and cmp_b in bits_3p1
            else gowers_u3_and_quadratic_bias_profile(
                b_len=cmp_b,
                horizons=horizons_fn(cmp_b),
                a_val=a_val,
                c_val=c_val,
                check_direct_u3_fft=(cmp_b <= direct_cap),
            )
        )
        return label, prof

    sys_profs = dict(map(_run_sys, systems))
    all_profs = rows_3p1 + tuple(sys_profs.values())
    alg_viols = sum(int(p["alg_viols"]) for p in all_profs)
    eplus_fft_viols = sum(1 for p in all_profs if float(p["eplus_fft_err"]) > 1e-8)
    u3_fft_viols = sum(1 for p in all_profs if float(p["u3_fft_err"]) > 1e-8)
    ap3_fft_viols = sum(1 for p in all_profs if float(p["ap3_fft_err"]) > 1e-8)
    mono_viols = sum(int(p["mono_viols"]) for p in all_profs)
    _, foil2_sep = foil2_continuation_separation((6, 8))

    def _sys_row(item: Tuple[str, Dict[str, object]]) -> Tuple[str, Dict[str, object]]:
        label, prof = item
        l2b = dict(prof["l2b_row"])
        return label, {
            "n_surv": int(l2b["n_surv"]),
            "u2_over_u1": float(l2b["u2_over_u1"]),
            "u3_over_u2": float(l2b["u3_over_u2"]),
            "centred_u2_bias": float(l2b["centred_u2_bias"]),
            "ap3_cyc_ratio": float(l2b["ap3_cyc_ratio"]),
            "ap3_int_ratio": float(l2b["ap3_int_ratio"]),
            "max_quad_weyl_bias": float(l2b["max_quad_weyl_bias"]),
            "argmax_quad_a": int(l2b["argmax_quad_a"]),
        }

    direct_rows = tuple(p for p in rows_3p1 if int(p["b_len"]) <= direct_cap)
    last_direct_l2b = dict(direct_rows[-1]["l2b_row"])
    last_3p1 = rows_3p1[-1]
    last_l2b = dict(last_3p1["l2b_row"])

    return {
        "census_b_max": int(last_3p1["b_len"]),
        "cmp_b": cmp_b,
        "direct_b": int(direct_rows[-1]["b_len"]),
        "alg_viols": alg_viols,
        "eplus_fft_viols": eplus_fft_viols,
        "u3_fft_viols": u3_fft_viols,
        "ap3_fft_viols": ap3_fft_viols,
        "mono_viols": mono_viols,
        "foil2_separated": foil2_sep,
        "last_l2b_surv": int(last_l2b["n_surv"]),
        "last_u2_over_u1": float(last_l2b["u2_over_u1"]),
        "last_u3_over_u2": float(last_l2b["u3_over_u2"]),
        "last_centred_u2_bias": float(last_l2b["centred_u2_bias"]),
        "direct_centred_u3_bias": float(last_direct_l2b["centred_u3_bias"]),
        "last_ap3_cyc_ratio": float(last_l2b["ap3_cyc_ratio"]),
        "last_ap3_int_ratio": float(last_l2b["ap3_int_ratio"]),
        "last_quad_weyl_bias": float(last_l2b["max_quad_weyl_bias"]),
        "b_curve_3p1": [
            {
                "b": int(p["b_len"]),
                "l2b_surv": int(p["l2b_row"]["n_surv"]),
                "u2_over_u1": float(p["l2b_row"]["u2_over_u1"]),
                "u3_over_u2": float(p["l2b_row"]["u3_over_u2"]),
                "centred_u2": float(p["l2b_row"]["centred_u2_bias"]),
                "centred_u3": float(p["l2b_row"]["centred_u3_bias"]),
                "ap3_cyc_ratio": float(p["l2b_row"]["ap3_cyc_ratio"]),
                "ap3_int_ratio": float(p["l2b_row"]["ap3_int_ratio"]),
                "quad_weyl": float(p["l2b_row"]["max_quad_weyl_bias"]),
            }
            for p in rows_3p1
        ],
        "system_rows": dict(map(_sys_row, sys_profs.items())),
    }


def ultrametric_branching_and_riesz_audit(max_census_bits: int = 14) -> Dict[str, object]:
    """Audit 3: Exact 2-adic ultrametric branching laws & Riesz pair-correlation on `W_B(L)`."""
    census_b = max(6, min(max_census_bits, 14))
    bits_3p1 = tuple(b for b in (8, 10, 12, 14) if b <= census_b) or (census_b,)
    horizons_fn = lambda b: (2 * b, 3 * b, 4 * b, 6 * b)

    rows_3p1 = tuple(
        ultrametric_branching_and_riesz_profile(b_len=b, horizons=horizons_fn(b), a_val=3, c_val=1)
        for b in bits_3p1
    )
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    cmp_b = min(census_b, 10)

    def _run_sys(sys_spec: Tuple[int, int, str]) -> Tuple[str, Dict[str, object]]:
        a_val, c_val, label = sys_spec
        prof = (
            rows_3p1[bits_3p1.index(cmp_b)]
            if (a_val, c_val) == (3, 1) and cmp_b in bits_3p1
            else ultrametric_branching_and_riesz_profile(
                b_len=cmp_b, horizons=horizons_fn(cmp_b), a_val=a_val, c_val=c_val
            )
        )
        return label, prof

    sys_profs = dict(map(_run_sys, systems))
    all_profs = rows_3p1 + tuple(sys_profs.values())

    alg_viols = sum(int(p["alg_viols"]) for p in all_profs)
    split_viols = sum(int(p["split_viols"]) for p in all_profs)
    diff_law_viols = sum(int(p["diff_law_viols"]) for p in all_profs)
    even_margin_viols = sum(int(p["even_margin_viols"]) for p in all_profs)
    neg_c_ca_viols = sum(int(p["neg_c_ca_viols"]) for p in all_profs)
    s01_a3_viols = sum(int(p["s01_a3_viols"]) for p in all_profs)
    f5_s1_present = int(sys_profs["5x+1"]["l2b_row"]["s1_pairs"]) > 0
    _, foil2_sep = foil2_continuation_separation((6, 8))
    foil2_ultra_sep = foil2_sep and (s01_a3_viols == 0) and f5_s1_present

    def _sys_row(item: Tuple[str, Dict[str, object]]) -> Tuple[str, Dict[str, object]]:
        label, prof = item
        l2b = dict(prof["l2b_row"])
        return label, {
            "n_surv": int(l2b["n_surv"]),
            "s1_pairs": int(l2b["s1_pairs"]),
            "s2_pairs": int(l2b["s2_pairs"]),
            "carry_assisted": int(l2b["carry_assisted_pairs"]),
            "mean_v2": float(l2b["mean_v2"]),
            "riesz_2adic": float(l2b["riesz_2adic_ratio"]),
            "riesz_arch": float(l2b["riesz_arch_ratio"]),
            "min_gap_ratio": float(l2b["min_gap_ratio"]),
        }

    last_3p1 = rows_3p1[-1]
    last_l2b = dict(last_3p1["l2b_row"])
    return {
        "census_b_max": int(last_3p1["b_len"]),
        "cmp_b": cmp_b,
        "alg_viols": alg_viols,
        "split_viols": split_viols,
        "diff_law_viols": diff_law_viols,
        "even_margin_viols": even_margin_viols,
        "neg_c_ca_viols": neg_c_ca_viols,
        "s01_a3_viols": s01_a3_viols,
        "f5_s1_pairs": int(sys_profs["5x+1"]["l2b_row"]["s1_pairs"]),
        "foil2_separated": foil2_ultra_sep,
        "last_n_pairs": int(last_l2b["n_pairs"]),
        "last_mean_v2": float(last_l2b["mean_v2"]),
        "last_riesz_2adic": float(last_l2b["riesz_2adic_ratio"]),
        "last_riesz_arch": float(last_l2b["riesz_arch_ratio"]),
        "last_min_gap_ratio": float(last_l2b["min_gap_ratio"]),
        "b_curve_3p1": [
            {
                "b": int(p["b_len"]),
                "n_surv": int(p["l2b_row"]["n_surv"]),
                "n_pairs": int(p["l2b_row"]["n_pairs"]),
                "s1_pairs": int(p["l2b_row"]["s1_pairs"]),
                "s2_pairs": int(p["l2b_row"]["s2_pairs"]),
                "mean_v2": float(p["l2b_row"]["mean_v2"]),
                "riesz_2adic": float(p["l2b_row"]["riesz_2adic_ratio"]),
                "riesz_arch": float(p["l2b_row"]["riesz_arch_ratio"]),
                "min_gap_ratio": float(p["l2b_row"]["min_gap_ratio"]),
            }
            for p in rows_3p1
        ],
        "system_rows": dict(map(_sys_row, sys_profs.items())),
    }


def _nonperiodic_ultra_anchor_scan(b_len: int) -> Tuple[Dict[str, object], ...]:
    """Scan `[2^B, 2^{B+1})` across `L = 2B..8B` for `UltrametricBranchingAndQuadraticAnchorHypothesis`."""
    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    horizons = (2 * b_len, 4 * b_len, 6 * b_len, 8 * b_len)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    h_bare = UltrametricBranchingAndQuadraticAnchorHypothesis(require_unit_c=False)
    h_unit = UltrametricBranchingAndQuadraticAnchorHypothesis(require_unit_c=True)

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


def ultrametric_quadratic_anchor_foil26_audit(max_foil_bits: int = 12) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & `Pattern #13`/`#14` non-periodic honesty audit."""
    gate = build_mod3_augmented_26_foil_gate()
    h_bare = UltrametricBranchingAndQuadraticAnchorHypothesis(require_unit_c=False)
    h_unit = UltrametricBranchingAndQuadraticAnchorHypothesis(require_unit_c=True)
    rep_bare = gate.screen(h_bare)
    rep_unit = gate.screen(h_unit)

    def _foil_div(fc: FoilCase) -> int:
        orb = fc.build_orbit()
        eff_b = fc.shell_B if fc.shell_B is not None else max(1, fc.horizon // 21)
        div_v, _ev, _m3, _rh = _orbit_even_margin_stats(orb, eff_b)
        return 1 if div_v != 0 else 0

    foil_div_viols = sum(map(_foil_div, gate.cases))

    scan_b = max(6, min(12, max_foil_bits))
    np_rows = _nonperiodic_ultra_anchor_scan(scan_b)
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
        "foil_div_viols": foil_div_viols,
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
class SaddleGowersUltrametricConfig:
    """Configuration for Saddle-Circle Fixed-Hamming, Gowers U^3, & Ultrametric Branching Sprint."""

    max_bits: int = 12
    max_toeplitz_bits: int = 10
    max_census_bits: int = 14
    max_direct_u3_bits: int = 8
    max_foil_bits: int = 12
    seed: int = 20261219


class SaddleGowersUltrametricProbe(BarrierSprintProbe):
    """Run all 4 Saddle-Circle, Gowers U^3, Ultrametric Branching, & 26-Foil audits."""

    name = "SaddleGowersUltrametricProbe"

    def run(self, config: Optional[SaddleGowersUltrametricConfig] = None) -> ProbeResult:
        cfg = config or SaddleGowersUltrametricConfig()
        a1 = saddle_circle_hamming_majorant_audit(
            max_bits=cfg.max_bits,
            max_toeplitz_bits=cfg.max_toeplitz_bits,
        )
        a2 = gowers_u3_and_quadratic_bias_audit(
            max_census_bits=cfg.max_census_bits,
            max_direct_u3_bits=cfg.max_direct_u3_bits,
        )
        a3 = ultrametric_branching_and_riesz_audit(max_census_bits=cfg.max_census_bits)
        a4 = ultrametric_quadratic_anchor_foil26_audit(max_foil_bits=cfg.max_foil_bits)

        exact_viols = (
            int(a1["parseval_viols"])
            + int(a1["slice_phys_viols"])
            + int(a1["mersenne_viols"])
            + int(a1["mass_viols"])
            + int(a1["atom_mult_viols"])
            + int(a1["refl_viols"])
            + int(a1["maj_viols"])
            + int(a1["spec_id_viols"])
            + int(a1["toep_maj_viols"])
            + int(a1["toep_solve_viols"])
            + int(a1["toep_expect_viols"])
            + int(a1["toep_phi0_viols"])
            + int(a1["toep_refl_viols"])
            + int(a1["f5_viols"])
            + int(a2["alg_viols"])
            + int(a2["eplus_fft_viols"])
            + int(a2["u3_fft_viols"])
            + int(a2["ap3_fft_viols"])
            + int(a2["mono_viols"])
            + int(a3["alg_viols"])
            + int(a3["split_viols"])
            + int(a3["diff_law_viols"])
            + int(a3["even_margin_viols"])
            + int(a3["neg_c_ca_viols"])
            + int(a3["s01_a3_viols"])
            + int(a4["foil_div_viols"])
        )
        foil2_sep = (
            bool(a2["foil2_separated"])
            and bool(a3["foil2_separated"])
            and bool(a4["foil2_separated"])
        )
        closes_front_i = bool(a1["majorant_closes"])
        closes_front_ii = (
            (int(a4["bare_killed_count"]) == 0 and (not bool(a4["bare_per_only"])))
            or (int(a4["unit_killed_count"]) == 0 and (not bool(a4["unit_per_only"])))
        )

        if exact_viols == 0 and foil2_sep and (closes_front_i or closes_front_ii):
            verdict = Verdict.PASSED
            evidence_mode = "saddle_gowers_or_ultrametric_cleared_wall1_gate"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0238_saddle_hamming_gowers_u3_and_ultrametric_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "a1_last_b": a1["last_b"],
            "a1_last_top_cs": a1["last_top_cs"],
            "a1_last_v_odd_l1": a1["last_v_odd_l1"],
            "a1_last_f_odd_l1": a1["last_f_odd_l1"],
            "a1_last_toep_odd": a1["last_toep_odd"],
            "a1_last_r_pow_cancel": a1["last_r_pow_cancel"],
            "a2_last_u2_over_u1": a2["last_u2_over_u1"],
            "a2_last_u3_over_u2": a2["last_u3_over_u2"],
            "a2_last_centred_u2_bias": a2["last_centred_u2_bias"],
            "a2_direct_centred_u3_bias": a2["direct_centred_u3_bias"],
            "a2_last_ap3_cyc_ratio": a2["last_ap3_cyc_ratio"],
            "a2_last_ap3_int_ratio": a2["last_ap3_int_ratio"],
            "a2_last_quad_weyl_bias": a2["last_quad_weyl_bias"],
            "a3_last_mean_v2": a3["last_mean_v2"],
            "a3_last_riesz_2adic": a3["last_riesz_2adic"],
            "a3_last_riesz_arch": a3["last_riesz_arch"],
            "a3_last_min_gap_ratio": a3["last_min_gap_ratio"],
            "a3_f5_s1_pairs": a3["f5_s1_pairs"],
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
                        "id": "DE-0238",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_v_odd_l1": a1["last_v_odd_l1"],
                        "a1_toep_odd": a1["last_toep_odd"],
                        "a2_centred_u2": a2["last_centred_u2_bias"],
                        "a2_quad_weyl": a2["last_quad_weyl_bias"],
                        "a3_riesz_2adic": a3["last_riesz_2adic"],
                        "a3_riesz_arch": a3["last_riesz_arch"],
                        "a4_bare_verdict": a4["bare_verdict"],
                        "a4_unit_verdict": a4["unit_verdict"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "SaddleGowersUltrametricConfig",
    "SaddleGowersUltrametricProbe",
    "UltrametricBranchingAndQuadraticAnchorHypothesis",
    "gowers_u3_and_quadratic_bias_audit",
    "saddle_circle_hamming_majorant_audit",
    "ultrametric_branching_and_riesz_audit",
    "ultrametric_quadratic_anchor_foil26_audit",
]

# APAF Bioinformatics | saddle_gowers_ultrametric_sprint.py | Approved | 2026-12-19