"""Wall 1 Selberg-Lambda^2 Toeplitz, Montgomery Large Sieve, & Two-Horizon v-Slice Sprint."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from typing import Dict, Optional, Tuple

from .foil_gate import (
    FoilCase,
    Hypothesis,
    build_mod3_augmented_26_foil_gate,
)
from .grid2d import foil2_continuation_separation
from .models import Orbit, ShortcutMap, Verdict
from .probes import ProbeResult
from .sprint_framework import BarrierSprintProbe
from .toeplitz_sieve_slice_ops import (
    large_sieve_prime_survivor_profile,
    selberg_toeplitz_and_fejerq_profile,
    two_horizon_vslice_bilinear_profile,
)


def _orbit_slice_stats(orbit: Orbit, shell_b: int) -> Tuple[int, int, int, int, int, int]:
    """Return `(div_viols, odd_mod3_bad, return_hits, x_b, m_b, m_l)` loop-free."""
    l_tot = orbit.horizon
    a_val = orbit.map.a
    c_val = orbit.map.c
    word_bits = orbit.word.bits
    eff_b = max(1, min(shell_b, l_tot))

    def _step(
        acc: Tuple[int, int, int, int, int, int, int],
        t_idx: int,
    ) -> Tuple[int, int, int, int, int, int, int]:
        m_cur, wc_cur, dv_v, mod3_bad, ret_hits, x_b_val, m_b_val = acc
        bit = (word_bits >> t_idx) & 1
        nxt_m = m_cur + bit
        nxt_wc = (a_val * wc_cur + (1 << t_idx)) if bit == 1 else wc_cur
        t1 = t_idx + 1
        x_nxt = orbit.states[t1]
        lhs = x_nxt << t1
        rhs = (a_val ** nxt_m) * orbit.x0 + c_val * nxt_wc
        dv_add = 0 if lhs == rhs else 1
        bad_m3 = 1 if (bit == 1 and (x_nxt % 3) != 2) else 0
        ret_add = 1 if x_nxt == orbit.x0 else 0
        xb_out = x_nxt if t1 == eff_b else x_b_val
        mb_out = nxt_m if t1 == eff_b else m_b_val
        return nxt_m, nxt_wc, dv_v + dv_add, mod3_bad + bad_m3, ret_hits + ret_add, xb_out, mb_out

    m_l, _wcl, div_v, odd_m3_bad, ret_hits, x_b, m_b = reduce(
        _step, range(l_tot), (0, 0, 0, 0, 0, orbit.x0, 0)
    )
    return div_v, odd_m3_bad, ret_hits, x_b, m_b, m_l


@dataclass(frozen=True)
class TwoHorizonSliceAndModulusAnchorHypothesis(Hypothesis):
    """Falsifiable Wall 1 hypothesis coupling two-horizon slice `v = 1` & odd-step `mod 3` polarity."""

    require_unit_c: bool = False
    ratio_eps: float = 0.05

    @property
    def name(self) -> str:
        return "TwoHorizonSliceAndModulusAnchorHypothesis"

    def applies_at_shell(self, orbit: Orbit, shell_b: int) -> bool:
        if orbit.map.a != 3 or not orbit.in_strict_ballot:
            return False
        eff_b = max(1, shell_b)
        if orbit.horizon < max(21, eff_b + 3):
            return False
        if orbit.x0 < (1 << eff_b) or orbit.x0 >= (1 << (eff_b + 1)):
            return False
        div_v, odd_m3_bad, ret_hits, x_b, m_b, _ml = _orbit_slice_stats(orbit, eff_b)
        if div_v != 0 or odd_m3_bad != 0:
            return False
        rho_b = float(x_b) / float(3 ** m_b)
        if rho_b < 1.0 or rho_b >= (2.0 + self.ratio_eps):
            return False
        if self.require_unit_c:
            if orbit.map.c != 1 or ret_hits != 0:
                return False
        return True

    def applies(self, orbit: Orbit) -> bool:
        eff_b = max(1, orbit.horizon // 21)
        return self.applies_at_shell(orbit, eff_b)


def selberg_toeplitz_and_fejerq_audit(
    max_bits: int = 14,
    max_toeplitz_bits: int = 10,
    max_ballot_bits: int = 12,
) -> Dict[str, object]:
    """Audit 1: Selberg-Lambda^2 Toeplitz, Vaaler band-limited, & Fejer-q smoothing on Top_B."""
    bits_list = tuple(b for b in (6, 8, 10, 12, 14) if b <= max_bits) or (max(6, min(max_bits, 10)),)
    toep_cap = max(6, min(max_toeplitz_bits, 10))
    bal_b = max(6, min(max_ballot_bits, max(bits_list), 12))
    bal_toep_b = max(6, min(bal_b, toep_cap))

    def _run_b(b_len: int) -> Dict[str, object]:
        return selberg_toeplitz_and_fejerq_profile(
            b_len=b_len,
            k_bits=b_len - 2,
            a_val=3,
            c_val=1,
            include_toeplitz=(b_len <= toep_cap),
            include_ballot=(b_len in (bal_b, bal_toep_b)),
        )

    rows = tuple(map(_run_b, bits_list))
    maj_viols = sum(int(r["maj_viols"]) for r in rows)
    spec_id_viols = sum(1 for r in rows if float(r["spec_id_err"]) > 1e-9)

    toep_rows = tuple(r for r in rows if "toep_maj_viols" in r)
    toep_maj_viols = sum(int(r["toep_maj_viols"]) for r in toep_rows)
    toep_solve_viols = sum(1 for r in toep_rows if float(r["toep_solve_err"]) > 1e-8)
    toep_expect_viols = sum(1 for r in toep_rows if float(r["toep_expect_err"]) > 1e-8)
    toep_phi0_viols = sum(1 for r in toep_rows if float(r["toep_phi0_err"]) > 1e-8)
    toep_refl_viols = sum(1 for r in toep_rows if float(r["toep_refl_err"]) > 1e-9)

    bal_rows = tuple(r for r in rows if "bal_maj_viols" in r)
    bal_row = bal_rows[-1]
    bal_toep_rows = tuple(r for r in bal_rows if "bal_toep_selberg_scaled" in r)
    bal_toep_row = bal_toep_rows[-1]
    bal_viols = (
        sum(int(r["bal_maj_viols"]) + int(r.get("bal_toep_maj_viol", 0)) for r in bal_rows)
        + sum(1 for r in bal_rows if float(r["bal_spec_id_err"]) > 1e-9)
        + (1 if float(bal_toep_row["bal_toep_solve_err"]) > 1e-8 else 0)
    )

    f5_b = min(10, max(bits_list))
    f5_prof = selberg_toeplitz_and_fejerq_profile(
        b_len=f5_b, k_bits=f5_b - 2, a_val=5, c_val=1, include_toeplitz=True, include_ballot=False
    )
    f5_viols = (
        int(f5_prof["maj_viols"])
        + int(f5_prof["toep_maj_viols"])
        + (1 if float(f5_prof["spec_id_err"]) > 1e-9 else 0)
        + (1 if float(f5_prof["toep_solve_err"]) > 1e-8 else 0)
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
            "top_cs": float(r["top_cs"]),
            "v_odd_l1": float(r["vaaler_min_odd_delta"]),
            "v_signed_best": float(r["vaaler_signed_at_best"]),
            "v_signed_worst": float(r["vaaler_signed_worst_odd"]),
            "f_odd_l1": float(r["fejer_min_odd_delta"]),
            "f_q_best": int(r["fejer_q_best"]),
            "f_signed_q4": float(r["fejer_signed_q4"]),
            "f_odd_q4": float(r["fejer_odd_delta_q4"]),
            "toep_r": int(r["toeplitz_max_r"]) if "toeplitz_max_r" in r else None,
            "toep_x1": float(r["toep_x1_selberg_scaled"]) if "toep_x1_selberg_scaled" in r else None,
            "toep_fejer": float(r["toep_x1_fejer_scaled"]) if "toep_x1_fejer_scaled" in r else None,
            "toep_odd": float(r["toep_odd_selberg_scaled"]) if "toep_odd_selberg_scaled" in r else None,
            "toep_true": float(r["toep_odd_true_scaled"]) if "toep_odd_true_scaled" in r else None,
        }

    return {
        "maj_viols": maj_viols,
        "spec_id_viols": spec_id_viols,
        "toep_maj_viols": toep_maj_viols,
        "toep_solve_viols": toep_solve_viols,
        "toep_expect_viols": toep_expect_viols,
        "toep_phi0_viols": toep_phi0_viols,
        "toep_refl_viols": toep_refl_viols,
        "bal_viols": bal_viols,
        "f5_viols": f5_viols,
        "majorant_closes": majorant_closes,
        "last_b": int(last["b_len"]),
        "last_top_cs": float(last["top_cs"]),
        "last_v_odd_l1": float(last["vaaler_min_odd_delta"]),
        "last_v_signed_worst": float(last["vaaler_signed_worst_odd"]),
        "last_f_odd_l1": float(last["fejer_min_odd_delta"]),
        "last_f_q_best": int(last["fejer_q_best"]),
        "last_f_signed_q4": float(last["fejer_signed_q4"]),
        "last_toep_b": int(last_toep["b_len"]),
        "last_toep_r": int(last_toep["toeplitz_max_r"]),
        "last_toep_x1": float(last_toep["toep_x1_selberg_scaled"]),
        "last_toep_fejer": float(last_toep["toep_x1_fejer_scaled"]),
        "last_toep_odd": float(last_toep["toep_odd_selberg_scaled"]),
        "last_toep_true": float(last_toep["toep_odd_true_scaled"]),
        "bal_b": int(bal_row["b_len"]),
        "bal_v_odd_l1": float(bal_row["bal_vaaler_min_odd_delta"]),
        "bal_v_signed_worst": float(bal_row["bal_vaaler_signed_worst"]),
        "bal_f_odd_l1": float(bal_row["bal_fejer_min_odd_delta"]),
        "bal_toep_b": int(bal_toep_row["b_len"]),
        "bal_toep_r": int(bal_toep_row["bal_toep_r"]),
        "bal_toep_selberg": float(bal_toep_row["bal_toep_selberg_scaled"]),
        "bal_toep_true": float(bal_toep_row["bal_toep_true_scaled"]),
        "f5_b": f5_b,
        "f5_v_odd_l1": float(f5_prof["vaaler_min_odd_delta"]),
        "f5_toep_odd": float(f5_prof["toep_odd_selberg_scaled"]),
        "rows": list(map(_compact, rows)),
    }


def large_sieve_prime_survivor_audit(
    max_census_bits: int = 14,
    max_prime: int = 53,
) -> Dict[str, object]:
    """Audit 2: Montgomery Large Sieve, prime chi2/df, Gallagher, & mod-3 polarity on W_B(L)."""
    census_b = max(6, min(max_census_bits, 14))
    bits_3p1 = tuple(b for b in (6, 8, 10, 12, 14) if b <= census_b) or (census_b,)
    horizons_fn = lambda b: (b, 2 * b, 3 * b, 4 * b, 6 * b, 8 * b)

    rows_3p1 = tuple(
        large_sieve_prime_survivor_profile(
            b_len=b, horizons=horizons_fn(b), max_prime=max_prime, a_val=3, c_val=1
        )
        for b in bits_3p1
    )

    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    cmp_b = min(census_b, 12)

    def _run_sys(sys_spec: Tuple[int, int, str]) -> Tuple[str, Dict[str, object]]:
        a_val, c_val, label = sys_spec
        prof = (
            rows_3p1[bits_3p1.index(cmp_b)]
            if (a_val, c_val) == (3, 1) and cmp_b in bits_3p1
            else large_sieve_prime_survivor_profile(
                b_len=cmp_b, horizons=horizons_fn(cmp_b), max_prime=max_prime, a_val=a_val, c_val=c_val
            )
        )
        return label, prof

    sys_profs = dict(map(_run_sys, systems))
    all_profs = rows_3p1 + tuple(sys_profs.values())
    alg_viols = sum(int(p["alg_viols"]) for p in all_profs)
    ls_viols = sum(int(p["ls_viols"]) for p in all_profs)
    mod3_odd_viols = sum(int(p["mod3_odd_viols"]) for p in all_profs)
    _, foil2_sep = foil2_continuation_separation((6, 8))

    last_3p1 = rows_3p1[-1]
    last_l2b = dict(last_3p1["l2b_row"])

    def _sys_row(item: Tuple[str, Dict[str, object]]) -> Tuple[str, Dict[str, object]]:
        label, prof = item
        l2b = dict(prof["l2b_row"])
        last_h = dict(prof["last_row"])
        return label, {
            "exp_mod3": int(prof["expected_mod3_odd"]),
            "l2b_surv": int(l2b["n_surv"]),
            "seed_chi2_df": float(l2b["seed_chi2_df"]),
            "seed_max_p_chi2": float(l2b["seed_max_p_chi2"]),
            "seed_max_p": int(l2b["seed_max_p"]),
            "seed_mv_ratio": float(l2b["seed_mv_ratio_ambient"]),
            "seed_gal_ratio": float(l2b["seed_gal_ratio_ambient"]),
            "end_chi2_df": float(l2b["end_chi2_df"]),
            "occ_3": int(l2b["occ_3"]),
            "occ_9": int(l2b["occ_9"]),
            "occ_27": int(l2b["occ_27"]),
            "l8b_surv": int(last_h["n_surv"]),
        }

    sieve_closes = (
        float(last_l2b["seed_mv_ratio_ambient"]) < 0.01
        and float(last_l2b["seed_gal_ratio_ambient"]) < 0.5
        and int(last_l2b["n_surv"]) == 0
    )

    return {
        "census_b_max": int(last_3p1["b_len"]),
        "cmp_b": cmp_b,
        "max_prime": max_prime,
        "alg_viols": alg_viols,
        "ls_viols": ls_viols,
        "mod3_odd_viols": mod3_odd_viols,
        "foil2_separated": foil2_sep,
        "sieve_closes": sieve_closes,
        "last_l2b_surv": int(last_l2b["n_surv"]),
        "last_seed_chi2_df": float(last_l2b["seed_chi2_df"]),
        "last_seed_max_p_chi2": float(last_l2b["seed_max_p_chi2"]),
        "last_seed_mv_ratio": float(last_l2b["seed_mv_ratio_ambient"]),
        "last_seed_gal_ratio": float(last_l2b["seed_gal_ratio_ambient"]),
        "last_end_chi2_df": float(last_l2b["end_chi2_df"]),
        "b_curve_3p1": [
            {
                "b": int(p["b_len"]),
                "l2b_surv": int(p["l2b_row"]["n_surv"]),
                "seed_chi2_df": float(p["l2b_row"]["seed_chi2_df"]),
                "seed_mv_ratio": float(p["l2b_row"]["seed_mv_ratio_ambient"]),
                "end_chi2_df": float(p["l2b_row"]["end_chi2_df"]),
            }
            for p in rows_3p1
        ],
        "system_rows": dict(map(_sys_row, sys_profs.items())),
    }


def two_horizon_vslice_bilinear_audit(max_vslice_k: int = 12) -> Dict[str, object]:
    """Audit 3: Two-horizon `v`-slice affine law, reflection, & bilinear FFT factorisation."""
    k_cap = max(4, min(max_vslice_k, 12))
    raw_pairs = (
        (2, min(12, k_cap)),
        (3, min(12, k_cap)),
        (4, min(10, k_cap)),
        (4, min(12, k_cap)),
        (6, min(8, k_cap)),
    )
    pairs = tuple(dict.fromkeys(raw_pairs))

    rows_3p1 = tuple(
        two_horizon_vslice_bilinear_profile(b_len=b, k_len=k, a_val=3, c_val=1, check_reflection=True)
        for b, k in pairs
    )
    f5_k = min(10, k_cap)
    f5_row = two_horizon_vslice_bilinear_profile(
        b_len=4, k_len=f5_k, a_val=5, c_val=1, check_reflection=True
    )
    all_rows = rows_3p1 + (f5_row,)

    prefix_div_viols = sum(int(r["prefix_div_viols"]) for r in all_rows)
    u_even_viols = sum(int(r["u_even_viols"]) for r in all_rows)
    affine_viols = sum(int(r["affine_viols"]) for r in all_rows)
    cons_viols = sum(int(r["cons_viols"]) for r in all_rows)
    refl_viols = sum(int(r["refl_viols"]) for r in all_rows)
    bilin_fft_viols = sum(1 for r in all_rows if float(r["bilin_fft_err"]) > 1e-8)
    parseval_viols = sum(1 for r in all_rows if float(r["parseval_err"]) > 1e-8)

    # Check whether sub-unit mean forces n_v1 == 0 and max_n <= 1 at B >= 3.
    bge3_sub = tuple(r for r in rows_3p1 if int(r["b_len"]) >= 3 and bool(r["sub_unit_mean"]))
    vslice_closes = bool(bge3_sub) and all(int(r["n_v1"]) == 0 and int(r["max_n"]) <= 1 for r in bge3_sub)
    _, foil2_sep = foil2_continuation_separation((6, 8))

    last_sub = bge3_sub[-1] if bge3_sub else rows_3p1[-1]

    def _compact(r: Dict[str, object]) -> Dict[str, object]:
        return {
            "b": int(r["b_len"]),
            "k": int(r["k_len"]),
            "total_surv": int(r["total_surv"]),
            "mean_s": float(r["mean_s"]),
            "empty_frac": float(r["empty_frac"]),
            "max_n": int(r["max_n"]),
            "argmax_v": int(r["argmax_v"]),
            "n_v0": int(r["n_v0"]),
            "n_v1": int(r["n_v1"]),
            "n_v_neg1": int(r["n_v_neg1_mirror"]),
            "fano": float(r["fano_var_over_mean"]),
            "y0_coll": int(r["y0_collisions"]),
            "l1_over_mean": float(r["l1_over_mean"]),
            "cross_m": float(r["cross_m_cancel_ratio"]),
            "v2_0_share": float(r["top_v2_0_energy_share"]),
        }

    return {
        "prefix_div_viols": prefix_div_viols,
        "u_even_viols": u_even_viols,
        "affine_viols": affine_viols,
        "cons_viols": cons_viols,
        "refl_viols": refl_viols,
        "bilin_fft_viols": bilin_fft_viols,
        "parseval_viols": parseval_viols,
        "foil2_separated": foil2_sep,
        "vslice_closes": vslice_closes,
        "last_b": int(last_sub["b_len"]),
        "last_k": int(last_sub["k_len"]),
        "last_mean_s": float(last_sub["mean_s"]),
        "last_empty_frac": float(last_sub["empty_frac"]),
        "last_max_n": int(last_sub["max_n"]),
        "last_n_v1": int(last_sub["n_v1"]),
        "last_fano": float(last_sub["fano_var_over_mean"]),
        "last_y0_coll": int(last_sub["y0_collisions"]),
        "last_l1_over_mean": float(last_sub["l1_over_mean"]),
        "last_cross_m": float(last_sub["cross_m_cancel_ratio"]),
        "last_v2_0_share": float(last_sub["top_v2_0_energy_share"]),
        "f5_mean_s": float(f5_row["mean_s"]),
        "f5_fano": float(f5_row["fano_var_over_mean"]),
        "f5_max_n": int(f5_row["max_n"]),
        "rows": list(map(_compact, rows_3p1)),
    }


def _nonperiodic_slice_anchor_scan(b_len: int) -> Tuple[Dict[str, object], ...]:
    """Scan `[2^B, 2^{B+1})` across `L = 2B..8B` for `TwoHorizonSliceAndModulusAnchorHypothesis`."""
    lo_seed = (1 << b_len) + 1
    hi_seed = 1 << (b_len + 1)
    horizons = (2 * b_len, 4 * b_len, 6 * b_len, 8 * b_len)
    systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 5, "3x+5"), (3, 13, "3x+13"), (5, 1, "5x+1"))
    h_bare = TwoHorizonSliceAndModulusAnchorHypothesis(require_unit_c=False)
    h_unit = TwoHorizonSliceAndModulusAnchorHypothesis(require_unit_c=True)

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


def two_horizon_slice_anchor_foil26_audit(max_foil_bits: int = 12) -> Dict[str, object]:
    """Audit 4: `26`-case `FoilGate` screening & `Pattern #13`/`#14` non-periodic honesty audit."""
    gate = build_mod3_augmented_26_foil_gate()
    h_bare = TwoHorizonSliceAndModulusAnchorHypothesis(require_unit_c=False)
    h_unit = TwoHorizonSliceAndModulusAnchorHypothesis(require_unit_c=True)
    rep_bare = gate.screen(h_bare)
    rep_unit = gate.screen(h_unit)

    def _foil_div(fc: FoilCase) -> int:
        orb = fc.build_orbit()
        eff_b = fc.shell_B if fc.shell_B is not None else max(1, fc.horizon // 21)
        div_v, _m3, _rh, _xb, _mb, _ml = _orbit_slice_stats(orb, eff_b)
        return 1 if div_v != 0 else 0

    foil_div_viols = sum(map(_foil_div, gate.cases))

    scan_b = max(6, min(12, max_foil_bits))
    np_rows = _nonperiodic_slice_anchor_scan(scan_b)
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
class ToeplitzSieveSliceConfig:
    """Configuration for Selberg-Lambda^2 Toeplitz, Large Sieve, & Two-Horizon v-Slice Sprint."""

    max_bits: int = 14
    max_toeplitz_bits: int = 10
    max_ballot_bits: int = 12
    max_census_bits: int = 14
    max_prime: int = 53
    max_vslice_k: int = 12
    max_foil_bits: int = 12
    seed: int = 20261219


class ToeplitzSieveSliceProbe(BarrierSprintProbe):
    """Run all 4 Selberg-Lambda^2 Toeplitz, Large Sieve, & Two-Horizon v-Slice audits."""

    name = "ToeplitzSieveSliceProbe"

    def run(self, config: Optional[ToeplitzSieveSliceConfig] = None) -> ProbeResult:
        cfg = config or ToeplitzSieveSliceConfig()
        a1 = selberg_toeplitz_and_fejerq_audit(
            max_bits=cfg.max_bits,
            max_toeplitz_bits=cfg.max_toeplitz_bits,
            max_ballot_bits=cfg.max_ballot_bits,
        )
        a2 = large_sieve_prime_survivor_audit(
            max_census_bits=cfg.max_census_bits,
            max_prime=cfg.max_prime,
        )
        a3 = two_horizon_vslice_bilinear_audit(max_vslice_k=cfg.max_vslice_k)
        a4 = two_horizon_slice_anchor_foil26_audit(max_foil_bits=cfg.max_foil_bits)

        exact_viols = (
            int(a1["maj_viols"])
            + int(a1["spec_id_viols"])
            + int(a1["toep_maj_viols"])
            + int(a1["toep_solve_viols"])
            + int(a1["toep_expect_viols"])
            + int(a1["toep_phi0_viols"])
            + int(a1["toep_refl_viols"])
            + int(a1["bal_viols"])
            + int(a1["f5_viols"])
            + int(a2["alg_viols"])
            + int(a2["ls_viols"])
            + int(a2["mod3_odd_viols"])
            + int(a3["prefix_div_viols"])
            + int(a3["u_even_viols"])
            + int(a3["affine_viols"])
            + int(a3["cons_viols"])
            + int(a3["refl_viols"])
            + int(a3["bilin_fft_viols"])
            + int(a3["parseval_viols"])
            + int(a4["foil_div_viols"])
        )
        foil2_sep = (
            bool(a2["foil2_separated"])
            and bool(a3["foil2_separated"])
            and bool(a4["foil2_separated"])
        )
        closes_front_i = bool(a1["majorant_closes"]) or bool(a2["sieve_closes"]) or bool(a3["vslice_closes"])
        closes_front_ii = (
            (int(a4["bare_killed_count"]) == 0 and (not bool(a4["bare_per_only"])))
            or (int(a4["unit_killed_count"]) == 0 and (not bool(a4["unit_per_only"])))
        )

        if exact_viols == 0 and foil2_sep and (closes_front_i or closes_front_ii):
            verdict = Verdict.PASSED
            evidence_mode = "toeplitz_sieve_or_vslice_anchor_cleared_wall1_gate"
        else:
            verdict = Verdict.KILLED
            evidence_mode = "de0237_toeplitz_vaaler_large_sieve_and_vslice_barrier"

        metrics: Dict[str, object] = {
            "exact_viols": exact_viols,
            "foil2_separated": foil2_sep,
            "a1_maj_viols": a1["maj_viols"],
            "a1_toep_maj_viols": a1["toep_maj_viols"],
            "a1_toep_refl_viols": a1["toep_refl_viols"],
            "a1_last_b": a1["last_b"],
            "a1_last_top_cs": a1["last_top_cs"],
            "a1_last_v_odd_l1": a1["last_v_odd_l1"],
            "a1_last_v_signed_worst": a1["last_v_signed_worst"],
            "a1_last_f_odd_l1": a1["last_f_odd_l1"],
            "a1_last_toep_odd": a1["last_toep_odd"],
            "a2_alg_viols": a2["alg_viols"],
            "a2_ls_viols": a2["ls_viols"],
            "a2_mod3_odd_viols": a2["mod3_odd_viols"],
            "a2_last_seed_chi2_df": a2["last_seed_chi2_df"],
            "a2_last_end_chi2_df": a2["last_end_chi2_df"],
            "a2_last_seed_mv_ratio": a2["last_seed_mv_ratio"],
            "a3_affine_viols": a3["affine_viols"],
            "a3_cons_viols": a3["cons_viols"],
            "a3_refl_viols": a3["refl_viols"],
            "a3_bilin_fft_viols": a3["bilin_fft_viols"],
            "a3_last_mean_s": a3["last_mean_s"],
            "a3_last_fano": a3["last_fano"],
            "a3_last_max_n": a3["last_max_n"],
            "a3_last_n_v1": a3["last_n_v1"],
            "a4_foil_div_viols": a4["foil_div_viols"],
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
                        "id": "DE-0237",
                        "probe": self.name,
                        "mode": evidence_mode,
                        "exact_viols": exact_viols,
                        "a1_v_odd_l1": a1["last_v_odd_l1"],
                        "a1_f_odd_l1": a1["last_f_odd_l1"],
                        "a1_toep_odd": a1["last_toep_odd"],
                        "a2_seed_chi2_df": a2["last_seed_chi2_df"],
                        "a3_last_fano": a3["last_fano"],
                        "a4_bare_verdict": a4["bare_verdict"],
                        "a4_unit_verdict": a4["unit_verdict"],
                    },
                )
                if verdict == Verdict.KILLED
                else ()
            ),
        )


__all__ = [
    "ToeplitzSieveSliceConfig",
    "ToeplitzSieveSliceProbe",
    "TwoHorizonSliceAndModulusAnchorHypothesis",
    "large_sieve_prime_survivor_audit",
    "selberg_toeplitz_and_fejerq_audit",
    "two_horizon_slice_anchor_foil26_audit",
    "two_horizon_vslice_bilinear_audit",
]

# APAF Bioinformatics | toeplitz_sieve_slice_sprint.py | Approved | 2026-12-19
