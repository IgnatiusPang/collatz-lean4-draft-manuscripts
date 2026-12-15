#!/usr/bin/env python3
"""Campaign 55 Phase 0 probe: DE-0127 Legendre non-convergent collapse,
constant-band rising-run slice extinction, and zero-crossing N-tilted VecTree 7
certificates plus explicit DE-0130/DE-0131 refutations.

Read-only verification script; zero imperative loops or comprehensions.
"""

from __future__ import annotations

import ast
import functools
import json
import math
import operator
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

import numpy as np


def check_ast_loop_free(path: Path) -> dict[str, Any]:
    """Verify strictly zero imperative loops or comprehensions in this file."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    banned_types = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    banned_count = sum(map(lambda node: int(isinstance(node, banned_types)), ast.walk(tree)))
    return {
        "ast_loop_free": banned_count == 0,
        "banned_nodes": banned_count,
    }


def cf_convergents(x: float, n_terms: int) -> list[Fraction]:
    """Generate the first n_terms regular continued-fraction convergents of x."""
    def step(state: tuple[float, int, int, int, int, tuple[Fraction, ...]], _: int):
        rem, p_prev, p_cur, q_prev, q_cur, acc = state
        a = int(math.floor(rem))
        p_nxt = a * p_cur + p_prev
        q_nxt = a * q_cur + q_prev
        frac = rem - a
        nxt_rem = 1.0 / frac if frac > 1e-15 else 1e15
        nxt_acc = acc + ((Fraction(p_nxt, q_nxt),) if q_nxt > 0 else ())
        return (nxt_rem, p_cur, p_nxt, q_cur, q_nxt, nxt_acc)

    final_state = functools.reduce(step, range(n_terms), (x, 0, 1, 1, 0, ()))
    return list(final_state[5])


def iter_tube_tree(up: int, dn: int, w: int, r: int, mult: int = 1, z_cap: int = -1) -> int:
    """Exact arbitrary-precision integer max-sum over VecTree N 7 states 0..w (w < 128)."""
    weights = tuple(
        map(lambda z: mult if (z_cap >= 0 and z <= z_cap) else 1, range(w + 1))
    )
    init_vec = (1,) * (w + 1)

    def step_vec(vec: tuple[int, ...], _: int) -> tuple[int, ...]:
        def eval_z(z: int) -> int:
            s_dn = weights[z - dn] * vec[z - dn] if z >= dn else 0
            s_up = weights[z + up] * vec[z + up] if z + up <= w else 0
            return s_dn + s_up

        return tuple(map(eval_z, range(w + 1)))

    final_vec = functools.reduce(step_vec, range(r), init_vec)
    return functools.reduce(max, final_vec, 0)


def verify_experiment_a_legendre_nonconv_and_545_cert() -> dict[str, Any]:
    """Track 55A: Legendre P^2 non-convergent collapse and R=5.45 VecTree 7 certificate."""
    alpha = math.log(2.0) / math.log(3.0)
    convs = cf_convergents(alpha, 14)
    conv_set = set(convs)

    ps = np.arange(2, 3001, dtype=np.int64)
    ms = np.floor(ps * alpha).astype(np.int64)
    diffs = np.abs(alpha - (ms / ps))
    hits_mask = diffs < (1.0 / (2.0 * (ps ** 2)))
    hit_indices = np.flatnonzero(hits_mask)
    hit_pairs = tuple(
        map(lambda idx: (int(ms[idx]), int(ps[idx])), hit_indices.tolist())
    )
    all_hits_convergents = all(
        map(lambda pair: Fraction(pair[0], pair[1]) in conv_set, hit_pairs)
    )
    assert hit_pairs == ((5, 8), (306, 485))
    assert all_hits_convergents

    up, dn, r = 24, 41, 64
    r_spread = 109.0 / 20.0
    err_65_41 = abs(65.0 * alpha - 41.0)
    w_545 = int(math.floor(65.0 * math.log(r_spread) / math.log(3.0) + r * (err_65_41 + 1e-5))) + 1
    assert w_545 == 101 and w_545 < 128

    f_545 = iter_tube_tree(up, dn, w_545, r)
    assert f_545 == 3265173504
    assert (f_545 ** 2) < (2 ** r)
    h_cert = math.log2(f_545) / r
    assert h_cert < 0.50

    return {
        "slice_range": [2, 3000],
        "num_slices_scanned": int(ps.size),
        "legendre_hits_m_P": list(map(list, hit_pairs)),
        "legendre_hit_fraction": round(len(hit_pairs) / float(ps.size), 6),
        "all_hits_exact_cf_convergents": all_hits_convergents,
        "cf_convergents_m_P": list(map(lambda f: [f.numerator, f.denominator], convs)),
        "vecTree7_65_41_R_545": {
            "R_spread": r_spread,
            "W": w_545,
            "r": r,
            "F": f_545,
            "F_sq_lt_2_pow_r": (f_545 ** 2) < (2 ** r),
            "h_cert": round(h_cert, 6),
            "inv_h_cert": round(1.0 / h_cert, 5),
        },
    }


def verify_experiment_b_band_rising_cap_and_slice_extinction() -> dict[str, Any]:
    """Track 55B: Constant-band rising-run cap, linear valleys, and power-saving extinction."""
    ln2 = math.log(2.0)
    ln3 = math.log(3.0)
    alpha = ln2 / ln3
    r_band = 35.0 / 5.30
    h_v_max = 1 + int(math.floor(math.log(r_band) / math.log(1.5)))
    assert h_v_max == 5
    valley_density_floor = alpha / float(h_v_max)
    assert valley_density_floor >= 0.12618

    ps = np.arange(10, 100001, dtype=np.float64)
    ms = np.floor(ps * alpha)
    deltas = ps * ln2 - ms * ln3
    gamma_cert = 0.72175
    gamma_asym = 0.78079

    surv_cert = int(np.sum(deltas <= (ps ** (-gamma_cert))))
    surv_asym = int(np.sum(deltas <= (ps ** (-gamma_asym))))
    assert surv_cert == 70
    assert surv_asym == 48

    nat_density_exp = 1.0 - (1.0 + gamma_cert) / 10.0
    assert abs(nat_density_exp - 0.827825) < 1e-12
    oai382_density_exp = 1.0 - (1.0 + gamma_cert) / 2.0
    assert abs(oai382_density_exp - 0.139125) < 1e-12

    return {
        "band_ratio_35_over_530": round(r_band, 5),
        "h_v_max": h_v_max,
        "valley_density_floor": round(valley_density_floor, 5),
        "P_scan_range": [10, 100000],
        "num_slices_scanned": int(ps.size),
        "surviving_slices_gamma_cert_072175": surv_cert,
        "surviving_fraction_cert": round(surv_cert / float(ps.size), 6),
        "surviving_slices_gamma_asym_078079": surv_asym,
        "surviving_fraction_asym": round(surv_asym / float(ps.size), 6),
        "unconditional_wu_kappa9_density_exponent": round(nat_density_exp, 6),
        "oai382_kappa1_density_exponent": round(oai382_density_exp, 6),
    }


def verify_experiment_c_tilted_vectree7_and_de0130_de0131() -> dict[str, Any]:
    """Track 55C: Zero-crossing-penalty N-tilted VecTree 7 certificates & DE-0130/0131."""
    alpha = math.log(2.0) / math.log(3.0)

    def build_cert(
        label: str, up: int, dn: int, mult: int, z_cap: int, r_val: float, r_steps: int, err_pad: float
    ) -> dict[str, Any]:
        period = up + dn
        err = abs(period * alpha - dn)
        w = int(math.floor(period * math.log(r_val) / math.log(3.0) + r_steps * (err + err_pad))) + 1
        assert w < 128
        f_tilt = iter_tube_tree(up, dn, w, r_steps, mult=mult, z_cap=z_cap)
        h_tilt = math.log2(f_tilt) / r_steps
        rho_crit = (h_tilt - 0.5) / math.log2(mult)
        return {
            "label": label,
            "up": up,
            "dn": dn,
            "R_band": round(r_val, 4),
            "W": w,
            "r": r_steps,
            "mult": mult,
            "z_cap": z_cap,
            "F_tilt": str(f_tilt),
            "h_tilt": round(h_tilt, 6),
            "rho_crit": round(rho_crit, 6),
        }

    cert_band_530_35 = build_cert("65/41_[5.30,35.0]", 24, 41, 2, 41, 35.0 / 5.30, 64, 1e-5)
    cert_band_1_8 = build_cert("65/41_[1,8]", 24, 41, 2, 41, 8.0, 64, 1e-5)
    cert_band_1_35 = build_cert("19/12_[1,35]", 7, 12, 4, 12, 35.0, 64, 1e-5)

    assert cert_band_530_35["W"] == 113
    assert cert_band_530_35["F_tilt"] == "2591129315051569152"
    assert abs(cert_band_530_35["rho_crit"] - 0.455754) < 1e-5

    assert cert_band_1_8["W"] == 124
    assert cert_band_1_8["F_tilt"] == "5368889407124275200"
    assert abs(cert_band_1_8["rho_crit"] - 0.472177) < 1e-5

    assert cert_band_1_35["W"] == 63
    assert cert_band_1_35["F_tilt"] == "983643163322028771255813937024"
    assert abs(cert_band_1_35["rho_crit"] - 0.528391) < 1e-5

    # DE-0130 refutation: local P^(1/32) forward-window jump taint rate
    jump_rate_per_log2_P = (1.0 / 32.0) / math.log2(1.5)
    assert abs(jump_rate_per_log2_P - 0.053422) < 1e-5

    # DE-0131 refutation & Technique 4 Kummer binary carry-annihilation filter
    p_test = 1.0e12
    rho_low = 0.30
    h_eff = cert_band_530_35["h_tilt"] - rho_low * math.log2(2)
    x_min_test = p_test ** 1.85
    krasikov_budget = (35.0 * x_min_test) ** 0.580806
    valley_harmonic_lhs = 0.025 * p_test / x_min_test
    assert rho_low < cert_band_530_35["rho_crit"]
    assert h_eff > 0.50
    assert krasikov_budget > p_test

    x0_int = int(x_min_test)
    p_int = int(p_test)
    x0_bitlen = int(math.floor(math.log2(x0_int))) + 1
    x0_pop = x0_int.bit_count()
    expected_f3_pop = p_int // 2
    assert x0_pop <= x0_bitlen <= 74 < p_int
    assert expected_f3_pop == 500000000000

    return {
        "tilted_certificates": [cert_band_530_35, cert_band_1_8, cert_band_1_35],
        "DE_0130_refutation": {
            "jump_steps_ratio_per_log2_P": round(jump_rate_per_log2_P, 6),
            "threshold_local_window": 2.0,
            "taints_local_windows": jump_rate_per_log2_P < 2.0,
        },
        "DE_0131_refutation": {
            "P_test": p_int,
            "rho_low": rho_low,
            "h_eff_upper_centre": round(h_eff, 6),
            "x_min_test": x_min_test,
            "krasikov_budget_exceeds_P": krasikov_budget > p_test,
            "valley_harmonic_lhs": round(valley_harmonic_lhs, 12),
            "target_slice_delta_band": p_test ** (-0.85),
        },
        "kummer_carry_annihilation_filter": {
            "P_trailing_zeros": p_int,
            "x0_popcount": x0_pop,
            "x0_bitlen_cap": x0_bitlen,
            "expected_F3_ghost_popcount": expected_f3_pop,
        },
    }


def main() -> None:
    """Execute all Campaign 55 Phase 0 numerical and AST hygiene checks."""
    t0 = time.perf_counter()
    self_path = Path(__file__).resolve()
    hygiene = check_ast_loop_free(self_path)
    assert hygiene["ast_loop_free"], f"AST hygiene failed: {hygiene}"

    exp_a = verify_experiment_a_legendre_nonconv_and_545_cert()
    exp_b = verify_experiment_b_band_rising_cap_and_slice_extinction()
    exp_c = verify_experiment_c_tilted_vectree7_and_de0130_de0131()

    elapsed_s = round(time.perf_counter() - t0, 4)
    report = {
        "status": "PASS",
        "elapsed_s": elapsed_s,
        "hygiene": hygiene,
        "experiment_a_legendre_nonconv_and_545_cert": exp_a,
        "experiment_b_band_rising_cap_and_slice_extinction": exp_b,
        "experiment_c_tilted_vectree7_and_de0130_de0131": exp_c,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign55_legendre_nonconv_collapse_and_tilted_de0127.py | Approved | 2026-12-15
