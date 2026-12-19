r"""Phase 2A Probe: Fast Multiplicative-Group FFT Tower on (Z/3^{m+1}Z)^x up to m = 13..14.

Uses the primitive-root isomorphism (Z/3^{m+1}Z)^x ~= Z/P_{m+1}Z (P_{m+1} = 2 * 3^m)
via exact circular convolution:
  f_{m+1} = ifft(g_hat_{m+1} * fft(w_{m+1} * Lift_3(f_m)))
where g_hat_{m+1}(j) = 1 / (2 * exp(2*pi*i * j / P_{m+1}) - 1) is the exact closed-form
DFT of the period-folded geometric kernel g(k) = 2^{P - k} / (2^P - 1).

Cross-checks m = 0..8 against probe_3adic_lowfreq_fourier_nonconcentration_summary.json to < 1e-7
before measuring Delta_m, mu_Phi, low-frequency band mass rho_m, Lambda_inf(m), L4/L2 ratio,
and exact maximising exponent s_max up to Q = 3^{14} (4.78M) / 3^{15} (14.35M).

Strictly loop-free AST (zero for, while, or comprehensions).
"""
from __future__ import annotations

import ast
import json
import math
import pathlib
import time
from functools import reduce
from typing import Any

import numpy as np


def pow2_table_mod_q(m_exp: int, q_mod: int) -> np.ndarray:
    """Computes [2^0 % q, ..., 2^{P-1} % q] for P = 2 * 3^m_exp via vectorised tripling."""
    init = np.array([1 % q_mod, 2 % q_mod], dtype=np.int64)

    def triple(arr: np.ndarray, _: int) -> np.ndarray:
        step_len = int(arr.shape[0])
        a1 = pow(2, step_len, q_mod)
        a2 = (a1 * a1) % q_mod
        return np.concatenate([arr, (arr * a1) % q_mod, (arr * a2) % q_mod])

    return reduce(triple, range(m_exp), init)


def assert_loop_free(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(), filename=str(path))
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.DictComp,
        ast.SetComp,
        ast.GeneratorExp,
    )
    bad = tuple(filter(lambda node: isinstance(node, forbidden), ast.walk(tree)))
    assert not bad, f"Loop-free AST violation in {path}: {bad}"


_pow2_table_mod_q = pow2_table_mod_q
_assert_loop_free = assert_loop_free


def _analyse_level(
    m: int,
    q_mod: int,
    period: int,
    f_curr: np.ndarray,
    prod_hat_abs2: np.ndarray | None,
    prev_delta: float | None,
    prev_lambda: float | None,
    cum_l2_prev: float,
    elapsed_ms: float,
) -> tuple[dict[str, Any], float, float]:
    abs_f = np.abs(f_curr)
    abs2_f = abs_f * abs_f
    delta_m = float(np.sum(abs2_f))
    scaled_l2_total = cum_l2_prev + delta_m

    max_pos = int(np.argmax(abs_f))
    lambda_inf = float(abs_f[max_pos])
    l2_norm = math.sqrt(delta_m / float(period))
    l4_norm = float(np.mean(abs2_f * abs2_f)) ** 0.25
    l4_over_l2 = (l4_norm / l2_norm) if l2_norm > 0.0 else 0.0

    # Symmetry pair exponent P - s_max and exact unit frequency xi_max = 2^{s_max} mod Q
    s_alt = (period - max_pos) % period
    xi_max = pow(2, max_pos, q_mod)
    signed_dist = min(xi_max, q_mod - xi_max)
    theta_xi = 2.0 * math.pi * (xi_max if xi_max <= q_mod // 2 else xi_max - q_mod) / float(q_mod)

    band_stats: dict[str, float] | None = None
    mu_phi: float | None = None
    if prod_hat_abs2 is not None and prev_delta is not None:
        tot_rho = float(np.sum(prod_hat_abs2))
        rho = prod_hat_abs2 / tot_rho
        mu_phi = delta_m / prev_delta

        js = np.arange(period, dtype=np.int64)
        d0 = np.minimum(js, period - js)
        # |theta_j| < pi/3 <=> d0 < P/6; bands pi/12 <=> P/24, pi/6 <=> P/12, pi/3 <=> P/6
        m_pi12 = float(np.sum(rho[d0 < (period // 24)]))
        m_pi6 = float(np.sum(rho[(d0 >= (period // 24)) & (d0 < (period // 12))]))
        m_pi3 = float(np.sum(rho[(d0 >= (period // 12)) & (d0 < (period // 6))]))
        m_low_total = float(np.sum(rho[d0 < (period // 6)]))
        m_high = float(np.sum(rho[d0 >= (period // 6)]))
        band_stats = {
            "rho_0_to_pi_over_12": round(m_pi12, 8),
            "rho_pi12_to_pi6": round(m_pi6, 8),
            "rho_pi6_to_pi3": round(m_pi3, 8),
            "rho_low_lt_pi3": round(m_low_total, 8),
            "rho_high_ge_pi3": round(m_high, 8),
        }

    rec = {
        "m": m,
        "Q": q_mod,
        "P": period,
        "Delta_m": round(delta_m, 8),
        "mu_Phi": round(mu_phi, 8) if mu_phi is not None else None,
        "scaled_l2_total": round(scaled_l2_total, 8),
        "Lambda_inf": round(lambda_inf, 8),
        "per_step_ratio": round(lambda_inf / prev_lambda, 6) if prev_lambda is not None else None,
        "log3_decay_exp": round(-math.log(max(1e-18, lambda_inf), 3) / float(m + 1), 6),
        "s_max": max_pos,
        "s_max_compl": s_alt,
        "s_max_mod_prev_P": (max_pos % (period // 3)) if m >= 1 else max_pos,
        "xi_max": int(xi_max),
        "signed_dist_to_zero": int(signed_dist),
        "theta_xi_rad": round(theta_xi, 6),
        "L4_over_L2": round(l4_over_l2, 6),
        "bands_rho": band_stats,
        "step_ms": round(elapsed_ms, 2),
    }
    return rec, delta_m, scaled_l2_total


def main() -> None:
    t_global = time.time()
    this_file = pathlib.Path(__file__).resolve()
    _assert_loop_free(this_file)

    # Base m = 0 (Q = 3, P = 2): pi_1 = (0, 1/3, 2/3)
    t_b0 = time.time()
    f_0_val = (1.0 / 3.0) * np.exp(2.0j * np.pi / 3.0) + (2.0 / 3.0) * np.exp(4.0j * np.pi / 3.0)
    f_prev = np.array([f_0_val, np.conj(f_0_val)], dtype=np.complex128)
    rec0, delta0, l2_0 = _analyse_level(
        0, 3, 2, f_prev, None, None, None, 1.0, (time.time() - t_b0) * 1000.0
    )

    def run_level(
        state: tuple[np.ndarray, float, float, float, list[dict[str, Any]]],
        m: int,
    ) -> tuple[np.ndarray, float, float, float, list[dict[str, Any]]]:
        f_prev_st, prev_delta, prev_lam, cum_l2, recs = state
        # Re-plan guard: skip m = 14 only if elapsed > 12s
        if m == 14 and (time.time() - t_global) > 12.0:
            return state
        t_step = time.time()
        q_curr = 3 ** (m + 1)
        period = 2 * (3 ** m)

        pow2_arr = _pow2_table_mod_q(m, q_curr)
        # Free pow2_arr immediately after computing w_curr to minimise RAM at m=13/14
        angles = (2.0 * np.pi / float(q_curr)) * pow2_arr
        del pow2_arr
        w_curr = np.exp(1.0j * angles)
        del angles

        lifted = np.tile(f_prev_st, 3)
        h_vec = w_curr * lifted
        del w_curr, lifted

        prod_hat = np.fft.fft(h_vec)
        del h_vec
        prod_hat_abs2 = np.real(prod_hat) ** 2 + np.imag(prod_hat) ** 2

        js = np.arange(period, dtype=np.float64)
        z_inv = np.exp(2.0j * np.pi * js / float(period))
        del js
        g_hat = 1.0 / (2.0 * z_inv - 1.0)
        del z_inv

        f_curr = np.fft.ifft(g_hat * prod_hat)
        del g_hat, prod_hat

        rec, delta_now, l2_now = _analyse_level(
            m,
            q_curr,
            period,
            f_curr,
            prod_hat_abs2,
            prev_delta,
            prev_lam,
            cum_l2,
            (time.time() - t_step) * 1000.0,
        )
        del prod_hat_abs2
        return (f_curr, delta_now, rec["Lambda_inf"], l2_now, recs + [rec])

    _, _, _, _, all_recs = reduce(
        run_level,
        range(1, 15),
        (f_prev, delta0, rec0["Lambda_inf"], l2_0, [rec0]),
    )

    # Mandatory cross-check against m = 0..8 baseline summary
    baseline_path = this_file.parent / "probe_3adic_lowfreq_fourier_nonconcentration_summary.json"
    baseline = json.loads(baseline_path.read_text())["module_1b_stationary_renewal_3adic_m0_to_8"]
    max_lambda_diff = max(
        map(
            lambda pair: abs(pair[0]["Lambda_inf"] - pair[1]["max_abs_unit_freq"]),
            zip(all_recs[:9], baseline),
        )
    )
    max_l2_diff = max(
        map(
            lambda pair: abs(pair[0]["scaled_l2_total"] - pair[1]["scaled_l2_energy"]),
            zip(all_recs[:9], baseline),
        )
    )
    assert max_lambda_diff < 1e-7, f"Cross-check Lambda_inf diff too large: {max_lambda_diff}"
    assert max_l2_diff < 1e-6, f"Cross-check scaled_l2 diff too large: {max_l2_diff}"

    total_sec = round(time.time() - t_global, 3)
    summary = {
        "probe": "Phase 2A: Multiplicative-Group FFT Tower up to m = 13..14",
        "elapsed_sec": total_sec,
        "max_m_completed": all_recs[-1]["m"],
        "cross_check_max_lambda_diff_m0_to_8": max_lambda_diff,
        "cross_check_max_l2_diff_m0_to_8": max_l2_diff,
        "levels": all_recs,
    }
    out_path = this_file.parent / "probe_3adic_fft_tower_m14_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Wrote {out_path} in {total_sec}s")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
