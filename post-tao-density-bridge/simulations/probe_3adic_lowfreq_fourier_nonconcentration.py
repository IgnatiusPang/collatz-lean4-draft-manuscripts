r"""Phase 1 Probe: 3-Adic Low-Frequency (|theta| < pi/3) Fourier Non-Concentration.

Empirically tests both the single-wave/single-shift flat-interval trap and the exact
multi-step Collatz / Syracuse characteristic function modulo 3^{m+1} without touching Lean 4:
  - Module 1A: Single phase wave w_m(x) = e(2^x / 3^{m+1}) and single binomial shift 2^{A_m}
    counterexample verification (3-cubic Ramanujan annihilation, low-band SVD norm -> 1,
    and resonant xi_* = 2^{-x_0} mod 3^{m+1} -> 1).
  - Module 1B: Exact multi-step Tao Syracuse renewal characteristic function \widehat{\pi}_{m+1}(\xi)
    for m = 0..8 (Q = 3..19,683), extracting \Lambda_\pi(m) = max_{3 \nmid \xi} |\widehat{\pi}_{m+1}(\xi)|,
    exact maximising frequency \xi_{\max}(m), and 3^{m+1} E_2 vs the 5/3 barrier.
  - Module 1C: Undivided forward numerator C_t mod 3^{m+1} at linear depth t = m + 1 and t = 2m
    under both i.i.d. Geom(1/2) gaps (m = 1..5) and fixed-S binomial conditioning (m = 1..4).
  - Module 1D: Foil calibration on F1 (3x - 1) and 7-adic (ord_7(2) = 3) renewal operators.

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


def _make_geom_kernel(k_max: int) -> np.ndarray:
    """Truncated normalised Geom(1/2) distribution on 1..k_max (index 0 is zero)."""
    ks = np.arange(1, k_max + 1, dtype=np.float64)
    raw = np.power(0.5, ks)
    weights = raw / np.sum(raw)
    out = np.zeros(k_max + 1, dtype=np.float64)
    out[1:] = weights
    return out


def _describe_xi(xi: int, q_mod: int) -> dict[str, Any]:
    """Identifies xi modulo q_mod = p^{m+1} relative to 0 and +-2^{-r}."""
    signed_dist = min(xi, q_mod - xi)
    shifts = tuple(range(-12, 13))

    def check_pow2(r: int) -> tuple[int, int, int]:
        val = pow(2, r, q_mod) if r >= 0 else pow(pow(2, -r, q_mod), -1, q_mod)
        d_plus = (xi - val) % q_mod
        d_neg = (xi + val) % q_mod
        if d_plus == 0:
            return (0, r, 1)
        if d_neg == 0:
            return (0, r, -1)
        best = min(d_plus, q_mod - d_plus, d_neg, q_mod - d_neg)
        return (best, r, 1 if min(d_plus, q_mod - d_plus) <= min(d_neg, q_mod - d_neg) else -1)

    best_match = min(map(check_pow2, shifts), key=lambda t: (t[0], abs(t[1])))
    return {
        "xi": int(xi),
        "signed_dist_to_zero": int(signed_dist),
        "theta_rad_approx": round(2.0 * math.pi * (xi if xi <= q_mod // 2 else xi - q_mod) / q_mod, 6),
        "closest_pm_two_pow_r": {
            "sign": best_match[2],
            "r": best_match[1],
            "mod_distance": best_match[0],
        },
    }


def _module_1a_single_wave_trap() -> list[dict[str, Any]]:
    """Verifies exact 3-cubic cancellation yet ||P_low M_{w_m} P_low|| -> 1 and E[e(xi_* 2^{A_m}/Q)] -> 1."""
    p_geom = _make_geom_kernel(24)

    def eval_m(m: int) -> dict[str, Any]:
        q_mod = 3 ** (m + 1)
        period = 2 * (3 ** m)
        xs = np.arange(period, dtype=np.int64)
        pow2_arr = np.array(tuple(map(lambda x: pow(2, int(x), q_mod), xs)), dtype=np.int64)
        w_m = np.exp(2.0j * np.pi * pow2_arr / float(q_mod))

        # 3-cubic Ramanujan annihilation sum over x, x + P/3, x + 2P/3
        third = period // 3
        cubic_sums = np.abs(w_m[:third] + w_m[third : 2 * third] + w_m[2 * third :])
        max_cubic_err = float(np.max(cubic_sums))

        w_hat = np.fft.fft(w_m) / float(period)
        bins_mult3 = np.abs(w_hat[0::3])
        max_mult3_dft = float(np.max(bins_mult3))

        # Low-frequency band |theta_k| < pi/3 <=> min(k, P - k) < P / 6
        freqs = np.arange(period, dtype=np.int64)
        dist0 = np.minimum(freqs, period - freqs)
        low_mask = dist0 < (period // 6)
        low_indices = np.nonzero(low_mask)[0]
        low_energy_frac = float(np.sum(np.abs(w_hat[low_mask]) ** 2) / np.sum(np.abs(w_hat) ** 2))

        if m <= 5:
            # Explicit matrix of P_low M_{w_m} P_low in orthonormal low-band Fourier basis
            eye_low = np.zeros((period, len(low_indices)), dtype=np.complex128)
            eye_low[low_indices, np.arange(len(low_indices))] = 1.0
            u_spatial = np.fft.ifft(eye_low, axis=0) * math.sqrt(float(period))
            v_spatial = w_m[:, None] * u_spatial
            v_freq = np.fft.fft(v_spatial, axis=0) / math.sqrt(float(period))
            op_mat = v_freq[low_indices, :]
            svals = np.linalg.svd(op_mat, compute_uv=False)
            op_norm_low = float(svals[0])
        else:
            # Power iteration for m = 6 (period = 1458) on T^* T
            rng = np.random.default_rng(42)
            v0 = np.zeros(period, dtype=np.complex128)
            v0[low_indices] = rng.normal(size=len(low_indices)) + 1.0j * rng.normal(size=len(low_indices))
            v0 = v0 / np.linalg.norm(v0)

            def pow_step(v_freq: np.ndarray, _: int) -> np.ndarray:
                x_sp = np.fft.ifft(v_freq)
                y_freq = np.fft.fft(w_m * x_sp)
                y_freq[~low_mask] = 0.0
                y_sp = np.fft.ifft(y_freq)
                z_freq = np.fft.fft(np.conj(w_m) * y_sp)
                z_freq[~low_mask] = 0.0
                nrm = np.linalg.norm(z_freq)
                return z_freq / nrm if nrm > 0.0 else z_freq

            v_fin = reduce(pow_step, range(250), v0)
            x_fin = np.fft.ifft(v_fin)
            y_fin = np.fft.fft(w_m * x_fin)
            y_fin[~low_mask] = 0.0
            op_norm_low = float(np.linalg.norm(y_fin) / np.linalg.norm(v_fin))

        # Resonant frequency xi_* = 2^{-x_0} mod 3^{m+1} on single binomial shift A_m = sum_{i=1}^m Geom(1/2)
        neg_bin = reduce(lambda acc, _: np.convolve(acc, p_geom), range(m), np.array([1.0]))
        x0 = max(0, int(math.floor(1.8 * m)))
        xi_star = pow(pow(2, x0, q_mod), -1, q_mod)
        s_grid = np.arange(len(neg_bin), dtype=np.int64)
        exp_vals = np.array(
            tuple(map(lambda s: cmath_exp_2pi_mod(xi_star * pow(2, int(s), q_mod), q_mod), s_grid)),
            dtype=np.complex128,
        )
        resonant_shift_abs = float(np.abs(np.sum(neg_bin * exp_vals)))
        assert max_cubic_err < 1e-11, f"Cubic cancellation failed at m={m}: {max_cubic_err}"
        assert max_mult3_dft < 1e-11, f"DFT k=0 mod 3 failed at m={m}: {max_mult3_dft}"

        return {
            "m": m,
            "Q": q_mod,
            "P": period,
            "low_band_dim": int(len(low_indices)),
            "max_cubic_ramanujan_err": max_cubic_err,
            "max_mult3_dft_err": max_mult3_dft,
            "w_m_low_band_energy_frac": round(low_energy_frac, 6),
            "op_norm_P_low_M_P_low": round(op_norm_low, 6),
            "single_shift_x0": x0,
            "single_shift_xi_star": int(xi_star),
            "single_shift_resonant_abs": round(resonant_shift_abs, 6),
        }

    return list(map(eval_m, range(1, 7)))


def cmath_exp_2pi_mod(num: int, mod: int) -> complex:
    r = num % mod
    ang = 2.0 * math.pi * (r / float(mod))
    return complex(math.cos(ang), math.sin(ang))


def _run_renewal_charfn_tower(
    base_p: int,
    sign_c: int,
    max_m: int,
    k_cap: int = 100,
) -> list[dict[str, Any]]:
    """Runs exact Fourier renewal recursion for X_{t+1} = 2^{-k}(p X_t + c) mod p^{m+1}."""
    pi_0 = np.array([1.0 + 0.0j], dtype=np.complex128)

    def step_m(
        state: tuple[np.ndarray, list[dict[str, Any]]],
        m: int,
    ) -> tuple[np.ndarray, list[dict[str, Any]]]:
        pi_prev, recs = state
        q_curr = base_p ** (m + 1)
        q_prev = base_p ** m
        # ord_{p^{m+1}}(2) for p=3 is 2*3^m; for p=7 is 3*7^m (bounded by k_cap = 100)
        period = (2 * (3 ** m)) if base_p == 3 else (3 * (7 ** m))
        k_max = min(period, k_cap)
        if period <= k_cap:
            ks = np.arange(1, k_max + 1, dtype=np.float64)
            # 2^{P - k} / (2^P - 1) exact without overflow using 2^{-k} / (1 - 2^{-P})
            denom = 1.0 - (0.5 ** period)
            ws = np.power(0.5, ks) / denom
        else:
            ks = np.arange(1, k_max + 1, dtype=np.float64)
            raw = np.power(0.5, ks)
            ws = raw / np.sum(raw)

        xis = np.arange(q_curr, dtype=np.int64)
        inv2_k = np.array(
            tuple(map(lambda k: pow(pow(2, int(k), q_curr), -1, q_curr), range(1, k_max + 1))),
            dtype=np.int64,
        )
        # Matrix indices shape (k_max, q_curr)
        prod = (inv2_k[:, None] * xis[None, :]) % q_curr
        phases = np.exp(2.0j * np.pi * (sign_c * prod) / float(q_curr))
        pi_curr = np.sum(ws[:, None] * phases * pi_prev[prod % q_prev], axis=0)

        assert abs(pi_curr[0] - 1.0) < 1e-10, f"DC bin drift at m={m}: {pi_curr[0]}"

        abs_vals = np.abs(pi_curr)
        unit_mask = (xis % base_p) != 0
        unit_xis = xis[unit_mask]
        unit_abs = abs_vals[unit_mask]

        top_order = np.argsort(-unit_abs)[:5]
        argmax_idx = int(unit_xis[top_order[0]])
        lambda_max = float(unit_abs[top_order[0]])
        scaled_l2 = float(np.sum(abs_vals ** 2))
        floor_val = (5.0 / 3.0) if base_p == 3 else 3.0
        assert scaled_l2 >= floor_val - 1e-10, f"Scaled L2 below floor at m={m}: {scaled_l2}"

        prev_lambda = recs[-1]["max_abs_unit_freq"] if recs else 1.0
        top5 = list(
            map(
                lambda pos: {
                    "xi": int(unit_xis[pos]),
                    "abs": round(float(unit_abs[pos]), 8),
                },
                top_order,
            )
        )
        rec = {
            "m": m,
            "Q": q_curr,
            "k_max": k_max,
            "max_abs_unit_freq": round(lambda_max, 8),
            "per_step_ratio": round(lambda_max / prev_lambda, 6) if m >= 1 else None,
            "base_p_decay_exponent": (
                round(-math.log(max(1e-18, lambda_max), base_p) / float(m + 1), 6)
            ),
            "scaled_l2_energy": round(scaled_l2, 8),
            "excess_above_floor": round(scaled_l2 - floor_val, 8),
            "argmax_info": _describe_xi(argmax_idx, q_curr),
            "top5_unit_freqs": top5,
        }
        return (pi_curr, recs + [rec])

    _, records = reduce(step_m, range(0, max_m + 1), (pi_0, []))
    return records


def _module_1c_numerator_c_t() -> list[dict[str, Any]]:
    """Propagates exact C_t mod 3^{m+1} at linear depth t in {m+1, 2m} for Geom(1/2) & fixed S."""
    p_geom = _make_geom_kernel(30)

    def eval_geom_m(m: int) -> dict[str, Any]:
        q_mod = 3 ** (m + 1)
        q_div3 = q_mod // 3
        period = 2 * (3 ** m)
        pow2_mod_q = np.array(
            tuple(map(lambda a: pow(2, a, q_mod), range(period))), dtype=np.int64
        )
        # Cyclic convolution kernel of length period
        kern_p = np.zeros(period, dtype=np.float64)
        np.add.at(kern_p, np.arange(1, 31, dtype=np.int64) % period, p_geom[1:])
        kern_fft = np.fft.rfft(kern_p)

        c_rows = np.arange(q_div3, dtype=np.int64)[:, None]
        a_cols = np.arange(period, dtype=np.int64)[None, :]
        dst_rows = (3 * c_rows + pow2_mod_q[None, :]) % q_mod
        dst_cols = np.broadcast_to(a_cols, (q_div3, period))

        init_dist = np.zeros((q_mod, period), dtype=np.float64)
        init_dist[0, 0] = 1.0

        def step_t(
            state: tuple[np.ndarray, dict[str, Any]],
            t_idx: int,
        ) -> tuple[np.ndarray, dict[str, Any]]:
            dist, snapshots = state
            folded = np.sum(dist.reshape(3, q_div3, period), axis=0)
            after_c = np.zeros((q_mod, period), dtype=np.float64)
            after_c[dst_rows, dst_cols] = folded
            after_a = np.fft.irfft(np.fft.rfft(after_c, axis=1) * kern_fft[None, :], n=period, axis=1)
            t_now = t_idx + 1
            if t_now not in (m + 1, 2 * m, 3 * m):
                return (after_a, snapshots)
            mu_c = np.sum(after_a, axis=1)
            mu_c = mu_c / np.sum(mu_c)
            # fft(mu_c) computes sum_c mu_c[c] * exp(-2pi i xi c / Q); conjugate has same abs
            chat = np.fft.fft(mu_c)
            abs_c = np.abs(chat)
            xis = np.arange(q_mod, dtype=np.int64)
            unit_mask = (xis % 3) != 0
            u_xis = xis[unit_mask]
            u_abs = abs_c[unit_mask]
            top_pos = int(np.argmax(u_abs))
            l2_c = float(np.sum(abs_c ** 2))
            snap_new = dict(snapshots)
            snap_new[f"t_{t_now}"] = {
                "t": t_now,
                "max_abs_unit_freq": round(float(u_abs[top_pos]), 8),
                "scaled_l2_energy": round(l2_c, 8),
                "argmax_xi": int(u_xis[top_pos]),
                "signed_dist": int(min(u_xis[top_pos], q_mod - u_xis[top_pos])),
            }
            return (after_a, snap_new)

        _, geom_snaps = reduce(step_t, range(3 * m), (init_dist, {}))

        # Fixed-S Binomial check for m <= 4 at t = m + 1 and S_fixed = 2 * t
        fixed_s_info: dict[str, Any] | None = None
        if m <= 4:
            t_fix = m + 1
            s_fix = 2 * t_fix
            # State dist_s of shape (q_mod, s_fix + 1)
            dist_s = np.zeros((q_mod, s_fix + 1), dtype=np.float64)
            dist_s[0, 0] = 1.0
            pow2_s = np.array(tuple(map(lambda a: pow(2, a, q_mod), range(s_fix + 1))), dtype=np.int64)
            s_idx = np.arange(s_fix + 1, dtype=np.int64)

            def step_fixed(d_in: np.ndarray, _: int) -> np.ndarray:
                folded_s = np.sum(d_in.reshape(3, q_div3, s_fix + 1), axis=0)
                after_cs = np.zeros((q_mod, s_fix + 1), dtype=np.float64)
                after_cs[(3 * c_rows + pow2_s[None, :]) % q_mod, s_idx[None, :]] = folded_s
                # Propagate a_{t} >= 1 forward into A_{new} <= s_fix
                k_shifts = np.arange(1, s_fix + 1, dtype=np.int64)

                def accum_shift(acc: np.ndarray, k_val: int) -> np.ndarray:
                    out = acc.copy()
                    out[:, k_val:] += after_cs[:, : s_fix + 1 - k_val] * p_geom[k_val]
                    return out

                return reduce(accum_shift, range(1, min(31, s_fix + 1)), np.zeros_like(after_cs))

            fin_s = reduce(step_fixed, range(t_fix), dist_s)
            col_s = fin_s[:, s_fix]
            tot_mass = float(np.sum(col_s))
            mu_s = col_s / tot_mass
            abs_s = np.abs(np.fft.fft(mu_s))
            xis = np.arange(q_mod, dtype=np.int64)
            unit_mask = (xis % 3) != 0
            u_abs_s = abs_s[unit_mask]
            u_xis_s = xis[unit_mask]
            pos_s = int(np.argmax(u_abs_s))
            fixed_s_info = {
                "t": t_fix,
                "S_fixed": s_fix,
                "prob_S_exact": round(tot_mass, 8),
                "max_abs_unit_freq": round(float(u_abs_s[pos_s]), 8),
                "scaled_l2_energy": round(float(np.sum(abs_s ** 2)), 8),
                "argmax_xi": int(u_xis_s[pos_s]),
            }

        return {
            "m": m,
            "Q": q_mod,
            "geom_snapshots": geom_snaps,
            "fixed_S_binomial": fixed_s_info,
        }

    return list(map(eval_geom_m, range(1, 6)))


def _assert_loop_free(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(), filename=str(path))
    forbidden = (ast.For, ast.AsyncFor, ast.While, ast.ListComp, ast.DictComp, ast.SetComp, ast.GeneratorExp)
    bad = tuple(filter(lambda node: isinstance(node, forbidden), ast.walk(tree)))
    assert not bad, f"Loop-free AST violation in {path}: {bad}"


def main() -> None:
    t0 = time.time()
    this_file = pathlib.Path(__file__).resolve()
    _assert_loop_free(this_file)

    mod_1a = _module_1a_single_wave_trap()
    mod_1b_3adic = _run_renewal_charfn_tower(base_p=3, sign_c=1, max_m=8, k_cap=100)
    mod_1c = _module_1c_numerator_c_t()
    mod_1d_f1 = _run_renewal_charfn_tower(base_p=3, sign_c=-1, max_m=7, k_cap=100)
    mod_1d_7adic = _run_renewal_charfn_tower(base_p=7, sign_c=1, max_m=4, k_cap=100)

    # Confirm F1 conjugation invariance |pi_F1| == |pi_{3x+1}|
    f1_max_diff = max(
        map(
            lambda pair: abs(pair[0]["max_abs_unit_freq"] - pair[1]["max_abs_unit_freq"]),
            zip(mod_1b_3adic[: len(mod_1d_f1)], mod_1d_f1),
        )
    )
    assert f1_max_diff < 1e-6, f"F1 conjugation check failed: {f1_max_diff}"

    elapsed = round(time.time() - t0, 3)
    summary = {
        "probe": "Phase 1: 3-Adic Low-Frequency Fourier Non-Concentration Probe",
        "elapsed_sec": elapsed,
        "module_1a_single_wave_and_shift_trap": mod_1a,
        "module_1b_stationary_renewal_3adic_m0_to_8": mod_1b_3adic,
        "module_1c_forward_numerator_Ct": mod_1c,
        "module_1d_foil_f1_max_diff_from_3x1": f1_max_diff,
        "module_1d_foil_7adic_m0_to_4": mod_1d_7adic,
    }
    out_path = this_file.parent / "probe_3adic_lowfreq_fourier_nonconcentration_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Wrote {out_path} in {elapsed}s")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
