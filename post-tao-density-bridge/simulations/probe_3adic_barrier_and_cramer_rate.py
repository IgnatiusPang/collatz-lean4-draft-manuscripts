r"""Phase 2B Probe: Operator Norm Barrier, Cramer Spike Rate, and Bulk/Flat Decomposition.

Executes Diagnostics 2B-1, 2B-2, and 2B-3 in strictly loop-free Python (zero Lean edits):
  - 2B-1: Single-step flat-window amplification ||T_{m+1} 1_{[0, L]}||_2^2 / ||1_{[0, L]}||_2^2,
          exact supremum operator norm ||T_{m+1}||_{2->2}^2 (> 1!), and 2-step amplification.
  - 2B-2: Exact Negative-Binomial survival P(B_{m+1} <= s_max) and Cramer benchmark
          0.94651153^m / sqrt(m + 1) vs observed Lambda_pi(m) for m = 1..14, plus truncated
          s_* = floor((m+1) log_2 3 - 4) partial expectation check for m = 1..6.
  - 2B-3: Decomposition of Delta_m = sum_{3 \nmid xi} |f_m|^2 into flat window [0, 2(m+1)]
          vs bulk for m = 1..13.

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

from probe_3adic_fft_tower_m14 import (
    assert_loop_free as _assert_loop_free,
    pow2_table_mod_q as _pow2_table_mod_q,
)

CRAMER_RHO = (math.log2(3.0) ** math.log2(3.0)) / (
    (2.0 ** math.log2(3.0)) * ((math.log2(3.0) - 1.0) ** (math.log2(3.0) - 1.0))
)


def _apply_t_step(f_in: np.ndarray, w_out: np.ndarray, g_hat_out: np.ndarray) -> np.ndarray:
    """Applies T_{m+1}(f) = g_{m+1} * (w_{m+1} * Lift_3(f))."""
    lifted = np.tile(f_in, 3)
    return np.fft.ifft(g_hat_out * np.fft.fft(w_out * lifted))


def _apply_t_adjoint(
    y_out: np.ndarray,
    w_out: np.ndarray,
    g_hat_out: np.ndarray,
    p_in: int,
) -> np.ndarray:
    """Applies adjoint T_{m+1}^*(y) = (Lift_3)^*(conj(w_{m+1}) * G^* y)."""
    g_star_y = np.fft.ifft(np.conj(g_hat_out) * np.fft.fft(y_out))
    masked = np.conj(w_out) * g_star_y
    return np.sum(masked.reshape(3, p_in), axis=0)


def _make_step_op_tables(m: int) -> tuple[int, int, int, np.ndarray, np.ndarray]:
    q_mod = 3 ** (m + 1)
    p_out = 2 * (3 ** m)
    p_in = p_out // 3
    pow2 = _pow2_table_mod_q(m, q_mod)
    w_out = np.exp((2.0j * np.pi / float(q_mod)) * pow2)
    js = np.arange(p_out, dtype=np.float64)
    g_hat_out = 1.0 / (2.0 * np.exp((2.0j * np.pi / float(p_out)) * js) - 1.0)
    return p_in, p_out, q_mod, w_out, g_hat_out


def _diagnostic_2b1_operator_norms() -> list[dict[str, Any]]:
    """Evaluates flat-window amplification and exact ||T_{m+1}||_{2->2}^2 for m = 2..6."""

    def eval_m(m: int) -> dict[str, Any]:
        p_in, p_out, q_mod, w_out, g_hat_out = _make_step_op_tables(m)
        l_win = max(2, int(math.floor(0.7 * m)))
        f_flat = np.zeros(p_in, dtype=np.complex128)
        f_flat[:l_win] = 1.0

        y_1 = _apply_t_step(f_flat, w_out, g_hat_out)
        amp_1_flat = float(np.sum(np.abs(y_1) ** 2) / np.sum(np.abs(f_flat) ** 2))

        # 2-step amplification for m = 2..5
        amp_2_flat: float | None = None
        if m <= 5:
            _, _, _, w_next, g_next = _make_step_op_tables(m + 1)
            y_2 = _apply_t_step(y_1, w_next, g_next)
            amp_2_flat = float(np.sum(np.abs(y_2) ** 2) / np.sum(np.abs(f_flat) ** 2))

        if m <= 4:
            eye_in = np.eye(p_in, dtype=np.complex128)
            cols = np.column_stack(
                tuple(map(lambda j: _apply_t_step(eye_in[:, j], w_out, g_hat_out), range(p_in)))
            )
            svals = np.linalg.svd(cols, compute_uv=False)
            op_norm_sq = float(svals[0] ** 2)
        else:
            rng = np.random.default_rng(7)
            v0 = rng.normal(size=p_in) + 1.0j * rng.normal(size=p_in)
            v0 = v0 / np.linalg.norm(v0)

            def pstep(v: np.ndarray, _: int) -> np.ndarray:
                nxt = _apply_t_adjoint(_apply_t_step(v, w_out, g_hat_out), w_out, g_hat_out, p_in)
                nrm = np.linalg.norm(nxt)
                return nxt / nrm if nrm > 0.0 else nxt

            v_fin = reduce(pstep, range(200), v0)
            tv = _apply_t_step(v_fin, w_out, g_hat_out)
            op_norm_sq = float(np.sum(np.abs(tv) ** 2) / np.sum(np.abs(v_fin) ** 2))

        return {
            "m": m,
            "P_in": p_in,
            "P_out": p_out,
            "Q": q_mod,
            "flat_window_L": l_win,
            "flat_1step_amp_sq": round(amp_1_flat, 6),
            "flat_2step_amp_sq": round(amp_2_flat, 6) if amp_2_flat is not None else None,
            "op_norm_T_sq": round(op_norm_sq, 6),
            "exceeds_one": op_norm_sq > 1.0,
        }

    return list(map(eval_m, range(2, 7)))


def _neg_binom_cdf(m_steps: int, s_max: int) -> float:
    """Exact P(sum_{i=1}^{m_steps} Geom(1/2) <= s_max) = sum_{r=m_steps}^{s_max} C(r-1, m_steps-1) 2^{-r}."""
    if s_max < m_steps:
        return 0.0
    return float(
        sum(
            map(
                lambda r: math.comb(r - 1, m_steps - 1) * (0.5 ** r),
                range(m_steps, s_max + 1),
            )
        )
    )


def _exact_truncated_partial_expectation(m: int) -> dict[str, Any]:
    """Computes exact E[e(2^{s_*} X_{m+1} / 3^{m+1}) * 1_{B_{m+1} <= s_*}] for m <= 6."""
    q_mod = 3 ** (m + 1)
    n_steps = m + 1
    s_star = int(math.floor(n_steps * math.log2(3.0) - 4.0))
    if s_star < n_steps:
        return {
            "m": m,
            "s_star": s_star,
            "prob_le_s_star": 0.0,
            "re_partial_exp": 0.0,
        }

    # Propagate exact distribution over (C_j mod Q, B_j) for j = 0..n_steps with B_j <= s_star
    # Start: C_0 = 0, B_0 = 0
    dist = np.zeros((q_mod, s_star + 1), dtype=np.float64)
    dist[0, 0] = 1.0
    q_div3 = q_mod // 3
    pow2_s = np.array(tuple(map(lambda b: pow(2, b, q_mod), range(s_star + 1))), dtype=np.int64)
    c_rows = np.arange(q_div3, dtype=np.int64)[:, None]
    b_cols = np.arange(s_star + 1, dtype=np.int64)[None, :]
    dst_rows = (3 * c_rows + pow2_s[None, :]) % q_mod
    dst_cols = np.broadcast_to(b_cols, (q_div3, s_star + 1))

    # Actually B_j = a_1 + ... + a_j and forward step C_{j+1} = 3*C_j + 2^{B_j}, B_{j+1} = B_j + k
    def step(d_in: np.ndarray, _: int) -> np.ndarray:
        folded = np.sum(d_in.reshape(3, q_div3, s_star + 1), axis=0)
        after_c = np.zeros((q_mod, s_star + 1), dtype=np.float64)
        after_c[dst_rows, dst_cols] = folded

        def add_k(acc: np.ndarray, k_val: int) -> np.ndarray:
            if k_val > s_star:
                return acc
            w_k = 0.5 ** k_val
            acc[:, k_val:] += after_c[:, : s_star + 1 - k_val] * w_k
            return acc

        return reduce(add_k, range(1, s_star + 1), np.zeros_like(after_c))

    # Note: after n_steps, C_{m+1} = sum_{j=0}^m 3^{m-j} 2^{A_j}, and X_{m+1} = 2^{-B} * C_{m+1}
    # Wait: in X_{m+1} mod Q, C_{m+1} matches backward-shifted Syracuse residue modulo Q
    # Explicitly: X_{m+1} = 2^{-a_1-...-a_{m+1}} * sum_{j=0}^m 3^{m-j} 2^{a_1+...+a_j} mod Q
    fin = reduce(step, range(n_steps), dist)
    prob_b = float(np.sum(fin))

    # Evaluate e(2^{s_star} * 2^{-b} * c / Q) = e(2^{s_star - b} * c / Q) since s_star >= b!
    c_grid = np.arange(q_mod, dtype=np.float64)[:, None]
    p2_diff = np.array(
        tuple(map(lambda b: float(pow(2, max(0, s_star - b), q_mod)), range(s_star + 1))),
        dtype=np.float64,
    )[None, :]
    re_val = float(np.sum(fin * np.cos((2.0 * np.pi / float(q_mod)) * c_grid * p2_diff)))
    return {
        "m": m,
        "s_star": s_star,
        "prob_le_s_star": round(prob_b, 8),
        "re_partial_exp": round(re_val, 8),
        "ratio_re_over_prob": round(re_val / prob_b, 6) if prob_b > 0.0 else None,
    }


def _diagnostic_2b2_cramer_rate(m14_levels: list[dict[str, Any]]) -> dict[str, Any]:
    """Compares observed Lambda_inf(m) against Negative-Binomial survival & Cramer rate."""

    def row(rec: dict[str, Any]) -> dict[str, Any]:
        m = int(rec["m"])
        s_max = int(rec["s_max"])
        lam = float(rec["Lambda_inf"])
        n_steps = m + 1
        nb_cdf = _neg_binom_cdf(n_steps, s_max)
        cram_bench = (CRAMER_RHO ** n_steps) / math.sqrt(float(n_steps))
        return {
            "m": m,
            "steps_m_plus_1": n_steps,
            "s_max": s_max,
            "Lambda_inf": lam,
            "neg_binom_cdf_s_max": round(nb_cdf, 8),
            "cramer_rho_pow_over_sqrt_m": round(cram_bench, 8),
            "ratio_lambda_over_nb_cdf": round(lam / nb_cdf, 4) if nb_cdf > 0.0 else None,
            "ratio_lambda_over_cramer": round(lam / cram_bench, 4),
        }

    comparison = list(map(row, m14_levels[1:]))
    partial_exp = list(map(_exact_truncated_partial_expectation, range(1, 7)))
    return {
        "cramer_rho": round(CRAMER_RHO, 8),
        "cramer_log3_exponent": round(-math.log(CRAMER_RHO, 3), 8),
        "m1_to_14_comparison": comparison,
        "truncated_s_star_partial_expectation_m1_to_6": partial_exp,
    }


def _diagnostic_2b3_flat_vs_bulk() -> list[dict[str, Any]]:
    """Decomposes Delta_m = sum |f_m|^2 into flat window [0, 2(m+1)] vs bulk for m = 1..13."""
    f_0_val = (1.0 / 3.0) * np.exp(2.0j * np.pi / 3.0) + (2.0 / 3.0) * np.exp(4.0j * np.pi / 3.0)
    f_0 = np.array([f_0_val, np.conj(f_0_val)], dtype=np.complex128)

    def step(
        state: tuple[np.ndarray, float | None, list[dict[str, Any]]],
        m: int,
    ) -> tuple[np.ndarray, float | None, list[dict[str, Any]]]:
        f_prev, prev_flat_e, recs = state
        p_in, p_out, q_mod, w_out, g_hat_out = _make_step_op_tables(m)
        _ = p_in, q_mod
        f_curr = _apply_t_step(f_prev, w_out, g_hat_out)
        abs2 = np.abs(f_curr) ** 2
        delta_m = float(np.sum(abs2))
        w_end = min(p_out, 2 * (m + 1) + 1)
        e_flat = float(np.sum(abs2[:w_end]))
        e_bulk = delta_m - e_flat
        rec = {
            "m": m,
            "Delta_m": round(delta_m, 8),
            "flat_cutoff_2m_plus_2": w_end - 1,
            "E_flat": round(e_flat, 8),
            "E_bulk": round(e_bulk, 8),
            "flat_share_of_Delta": round(e_flat / delta_m, 6),
            "E_flat_ratio": round(e_flat / prev_flat_e, 6) if prev_flat_e is not None else None,
        }
        return (f_curr, e_flat, recs + [rec])

    _, _, recs = reduce(step, range(1, 14), (f_0, None, []))
    return recs


def main() -> None:
    t0 = time.time()
    this_file = pathlib.Path(__file__).resolve()
    _assert_loop_free(this_file)

    m14_path = this_file.parent / "probe_3adic_fft_tower_m14_summary.json"
    m14_levels = json.loads(m14_path.read_text())["levels"]

    d2b1 = _diagnostic_2b1_operator_norms()
    d2b2 = _diagnostic_2b2_cramer_rate(m14_levels)
    d2b3 = _diagnostic_2b3_flat_vs_bulk()

    elapsed = round(time.time() - t0, 3)
    summary = {
        "probe": "Phase 2B: Operator Norm Barrier, Cramer Spike Rate & Flat/Bulk Decomposition",
        "elapsed_sec": elapsed,
        "diagnostic_2b1_operator_norms": d2b1,
        "diagnostic_2b2_cramer_and_lower_bound": d2b2,
        "diagnostic_2b3_flat_vs_bulk": d2b3,
    }
    out_path = this_file.parent / "probe_3adic_barrier_and_cramer_rate_summary.json"
    out_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(f"Wrote {out_path} in {elapsed}s")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
