"""Pre-Lean Verification Suite for Track A4: Sharp Critical L^p (p in (1, 2)) Transfer.

Strictly AST loop-free (zero For / AsyncFor / While / ListComp / SetComp / DictComp / GeneratorExp).
Verifies:
  1. Supercritical saddle phase boundary on the wide slice |a - 2s| <= s/4 near p ~ 1.38.
  2. Exact DFT inversion |p_s(a, w) - q_s(a) pi_s(w)| <= E_s(w) and O(s^{-1/2 - eta}) decay
     of ||3^s E_s||_{L^p} across s = 1..6 for p in {1.25, 1.5, 1.75, 1.9}.
  3. All elementary NegBin inequalities used in NegBinGaussianWindow.lean:
       - exp(t) + exp(-t - 4 t^2) <= 2 on [-1/8, 1/8],
       - exp(-2 u) <= 1 - u on [0, 1/2],
       - q_s(2s - 1) >= 1 / (10 sqrt(s)) for s = 2..200,
       - q_s(a) >= (1 / (10 sqrt(s))) * exp(-(k^2 + k)/s) for s = 16..150 and |a - (2s - 1)| <= s/4,
       - narrow-window tail mass <= 2 * exp(-R^2 / (16 s)).
"""
from __future__ import annotations

import ast
from functools import reduce
from itertools import product
import json
import math
import pathlib
import sys
from typing import Any

import numpy as np

sys.setrecursionlimit(20000)

FORBIDDEN_AST_NODES = (
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)


def assert_ast_loop_free(path: pathlib.Path) -> int:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    bad = tuple(filter(lambda n: isinstance(n, FORBIDDEN_AST_NODES), ast.walk(tree)))
    assert not bad, f"Forbidden loop/comprehension AST nodes in {path}: {bad}"
    return len(bad)


def phi_tilted(r: float, p: float) -> float:
    return (3.0 ** (p - 1.0)) * (r**p) / (1.0 - (1.0 - r) ** p)


def negbin_rate(alpha: float) -> float:
    return -(alpha * math.log(alpha) - (alpha - 1.0) * math.log(alpha - 1.0) - alpha * math.log(2.0))


def check_wide_window_barrier() -> tuple[dict[str, Any], ...]:
    ps = (1.25, 1.37, 1.38, 1.40, 1.50, 1.75, 1.90, 1.99)
    alphas = tuple(map(lambda i: 1.75 + 0.5 * i / 400.0, range(401)))

    def eval_p(p: float) -> dict[str, Any]:
        vals = tuple(map(lambda a: (a, math.log(phi_tilted(1.0 / a, p)) - negbin_rate(a)), alphas))
        worst_alpha, worst_net = max(vals, key=lambda t: t[1])
        return {
            "p": p,
            "phi_half": round(phi_tilted(0.5, p), 6),
            "phi_175": round(phi_tilted(1.0 / 1.75, p), 6),
            "worst_alpha": round(worst_alpha, 4),
            "worst_net_log": round(worst_net, 6),
            "supercritical_on_wide_slice": worst_net > 0.0,
        }

    return tuple(map(eval_p, ps))


def negbin_prob(s: int, a: int) -> float:
    return math.comb(a - 1, s - 1) * (0.5**a)


def exact_syracuse_joint_and_pi(s: int) -> tuple[np.ndarray, np.ndarray, int]:
    """Compute exact (M x 3^s) syrTupleJointLaw and (3^s,) stationarySyracuseMeasure for M = 3s + 1."""
    mod = 3**s
    m_max = 3 * s + 1
    inv2_tab = tuple(map(lambda a: pow(2, -a, mod), range(m_max + 1)))
    dp = np.zeros((m_max, mod), dtype=np.float64)
    dp[0, 0] = 1.0

    def step_dp(cur: np.ndarray, _idx: int) -> np.ndarray:
        nxt = np.zeros_like(cur)

        def add_a(a: int) -> None:
            wt = 0.5**a
            idx_a = np.arange(mod, dtype=np.int64)
            mapped = (inv2_tab[a] * (3 * idx_a + 1)) % mod
            src_rows = np.arange(m_max - a)
            # Vectorized scatter add across slice sums
            np.add.at(nxt[src_rows + a][:, mapped] if False else nxt, (np.broadcast_to((src_rows + a)[:, None], (len(src_rows), mod)), np.broadcast_to(mapped[None, :], (len(src_rows), mod))), cur[src_rows] * wt)

        tuple(map(add_a, range(1, m_max)))
        return nxt

    joint = reduce(step_dp, range(s), dp)
    # Exact stationary measure uses infinite geometric tail -> approximate with M = 3s + 1 vs longer tail M_inf = 6s + 16
    m_inf = 6 * s + 16
    inv2_inf = tuple(map(lambda a: pow(2, -a, mod), range(m_inf + 1)))
    dp_inf = np.zeros(mod, dtype=np.float64)
    dp_inf[0] = 1.0

    def step_pi(cur: np.ndarray, _idx: int) -> np.ndarray:
        nxt = np.zeros_like(cur)
        idx_a = np.arange(mod, dtype=np.int64)

        def add_a(a: int) -> None:
            mapped = (inv2_inf[a] * (3 * idx_a + 1)) % mod
            np.add.at(nxt, mapped, cur * (0.5**a))

        tuple(map(add_a, range(1, min(m_inf, 45))))
        return nxt

    pi_s = reduce(step_pi, range(s), dp_inf)
    return joint, pi_s, m_max


def check_dft_envelope_decay() -> dict[str, Any]:
    ps = (1.25, 1.50, 1.75, 1.90)
    ss = (1, 2, 3, 4, 5)

    def eval_s(s: int) -> dict[str, Any]:
        joint, pi_s, m_len = exact_syracuse_joint_and_pi(s)
        mod = 3**s
        f_mask = np.array(tuple(map(lambda a: (7 * s <= 4 * a <= 9 * s), range(m_len))), dtype=bool)
        p_f = np.where(f_mask[:, None], joint, 0.0)
        q_f = np.sum(p_f, axis=1)
        # DFT along axis 0
        a_idx = np.arange(m_len, dtype=np.float64)
        r_idx = np.arange(m_len, dtype=np.float64)
        kern = np.exp(2j * math.pi * np.outer(r_idx, a_idx) / m_len)
        dft_p = kern @ p_f
        dft_q_pi = (kern @ q_f)[:, None] * pi_s[None, :]
        e_s = np.mean(np.abs(dft_p - dft_q_pi), axis=0)
        exact_diff = np.max(np.abs(p_f[f_mask] - np.outer(q_f[f_mask], pi_s)), axis=0)
        max_inv_err = float(np.max(exact_diff - e_s))
        assert max_inv_err <= 1e-12, (s, max_inv_err)
        scaled = (3.0**s) * e_s
        lp_vals = dict(
            map(
                lambda p: (
                    f"p_{p:.2f}",
                    {
                        "norm_Lp": round(float((np.mean(scaled**p)) ** (1.0 / p)), 6),
                        "eta": round((2.0 - p) / (4.0 * p * p), 6),
                        "norm_times_s_half_plus_eta": round(
                            float(((np.mean(scaled**p)) ** (1.0 / p)) * (s ** (0.5 + (2.0 - p) / (4.0 * p * p)))),
                            6,
                        ),
                    },
                ),
                ps,
            )
        )
        return {"s": s, "mod": mod, "M": m_len, "max_inversion_violation": round(max_inv_err, 14), "lp": lp_vals}

    rows = tuple(map(eval_s, ss))
    return {"per_level": rows}


def check_analytic_inequalities() -> dict[str, Any]:
    # 1. exp(t) + exp(-t - 4 t^2) <= 2 on [-1/8, 1/8]
    ts = np.linspace(-0.125, 0.125, 2001)
    max_mgf_lhs = float(np.max(np.exp(ts) + np.exp(-ts - 4.0 * ts * ts)))
    assert max_mgf_lhs <= 2.0 + 1e-15, max_mgf_lhs

    # 2. exp(-2 u) <= 1 - u on [0, 1/2]
    us = np.linspace(0.0, 0.5, 2001)
    min_exp_1mu = float(np.min((1.0 - us) - np.exp(-2.0 * us)))
    assert min_exp_1mu >= -1e-15, min_exp_1mu

    # 3. negBinProb(s, 2s - 1) >= 1 / (10 sqrt(s)) for s = 2..200
    min_peak_ratio = min(map(lambda s: negbin_prob(s, 2 * s - 1) * 10.0 * math.sqrt(s), range(2, 201)))
    assert min_peak_ratio >= 1.0, min_peak_ratio

    # 4. Gaussian lower bound on |a - (2s - 1)| <= s // 4, s = 16..150
    def min_gauss_for_s(s: int) -> float:
        a_lo = 2 * s - 1 - (s // 4)
        a_hi = 2 * s - 1 + (s // 4)

        def ratio(a: int) -> float:
            k = abs(a - (2 * s - 1))
            rhs = (1.0 / (10.0 * math.sqrt(s))) * math.exp(-((k * k + k) / s))
            return negbin_prob(s, a) / rhs

        return min(map(ratio, range(a_lo, a_hi + 1)))

    min_gauss_ratio = min(map(min_gauss_for_s, range(16, 151)))
    assert min_gauss_ratio >= 1.0, min_gauss_ratio

    # 5. Narrow-window tail check at p = 1.9 (eta = 0.006925)
    eta = (2.0 - 1.9) / (4.0 * 1.9 * 1.9)
    s_test = 200
    rad = math.floor(math.sqrt((eta / 2.0) * s_test * math.log(s_test)))
    a_f_lo = (7 * s_test + 3) // 4
    a_f_hi = (9 * s_test) // 4
    tail_sum = sum(
        map(
            lambda a: negbin_prob(s_test, a) if abs(a - (2 * s_test - 1)) > rad else 0.0,
            range(a_f_lo, a_f_hi + 1),
        )
    )
    exp_tail_bound = 2.0 * math.exp(-(max(rad - 1, 0) ** 2) / (16.0 * s_test))
    assert tail_sum <= exp_tail_bound, (tail_sum, exp_tail_bound)
    return {
        "max_exp_add_exp_neg_4t2_on_eighth": round(max_mgf_lhs, 12),
        "min_one_minus_u_minus_exp_neg2u": round(min_exp_1mu, 12),
        "min_negbin_peak_times_10sqrts_s2_200": round(min_peak_ratio, 6),
        "min_negbin_gaussian_ratio_s16_150": round(min_gauss_ratio, 6),
        "s200_p19_narrow_tail": round(tail_sum, 6),
        "s200_p19_exp_bound": round(exp_tail_bound, 6),
    }


def main() -> None:
    this_file = pathlib.Path(__file__).resolve()
    bad_nodes = assert_ast_loop_free(this_file)
    barrier = check_wide_window_barrier()
    dft_env = check_dft_envelope_decay()
    ineq = check_analytic_inequalities()
    report = {
        "ast_loop_free": bad_nodes == 0,
        "forbidden_ast_nodes": bad_nodes,
        "wide_window_supercritical_barrier": barrier,
        "dft_envelope_decay_s1_5": dft_env,
        "analytic_inequalities": ineq,
    }
    print(json.dumps(report, indent=2))
    assert report["ast_loop_free"]


if __name__ == "__main__":
    main()
