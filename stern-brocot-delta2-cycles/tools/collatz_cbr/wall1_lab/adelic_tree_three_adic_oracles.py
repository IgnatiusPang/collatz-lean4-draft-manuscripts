"""AST loop-free Python 3.9.6 oracle for `#607` (`UnconditionalAdelicDualityAndHighRayBallotCore`).

Verifies on the actual unweighted Collatz strict-ballot tree `C_L`:
1. Universal zero-wrap `2`-adic <-> `3`-adic duality and Theorem 1 Fourier transfer (`L = 8..14`).
2. `3`-adic Bugeaud-Laurent parameter feasibility (`C_BL3 = 345,600`, `u_1 = 4 = 1 + 3`) and
   exact valuation cap on test triples and run-pairs.
3. Exact `O(L^2)` `3`-adic suffix DP (`ballotNu3`) matching brute-force `ballotNu3Raw`,
   `h_3 = 5` adaptive parent-child integer forcing (`97 < 243`), and high-ray collapse past
   `0.50 L` (`L = 120`: `3^54`, `5 * 3^60`, `2^18 * 7 * 3^42`).
"""

from __future__ import annotations

import cmath
import math
from functools import reduce
from itertools import groupby
from typing import Dict, List, Tuple

from .adelic_tree_geometry import AdelicPrunedTree
from .adelic_tree_oracle_base import AdelicTreeOracle, OracleVerificationReport
from .adelic_tree_representations import (
    SymbolicBallotCompletionDAG,
    ballot_min_m as _ballot_min_m,
    forced_ones_step as _forced_ones_step_tbl,
)
from .fourier_2adic import radix2_fft

C_BL3: int = 345600
LAM_BAL3: float = 1.0 - (2.0 / 11.0) * (1.0 - math.cos(math.pi / 243.0))


def _padic_val(n_val: int, prime: int) -> int:
    """Return `v_prime(|n_val|)` recursively (zero loops)."""
    abs_n = abs(int(n_val))
    if abs_n == 0:
        raise ValueError("padic valuation of 0 is undefined")
    if abs_n % prime != 0:
        return 0
    return 1 + _padic_val(abs_n // prime, prime)


def _signed_res3(e_exp: int, k_exp: int, a_val: int) -> Tuple[int, int]:
    """Return `(nodeU3 e k a, signedRes3 e k a)` modulo `3^k`."""
    mod3 = 3 ** k_exp
    u_val = (a_val * pow(2, -e_exp, mod3)) % mod3
    s_val = u_val if 2 * u_val <= mod3 else u_val - mod3
    return (u_val, s_val)


def _is_quiet3(e_exp: int, k_exp: int, a_val: int) -> bool:
    """Return `h_3 = 5` quiet-node predicate `|signedRes3| < 3^{k - 5}`."""
    if k_exp < 5:
        return False
    _, s_val = _signed_res3(e_exp, k_exp, a_val)
    return abs(s_val) < (3 ** (k_exp - 5))


def _forced_ones(t_v: int, m_v: int) -> int:
    """Return exact forced `1`-prefix length in `{0, 1, 2}`."""
    if (1 << (t_v + 1)) < (3 ** m_v):
        return 0
    if (1 << (t_v + 2)) < (3 ** (m_v + 1)):
        return 1
    return 2


def _ballot_completion_table(horizon_l: int) -> Tuple[Dict[int, int], ...]:
    """Build exact strict-ballot completion counts via `SymbolicBallotCompletionDAG`."""
    return SymbolicBallotCompletionDAG.build(horizon_l).completion_table()


def _verify_zero_wrap_duality(horizons: Tuple[int, ...]) -> Dict[str, object]:
    """Verify exact zero-wrap duality and Theorem 1 Fourier transfer across `horizons`."""
    def _check_one(horizon_l: int) -> Dict[str, object]:
        tree = AdelicPrunedTree.build(horizon_l, a_val=3, c_val=1)
        leaves = tree.leaves
        n_leaves = len(leaves)
        mod_l = 1 << horizon_l
        bound = float(horizon_l) / (3.0 * float(mod_l))

        def _leaf_stats(node: object) -> Tuple[int, float, int]:
            coord = node.coord  # type: ignore[attr-defined]
            z2 = coord.z_address
            m_l = coord.odd_steps_m
            c_l = coord.word_c
            p3m = 3 ** m_l
            num = p3m * z2 + c_l
            rem_ok = (num % mod_l) == 0
            z3 = num // mod_l
            no_wrap = rem_ok and (1 <= z3 < p3m)
            c_ok = (m_l >= 1) and (c_l > 0) and (3 * c_l <= m_l * p3m)
            diff = (float(z3) / float(p3m)) - (float(z2) / float(mod_l))
            arch_ok = (0.0 < diff) and (diff <= bound + 1e-18)
            viol = 0 if (no_wrap and c_ok and arch_ok) else 1
            return (viol, diff / bound if bound > 0.0 else 0.0, z3)

        leaf_rows = tuple(map(_leaf_stats, leaves))
        wrap_viols = sum(map(lambda r: r[0], leaf_rows))
        max_ratio = max(map(lambda r: r[1], leaf_rows)) if leaf_rows else 0.0

        def _check_r(r_val: int) -> Tuple[float, int]:
            nu2 = sum(
                map(
                    lambda nd: cmath.exp(2j * math.pi * float(r_val * nd.coord.z_address) / float(mod_l)),
                    leaves,
                )
            ) / float(n_leaves)
            nu3 = sum(
                map(
                    lambda nd: cmath.exp(
                        2j * math.pi * float(r_val)
                        * float((3 ** nd.coord.odd_steps_m * nd.coord.z_address + nd.coord.word_c) // mod_l)
                        / float(3 ** nd.coord.odd_steps_m)
                    ),
                    leaves,
                )
            ) / float(n_leaves)
            err = abs(nu2 - nu3)
            rhs = 2.0 * math.pi * float(abs(r_val)) * float(horizon_l) / (3.0 * float(mod_l))
            return (err, 0 if err <= rhs + 1e-12 else 1)

        r_rows = tuple(map(_check_r, (1, 3, -5, 9, 17, 27)))
        tr_viols = sum(map(lambda x: x[1], r_rows))
        max_tr_err = max(map(lambda x: x[0], r_rows)) if r_rows else 0.0
        return {
            "L": horizon_l,
            "leaves": n_leaves,
            "wrap_viols": int(wrap_viols),
            "tr_viols": int(tr_viols),
            "max_arch_ratio": float(max_ratio),
            "max_tr_err": float(max_tr_err),
        }

    rows = tuple(map(_check_one, horizons))
    return {
        "rows": rows,
        "wrap_viols": sum(map(lambda r: int(r["wrap_viols"]), rows)),
        "tr_viols": sum(map(lambda r: int(r["tr_viols"]), rows)),
    }


def _rect_zero_bound(l1: int, l2: int, k_deg: int, r_deg: int) -> int:
    """Exact pure-integer `rectZeroBound` matching `TwoAdicLaurentZeroGridBase.lean`."""
    return int(math.isqrt(8 * (l1 + 1) * (l2 + 1) * k_deg * r_deg)) + 1


def _verify_bugeaud_laurent_three_adic(
    param_hs: Tuple[int, ...],
    param_es: Tuple[int, ...],
) -> Dict[str, object]:
    """Verify `C_BL3 = 345,600` parameter inequalities and exact `3`-adic valuation caps."""
    def _param_row(pair: Tuple[int, int]) -> Tuple[int, float, float]:
        h_v, e_v = pair
        x_v = max(float(e_v) / float(h_v), 4.0)
        r_v = max(16, int(math.ceil(10.0 * math.log(x_v) / math.log(3.0))))
        l2 = 200 * r_v
        l1 = h_v * l2
        k_v = 12 * h_v * l2
        m_g = (l1 + 1) * (l2 + 1)
        m_cnt = k_v * (r_v - 1)
        rz = _rect_zero_bound(l1, l2, k_v - 1, r_v - 1)
        rz_ratio = float(rz) / float(m_g)
        arch_log3 = (
            math.log(float(k_v * r_v))
            + float(k_v) * math.log(x_v)
            + float(l1 * (r_v - 1)) * math.log(4.0)
            + 2.0 * float(h_v * l2 * (r_v - 1)) * math.log(3.0)
        ) / math.log(3.0)
        tri = float(m_cnt * (m_cnt + 1)) / 2.0
        arch_ratio = arch_log3 / tri
        viol = 0 if (rz < m_g and arch_ratio < 1.0 and k_v * r_v <= C_BL3 * h_v * (math.log(x_v) ** 2) + 1e-6) else 1
        return (viol, rz_ratio, arch_ratio)

    pairs = tuple(reduce(lambda acc, h: acc + tuple(map(lambda e: (h, e), param_es)), param_hs, ()))
    p_rows = tuple(map(_param_row, pairs))
    param_viols = sum(map(lambda r: r[0], p_rows))
    max_rz = max(map(lambda r: r[1], p_rows))
    max_arch = max(map(lambda r: r[2], p_rows))

    triples = (
        (5, 1, 1),
        (10, 1, 5),
        (20, 7, 11),
        (37, 5, 13),
        (60, 17, 19),
        (100, 29, 41),
    )

    def _cap_viol(tr: Tuple[int, int, int]) -> int:
        e_v, b_v, a_v = tr
        diff = (1 << e_v) * b_v - a_v
        if diff == 0:
            return 0
        v3 = _padic_val(diff, 3)
        h_v = max(1, int(math.ceil(math.log(max(abs(b_v), abs(a_v)) + 1, 3))))
        x_v = max(float(e_v) / float(h_v), 4.0)
        cap = float(C_BL3) * float(h_v) * (math.log(x_v) ** 2)
        return 0 if float(v3) <= cap else 1

    cap_viols = sum(map(_cap_viol, triples))

    run_pairs = ((1, 3, 5), (3, 5, 7), (5, 7, 11), (11, 13, 17))

    def _rp_viol(rp: Tuple[int, int, int]) -> int:
        u_v, r_v, q_v = rp
        diff = (1 << (r_v + u_v)) * q_v - ((1 << r_v) - 1)
        if diff == 0:
            return 0
        v3 = _padic_val(diff, 3)
        h_v = max(1, int(math.ceil(math.log(max(q_v, 1 << r_v) + 1, 3))))
        x_v = max(float(r_v + u_v) / float(h_v), 4.0)
        cap = float(C_BL3) * float(h_v) * (math.log(x_v) ** 2)
        return 0 if float(v3) <= cap else 1

    rp_viols = sum(map(_rp_viol, run_pairs))
    return {
        "c_bl3": C_BL3,
        "param_viols": int(param_viols),
        "cap_viols": int(cap_viols),
        "rp_viols": int(rp_viols),
        "max_rz_ratio": float(max_rz),
        "max_arch_ratio": float(max_arch),
    }


def _step_phase3(t_stop: int, v_exp: int, a_val: int, t_v: int, m_v: int) -> float:
    """Exact phase contributed by a `1`-bit at `(t_v, m_v)`."""
    if m_v + 1 <= v_exp:
        return 0.0
    k_exp = m_v + 1 - v_exp
    mod3 = 3 ** k_exp
    if t_v < t_stop:
        u_v, _ = _signed_res3(t_stop - t_v, k_exp, a_val)
        return float(u_v) / float(mod3)
    return float((a_val * (1 << (t_v - t_stop))) % mod3) / float(mod3)


def _ballot_nu3_and_adapt_u3(
    horizon_l: int,
    u_exp: int,
    v_exp: int,
    a_val: int,
) -> Tuple[complex, float, int]:
    """Compute exact `O(L^2)` `(ballotNu3, ballotAdaptU3Stop, minLoud3)` at `t_stop = L - u`."""
    t_stop = horizon_l - u_exp
    d_tbl = _ballot_completion_table(horizon_l)

    def _f_step(acc: Tuple[Dict[int, complex], ...], t_v: int) -> Tuple[Dict[int, complex], ...]:
        nxt = acc[0]
        p2 = 1 << (t_v + 1)

        def _entry(m_v: int) -> Tuple[int, complex]:
            s0 = nxt[m_v] if p2 < (3 ** m_v) else 0j
            ph = cmath.exp(2j * math.pi * _step_phase3(t_stop, v_exp, a_val, t_v, m_v))
            s1 = ph * nxt[m_v + 1] if p2 < (3 ** (m_v + 1)) else 0j
            return (m_v, s0 + s1)

        return (dict(map(_entry, d_tbl[t_v].keys())),) + acc

    f_base = dict(map(lambda m_v: (m_v, 1.0 + 0j), d_tbl[horizon_l].keys()))
    f_all = reduce(_f_step, range(horizon_l - 1, -1, -1), (f_base,))
    nu3 = f_all[0][0] / float(d_tbl[0][0])

    def _u_step(
        acc: Tuple[Tuple[Dict[int, float], ...], Tuple[Dict[int, int], ...]],
        t_v: int,
    ) -> Tuple[Tuple[Dict[int, float], ...], Tuple[Dict[int, int], ...]]:
        u_tail, ml_tail = acc
        d_cur = d_tbl[t_v]

        def _eval_node(m_v: int) -> Tuple[int, Tuple[float, int]]:
            if not (t_v + 16 <= t_stop and t_stop <= horizon_l):
                return (m_v, (1.0, 0))
            b_v = _forced_ones(t_v, m_v)
            t1 = t_v + b_v
            m1 = m_v + b_v
            t2 = t1 + 2
            cnt = float(d_tbl[t1][m1])
            p2 = 1 << t2
            w0 = float(d_tbl[t2][m1]) / cnt if p2 < (3 ** m1) else 0.0
            w1 = float(d_tbl[t2][m1 + 1]) / cnt
            w2 = float(d_tbl[t2][m1 + 2]) / cnt
            u_t2 = u_tail[t2 - t_v - 1]
            ml_t2 = ml_tail[t2 - t_v - 1]
            if v_exp <= m1:
                k_p = m1 + 1 - v_exp
                u_res, _ = _signed_res3(t_stop - t1, k_p, a_val)
                cfac = abs(math.cos(math.pi * float(u_res) / float(3 ** k_p)))
            else:
                cfac = 1.0
            val_u = (
                w0 * u_t2.get(m1, 1.0)
                + (2.0 * w1 * cfac) * u_t2[m1 + 1]
                + w2 * u_t2[m1 + 2]
            )
            best_ml = min(
                ml_t2[m1] if p2 < (3 ** m1) else ml_t2[m1 + 1],
                ml_t2[m1 + 1],
                ml_t2[m1 + 2],
            )
            cost = 0 if (v_exp + 5 > m1 or _is_quiet3(t_stop - t1, m1 + 1 - v_exp, a_val)) else 1
            return (m_v, (val_u, cost + best_ml))

        rows = tuple(map(_eval_node, d_cur.keys()))
        u_cur = dict(map(lambda r: (r[0], r[1][0]), rows))
        ml_cur = dict(map(lambda r: (r[0], r[1][1]), rows))
        return ((u_cur,) + u_tail, (ml_cur,) + ml_tail)

    u_base = dict(map(lambda m_v: (m_v, 1.0), d_tbl[horizon_l].keys()))
    ml_base = dict(map(lambda m_v: (m_v, 0), d_tbl[horizon_l].keys()))
    u_all, ml_all = reduce(_u_step, range(horizon_l - 1, -1, -1), ((u_base,), (ml_base,)))
    return (nu3, float(u_all[0][0]), int(ml_all[0][0]))


def _verify_h5_forcing() -> Tuple[int, int]:
    """Verify exact `h_3 = 5` adaptive parent-child integer forcing (`97 < 243`)."""
    a_vals = (
        1,
        5,
        7,
        11,
        (1 << 14) % (3 ** 8),
        (5 * (1 << 14)) % (3 ** 8),
        ((-7) * (1 << 15)) % (3 ** 9),
    )
    params = tuple(
        reduce(
            lambda acc, a_v: acc + tuple(
                reduce(
                    lambda a2, k_p: a2 + tuple(
                        reduce(
                            lambda a3, de: a3 + tuple(
                                map(lambda dk: (a_v, k_p, de, dk), (0, 1, 2, 3, 4))
                            ),
                            (2, 3, 4),
                            (),
                        )
                    ),
                    (6, 7, 8),
                    (),
                )
            ),
            a_vals,
            (),
        )
    )

    def _check(p: Tuple[int, int, int, int]) -> Tuple[int, int]:
        a_v, k_p, de, dk = p
        e_c = 12
        if _is_quiet3(e_c + de, k_p, a_v) and _is_quiet3(e_c, k_p + dk, a_v):
            _, sp = _signed_res3(e_c + de, k_p, a_v)
            _, sc = _signed_res3(e_c, k_p + dk, a_v)
            return (1, 0 if ((1 << de) * sp == sc) else 1)
        return (0, 0)

    res = tuple(map(_check, params))
    return (sum(map(lambda r: r[0], res)), sum(map(lambda r: r[1], res)))


def run_adelic_duality_three_adic_bugeaud_laurent_and_high_ray_oracle(
    duality_horizons: Tuple[int, ...] = (8, 10, 12),
    param_hs: Tuple[int, ...] = (1, 10, 100),
    param_es: Tuple[int, ...] = (10**4, 10**8, 10**15),
    high_ray_horizon: int = 120,
) -> Dict[str, object]:
    """Run full AST loop-free verification oracle for `#607`."""
    duality = _verify_zero_wrap_duality(duality_horizons)
    bl3 = _verify_bugeaud_laurent_three_adic(param_hs, param_es)

    dp_cases = (
        (8, 0, 1, 1),
        (8, 1, 1, 5),
        (10, 0, 2, 7),
        (10, 2, 1, 11),
    )

    def _check_dp(case: Tuple[int, int, int, int]) -> Tuple[float, int]:
        l_v, u_v, v_v, a_v = case
        nu3_dp, u3_v, ml3_v = _ballot_nu3_and_adapt_u3(l_v, u_v, v_v, a_v)
        r_val = (1 << u_v) * a_v * (3 ** v_v)
        tree = AdelicPrunedTree.build(l_v, a_val=3, c_val=1)
        mod_l = 1 << l_v
        nu3_raw = sum(
            map(
                lambda nd: cmath.exp(
                    2j * math.pi * float(r_val)
                    * float((3 ** nd.coord.odd_steps_m * nd.coord.z_address + nd.coord.word_c) // mod_l)
                    / float(3 ** nd.coord.odd_steps_m)
                ),
                tree.leaves,
            )
        ) / float(len(tree.leaves))
        err = abs(nu3_dp - nu3_raw)
        ok_bound = abs(nu3_dp) <= u3_v + 1e-12 and u3_v <= (LAM_BAL3 ** ml3_v) + 1e-12
        return (err, 0 if (err < 1e-12 and ok_bound) else 1)

    dp_rows = tuple(map(_check_dp, dp_cases))
    max_dp_err = max(map(lambda r: r[0], dp_rows))
    dp_viols = sum(map(lambda r: r[1], dp_rows))

    h5_checked, h5_viols = _verify_h5_forcing()

    hr_cases = (
        (0, 54, 1),
        (0, 60, 5),
        (18, 42, 7),
    )

    def _check_hr(case: Tuple[int, int, int]) -> Dict[str, object]:
        u_v, v_v, a_v = case
        nu3_dp, u3_v, ml3_v = _ballot_nu3_and_adapt_u3(high_ray_horizon, u_v, v_v, a_v)
        r_val = (1 << u_v) * a_v * (3 ** v_v)
        ok = abs(nu3_dp) <= u3_v + 1e-12 and u3_v <= (LAM_BAL3 ** ml3_v) + 1e-12 and ml3_v >= 2
        return {
            "u": u_v,
            "v": v_v,
            "a": a_v,
            "log2_r_over_L": math.log2(float(r_val)) / float(high_ray_horizon),
            "nu3_abs": float(abs(nu3_dp)),
            "u3_stop": float(u3_v),
            "min_loud3": int(ml3_v),
            "viol": 0 if ok else 1,
        }

    hr_rows = tuple(map(_check_hr, hr_cases))
    hr_viols = sum(map(lambda r: int(r["viol"]), hr_rows))
    exact_viols = (
        int(duality["wrap_viols"])
        + int(duality["tr_viols"])
        + int(bl3["param_viols"])
        + int(bl3["cap_viols"])
        + int(bl3["rp_viols"])
        + int(dp_viols)
        + int(h5_viols)
        + int(hr_viols)
    )
    return {
        "c_bl3": C_BL3,
        "lam_bal3": LAM_BAL3,
        "duality": duality,
        "bl3": bl3,
        "max_dp_err": float(max_dp_err),
        "dp_viols": int(dp_viols),
        "h5_checked": int(h5_checked),
        "h5_viols": int(h5_viols),
        "high_ray_horizon": int(high_ray_horizon),
        "high_ray_rows": hr_rows,
        "high_ray_viols": int(hr_viols),
        "exact_viols": int(exact_viols),
    }


def _eval_suffix_u3_ml3_all_m0(
    horizon_l: int,
    t0: int,
    v_exp: int,
    a_val: int,
    u_exp: int = 0,
) -> Dict[int, Tuple[float, float, int]]:
    """Compute exact `O(L^2)` suffix `(nu3_abs, u3_stop, min_loud3)` for all `m_0` at `t0`."""
    t_stop = horizon_l - u_exp
    d_tbl = _ballot_completion_table(horizon_l)
    u3_base = dict(map(lambda m_v: (m_v, 1.0), d_tbl[horizon_l].keys()))
    ml3_base = dict(map(lambda m_v: (m_v, 0), d_tbl[horizon_l].keys()))
    f3_base = dict(map(lambda m_v: (m_v, 1.0 + 0j), d_tbl[horizon_l].keys()))

    def _step(
        acc: Tuple[Tuple[Dict[int, float], ...], Tuple[Dict[int, int], ...], Tuple[Dict[int, complex], ...]],
        t_v: int,
    ) -> Tuple[Tuple[Dict[int, float], ...], Tuple[Dict[int, int], ...], Tuple[Dict[int, complex], ...]]:
        u_tail, ml_tail, f_tail = acc
        f_nxt = f_tail[0]
        p2 = 1 << (t_v + 1)

        def _eval_m(m_v: int) -> Tuple[int, Tuple[float, int, complex]]:
            s0 = f_nxt[m_v] if p2 < (3 ** m_v) else 0j
            ph = cmath.exp(2j * math.pi * _step_phase3(t_stop, v_exp, a_val, t_v, m_v))
            s1 = ph * f_nxt[m_v + 1] if p2 < (3 ** (m_v + 1)) else 0j
            f_val = s0 + s1
            if not (t_v + 16 <= t_stop and t_stop <= horizon_l):
                return (m_v, (1.0, 0, f_val))
            b_v = _forced_ones(t_v, m_v)
            t1 = t_v + b_v
            m1 = m_v + b_v
            t2 = t1 + 2
            cnt1 = float(d_tbl[t1][m1])
            p22 = 1 << t2
            w0 = float(d_tbl[t2][m1]) / cnt1 if p22 < (3 ** m1) else 0.0
            w1 = float(d_tbl[t2][m1 + 1]) / cnt1
            w2 = float(d_tbl[t2][m1 + 2]) / cnt1
            u_t2 = u_tail[t2 - t_v - 1]
            ml_t2 = ml_tail[t2 - t_v - 1]
            if v_exp <= m1:
                k_p = m1 + 1 - v_exp
                u_res, _ = _signed_res3(t_stop - t1, k_p, a_val)
                cfac = abs(math.cos(math.pi * float(u_res) / float(3 ** k_p)))
            else:
                cfac = 1.0
            val_u = w0 * u_t2.get(m1, 1.0) + 2.0 * w1 * cfac * u_t2[m1 + 1] + w2 * u_t2[m1 + 2]
            cands = (ml_t2[m1 + 1], ml_t2[m1 + 2]) + ((ml_t2[m1],) if p22 < (3 ** m1) else ())
            cost = 0 if (v_exp + 5 > m1 or _is_quiet3(t_stop - t1, m1 + 1 - v_exp, a_val)) else 1
            return (m_v, (val_u, cost + min(cands), f_val))

        rows = tuple(map(_eval_m, d_tbl[t_v].keys()))
        u_cur = dict(map(lambda r: (r[0], r[1][0]), rows))
        ml_cur = dict(map(lambda r: (r[0], r[1][1]), rows))
        f_cur = dict(map(lambda r: (r[0], r[1][2]), rows))
        return ((u_cur,) + u_tail, (ml_cur,) + ml_tail, (f_cur,) + f_tail)

    u_all, ml_all, f_all = reduce(
        _step, range(horizon_l - 1, t0 - 1, -1), ((u3_base,), (ml3_base,), (f3_base,))
    )
    return dict(
        map(
            lambda m_v: (
                m_v,
                (
                    abs(f_all[0][m_v]) / float(d_tbl[t0][m_v]),
                    float(u_all[0][m_v]),
                    int(ml_all[0][m_v]),
                ),
            ),
            d_tbl[t0].keys(),
        )
    )


def _verify_shell_l2_parseval(horizons: Tuple[int, ...]) -> Dict[str, object]:
    """Verify Theorem 1 exact closed-form odd-shell `L^2` Parseval on actual `C_L`."""
    def _check_h(horizon_l: int) -> Tuple[float, int, float]:
        tree = AdelicPrunedTree.build(horizon_l, a_val=3, c_val=1)
        n_mod = 1 << horizon_l
        cnt = len(tree.leaves)

        def _acc_leaf(arr: List[complex], nd: object) -> List[complex]:
            z_v = nd.coord.z_address  # type: ignore[attr-defined]
            arr[z_v] = arr[z_v] + 1.0
            return arr

        vec = reduce(_acc_leaf, tree.leaves, [0.0 + 0.0j] * n_mod)
        fft = radix2_fft(tuple(vec))
        d_tbl = _ballot_completion_table(horizon_l)

        def _check_shell(l_v: int) -> Tuple[float, int, float]:
            scale = 1 << (horizon_l - l_v)
            emp = sum(map(lambda r0: (abs(fft[scale * r0]) / float(cnt)) ** 2, range(1, 1 << l_v, 2)))
            ms = sorted(map(lambda nd: nd.coord.odd_steps_m, tree.levels[l_v - 1]))
            grouped = tuple(map(lambda kg: (kg[0], len(tuple(kg[1]))), groupby(ms)))
            p2 = 1 << l_v

            def _sq_term(mc: Tuple[int, int]) -> float:
                m_v, c_v = mc
                d1 = d_tbl[l_v].get(m_v + 1, 0) if p2 < (3 ** (m_v + 1)) else 0
                d0 = d_tbl[l_v].get(m_v, 0) if p2 < (3 ** m_v) else 0
                diff = d1 - d0
                return float(c_v * diff * diff)

            pred = (float(1 << (l_v - 1)) / float(cnt * cnt)) * sum(map(_sq_term, grouped))
            err = abs(emp - pred)
            return (err, 0 if err < 1e-11 else 1, emp if l_v == horizon_l else -1.0)

        s_rows = tuple(map(_check_shell, range(1, horizon_l + 1)))
        is_free = (1 << horizon_l) < (3 ** _ballot_min_m(horizon_l - 1))
        top_emp = s_rows[-1][2]
        free_viol = 1 if (is_free and abs(top_emp) > 1e-12) else 0
        return (
            max(map(lambda r: r[0], s_rows)),
            sum(map(lambda r: r[1], s_rows)) + free_viol,
            top_emp if is_free else -1.0,
        )

    rows = tuple(map(_check_h, horizons))
    free_vals = tuple(filter(lambda x: x >= 0.0, map(lambda r: r[2], rows)))
    return {
        "max_shell_l2_err": float(max(map(lambda r: r[0], rows))),
        "shell_viols": sum(map(lambda r: r[1], rows)),
        "pure_free_depths_checked": len(free_vals),
    }


def _verify_raney_and_slack_tail(
    raney_max_l: int,
    slack_horizons: Tuple[int, ...],
) -> Dict[str, object]:
    """Verify Theorems 2A (Raney) and 2B (exponential-tilt ballot-slack tail bound)."""
    def _check_raney(h_len: int) -> int:
        c_tbl = SymbolicBallotCompletionDAG.build(h_len).prefix_table()
        tot = sum(c_tbl[h_len].values())
        m_min = _ballot_min_m(h_len)
        return sum(map(lambda m_v: 0 if math.comb(h_len, m_v) <= h_len * tot else 1, range(m_min, h_len + 1)))

    raney_viols = sum(map(_check_raney, range(1, raney_max_l + 1)))

    def _check_slack(h_len: int) -> Tuple[int, float]:
        c_tbl = SymbolicBallotCompletionDAG.build(h_len).prefix_table()
        d_tbl = _ballot_completion_table(h_len)
        tot = d_tbl[0][0]
        t0 = int(0.80 * float(h_len))
        m_min0 = _ballot_min_m(t0)
        g_val = max(8, int(round(float(h_len) ** (2.0 / 3.0))))
        emp = sum(
            map(
                lambda kv: kv[1] * d_tbl[t0].get(kv[0], 0) if kv[0] >= m_min0 + g_val else 0,
                c_tbl[t0].items(),
            )
        ) / float(tot)
        eta = min(1.0, float(g_val) / float(h_len))
        theo = (
            float(h_len * (h_len + 1)) * ((3.0 / 5.0) ** (g_val // 2))
            + float(h_len * ((h_len + 1) ** 3))
            * math.exp(-eta * (float(g_val) / 2.0 - 1.0) + (eta * eta * float(t0)) / 4.0)
        )
        return (0 if emp <= theo + 1e-12 else 1, emp)

    s_rows = tuple(map(_check_slack, slack_horizons))
    return {
        "raney_viols": int(raney_viols),
        "slack_viols": sum(map(lambda r: r[0], s_rows)),
        "max_emp_slack_tail": float(max(map(lambda r: r[1], s_rows))),
    }


def _verify_prefix_suffix_split_and_witness(
    split_horizons: Tuple[Tuple[int, int], ...],
    scaled_horizons: Tuple[int, ...],
) -> Dict[str, object]:
    """Verify Theorem 3A (prefix-suffix split) and Theorem 4C (zero-collision witness + decay)."""
    def _check_split(pair: Tuple[int, int]) -> Tuple[float, int]:
        horizon_l, t0 = pair
        s_len = horizon_l - t0
        tree = AdelicPrunedTree.build(horizon_l, a_val=3, c_val=1)
        mod_l = 1 << horizon_l
        cnt = len(tree.leaves)
        v_exp = _ballot_min_m(t0)
        r_base = 3 ** v_exp
        b_pert = (1 << max(0, t0 - 1)) - 1 if t0 >= 2 else 1
        r_full = r_base + (b_pert << s_len)
        nu2 = sum(
            map(
                lambda nd: cmath.exp(2j * math.pi * float((r_full * nd.coord.z_address) % mod_l) / float(mod_l)),
                tree.leaves,
            )
        ) / float(cnt)
        d_tbl = _ballot_completion_table(horizon_l)
        c_tbl = SymbolicBallotCompletionDAG.build(horizon_l).prefix_table()
        suf_map = _eval_suffix_u3_ml3_all_m0(horizon_l, t0, v_exp, a_val=1, u_exp=0)
        rhs = (
            2.0 * math.pi * float(r_base) * float(horizon_l) / (3.0 * float(mod_l))
            + sum(
                map(
                    lambda kv: float(kv[1] * d_tbl[t0].get(kv[0], 0)) * suf_map[kv[0]][0],
                    c_tbl[t0].items(),
                )
            )
            / float(cnt)
        )
        ok = abs(nu2) <= rhs + 1e-11
        coset_sz = 1 << t0
        uniq = len(set(map(lambda b_v: (r_base + (b_v << s_len)) % mod_l, range(coset_sz))))
        return (rhs - abs(nu2), 0 if (ok and uniq == coset_sz) else 1)

    sp_rows = tuple(map(_check_split, split_horizons))

    def _check_scaled(horizon_l: int) -> Dict[str, object]:
        t0 = int(0.75 * float(horizon_l))
        v_exp = _ballot_min_m(t0)
        c_tbl = SymbolicBallotCompletionDAG.build(horizon_l).prefix_table()
        d_tbl = _ballot_completion_table(horizon_l)
        tot = float(d_tbl[0][0])
        res1 = _eval_suffix_u3_ml3_all_m0(horizon_l, t0, v_exp, a_val=1, u_exp=0)
        avg_nu = sum(
            map(lambda kv: float(kv[1] * d_tbl[t0][kv[0]]) * res1[kv[0]][0], c_tbl[t0].items())
        ) / tot
        avg_u3 = sum(
            map(lambda kv: float(kv[1] * d_tbl[t0][kv[0]]) * res1[kv[0]][1], c_tbl[t0].items())
        ) / tot
        min_ml = min(
            map(
                lambda kv: res1[kv[0]][2],
                filter(lambda kv: kv[0] <= v_exp + 6, c_tbl[t0].items()),
            )
        )
        viol = 0 if (avg_nu <= avg_u3 + 1e-12 and min_ml >= 3) else 1
        return {
            "L": horizon_l,
            "t0": t0,
            "v": v_exp,
            "avg_nu": float(avg_nu),
            "avg_u3": float(avg_u3),
            "min_ml3_slack6": int(min_ml),
            "viol": viol,
        }

    sc_rows = tuple(map(_check_scaled, scaled_horizons))
    return {
        "split_viols": sum(map(lambda r: r[1], sp_rows)),
        "min_split_slack": float(min(map(lambda r: r[0], sp_rows))),
        "scaled_rows": sc_rows,
        "scaled_viols": sum(map(lambda r: int(r["viol"]), sc_rows)),
    }


def run_full_dimension_perturbed_ray_and_shell_l2_oracle(
    shell_horizons: Tuple[int, ...] = (10, 12, 14, 15),
    raney_max_l: int = 18,
    slack_horizons: Tuple[int, ...] = (40, 80, 120),
    split_horizons: Tuple[Tuple[int, int], ...] = ((10, 3), (12, 4), (14, 5)),
    scaled_horizons: Tuple[int, ...] = (120, 160),
) -> Dict[str, object]:
    """Run full AST loop-free verification oracle for `#608`."""
    shell = _verify_shell_l2_parseval(shell_horizons)
    rs = _verify_raney_and_slack_tail(raney_max_l, slack_horizons)
    sw = _verify_prefix_suffix_split_and_witness(split_horizons, scaled_horizons)
    exact_viols = (
        int(shell["shell_viols"])
        + int(rs["raney_viols"])
        + int(rs["slack_viols"])
        + int(sw["split_viols"])
        + int(sw["scaled_viols"])
    )
    return {
        "shell": shell,
        "raney_slack": rs,
        "split_witness": sw,
        "exact_viols": int(exact_viols),
    }


class AdelicDualityHighRayOracle(AdelicTreeOracle):
    """OOP oracle wrapper for Lean `#607` adelic duality, `C_BL3`, & high-ray collapse."""

    @property
    def declaration_id(self) -> str:
        return "#607"

    @property
    def oracle_name(self) -> str:
        return "adelic_duality_three_adic_bugeaud_laurent_and_high_ray"

    def verify(self) -> OracleVerificationReport:
        payload = run_adelic_duality_three_adic_bugeaud_laurent_and_high_ray_oracle()
        return OracleVerificationReport(
            declaration_id=self.declaration_id,
            oracle_name=self.oracle_name,
            exact_viols=int(payload["exact_viols"]),
            payload=payload,
        )


class FullDimPerturbedRayOracle(AdelicTreeOracle):
    """OOP oracle wrapper for Lean `#608` full-dimension perturbed smooth rays & shell `L^2`."""

    @property
    def declaration_id(self) -> str:
        return "#608"

    @property
    def oracle_name(self) -> str:
        return "full_dimension_perturbed_ray_and_shell_l2"

    def verify(self) -> OracleVerificationReport:
        payload = run_full_dimension_perturbed_ray_and_shell_l2_oracle()
        return OracleVerificationReport(
            declaration_id=self.declaration_id,
            oracle_name=self.oracle_name,
            exact_viols=int(payload["exact_viols"]),
            payload=payload,
        )


__all__ = [
    "AdelicDualityHighRayOracle",
    "C_BL3",
    "FullDimPerturbedRayOracle",
    "LAM_BAL3",
    "run_adelic_duality_three_adic_bugeaud_laurent_and_high_ray_oracle",
    "run_full_dimension_perturbed_ray_and_shell_l2_oracle",
]

# APAF Bioinformatics | adelic_tree_three_adic_oracles.py | Approved | 2026-12-20
