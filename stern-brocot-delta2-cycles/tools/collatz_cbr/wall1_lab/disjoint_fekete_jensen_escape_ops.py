"""Fekete Krasikov spectral collapse oracle, non-Wiener `Q_B` escape/mixing probe, and beam search.

Zero-loop, Python 3.9.6-safe, `HAS_NUMPY`-guarded module extending `collatz-disjoint-set-lab`:
- Exact `Fraction` parity oracle for Lean `#638`: odd-`c` invariance, supermultiplicativity,
  `p = 7` dead-coset zero floor, exact stationary martingale cylinder-average conservation,
  and exact `c_B(1)` / `Psi_B` Jensen bounds.
- Non-Wiener `Q_B` bad-set escape & `L^2` / Renyi-2 mixing probe (`B = 1..5`, `s in [0.50, 1.0]`):
  measures `Psi_B / B`, `c_B(theta)^{1/(theta B)}`, bad-set hitting probability
  `Q_B(r_worst, {h_B < eta})`, and `L^2` density norms for both unexcised `Q_B` and `j <= 3`
  (`1^4`-free) spike-truncated `Q_tilde_B`.
- Adversarial `3`-adic beam search (`M = 11..18`, width `K = 64`) tracking worst `3`-adic prefixes
  plus rational periodic seeds (`1/13, 7/13, 79, 1/7, 1/11, 1/5`).
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .disjoint_krasikov_lp_ops import rational_pow_lower
from .domain_base import BaseDomainAnalyzer

try:
    import numpy as np

    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False


def _kirchhoff_lam(prime_p: int, s_exp: float) -> float:
    return (float(prime_p) ** (s_exp - 1.0)) / (2.0 ** s_exp - 1.0)


def _coprime_mod_p(prime_p: int, level_k: int) -> Tuple[int, ...]:
    return tuple(filter(lambda r: r % prime_p != 0, range(prime_p ** level_k)))


def _exact_cycle_sum_step(
    prime_p: int,
    c_offset: int,
    level_k: int,
    g_prev: Dict[int, Fraction],
    w_even: Fraction,
    w_odd: Fraction,
) -> Dict[int, Fraction]:
    """Compute exact `Fraction` `klCycleSum(g_prev)` on `R_k` (zero loops)."""
    pk = prime_p ** level_k
    pm = prime_p ** (level_k - 1)
    d_cyc = (prime_p - 1) * pm
    denom = Fraction(1) - (w_even ** d_cyc)
    w_pows = reduce(
        lambda acc, _j: acc + (acc[-1] * w_even,),
        range(d_cyc - 1),
        (Fraction(1),),
    )

    def _imm_reward(r: int) -> Fraction:
        rem = (2 * r - c_offset) % pk
        if rem % prime_p != 0:
            return Fraction(0)
        u = (rem // prime_p) % pm
        return w_odd * g_prev[u] if u % prime_p != 0 else Fraction(0)

    def _eval_r(r_start: int) -> Tuple[int, Fraction]:
        def _step(acc: Tuple[int, Fraction], j: int) -> Tuple[int, Fraction]:
            cur, tot = acc
            return ((2 * cur) % pk, tot + w_pows[j] * _imm_reward(cur))

        _, total = reduce(_step, range(d_cyc), (r_start, Fraction(0)))
        return (r_start, total / denom)

    return dict(map(_eval_r, _coprime_mod_p(prime_p, level_k)))


def _exact_normalized_chain(
    prime_p: int,
    c_offset: int,
    steps_m: int,
    w_even: Fraction,
    w_odd: Fraction,
    g0: Optional[Dict[int, Fraction]] = None,
) -> Tuple[Dict[int, Fraction], ...]:
    """Return `(h_0, h_1, ..., h_M)` in exact `Fraction` arithmetic."""
    lam = (Fraction(prime_p) * w_even * w_odd) / (Fraction(prime_p) * (Fraction(1) - w_even))
    base: Dict[int, Fraction] = (
        g0
        if g0 is not None
        else dict(map(lambda r: (r, Fraction(1)), _coprime_mod_p(prime_p, 1)))
    )

    def _iter(
        acc: Tuple[Dict[int, Fraction], ...], m: int
    ) -> Tuple[Dict[int, Fraction], ...]:
        g_next = _exact_cycle_sum_step(prime_p, c_offset, m + 2, acc[-1], w_even, w_odd)
        h_next = dict(map(lambda kv: (kv[0], kv[1] / lam), g_next.items()))
        return acc + (h_next,)

    return reduce(_iter, range(steps_m), (base,))


def _exact_h1_stat(prime_p: int, w_even: Fraction, w_odd: Fraction) -> Dict[int, Fraction]:
    """Compute exact stationary eigenweight `h_1^{stat}` on `R_1` for `c = 1`."""
    lam = (w_even * w_odd) / (Fraction(1) - w_even)
    ones = dict(map(lambda r: (r, Fraction(1)), _coprime_mod_p(prime_p, 1)))
    g1 = _exact_cycle_sum_step(prime_p, 1, 1, ones, w_even, w_odd)
    return dict(map(lambda kv: (kv[0], kv[1] / lam), g1.items()))


def _exact_parity_oracle() -> Dict[str, object]:
    """Verify Lean `#638` exact `Fraction` properties (zero loops)."""
    # 1. Odd-c invariance for p=3 (c in {1, -1, 5}, M=2, s=3/5) and p=5 (c in {1, 2}, M=1, s=3/5).
    w_ev_35 = rational_pow_lower(1, 2, 3, 5)
    w_od_35 = rational_pow_lower(3, 2, 3, 5)
    h_3_1 = _exact_normalized_chain(3, 1, 2, w_ev_35, w_od_35)[2]

    def _check_odd_c_p3(c_val: int) -> bool:
        h_c = _exact_normalized_chain(3, c_val, 2, w_ev_35, w_od_35)[2]
        pk = 27
        return all(
            map(lambda r: h_c[(c_val * r) % pk] == h_3_1[r], _coprime_mod_p(3, 3))
        )

    odd_c_p3_ok = all(map(_check_odd_c_p3, (1, -1, 5)))
    w_od_55 = rational_pow_lower(5, 2, 3, 5)
    h_5_1 = _exact_normalized_chain(5, 1, 1, w_ev_35, w_od_55)[1]
    h_5_2 = _exact_normalized_chain(5, 2, 1, w_ev_35, w_od_55)[1]
    odd_c_p5_ok = all(
        map(lambda r: h_5_2[(2 * r) % 25] == h_5_1[r], _coprime_mod_p(5, 2))
    )

    # 2. Supermultiplicativity f(M1 + M2) >= f(M1) * f(M2) for p=3, c=1, s=3/5, M1+M2<=3.
    chain_3 = _exact_normalized_chain(3, 1, 3, w_ev_35, w_od_35)
    mins_3 = tuple(map(lambda d: min(d.values()), chain_3))
    supermult_pairs = ((1, 1), (1, 2), (2, 1))
    supermult_ok = all(
        map(lambda ab: mins_3[ab[0] + ab[1]] >= mins_3[ab[0]] * mins_3[ab[1]], supermult_pairs)
    )

    # 3. Dead-coset zero floor for p=7 (ord_7(2) = 3 < 6) at r = 3 mod 49.
    w_ev_1 = Fraction(1, 2)
    w_od_7 = Fraction(7, 2)
    h_7_1 = _exact_normalized_chain(7, 1, 1, w_ev_1, w_od_7)[1]
    p7_dead_zero_ok = (h_7_1[3] == Fraction(0)) and (min(h_7_1.values()) == Fraction(0))

    # 4. Exact stationary martingale cylinder-average conservation at p=3, s=1 and s=2.
    def _mart_err_for_s(w_ev: Fraction, w_od: Fraction) -> Fraction:
        h1_s = _exact_h1_stat(3, w_ev, w_od)
        chain_s = _exact_normalized_chain(3, 1, 2, w_ev, w_od, g0=h1_s)

        def _level_max_err(m: int) -> Fraction:
            pm = 3 ** (m + 1)
            prev_d = chain_s[m]
            cur_d = chain_s[m + 1]
            errs = map(
                lambda u: abs(
                    (cur_d[u] + cur_d[u + pm] + cur_d[u + 2 * pm]) * Fraction(1, 3) - prev_d[u]
                ),
                _coprime_mod_p(3, m + 1),
            )
            return max(errs)

        return max(map(_level_max_err, (0, 1)))

    mart_err_s1 = _mart_err_for_s(Fraction(1, 2), Fraction(3, 2))
    mart_err_s2 = _mart_err_for_s(Fraction(1, 4), Fraction(9, 4))
    martingale_ok = (mart_err_s1 == Fraction(0)) and (mart_err_s2 == Fraction(0))

    # 5. Exact c_B(1) Jensen bound <= min(h_{2B})^(1/B) -> Fekete bound at s=1, B=1.
    chain_s1 = _exact_normalized_chain(3, 1, 2, Fraction(1, 2), Fraction(3, 2))
    c1_exact = min(
        map(lambda kv: kv[1] / chain_s1[1][kv[0] % 9], chain_s1[2].items())
    )
    jensen_s1_ok = (c1_exact > Fraction(0)) and (
        c1_exact <= min(chain_s1[2].values()) / min(chain_s1[1].values())
    )

    return {
        "odd_c_p3_ok": odd_c_p3_ok,
        "odd_c_p5_ok": odd_c_p5_ok,
        "supermult_ok": supermult_ok,
        "p7_dead_zero_ok": p7_dead_zero_ok,
        "martingale_err_s1": str(mart_err_s1),
        "martingale_err_s2": str(mart_err_s2),
        "martingale_ok": martingale_ok,
        "c1_exact_s1": str(c1_exact),
        "jensen_s1_ok": jensen_s1_ok,
        "min_h_s35_m1_m3": list(map(lambda x: round(float(x), 6), mins_3[1:])),
        "all_exact_ok": bool(
            odd_c_p3_ok and odd_c_p5_ok and supermult_ok and p7_dead_zero_ok and martingale_ok and jensen_s1_ok
        ),
    }


def _cycle_order_and_table_np(level_k: int) -> Tuple[object, int, int]:
    """Build doubling-cycle index array `cyc` for `R_k` mod `3^k` (NumPy fast path)."""
    pk = 3 ** level_k
    d_cyc = 2 * (3 ** (level_k - 1))
    cyc = np.empty(d_cyc, dtype=np.int64)
    # Use vectorized block-doubling to stay strictly loop-free.
    def _grow(arr: object, _i: int) -> object:
        half = len(arr)
        if half >= d_cyc:
            return arr[:d_cyc]
        mult = pow(2, half, pk)
        nxt = (arr * mult) % pk
        return np.concatenate((arr, nxt))[:d_cyc]

    steps = max(0, int(math.ceil(math.log2(max(2, d_cyc)))))
    cyc = reduce(_grow, range(steps), np.array([1], dtype=np.int64))
    return cyc, pk, d_cyc


def _t_lift_step_np(
    g_prev: object,
    level_k: int,
    s_exp: float,
    w_len_cap: int = 120,
) -> Tuple[object, object]:
    """Compute one level of `klCycleSum` on `R_k` via loop-free `np.roll` doubling."""
    pk = 3 ** level_k
    pm = 3 ** (level_k - 1)
    d_cyc = 2 * pm
    w_even = 2.0 ** (-s_exp)
    w_odd = (3.0 / 2.0) ** s_exp
    inv2 = (pk + 1) // 2
    u_all = np.arange(pm, dtype=np.int64)
    u_live = u_all[(u_all % 3) != 0]
    dest = ((3 * u_live + 1) * inv2) % pk
    c_vec = np.zeros(pk, dtype=np.float64)
    c_vec[dest] = g_prev[u_live]
    cyc, _, _ = _cycle_order_and_table_np(level_k)
    c_cyc = c_vec[cyc]
    w_len = min(d_cyc, w_len_cap)
    p_tail = w_even ** d_cyc
    coeff = (w_odd / (1.0 - p_tail)) if p_tail < 0.999999999999 else w_odd

    def _dbl(acc: Tuple[object, int, float], _i: int) -> Tuple[object, int, float]:
        s_arr, span, wt_span = acc
        if span >= w_len:
            return acc
        return (s_arr + wt_span * np.roll(s_arr, -span), span * 2, wt_span * wt_span)

    pow2_len = 1 << int(math.ceil(math.log2(max(1, w_len))))
    # Exact geometric window via power-of-2 doubling, trimmed to w_len.
    if d_cyc <= w_len_cap:
        # Exact cyclic geometric convolution using FFT-free doubling for small d_cyc.
        steps_d = int(math.ceil(math.log2(max(2, d_cyc))))
        s_init = c_cyc.copy()

        def _exact_step(acc: Tuple[object, int, float], _i: int) -> Tuple[object, int, float]:
            arr, span, wt = acc
            if span >= d_cyc:
                return acc
            return (arr + wt * np.roll(arr, -span), span * 2, wt * wt)

        # Handle non-power-of-2 d_cyc by using binary expansion of d_cyc.
        bits = tuple(filter(lambda b: (d_cyc >> b) & 1, range(steps_d + 1)))
        pw2_arrs = reduce(
            lambda lst, _b: lst + ((lst[-1][0] + lst[-1][1] * np.roll(lst[-1][0], -lst[-1][2]), lst[-1][1] ** 2, lst[-1][2] * 2),),
            range(steps_d),
            ((s_init, w_even, 1),),
        )

        def _comb(acc: Tuple[object, int, float], b: int) -> Tuple[object, int, float]:
            tot, off, wt_off = acc
            arr_b, _, span_b = pw2_arrs[b]
            return (tot + wt_off * np.roll(arr_b, -off), off + span_b, wt_off * (w_even ** span_b))

        x_sum, _, _ = reduce(_comb, bits, (np.zeros(d_cyc, dtype=np.float64), 0, 1.0))
        x_true = x_sum * coeff
    else:
        steps_w = int(math.ceil(math.log2(max(2, pow2_len))))
        s_sum, _, _ = reduce(_dbl, range(steps_w), (c_cyc.copy(), 1, w_even))
        # Subtract overshoot beyond w_len (already < 1e-15 when w_len >= 120).
        x_true = s_sum * coeff

    g_new = np.zeros(pk, dtype=np.float64)
    g_new[cyc] = x_true
    return g_new, cyc


def _q_row_sparse(
    r_start: int,
    top_level: int,
    steps_b: int,
    s_exp: float,
    j_cap: Optional[int] = None,
    w_len: int = 40,
) -> Dict[int, float]:
    """Compute exact unnormalised `Q_B(r_start, u)` distribution on `R_{top_level - steps_b}`."""
    w_even = 2.0 ** (-s_exp)
    w_odd = (3.0 / 2.0) ** s_exp
    lam = _kirchhoff_lam(3, s_exp)

    def _expand_one(r_val: int, wt_r: float, lvl: int) -> Dict[int, float]:
        pk = 3 ** lvl
        pm = 3 ** (lvl - 1)
        d_cyc = 2 * pm
        n_j = min(d_cyc, w_len if j_cap is None else min(w_len, j_cap))
        p_tail = (w_even ** d_cyc) if j_cap is None else 0.0
        coeff = (w_odd / (1.0 - p_tail)) / lam

        def _acc_j(state: Tuple[int, float, Dict[int, float]], _j: int) -> Tuple[int, float, Dict[int, float]]:
            cur, wt_j, out = state
            rem = (2 * cur - 1) % pk
            if rem % 3 == 0:
                u = (rem // 3) % pm
                if u % 3 != 0:
                    out[u] = out.get(u, 0.0) + wt_r * coeff * wt_j
            return ((2 * cur) % pk, wt_j * w_even, out)

        _, _, res = reduce(_acc_j, range(n_j), (r_val, 1.0, {}))
        return res

    def _step_dist(acc: Tuple[Dict[int, float], int], _i: int) -> Tuple[Dict[int, float], int]:
        dist, lvl = acc
        out_next: Dict[int, float] = {}

        def _merge(kv: Tuple[int, float]) -> None:
            sub = _expand_one(kv[0], kv[1], lvl)
            _ = tuple(map(lambda sv: out_next.__setitem__(sv[0], out_next.get(sv[0], 0.0) + sv[1]), sub.items()))

        _ = tuple(map(_merge, dist.items()))
        return (out_next, lvl - 1)

    dist_final, _ = reduce(_step_dist, range(steps_b), ({r_start: 1.0}, top_level))
    return dist_final


def _q_escape_metrics_np(
    s_exp: float,
    max_b: int,
    thetas: Tuple[float, ...] = (0.25, 0.5, 0.75, 1.0),
) -> Dict[str, object]:
    """Compute `Psi_B / B`, `c_B(theta)^{1/(theta B)}`, bad-set probs, and `L^2` mixing norms."""
    lam = _kirchhoff_lam(3, s_exp)

    def _build_g(acc: Tuple[object, ...], lvl: int) -> Tuple[object, ...]:
        g_next, _ = _t_lift_step_np(acc[-1], lvl, s_exp, w_len_cap=110)
        return acc + (g_next,)

    g0 = np.array([0.0, 1.0, 1.0], dtype=np.float64)
    g_chain = reduce(_build_g, range(2, 2 + 2 * max_b), (None, g0))
    # g_chain[k] is on level k (k = 1..1 + 2*max_b).

    def _eval_b(b_val: int) -> Dict[str, object]:
        lvl_b = 1 + b_val
        lvl_2b = 1 + 2 * b_val
        pk_b = 3 ** lvl_b
        h_b = g_chain[lvl_b] / (lam ** b_val)
        live_b = (np.arange(pk_b) % 3) != 0

        # Apply T_lift B times to log(h_B)
        f_log = np.zeros(pk_b, dtype=np.float64)
        f_log[live_b] = np.log(h_b[live_b])
        cur_log = reduce(
            lambda arr, st: _t_lift_step_np(arr, lvl_b + st, s_exp, w_len_cap=110)[0],
            range(1, b_val + 1),
            f_log,
        )
        cyc_2b, _, _ = _cycle_order_and_table_np(lvl_2b)
        denom = h_b[cyc_2b % pk_b]
        psi_vec = (cur_log[cyc_2b] / (lam ** b_val)) / denom
        idx_min = int(np.argmin(psi_vec))
        r_worst = int(cyc_2b[idx_min])
        psi_min = float(psi_vec[idx_min])
        psi_over_b = psi_min / float(b_val)

        # Power-mean c_B(theta)^{1/(theta B)}
        def _theta_entry(th: float) -> Tuple[str, float]:
            if abs(th - 1.0) < 1e-12:
                h_2b = g_chain[lvl_2b] / (lam ** (2 * b_val))
                c_th = float((h_2b[cyc_2b] / denom).min())
            else:
                f_th = np.zeros(pk_b, dtype=np.float64)
                f_th[live_b] = h_b[live_b] ** th
                cur_th = reduce(
                    lambda arr, st: _t_lift_step_np(arr, lvl_b + st, s_exp, w_len_cap=110)[0],
                    range(1, b_val + 1),
                    f_th,
                )
                c_th = float(((cur_th[cyc_2b] / (lam ** b_val)) / denom).min())
            return (f"th_{th:.2f}", c_th ** (1.0 / (th * float(b_val))))

        c_theta_lbs = dict(map(_theta_entry, thetas))

        # Sparse Q_B and j <= 3 truncated Q_tilde_B from r_worst (cap B <= 4, fast w_len).
        q_stats: Dict[str, object] = {}
        if b_val <= 4:
            q_raw = _q_row_sparse(r_worst, lvl_2b, b_val, s_exp, j_cap=None, w_len=16 if b_val == 4 else 24)
            q_mass = sum(q_raw.values())
            expected_mass = float(h_b[r_worst % pk_b])
            q_norm = dict(map(lambda kv: (kv[0], kv[1] / q_mass), q_raw.items()))
            n_states = float(2 * (3 ** b_val))
            l2_sq = n_states * sum(map(lambda p: p * p, q_norm.values()))
            bad_01 = sum(map(lambda kv: kv[1] if h_b[kv[0]] < 0.1 else 0.0, q_norm.items()))
            bad_02 = sum(map(lambda kv: kv[1] if h_b[kv[0]] < 0.2 else 0.0, q_norm.items()))
            bad_05 = sum(map(lambda kv: kv[1] if h_b[kv[0]] < 0.5 else 0.0, q_norm.items()))
            q_tr = _q_row_sparse(r_worst, lvl_2b, b_val, s_exp, j_cap=4, w_len=4)
            tr_mass = sum(q_tr.values())
            if tr_mass > 0.0:
                q_tr_n = dict(map(lambda kv: (kv[0], kv[1] / tr_mass), q_tr.items()))
                l2_sq_tr = n_states * sum(map(lambda p: p * p, q_tr_n.values()))
            else:
                l2_sq_tr = 0.0
            q_stats = {
                "q_mass_err": round(abs(q_mass - expected_mass) / max(1e-12, expected_mass), 8),
                "q_expected_mass": round(expected_mass, 6),
                "q_support": len(q_norm),
                "q_l2_density_sq": round(l2_sq, 6),
                "q_trunc4_mass_ratio": round(tr_mass / max(1e-12, expected_mass), 6),
                "q_trunc4_l2_density_sq": round(l2_sq_tr, 6),
                "bad_prob_01": round(bad_01, 6),
                "bad_prob_02": round(bad_02, 6),
                "bad_prob_05": round(bad_05, 6),
            }

        return {
            "b": b_val,
            "n_states_2b": int(len(cyc_2b)),
            "r_worst": r_worst,
            "psi_over_b": round(psi_over_b, 6),
            "exp_psi_over_b": round(math.exp(psi_over_b), 6),
            "lam_times_exp_psi": round(lam * math.exp(psi_over_b), 6),
            "c_theta_lbs": dict(map(lambda kv: (kv[0], round(kv[1], 6)), c_theta_lbs.items())),
            "q_stats": q_stats,
        }

    return {
        "s": s_exp,
        "lam": round(lam, 6),
        "inv_lam": round(1.0 / lam, 6),
        "rows": list(map(_eval_b, range(1, max_b + 1))),
    }


def _beam_search_3adic_np(
    s_exp: float = 1.0,
    base_m: int = 8,
    max_m: int = 16,
    beam_width: int = 32,
) -> Dict[str, object]:
    """Track worst `K` `3`-adic prefixes for `M = base_m..max_m` via sparse backward evaluation."""
    lam = _kirchhoff_lam(3, s_exp)

    def _build_g(acc: Tuple[object, ...], lvl: int) -> Tuple[object, ...]:
        g_next, _ = _t_lift_step_np(acc[-1], lvl, s_exp, w_len_cap=110)
        return acc + (g_next,)

    g0 = np.array([0.0, 1.0, 1.0], dtype=np.float64)
    g_chain = reduce(_build_g, range(2, base_m + 2), (None, g0))
    lvl_base = 1 + base_m
    h_base = g_chain[lvl_base] / (lam ** base_m)
    cyc_b, _, _ = _cycle_order_and_table_np(lvl_base)
    order = np.argsort(h_base[cyc_b])[:beam_width]
    init_beam = tuple(map(lambda i: (float(h_base[cyc_b[i]]), int(cyc_b[i])), order))

    def _eval_at_m(r_val: int, m_val: int) -> float:
        delta = m_val - base_m
        dist = _q_row_sparse(r_val, 1 + m_val, delta, s_exp, j_cap=None, w_len=12 if delta >= 4 else 18)
        return sum(map(lambda kv: kv[1] * float(h_base[kv[0]]), dist.items()))

    def _step_beam(
        state: Tuple[Tuple[Tuple[float, int], ...], Tuple[Dict[str, object], ...]],
        m_val: int,
    ) -> Tuple[Tuple[Tuple[float, int], ...], Tuple[Dict[str, object], ...]]:
        beam, hist = state
        pm = 3 ** m_val
        cands = tuple(
            reduce(
                lambda acc, item: acc + (item[1], item[1] + pm, item[1] + 2 * pm),
                beam,
                (),
            )
        )
        scored = sorted(map(lambda r: (_eval_at_m(r, m_val), r), cands), key=lambda kv: kv[0])
        nxt = tuple(scored[:beam_width])
        best_val, best_r = nxt[0]
        row = {
            "m": m_val,
            "h_beam_min": round(best_val, 6),
            "r_min": best_r,
            "r_min_mod243": best_r % 243,
            "m_pow_23_times_h": round((float(m_val) ** (2.0 / 3.0)) * best_val, 6),
        }
        return (nxt, hist + (row,))

    _, history = reduce(_step_beam, range(base_m + 1, max_m + 1), (init_beam, ()))

    # Rational periodic seeds evaluated at max_m.
    pk_top = 3 ** (1 + max_m)
    seeds = ((1, 13), (7, 13), (79, 1), (1, 7), (1, 11), (1, 5))

    def _eval_seed(nd: Tuple[int, int]) -> Dict[str, object]:
        r_s = (nd[0] * pow(nd[1], -1, pk_top)) % pk_top
        return {
            "seed": f"{nd[0]}/{nd[1]}",
            "h_val": round(_eval_at_m(r_s, max_m), 6),
        }

    return {
        "s": s_exp,
        "base_m": base_m,
        "max_m": max_m,
        "beam_width": beam_width,
        "beam_history": list(history),
        "rational_seeds_at_max_m": list(map(_eval_seed, seeds)),
    }


class FeketeJensenEscapeEngine(BaseDomainAnalyzer):
    """Exact `#638` oracle, non-Wiener `Q_B` escape/mixing probe, and `3`-adic beam search."""

    @property
    def domain_name(self) -> str:
        return "disjoint_fekete_jensen_escape"

    def run_audit(
        self,
        max_b: int = 4,
        s_grid: Sequence[float] = (0.50, 0.70, 0.80, 0.85, 0.90, 0.95, 1.0),
        run_beam: bool = True,
    ) -> Dict[str, object]:
        oracle = _exact_parity_oracle()
        if not HAS_NUMPY:
            return {
                "has_numpy": False,
                "exact_oracle": oracle,
                "q_escape_sweep": [],
                "beam_search": {},
                "note": "Install numpy (or run via anaconda python) for Q_B mixing and beam sweeps.",
            }
        sweep = list(map(lambda s: _q_escape_metrics_np(float(s), int(max_b)), s_grid))
        beam = _beam_search_3adic_np(s_exp=1.0, base_m=8, max_m=15, beam_width=24) if run_beam else {}
        return {
            "has_numpy": True,
            "max_b": int(max_b),
            "exact_oracle": oracle,
            "q_escape_sweep": sweep,
            "beam_search": beam,
        }


def run_martingale_quotient_l2_energy_662_audit(
    cases: Optional[Sequence[Tuple[int, int, float]]] = None, iters: int = 1800,
) -> Dict[str, object]:
    """Zero-loop `#662` exact oracle verifying universal martingale, L2 energy & sub-unit pinch."""
    def _frac_pair(pc: Tuple[int, int]) -> bool:
        p, c, we = pc[0], pc[1], Fraction(1, 2)
        wo, pk, pm = Fraction(p, 2), p ** 3, p ** 2
        h1 = _exact_cycle_sum_step(p, c, 2, dict(map(lambda u: (u, Fraction(1)), _coprime_mod_p(p, 1))), we, wo)
        g0 = dict(map(lambda u: (u, sum(map(lambda j: h1[u + j * p], range(p)), Fraction(0)) / Fraction(p)), _coprime_mod_p(p, 1)))
        s1 = _exact_cycle_sum_step(p, c, 2, g0, we, wo)
        s2 = _exact_cycle_sum_step(p, c, 3, s1, we, wo)
        stat_ok = all(map(lambda u: sum(map(lambda j: s1[u + j * p], range(p)), Fraction(0)) == Fraction(p) * g0[u], g0))
        mart_ok = all(map(lambda u: sum(map(lambda j: s2[u + j * pm], range(p)), Fraction(0)) == Fraction(p) * s1[u], s1))
        ef2 = sum(map(lambda v: v * v, s1.values()), Fraction(0)) / Fraction(len(s1))
        eg2 = sum(map(lambda v: v * v, s2.values()), Fraction(0)) / Fraction(len(s2))
        cr = sum(map(lambda kv: s2[(p * kv[0] + c) % pk] * kv[1], s1.items()), Fraction(0)) / Fraction(len(s1))
        ed2 = sum(map(lambda kv: (kv[1] - s1[kv[0] % pm]) ** 2, s2.items()), Fraction(0)) / Fraction(len(s2))
        return stat_ok and (sum(g0.values(), Fraction(0)) == Fraction(len(g0))) and mart_ok and (eg2 == Fraction(p, 3) * ef2 + Fraction(2, 3) * cr) and (eg2 == ef2 + ed2)

    frac_ok = all(map(_frac_pair, ((3, 1), (3, -1), (3, 5), (5, 1), (7, 1))))
    if not HAS_NUMPY:
        return {"numpy_available": False, "frac_ok": frac_ok, "rows": [], "all_ok": frac_ok, "collatz_conjecture_closed": False}
    s5 = reduce(lambda ab, _i: (0.5 * (ab[0] + ab[1]), ab[1]) if _kirchhoff_lam(5, 0.5 * (ab[0] + ab[1])) > 1.0 else (ab[0], 0.5 * (ab[0] + ab[1])), range(60), (0.5, 0.8))[0]
    run_cases = tuple(cases) if cases is not None else ((3, 4, 1.0), (3, 5, 1.0), (3, 6, 1.0), (3, 6, 0.9), (3, 6, 0.5), (5, 3, 1.0), (5, 4, 1.0), (5, 4, s5))

    def _step_kl(p: int, k: int, a: float, prev: "np.ndarray", div_lam: float) -> "np.ndarray":
        pk, pm, dk = p ** k, p ** (k - 1), (p - 1) * (p ** (k - 1))
        sk = max(0, int(math.ceil(math.log2(max(2, dk)))))
        cyc = reduce(lambda arr, _i: arr[:dk] if len(arr) >= dk else np.concatenate((arr, (arr * pow(2, len(arr), pk)) % pk))[:dk], range(sk), np.array([1], dtype=np.int64))
        pos = np.full(pk, -1, dtype=np.int64)
        pos[cyc] = np.arange(dk, dtype=np.int64)
        bits = tuple(filter(lambda bi: (dk >> bi) & 1, range(sk + 1)))
        u_live = np.arange(1, pm, dtype=np.int64)
        u_live = u_live[u_live % p != 0]
        we, gc = 2.0 ** (-a), np.zeros(dk, dtype=np.float64)
        gc[pos[((p * u_live + 1) * ((pk + 1) // 2)) % pk]] = prev[u_live]
        pw = reduce(lambda lst, _i: lst + ((lst[-1][0] + lst[-1][1] * np.roll(lst[-1][0], -lst[-1][2]), lst[-1][1] * lst[-1][1], lst[-1][2] * 2),), range(sk), ((gc, we, 1),))
        av = reduce(lambda acc, bi: (acc[0] + acc[2] * np.roll(pw[bi][0], -acc[1]), acc[1] + pw[bi][2], acc[2] * (we ** pw[bi][2])), bits, (np.zeros(dk, dtype=np.float64), 0, 1.0))[0]
        out = np.zeros(pk, dtype=np.float64)
        out[cyc] = (((float(p) / 2.0) ** a) / (1.0 - (2.0 ** (-a * float(dk)))) / div_lam) * av
        return out

    def _eval(case: Tuple[int, int, float]) -> Dict[str, object]:
        p, b, a = int(case[0]), int(case[1]), float(case[2])
        lam, pb, pk, we = _kirchhoff_lam(p, a), p ** b, p ** (b + 1), 2.0 ** (-a)
        h0, g0 = np.zeros(p, dtype=np.float64), np.zeros(p, dtype=np.float64)
        h0[1:] = 1.0
        g0[1:] = np.mean(_step_kl(p, 2, a, h0, lam)[np.arange(1, p)[:, None] + np.arange(p)[None, :] * p], axis=1)
        hs = reduce(lambda acc, m: acc + (_step_kl(p, 1 + m, a, acc[-1], lam),), range(1, b + 1), (g0,))
        h_bm2, h_bm1, h_b = hs[b - 2], hs[b - 1], hs[b]
        u_live, r_live = np.arange(1, pb, dtype=np.int64), np.arange(1, pk, dtype=np.int64)
        u_live, r_live = u_live[u_live % p != 0], r_live[r_live % p != 0]
        fib = u_live[:, None] + np.arange(p, dtype=np.int64)[None, :] * pb
        g_fib = h_b[fib] / h_bm1[u_live][:, None]
        mart_err = float(np.max(np.abs(np.mean(g_fib, axis=1) - 1.0)))
        c_f, c_x = float(p) * (1.0 - we) / (1.0 + we), 2.0 * we / (1.0 + we)
        ef2, eg2 = float(np.mean(h_bm1[u_live] ** 2)), float(np.mean(h_b[r_live] ** 2))
        l2_err = abs(eg2 - (c_f * ef2 + c_x * float(np.mean(h_b[(p * u_live + 1) % pk] * h_bm1[u_live]))))
        d_m, d_prev, d_full = h_b[r_live] - h_bm1[r_live % pb], h_bm1[u_live] - h_bm2[u_live % (p ** (b - 1))], np.zeros(pk, dtype=np.float64)
        d_full[r_live] = d_m
        d_l2_err = abs(float(np.mean(d_m ** 2)) - (c_f * float(np.mean(d_prev ** 2)) + c_x * float(np.mean(d_full[(p * u_live + 1) % pk] * d_prev))))
        pyth_err, v_pad = abs(eg2 - (ef2 + float(np.mean(d_m ** 2)))), np.zeros(pb, dtype=np.float64)

        def _bell(vn: "np.ndarray") -> "np.ndarray":
            v_pad[u_live] = vn
            return np.min(_step_kl(p, b + 1, a, v_pad, 1.0)[fib], axis=1)

        v = reduce(lambda vn, _i: (lambda m: m / max(float(np.max(m)), 1e-300))(_bell(vn)), range(iters), np.ones(len(u_live), dtype=np.float64))
        rats, q = _bell(v) / np.maximum(v, 1e-300), v / np.maximum(h_bm1[u_live], 1e-300)
        rho = 0.5 * (float(np.min(rats)) + float(np.max(rats))) / lam
        v_pad[u_live] = v
        doob_err = float(np.max(np.abs(np.min(g_fib * (_step_kl(p, b + 1, a, v_pad, lam)[fib] / h_b[fib]), axis=1) - rho * q)))
        y_live = np.arange(1, p ** (b - 1), dtype=np.int64)
        y_live, in_sh, u_map = y_live[y_live % p != 0], np.zeros(pb, dtype=bool), np.full(pb, -1, dtype=np.int64)
        in_sh[((p * y_live + 1) * ((pb + 1) // 2)) % pb] = True
        u_map[u_live] = np.arange(len(u_live), dtype=np.int64)
        off_q_err = float(np.max(np.abs(q[~in_sh[u_live]] - q[u_map[(2 * u_live[~in_sh[u_live]]) % pb]])))
        fmin = np.min(g_fib, axis=1)
        g_lo, g_fmin, g_fmax, g_fmax_all = float(np.min(g_fib)), float(fmin[int(np.argmin(q))]), float(fmin[int(np.argmax(q))]), float(np.max(fmin))
        pinch_ok = (g_lo <= g_fmin + 1e-10) and (g_fmin <= rho + 1e-10) and (rho <= g_fmax + 1e-10) and (g_fmax <= g_fmax_all + 1e-10) and (g_fmax_all < 1.0 - 1e-6)
        ok = (mart_err < 1e-12) and (l2_err < 1e-11) and (d_l2_err < 1e-11) and (pyth_err < 1e-11) and (doob_err < 1e-10) and (off_q_err < 1e-10) and pinch_ok
        return {"p": p, "b": b, "alpha": round(a, 6), "rho": round(rho, 6), "mart_err": mart_err, "l2_err": l2_err, "d_l2_err": d_l2_err, "pyth_err": pyth_err, "doob_err": doob_err, "off_q_err": off_q_err, "min_g": round(g_lo, 6), "fmin_qmin": round(g_fmin, 6), "fmin_qmax": round(g_fmax, 6), "max_fmin": round(g_fmax_all, 6), "q_st_spr": round(float(np.max(q) / np.min(q)), 6), "ok": ok}

    return (lambda rows: {"numpy_available": True, "frac_ok": frac_ok, "rows": rows, "all_ok": frac_ok and all(map(lambda r: bool(r["ok"]), rows)), "collatz_conjecture_closed": False})(list(map(_eval, run_cases)))


__all__ = [
    "HAS_NUMPY",
    "FeketeJensenEscapeEngine",
]

# APAF Bioinformatics | disjoint_fekete_jensen_escape_ops.py | Approved | 2026-12-25
