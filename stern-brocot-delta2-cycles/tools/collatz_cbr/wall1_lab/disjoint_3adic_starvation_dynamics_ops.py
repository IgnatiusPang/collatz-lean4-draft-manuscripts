"""Zero-loop `#641` oracle and `3`-adic starvation dynamics microscope (`collatz-disjoint-set-lab`).

Strictly zero imperative loops (`for`/`while`), zero multi-clause comprehensions, Python `3.9.6`-safe,
and `HAS_NUMPY`-guarded. Does **not** modify or call `_exact_h1_stat`.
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


def _cycle_order_and_table_np(level_k: int) -> Tuple[object, int, int]:
    """Build doubling-cycle index array `cyc` for `R_k` mod `3^k` (NumPy fast path)."""
    pk = 3 ** level_k
    d_cyc = 2 * (3 ** (level_k - 1))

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
    if d_cyc <= w_len_cap:
        steps_d = int(math.ceil(math.log2(max(2, d_cyc))))
        bits = tuple(filter(lambda b: (d_cyc >> b) & 1, range(steps_d + 1)))
        pw2_arrs = reduce(
            lambda lst, _b: lst
            + (
                (
                    lst[-1][0] + lst[-1][1] * np.roll(lst[-1][0], -lst[-1][2]),
                    lst[-1][1] ** 2,
                    lst[-1][2] * 2,
                ),
            ),
            range(steps_d),
            ((c_cyc.copy(), w_even, 1),),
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
        x_true = s_sum * coeff

    g_new = np.zeros(pk, dtype=np.float64)
    g_new[cyc] = x_true
    return g_new, cyc


def closed_form_p3_stat_seed(c_offset: int, two_pow_alpha: Fraction) -> Dict[int, Fraction]:
    """Return exact closed-form level-`1` stationary eigenweight `g_0` on `R_1 = {1, 2}`."""
    g_lo = Fraction(2) / (two_pow_alpha + Fraction(1))
    g_hi = (Fraction(2) * two_pow_alpha) / (two_pow_alpha + Fraction(1))
    return {1: g_lo, 2: g_hi} if (c_offset % 3 == 1) else {1: g_hi, 2: g_lo}


def exact_p3_sibling_check(c_offset: int, r_val: int, a_exp: int) -> Dict[str, object]:
    """Verify `v_{a+2}(r) = 4 * v_a(r) + c` and `7c mod 9 -> 2c mod 9` escape."""
    num_a = (1 << a_exp) * r_val - c_offset
    if num_a % 3 != 0:
        return {"applicable": False}
    v_a = num_a // 3
    num_a2 = (1 << (a_exp + 2)) * r_val - c_offset
    v_a2 = num_a2 // 3
    escaped_ok = True
    if (v_a % 9) == ((7 * c_offset) % 9):
        escaped_ok = ((v_a2 % 9) == ((2 * c_offset) % 9)) and ((v_a2 % 9) != ((7 * c_offset) % 9))
    return {
        "applicable": True,
        "v_a_mod9": v_a % 9,
        "v_a2_mod9": v_a2 % 9,
        "exact_identity_ok": (num_a2 % 3 == 0) and (v_a2 == 4 * v_a + c_offset),
        "escaped_ok": escaped_ok,
    }


def _exact_oracle_641() -> Dict[str, object]:
    """Exact `Fraction` parity oracle for Lean `#641` (zero loops)."""
    # 1. Concrete closed-form p=3 stationary martingale conservation across s in {1, 2, 3/5}, c in {1, 2, 5, -1}.
    def _mart_case(case: Tuple[str, Fraction, Fraction, int]) -> Dict[str, object]:
        s_name, w_ev, w_od, c_val = case
        two_a = Fraction(1) / w_ev
        g0 = closed_form_p3_stat_seed(c_val, two_a)
        lam = w_od / (Fraction(3) * (Fraction(1) - w_ev))
        # Confirm exact base & level-2 cylinder conservation with true kirchhoffLamP 3 alpha.
        s2 = _exact_cycle_sum_step(3, c_val, 2, g0, w_ev, w_od)
        base_err = max(
            map(
                lambda u: abs((s2[u] + s2[u + 3] + s2[u + 6]) * Fraction(1, 3) - lam * g0[u]),
                (1, 2),
            )
        )
        h1_true = dict(map(lambda kv: (kv[0], kv[1] / lam), s2.items()))
        s3 = _exact_cycle_sum_step(3, c_val, 3, h1_true, w_ev, w_od)
        h2_true = dict(map(lambda kv: (kv[0], kv[1] / lam), s3.items()))
        lvl2_err = max(
            map(
                lambda u: abs(
                    (h2_true[u] + h2_true[u + 9] + h2_true[u + 18]) * Fraction(1, 3) - h1_true[u]
                ),
                _coprime_mod_p(3, 2),
            )
        )
        return {
            "s": s_name,
            "c": c_val,
            "g0_sum": str(g0[1] + g0[2]),
            "g0_1": str(g0[1]),
            "base_err": str(base_err),
            "lvl2_err": str(lvl2_err),
            "ok": (g0[1] + g0[2] == Fraction(2)) and (base_err == 0) and (lvl2_err == 0),
        }

    t2_35 = rational_pow_lower(2, 1, 3, 5)
    t3_35 = rational_pow_lower(3, 1, 3, 5)
    s_specs = (
        ("1", Fraction(1, 2), Fraction(3, 2)),
        ("2", Fraction(1, 4), Fraction(9, 4)),
        ("3/5", Fraction(1) / t2_35, t3_35 / t2_35),
    )
    mart_cases = tuple(
        map(
            lambda sc: (sc[0][0], sc[0][1], sc[0][2], sc[1]),
            reduce(
                lambda acc, sp: acc + tuple(map(lambda c_val: (sp, c_val), (1, 2, 5, -1))),
                s_specs,
                (),
            ),
        )
    )
    mart_rows = tuple(map(_mart_case, mart_cases))
    mart_all_ok = all(map(lambda r: bool(r["ok"]), mart_rows))

    # 2. Exact sibling identity v_{a+2} = 4 v_a + c & 7c -> 2c mod 9 escape.
    sib_cases = tuple(
        filter(
            lambda d: bool(d["applicable"]),
            map(
                lambda triple: exact_p3_sibling_check(triple[0], triple[1], triple[2]),
                reduce(
                    lambda acc, c_val: acc
                    + tuple(
                        map(
                            lambda ra: (c_val, ra[0], ra[1]),
                            reduce(
                                lambda a2, r_val: a2 + tuple(map(lambda ae: (r_val, ae), (1, 2, 3))),
                                range(1, 27),
                                (),
                            ),
                        )
                    ),
                    (1, 2, 5, -1),
                    (),
                ),
            ),
        )
    )
    sib_all_ok = all(map(lambda d: bool(d["exact_identity_ok"]) and bool(d["escaped_ok"]), sib_cases))

    return {
        "martingale_cases": list(mart_rows),
        "martingale_all_ok": mart_all_ok,
        "sibling_checked_count": len(sib_cases),
        "sibling_all_ok": sib_all_ok,
        "all_exact_ok": bool(mart_all_ok and sib_all_ok),
    }


def _to_base3_lsb(val: int, digits: int) -> str:
    _, s = reduce(
        lambda acc, _i: (acc[0] // 3, acc[1] + str(acc[0] % 3)),
        range(digits),
        (val, ""),
    )
    return s


def _periodic_mod_3pow(num: int, den: int, level_k: int) -> int:
    pk = 3 ** level_k
    inv_den = pow(den, -1, pk)
    return (num * inv_den) % pk


def _min_h_prefix_and_periodic_audit_np(s_exp: float = 1.0, max_m: int = 11) -> Dict[str, object]:
    """Track exact base-`3` LSB prefixes of `r_min(M)` vs `55/13` and `1/13`."""
    lam = _kirchhoff_lam(3, s_exp)

    def _build_step(acc: Tuple[object, ...], lvl: int) -> Tuple[object, ...]:
        g_next, _ = _t_lift_step_np(acc[-1], lvl, s_exp, w_len_cap=110)
        return acc + (g_next,)

    g0 = np.array([0.0, 1.0, 1.0], dtype=np.float64)
    gs = reduce(_build_step, range(2, max_m + 2), (None, g0))

    def _row(m_val: int) -> Dict[str, object]:
        lvl = m_val + 1
        pk = 3 ** lvl
        h_m = gs[lvl] / (lam ** m_val)
        live = np.where((np.arange(pk) % 3) != 0)[0]
        idx_min = int(live[int(np.argmin(h_m[live]))])
        h_min = float(h_m[idx_min])
        r_55_13 = _periodic_mod_3pow(55, 13, lvl)
        r_1_13 = _periodic_mod_3pow(1, 13, lvl)
        r_7_13 = _periodic_mod_3pow(7, 13, lvl)
        return {
            "m": m_val,
            "n_states": int(len(live)),
            "r_min": idx_min,
            "base3_lsb": _to_base3_lsb(idx_min, lvl),
            "matches_55_13": (idx_min == r_55_13),
            "h_min": round(h_min, 6),
            "m23_h_min": round((float(m_val) ** (2.0 / 3.0)) * h_min, 6),
            "h_55_13": round(float(h_m[r_55_13]), 6),
            "h_1_13": round(float(h_m[r_1_13]), 6),
            "h_7_13": round(float(h_m[r_7_13]), 6),
            "h_max": round(float(h_m[live].max()), 4),
        }

    rows = list(map(_row, range(1, max_m + 1)))
    return {"s": s_exp, "max_m": max_m, "rows": rows}


def _alpha_monotonicity_sweep_np(
    alphas: Sequence[float] = (0.50, 0.70, 0.80, 0.84, 0.85, 0.90, 0.95, 1.00),
    max_m: int = 8,
) -> Dict[str, object]:
    """Check whether `alpha -> min_h(M, alpha)` is monotonically decreasing on `[0.5, 1.0]`."""
    def _eval_alpha(s_exp: float) -> Tuple[float, Tuple[float, ...]]:
        lam = _kirchhoff_lam(3, s_exp)
        g0 = np.array([0.0, 1.0, 1.0], dtype=np.float64)
        gs = reduce(
            lambda acc, lvl: acc + (_t_lift_step_np(acc[-1], lvl, s_exp, w_len_cap=110)[0],),
            range(2, max_m + 2),
            (None, g0),
        )

        def _min_at(m_val: int) -> float:
            lvl = m_val + 1
            h_m = gs[lvl] / (lam ** m_val)
            live = (np.arange(3 ** lvl) % 3) != 0
            return float(h_m[live].min())

        return (s_exp, tuple(map(_min_at, range(1, max_m + 1))))

    grid = tuple(map(_eval_alpha, alphas))

    def _check_m(idx: int) -> Dict[str, object]:
        vals = tuple(map(lambda entry: entry[1][idx], grid))
        monotone_dec = all(map(lambda ab: ab[0] >= ab[1] - 1e-12, zip(vals, vals[1:])))
        return {
            "m": idx + 1,
            "monotone_decreasing": monotone_dec,
            "vals": dict(map(lambda sa: (f"s_{sa[0]:.2f}", round(sa[1][idx], 6)), grid)),
        }

    rows = list(map(_check_m, range(max_m)))
    return {
        "alphas": list(alphas),
        "max_m": max_m,
        "all_monotone_decreasing": all(map(lambda r: bool(r["monotone_decreasing"]), rows)),
        "rows": rows,
    }


def _hitting_time_survival_tail_np(level_b: int = 4, steps_t: int = 24, s_exp: float = 1.0) -> Dict[str, object]:
    """Compute exact normalised live-jump survival tail `P(tau_{h_B >= 1} > t | r_min)`."""
    lam = _kirchhoff_lam(3, s_exp)
    g0 = np.array([0.0, 1.0, 1.0], dtype=np.float64)
    gs = reduce(
        lambda acc, lvl: acc + (_t_lift_step_np(acc[-1], lvl, s_exp, w_len_cap=110)[0],),
        range(2, level_b + 3),
        (None, g0),
    )
    pk = 3 ** (level_b + 1)
    pm = pk // 3
    h_b = gs[level_b + 1] / (lam ** level_b)
    live = np.where((np.arange(pk) % 3) != 0)[0]
    r_min = int(live[int(np.argmin(h_b[live]))])
    bad_mask = np.zeros(pk, dtype=bool)
    bad_mask[live] = h_b[live] < 1.0
    w_ev = 2.0 ** (-s_exp)
    max_a = 24

    def _live_jumps(r_cur: int) -> Tuple[Tuple[int, float], ...]:
        raw = tuple(
            filter(
                lambda ap: ((ap[0] * r_cur - 1) % 3 == 0)
                and ((((ap[0] * r_cur - 1) // 3) % 3) != 0),
                map(lambda a: (1 << a, w_ev ** a), range(1, max_a + 1)),
            )
        )
        z_tot = sum(map(lambda ap: ap[1], raw))
        if z_tot <= 0.0:
            return ()
        return tuple(
            map(lambda ap: (((ap[0] * r_cur - 1) // 3) % pm, ap[1] / (3.0 * z_tot)), raw)
        )

    def _step_dist(
        state: Tuple[Dict[int, float], Tuple[Dict[str, float], ...]], t: int
    ) -> Tuple[Dict[int, float], Tuple[Dict[str, float], ...]]:
        dist, hist = state
        nxt_raw: Dict[int, float] = {}

        def _expand_r(kv: Tuple[int, float]) -> None:
            r_cur, prob = kv
            jumps = _live_jumps(r_cur)
            _ = tuple(
                map(
                    lambda jd: tuple(
                        map(
                            lambda dig: nxt_raw.__setitem__(
                                jd[0] + dig * pm,
                                nxt_raw.get(jd[0] + dig * pm, 0.0) + prob * jd[1],
                            )
                            if bad_mask[jd[0] + dig * pm]
                            else None,
                            (0, 1, 2),
                        )
                    ),
                    jumps,
                )
            )

        _ = tuple(map(_expand_r, dist.items()))
        surv = sum(nxt_raw.values())
        return (nxt_raw, hist + ({"t": t, "survival": round(surv, 6)},))

    _, hist = reduce(_step_dist, range(1, steps_t + 1), ({r_min: 1.0}, ()))
    return {
        "level_b": level_b,
        "r_min": r_min,
        "bad_set_frac": round(float(bad_mask[live].mean()), 6),
        "tail": list(hist),
    }


def _spike_capped_escape_sweep_np(
    max_b: int = 5,
    s_values: Sequence[float] = (0.84, 0.85, 0.90, 1.00),
    caps: Sequence[float] = (0.5, 0.8, 1.0, 1.25, 1.5, 2.0, 3.0),
) -> Dict[str, object]:
    """Measure best `min(h_B, C)` sub-solution `gamma_B^{1/B}` vs `1 / lambda_3(s)`."""
    inv_lam_084 = 1.0 / _kirchhoff_lam(3, 0.84)

    def _run_s(s_exp: float) -> Dict[str, object]:
        lam = _kirchhoff_lam(3, s_exp)
        inv_lam = 1.0 / lam
        g0 = np.array([0.0, 1.0, 1.0], dtype=np.float64)
        gs = reduce(
            lambda acc, lvl: acc + (_t_lift_step_np(acc[-1], lvl, s_exp, w_len_cap=110)[0],),
            range(2, 2 * max_b + 2),
            (None, g0),
        )

        def _eval_b(b_val: int) -> Dict[str, object]:
            lvl_b = 1 + b_val
            lvl_2b = 1 + 2 * b_val
            pk_b = 3 ** lvl_b
            h_b = gs[lvl_b] / (lam ** b_val)
            live_2b = np.where((np.arange(3 ** lvl_2b) % 3) != 0)[0]
            h_2b = gs[lvl_2b] / (lam ** (2 * b_val))
            raw_lb = float((h_2b[live_2b] / h_b[live_2b % pk_b]).min()) ** (1.0 / float(b_val))

            def _try_cap(c_cap: float) -> Tuple[float, float]:
                f_cap = np.minimum(h_b, c_cap)
                cur = reduce(
                    lambda arr, st: _t_lift_step_np(arr, lvl_b + st, s_exp, w_len_cap=110)[0],
                    range(1, b_val + 1),
                    f_cap,
                )
                ratio = float(((cur[live_2b] / (lam ** b_val)) / f_cap[live_2b % pk_b]).min())
                return (c_cap, ratio ** (1.0 / float(b_val)))

            cap_res = tuple(map(_try_cap, caps))
            best_cap, best_lb = max(cap_res, key=lambda kv: kv[1])
            return {
                "b": b_val,
                "raw_lb": round(raw_lb, 6),
                "best_cap": best_cap,
                "capped_lb": round(best_lb, 6),
                "gain_over_raw": round(best_lb - raw_lb, 6),
                "lam_times_capped": round(lam * best_lb, 6),
                "clears_1": bool(lam * best_lb > 1.0),
            }

        rows = list(map(_eval_b, range(1, max_b + 1)))
        max_capped = max(map(lambda r: float(r["capped_lb"]), rows))
        return {
            "s": s_exp,
            "lam": round(lam, 6),
            "inv_lam": round(inv_lam, 6),
            "rows": rows,
            "max_capped_lb": round(max_capped, 6),
            "any_clears_1": any(map(lambda r: bool(r["clears_1"]), rows)),
        }

    s_rows = list(map(_run_s, s_values))
    clears_084 = any(
        map(lambda sr: abs(float(sr["s"]) - 0.84) < 1e-9 and bool(sr["any_clears_1"]), s_rows)
    )
    return {
        "max_b": max_b,
        "inv_lam_084": round(inv_lam_084, 6),
        "clears_084_record": clears_084,
        "sweeps": s_rows,
    }


def _cycle_step_dense_np(g_prev: object, p: int, lvl: int, s_exp: float, n_terms: int) -> object:
    """Dense-indexed `klCycleSum` on `coprimeModP p lvl` (NumPy fast path, zero loops)."""
    pk, pm = p ** lvl, p ** (lvl - 1)
    n_k, inv2, w_ev, w_od = (p - 1) * pm, (pk + 1) // 2, 2.0 ** (-s_exp), (float(p) / 2.0) ** s_exp
    u_all = np.arange(1, pm, dtype=np.int64)
    u_live = u_all[(u_all % p) != 0]
    dest = ((p * u_live + 1) * inv2) % pk
    c_vec = np.zeros(n_k, dtype=np.float64)
    c_vec[dest - 1 - (dest // p)] = g_prev[u_live - 1 - (u_live // p)]
    r_all = np.arange(1, pk, dtype=np.int64)
    r_live = r_all[(r_all % p) != 0]
    coeff = (w_od / (1.0 - (w_ev ** n_k))) if n_k <= n_terms else w_od
    tot, _, _ = reduce(
        lambda a, _j: (a[0] + a[2] * c_vec[a[1] - 1 - (a[1] // p)], (2 * a[1]) % pk, a[2] * w_ev),
        range(min(n_k, n_terms)), (np.zeros(n_k, dtype=np.float64), r_live, 1.0),
    )
    return coeff * tot


def _orbit_shell_stats(p: int, lvl: int, s_exp: float, r_val: int, prev_h: object, prev_min: float, n_terms: int) -> Tuple[int, float, float]:
    """Return `(J_star, first_parent_ratio, avg_parent_ratio)` along doubling orbit of `r_val`."""
    pk, pm, w_ev = p ** lvl, p ** (lvl - 1), 2.0 ** (-s_exp)

    def _step(st: Tuple[int, int, float, float, float, float], j: int) -> Tuple[int, int, float, float, float, float]:
        cur, j_hit, wt, ws, num, fpr = st
        rem = (2 * cur - 1) % pk
        if (rem % p == 0) and (((rem // p) % p) != 0):
            u_par = (rem // p) % pm
            pr = float(prev_h[u_par - 1 - (u_par // p)]) / max(prev_min, 1e-300)
            return ((2 * cur) % pk, j if j_hit < 0 else j_hit, wt * w_ev, ws + wt, num + wt * pr, pr if j_hit < 0 else fpr)
        return ((2 * cur) % pk, j_hit, wt * w_ev, ws, num, fpr)

    _, j_hit, _, ws, num, fpr = reduce(_step, range(min((p - 1) * pm, n_terms)), (r_val, -1, 1.0, 0.0, 0.0, 0.0))
    return (j_hit, fpr, (num / ws) if ws > 0.0 else 0.0)


def _eval_four_regime_np(name: str, p: int, s_exp: float, max_m: int) -> Dict[str, object]:
    """Run Track A (`A1`-`A3`, `QA`) for one `(name, p, alpha, max_m)` regime."""
    lam, n_terms, p2 = _kirchhoff_lam(p, s_exp), (100 if s_exp >= 1.0 else 130), p * p
    h0 = np.ones(p - 1, dtype=np.float64)
    h1_vec = _cycle_step_dense_np(h0, p, 2, s_exp, n_terms) / lam

    def _step_m(state: Tuple[object, int, float, Tuple[Dict[str, object], ...]], m_val: int) -> Tuple[object, int, float, Tuple[Dict[str, object], ...]]:
        prev_h, prev_r, prev_min, rows = state
        lvl, pk = m_val + 1, p ** (m_val + 1)
        cur_h = h1_vec if m_val == 1 else (_cycle_step_dense_np(prev_h, p, lvl, s_exp, n_terms) / lam)
        r_all = np.arange(1, pk, dtype=np.int64)
        r_live = r_all[(r_all % p) != 0]
        idx_min = int(np.argmin(cur_h))
        r_star, min_h = int(r_live[idx_min]), float(cur_h[idx_min])
        j_star, fpr, apr = _orbit_shell_stats(p, lvl, s_exp, r_star, prev_h, prev_min, n_terms)
        r2 = r_star % p2
        stab = 0 if m_val == 1 else max(filter(lambda d: (r_star % (p ** d)) == (prev_r % (p ** d)), range(m_val + 1)), default=0)
        row: Dict[str, object] = {"M": m_val, "min_h": min_h, "min_h_root": min_h ** (1.0 / m_val), "r_star": r_star, "r_star_mod_p5": r_star % (p ** 5), "stable_digits": stab, "J_star": j_star, "W_star": round(float(h1_vec[r2 - 1 - (r2 // p)]), 8), "first_parent_ratio": round(fpr, 6), "avg_parent_ratio": round(apr, 6)}
        if m_val == max_m:
            bot_idx = np.argsort(cur_h)[:max(6, min(200, len(cur_h) // 100))]
            ws = np.array(tuple(map(lambda i: float(h1_vec[(int(r_live[i]) % p2) - 1 - ((int(r_live[i]) % p2) // p)]), bot_idx)), dtype=np.float64)
            prs = np.array(tuple(map(lambda i: _orbit_shell_stats(p, lvl, s_exp, int(r_live[i]), prev_h, prev_min, n_terms)[2], bot_idx)), dtype=np.float64)
            corr = float(np.corrcoef(ws, prs)[0, 1]) if (np.std(ws) > 1e-15 and np.std(prs) > 1e-15) else 0.0
            mw = prs[ws <= float(ws.min()) + 1e-12]
            row["a3_top"] = {"n_bot": int(len(bot_idx)), "corr_w_parent": round(corr, 6), "min_w_count": int(len(mw)), "min_w_mean_ratio": round(float(mw.mean()), 6), "min_w_min_ratio": round(float(mw.min()), 6)}
        return (cur_h, r_star, min_h, rows + (row,))

    _, _, _, raw_rows = reduce(_step_m, range(1, max_m + 1), (h0, -1, 1.0, ()))
    c_pairs = tuple(map(lambda i: (i + 1, (i + 2) * (1.0 - float(raw_rows[i + 1]["min_h"]) / max(float(raw_rows[i]["min_h"]), 1e-300))), range(len(raw_rows) - 1)))
    rows_out = list(map(lambda i: dict(raw_rows[i], C_M=round(c_pairs[i][1], 6) if i < len(c_pairs) else None), range(len(raw_rows))))
    win = tuple(filter(lambda mc: 6 <= mc[0] <= 13, c_pairs))
    slope = float(np.polyfit(tuple(map(lambda mc: float(mc[0]), win)), tuple(map(lambda mc: mc[1], win)), 1)[0]) if len(win) >= 2 else None
    c_max = max(map(lambda mc: mc[1], filter(lambda mc: mc[0] <= 13, c_pairs)), default=0.0)
    max_gt_3, slp_ge = (c_max > 3.0), (slope is not None and slope >= 0.05)
    return {"regime": name, "p": p, "alpha": s_exp, "lam": round(lam, 8), "max_m": max_m, "n_terms": n_terms, "rows": rows_out, "a3_summary": raw_rows[-1].get("a3_top"), "ka2": {"c_max_le13": round(c_max, 6), "slope_6_13": round(slope, 6) if slope is not None else None, "ka2_max_gt_3": bool(max_gt_3), "ka2_slope_ge_005": bool(slp_ge), "ka2_triggered": bool(max_gt_3 or slp_ge)}}


class StarvationDynamicsEngine(BaseDomainAnalyzer):
    """Unified zero-loop `#641` oracle and `3`-adic starvation dynamics microscope."""

    @property
    def domain_name(self) -> str:
        return "starvation_dynamics_641"

    def run_four_regime_min_h_starvation_audit(self, regimes: Optional[Sequence[Tuple[str, int, float, int]]] = None) -> Dict[str, object]:
        specs = tuple(regimes) if regimes is not None else (("p3_a1", 3, 1.0, 13), ("p5_twin", 5, 0.65091864, 8), ("p3_a2", 3, 2.0, 12), ("p5_a1", 5, 1.0, 8))
        if not HAS_NUMPY:
            return {"numpy_available": False, "regimes": list(map(lambda sp: {"regime": sp[0], "p": sp[1], "alpha": sp[2], "max_m": 1, "rows": [{"M": 1, "min_h": float(min(_exact_cycle_sum_step(sp[1], 1, 2, dict(map(lambda r: (r, Fraction(1)), _coprime_mod_p(sp[1], 1))), Fraction(1, 2), Fraction(sp[1], 2)).values())), "C_M": None}], "ka2": {"ka2_triggered": False}}, specs)), "collatz_conjecture_closed": False}
        return {"numpy_available": True, "regimes": list(map(lambda sp: _eval_four_regime_np(*sp), specs)), "collatz_conjecture_closed": False}

    def run_full_audit(self, max_m: int = 10, max_b: int = 4) -> Dict[str, object]:
        oracle = _exact_oracle_641()
        if not HAS_NUMPY:
            return {
                "verdict": "STDLIB_ORACLE_ONLY",
                "exact_oracle_641": oracle,
                "numpy_available": False,
                "collatz_conjecture_closed": False,
            }
        prefix = _min_h_prefix_and_periodic_audit_np(s_exp=1.0, max_m=max_m)
        mono = _alpha_monotonicity_sweep_np(max_m=min(max_m, 8))
        tail = _hitting_time_survival_tail_np(level_b=min(max_b, 4), steps_t=16, s_exp=1.0)
        capped = _spike_capped_escape_sweep_np(max_b=max_b)
        verdict = (
            "CAPPED_ESCAPE_CROSSES_084"
            if bool(capped["clears_084_record"])
            else "CAPPED_ESCAPE_STALLS_BELOW_084"
        )
        return {
            "verdict": verdict,
            "numpy_available": True,
            "exact_oracle_641": oracle,
            "prefix_audit": prefix,
            "alpha_monotonicity": mono,
            "survival_tail": tail,
            "capped_escape_sweep": capped,
            "collatz_conjecture_closed": False,
        }


__all__ = [
    "StarvationDynamicsEngine",
    "closed_form_p3_stat_seed",
    "exact_p3_sibling_check",
]

# APAF Bioinformatics | disjoint_3adic_starvation_dynamics_ops.py | Approved | 2026-12-24
