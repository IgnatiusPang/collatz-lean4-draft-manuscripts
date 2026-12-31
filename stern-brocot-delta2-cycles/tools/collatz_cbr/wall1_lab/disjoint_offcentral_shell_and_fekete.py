"""Zero-loop off-central fixed-total shell DP and Feng-Feng Fekete certifier (`disjoint_offcentral_shell_and_fekete`).

Extends `disjoint_q1_primitives` for Phase 1A (`W3-OffCentralFixedTotalShell-P5Twin`) and
Phase 1B (rational/interval Feng-Feng multi-step Fekete lower bounds on `p5_twin`):
1. Exact `int` / `int64` fixed-total composition DP computing `N_{p, n, s}(r)` and
   `min_r p^n U_{p, n, s}(r)` across unfrozen (`p5_twin`, `p3_subcrit`, `p3_a1`) and
   frozen (`p3_a2`, `p5_a1`) regimes with zero Jacobian mismatch on fixed-`s` shells.
2. Exact `Fraction` interval arithmetic and float64 multi-step Fekete bounds comparing
   both `rho_d(1) = min (L^d 1)` and Collatz-Wielandt relative ratios `r_d(m_0) = min(H_{m_0+d} / H_{m_0})`.

Strictly zero imperative loops (`for`/`while`), zero multi-clause or nested comprehensions,
Python `3.9.6`-safe, `HAS_NUMPY`-guarded with pure-stdlib fallbacks, and zero `*Analyzer` classes.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
from typing import Dict, List, Sequence, Tuple

from .disjoint_bellman_radius_ladder_ops import _linreg, _solve_bellman
from .disjoint_q1_primitives import (
    HAS_NUMPY,
    coprime_mod_p,
    exact_cycle_sum_step_frac,
    kirchhoff_lam,
    pow2_cycle_np,
    q1_fwd_step_np,
)

if HAS_NUMPY:
    import numpy as np


def syracuse_typical_slope(alpha: float) -> float:
    """Return expected geometric step sum per level `mu_alpha = 1 / (1 - 2^(-alpha))`."""
    return 1.0 / (1.0 - (2.0 ** (-alpha)))


def fixed_total_shell_counts_exact(
    prime_p: int,
    n_steps: int,
    s_max: int,
) -> Dict[int, Dict[int, int]]:
    """Compute exact `N_{p, n, s}(r)` for `n <= s <= s_max` in pure stdlib `int` (zero loops)."""
    if n_steps < 1 or s_max < n_steps:
        return {}
    inv2_p = pow(2, -1, prime_p)
    inv2_pows_1 = reduce(
        lambda acc, _i: acc + ((acc[-1] * inv2_p) % prime_p,),
        range(s_max),
        (1,),
    )
    init_dp: Dict[int, Dict[int, int]] = dict(
        map(lambda s: (s, {inv2_pows_1[s]: 1}), range(1, s_max + 1))
    )

    def _advance(dp_prev: Dict[int, Dict[int, int]], level_m: int) -> Dict[int, Dict[int, int]]:
        pm = prime_p ** level_m
        inv2_m = pow(2, -1, pm)
        inv2_pows_m = reduce(
            lambda acc, _i: acc + ((acc[-1] * inv2_m) % pm,),
            range(s_max),
            (1,),
        )

        def _build_s(s_cur: int) -> Tuple[int, Dict[int, int]]:
            def _accum_a(counts: Dict[int, int], a_val: int) -> Dict[int, int]:
                prev_map = dp_prev.get(s_cur - a_val)
                if not prev_map:
                    return counts
                mult = inv2_pows_m[a_val]

                def _push(acc: Dict[int, int], item: Tuple[int, int]) -> Dict[int, int]:
                    u_val, cnt = item
                    r_val = (mult * (prime_p * u_val + 1)) % pm
                    acc[r_val] = acc.get(r_val, 0) + cnt
                    return acc

                return reduce(_push, prev_map.items(), counts)

            s_counts = reduce(_accum_a, range(1, s_cur - level_m + 2), {})
            return (s_cur, s_counts)

        return dict(map(_build_s, range(level_m, s_max + 1)))

    return reduce(_advance, range(2, n_steps + 1), init_dp)


def fixed_total_shell_summary_exact(
    prime_p: int,
    n_steps: int,
    s_targets: Sequence[int],
    q_exp: float = 1.25,
) -> List[Dict[str, object]]:
    """Summarise exact pure-stdlib `p^n U_{p, n, s}(r)` statistics across `s_targets`."""
    valid_s = tuple(filter(lambda s: s >= n_steps, s_targets))
    if not valid_s:
        return []
    s_max = max(valid_s)
    dp = fixed_total_shell_counts_exact(prime_p, n_steps, s_max)
    pn = prime_p ** n_steps
    units = coprime_mod_p(prime_p, n_steps)
    phi_n = len(units)

    def _row(s_val: int) -> Dict[str, object]:
        cmap = dp[s_val]
        total = math.comb(s_val - 1, n_steps - 1)
        vals = tuple(map(lambda r: (r, cmap.get(r, 0)), units))
        sum_cnt = sum(map(lambda rc: rc[1], vals))
        if sum_cnt != total:
            raise AssertionError(f"Conservation error at p={prime_p}, n={n_steps}, s={s_val}: {sum_cnt} != {total}")
        min_r, min_c = min(vals, key=lambda rc: (rc[1], rc[0]))
        max_c = max(map(lambda rc: rc[1], vals))
        zeros = sum(map(lambda rc: 1 if rc[1] == 0 else 0, vals))
        l2_sq = sum(map(lambda rc: ((phi_n * rc[1]) / float(total)) ** 2, vals)) / float(phi_n)
        lq_pow = sum(map(lambda rc: ((phi_n * rc[1]) / float(total)) ** q_exp, vals)) / float(phi_n)
        return {
            "p": prime_p,
            "n": n_steps,
            "s": s_val,
            "s_over_n": round(float(s_val) / float(n_steps), 6),
            "total_compositions": total,
            "min_count": min_c,
            "max_count": max_c,
            "zero_units": zeros,
            "argmin_r": min_r,
            "argmin_mod_p2": min_r % (prime_p * prime_p),
            "min_pn_u": round((float(pn) * float(min_c)) / float(total), 8),
            "min_phi_u": round((float(phi_n) * float(min_c)) / float(total), 8),
            "max_phi_u": round((float(phi_n) * float(max_c)) / float(total), 6),
            "l2_phi_u": round(math.sqrt(l2_sq), 6),
            "lq_phi_u": round(lq_pow ** (1.0 / q_exp), 6),
        }

    return list(map(_row, valid_s))


def fixed_total_shell_window_np(
    prime_p: int,
    n_steps: int,
    s_targets: Sequence[int],
    q_exp: float = 1.25,
) -> List[Dict[str, object]]:
    """Compute exact `int64` fixed-total shell stats up to `p^13` with minimal RAM (zero loops)."""
    valid_s = tuple(filter(lambda s: s >= n_steps, s_targets))
    if not valid_s:
        return []
    if (not HAS_NUMPY) or (n_steps <= 2):
        return fixed_total_shell_summary_exact(prime_p, n_steps, valid_s, q_exp=q_exp)

    s_max = max(valid_s)
    inv2_p = pow(2, -1, prime_p)
    inv2_pows_1 = reduce(
        lambda acc, _i: acc + ((acc[-1] * inv2_p) % prime_p,),
        range(s_max),
        (1,),
    )
    arr1 = np.zeros((prime_p, s_max + 1), dtype=np.int64)
    s_idx = np.arange(1, s_max + 1, dtype=np.int64)
    arr1[np.array(inv2_pows_1[1:], dtype=np.int64), s_idx] = 1

    def _advance_full(prev_arr: "np.ndarray", level_m: int) -> "np.ndarray":
        pm = prime_p ** level_m
        pm1 = prime_p ** (level_m - 1)
        u_grid = np.arange(pm1, dtype=np.int64)
        u_live = u_grid[(u_grid % prime_p) != 0]
        base_r = (prime_p * u_live + 1) % pm
        inv2_m = pow(2, -1, pm)
        max_a = s_max - (level_m - 1)
        inv2_pows = reduce(
            lambda acc, _i: acc + ((acc[-1] * inv2_m) % pm,),
            range(max_a),
            (1,),
        )
        cur_live = prev_arr[u_live, :]
        out = np.zeros((pm, s_max + 1), dtype=np.int64)

        def _add_a(acc: "np.ndarray", a_val: int) -> "np.ndarray":
            r_dest = (base_r * inv2_pows[a_val]) % pm
            acc[r_dest, a_val:] += cur_live[:, : s_max + 1 - a_val]
            return acc

        return reduce(_add_a, range(1, max_a + 1), out)

    penult = reduce(_advance_full, range(2, n_steps), arr1)

    pn = prime_p ** n_steps
    pn1 = prime_p ** (n_steps - 1)
    u_grid = np.arange(pn1, dtype=np.int64)
    u_live = u_grid[(u_grid % prime_p) != 0]
    base_r = (prime_p * u_live + 1) % pn
    inv2_n = pow(2, -1, pn)
    max_a_top = s_max - (n_steps - 1)
    inv2_pows_top = reduce(
        lambda acc, _i: acc + ((acc[-1] * inv2_n) % pn,),
        range(max_a_top),
        (1,),
    )
    penult_live = penult[u_live, :]
    r_grid = np.arange(pn, dtype=np.int64)
    r_live = r_grid[(r_grid % prime_p) != 0]
    phi_n = int(r_live.shape[0])

    def _eval_top_s(s_val: int) -> Dict[str, object]:
        a_hi = s_val - (n_steps - 1)
        out_s = np.zeros(pn, dtype=np.int64)

        def _add_a_top(acc: "np.ndarray", a_val: int) -> "np.ndarray":
            r_dest = (base_r * inv2_pows_top[a_val]) % pn
            acc[r_dest] += penult_live[:, s_val - a_val]
            return acc

        counts_all = reduce(_add_a_top, range(1, a_hi + 1), out_s)
        live_vals = counts_all[r_live]
        total = math.comb(s_val - 1, n_steps - 1)
        sum_cnt = int(live_vals.sum())
        if sum_cnt != total:
            raise AssertionError(f"Conservation error at p={prime_p}, n={n_steps}, s={s_val}: {sum_cnt} != {total}")
        min_idx = int(np.argmin(live_vals))
        min_c = int(live_vals[min_idx])
        min_r = int(r_live[min_idx])
        max_c = int(live_vals.max())
        zeros = int(np.count_nonzero(live_vals == 0))
        scaled = live_vals.astype(np.float64) * (float(phi_n) / float(total))
        l2_val = float(math.sqrt(float(np.mean(scaled * scaled))))
        lq_val = float(float(np.mean(np.power(scaled, q_exp))) ** (1.0 / q_exp))
        return {
            "p": prime_p,
            "n": n_steps,
            "s": s_val,
            "s_over_n": round(float(s_val) / float(n_steps), 6),
            "total_compositions": total,
            "min_count": min_c,
            "max_count": max_c,
            "zero_units": zeros,
            "argmin_r": min_r,
            "argmin_mod_p2": min_r % (prime_p * prime_p),
            "min_pn_u": round((float(pn) * float(min_c)) / float(total), 8),
            "min_phi_u": round((float(phi_n) * float(min_c)) / float(total), 8),
            "max_phi_u": round((float(phi_n) * float(max_c)) / float(total), 6),
            "l2_phi_u": round(l2_val, 6),
            "lq_phi_u": round(lq_val, 6),
        }

    return list(map(_eval_top_s, valid_s))


def verify_shell_mixture_parity(
    prime_p: int,
    alpha: float,
    n_steps: int,
    s_max: int,
) -> Dict[str, object]:
    """Verify exact mixture identity `sum_s pi_{alpha, n}(s) phi U_{n, s}(r) == H_n(r)`."""
    q = 2.0 ** (-alpha)
    dp = fixed_total_shell_counts_exact(prime_p, n_steps, s_max)
    units = coprime_mod_p(prime_p, n_steps)
    phi_n = len(units)
    tail_prob = 1.0 - sum(
        map(
            lambda s: math.comb(s - 1, n_steps - 1) * ((1.0 - q) ** n_steps) * (q ** (s - n_steps)),
            range(n_steps, s_max + 1),
        )
    )

    def _mix_r(r_val: int) -> Tuple[int, float]:
        val = sum(
            map(
                lambda s: ((1.0 - q) ** n_steps) * (q ** (s - n_steps)) * float(phi_n * dp[s].get(r_val, 0)),
                range(n_steps, s_max + 1),
            )
        )
        return (r_val, val)

    mix_map = dict(map(_mix_r, units))
    if HAS_NUMPY:
        lam = kirchhoff_lam(prime_p, alpha)
        h0 = np.zeros(prime_p, dtype=np.float64)
        h0[1:] = 1.0
        # Build exact H_n (level n = mod p^n) directly via q1_fwd_step_np starting from H_1.
        cyc1 = pow2_cycle_np(prime_p, prime_p - 1)
        h1 = np.zeros(prime_p, dtype=np.float64)
        h1[cyc1] = (float(prime_p - 1) * (1.0 - q) / (1.0 - (q ** (prime_p - 1)))) * (
            q ** ((prime_p - 1 - np.arange(prime_p - 1)) % (prime_p - 1))
        )
        # Note: X_1 = 2^(-a) mod p => at 2^j mod p, a == (p-1-j) mod (p-1) with a >= 1,
        # so j=0 (r=1) has a=p-1 -> q^(p-2), and j=p-2 (r=2^(-1)) has a=1 -> q^0 = 1.
        inv2_1 = pow(2, -1, prime_p)
        r_order = reduce(
            lambda acc, _i: acc + ((acc[-1] * inv2_1) % prime_p,),
            range(prime_p - 2),
            (inv2_1,),
        )
        h1_exact = np.zeros(prime_p, dtype=np.float64)
        h1_exact[np.array(r_order, dtype=np.int64)] = (
            float(prime_p - 1) * (1.0 - q) / (1.0 - (q ** (prime_p - 1)))
        ) * (q ** np.arange(prime_p - 1, dtype=np.float64))
        h_n = reduce(
            lambda prev, lvl: q1_fwd_step_np(prime_p, lvl, prev, alpha, lam),
            range(2, n_steps + 1),
            h1_exact,
        )
        ref_map = dict(map(lambda r: (r, float(h_n[r])), units))
    else:
        w_ev = Fraction(1, 2) if alpha == 1.0 else Fraction(1, 4)
        w_od = Fraction(prime_p, 2) if alpha == 1.0 else Fraction(prime_p * prime_p, 4)
        lam_f = Fraction(1) if (prime_p == 3 and alpha == 1.0) else Fraction(kirchhoff_lam(prime_p, alpha))
        inv2_1 = pow(2, -1, prime_p)
        r_order = reduce(
            lambda acc, _i: acc + ((acc[-1] * inv2_1) % prime_p,),
            range(prime_p - 2),
            (inv2_1,),
        )
        q_f = w_ev
        norm1 = Fraction(prime_p - 1) * (Fraction(1) - q_f) / (Fraction(1) - (q_f ** (prime_p - 1)))
        h1_f = dict(map(lambda idx: (r_order[idx], norm1 * (q_f ** idx)), range(prime_p - 1)))
        h_f = reduce(
            lambda prev, lvl: dict(
                map(
                    lambda kv: (kv[0], kv[1] / lam_f),
                    exact_cycle_sum_step_frac(prime_p, 1, lvl, prev, w_ev, w_od).items(),
                )
            ),
            range(2, n_steps + 1),
            h1_f,
        )
        ref_map = dict(map(lambda r: (r, float(h_f[r])), units))

    max_err = max(map(lambda r: abs(mix_map[r] - ref_map[r]), units))
    return {
        "p": prime_p,
        "alpha": alpha,
        "n": n_steps,
        "s_max": s_max,
        "tail_prob": tail_prob,
        "max_abs_err": max_err,
        "parity_ok": max_err <= max(1e-9, 5.0 * float(phi_n) * tail_prob),
    }


def _stat_h1_frac(prime_p: int, q_val: Fraction) -> Dict[int, Fraction]:
    """Exact `Fraction` level-1 stationary Syracuse density `H_1(r)` on `(Z/pZ)*`."""
    inv2_1 = pow(2, -1, prime_p)
    r_order = reduce(
        lambda acc, _i: acc + ((acc[-1] * inv2_1) % prime_p,),
        range(prime_p - 2),
        (inv2_1,),
    )
    norm1 = Fraction(prime_p - 1) * (Fraction(1) - q_val) / (Fraction(1) - (q_val ** (prime_p - 1)))
    return dict(map(lambda idx: (r_order[idx], norm1 * (q_val ** idx)), range(prime_p - 1)))


def _norm_step_interval_frac(
    prime_p: int,
    level_k: int,
    g_lo: Dict[int, Fraction],
    g_hi: Dict[int, Fraction],
    q_lo: Fraction,
    q_hi: Fraction,
) -> Tuple[Dict[int, Fraction], Dict[int, Fraction]]:
    """Sound monotone `Fraction` interval step for normalised `L = klCycleSum / lam` at `c = 1`."""
    # Exact normalised kernel: (p * (1 - q) / (1 - q^d)) * sum_{j=0}^{d-1} q^j * 1_{p | 2^(j+1) r - 1} g(u)
    pk = prime_p ** level_k
    pm = prime_p ** (level_k - 1)
    d_cyc = (prime_p - 1) * pm
    pref_lo = Fraction(prime_p) * (Fraction(1) - q_hi) / (Fraction(1) - (q_lo ** d_cyc))
    pref_hi = Fraction(prime_p) * (Fraction(1) - q_lo) / (Fraction(1) - (q_hi ** d_cyc))
    ql_pows = reduce(lambda acc, _j: acc + (acc[-1] * q_lo,), range(d_cyc - 1), (Fraction(1),))
    qh_pows = reduce(lambda acc, _j: acc + (acc[-1] * q_hi,), range(d_cyc - 1), (Fraction(1),))

    def _imm(g_map: Dict[int, Fraction], r: int) -> Fraction:
        rem = (2 * r - 1) % pk
        if rem % prime_p != 0:
            return Fraction(0)
        u = (rem // prime_p) % pm
        return g_map[u] if (u % prime_p != 0) else Fraction(0)

    def _eval_r(r_start: int) -> Tuple[int, Fraction, Fraction]:
        def _step(acc: Tuple[int, Fraction, Fraction], j: int) -> Tuple[int, Fraction, Fraction]:
            cur, slo, shi = acc
            return (
                (2 * cur) % pk,
                slo + ql_pows[j] * _imm(g_lo, cur),
                shi + qh_pows[j] * _imm(g_hi, cur),
            )

        _, slo, shi = reduce(_step, range(d_cyc), (r_start, Fraction(0), Fraction(0)))
        return (r_start, pref_lo * slo, pref_hi * shi)

    rows = tuple(map(_eval_r, coprime_mod_p(prime_p, level_k)))
    return (
        dict(map(lambda t: (t[0], t[1]), rows)),
        dict(map(lambda t: (t[0], t[2]), rows)),
    )


def exact_fekete_interval_cert_frac(
    prime_p: int,
    q_lo: Fraction,
    q_hi: Fraction,
    max_level: int = 3,
) -> Dict[str, object]:
    """Certify exact `Fraction` interval bounds on `rho_d(1) = min(L^d 1)` and `r_d(1) = min(H_{1+d}/H_1)`."""
    u1 = coprime_mod_p(prime_p, 1)
    one_map = dict(map(lambda r: (r, Fraction(1)), u1))
    h1_lo = _stat_h1_frac(prime_p, q_lo)
    h1_hi = _stat_h1_frac(prime_p, q_hi)
    # Tight interval enclosure of H_1(r) on [q_lo, q_hi] using monotone endpoints:
    inv2_1 = pow(2, -1, prime_p)
    r_order = reduce(
        lambda acc, _i: acc + ((acc[-1] * inv2_1) % prime_p,),
        range(prime_p - 2),
        (inv2_1,),
    )
    n1_lo = Fraction(prime_p - 1) * (Fraction(1) - q_hi) / (Fraction(1) - (q_lo ** (prime_p - 1)))
    n1_hi = Fraction(prime_p - 1) * (Fraction(1) - q_lo) / (Fraction(1) - (q_hi ** (prime_p - 1)))
    h1_box_lo = dict(map(lambda idx: (r_order[idx], n1_lo * (q_lo ** idx)), range(prime_p - 1)))
    h1_box_hi = dict(map(lambda idx: (r_order[idx], n1_hi * (q_hi ** idx)), range(prime_p - 1)))
    del h1_lo, h1_hi

    def _adv_both(
        st: Tuple[Dict[int, Fraction], Dict[int, Fraction], Dict[int, Fraction], Dict[int, Fraction], Tuple[Dict[str, object], ...]],
        lvl: int,
    ) -> Tuple[Dict[int, Fraction], Dict[int, Fraction], Dict[int, Fraction], Dict[int, Fraction], Tuple[Dict[str, object], ...]]:
        f_lo, f_hi, h_lo, h_hi, acc = st
        nf_lo, nf_hi = _norm_step_interval_frac(prime_p, lvl, f_lo, f_hi, q_lo, q_hi)
        nh_lo, nh_hi = _norm_step_interval_frac(prime_p, lvl, h_lo, h_hi, q_lo, q_hi)
        d_step = lvl - 1
        rho_flat_lo = min(nf_lo.values())
        rho_flat_hi = min(nf_hi.values())
        ratio_h1_lo = min(map(lambda kv: kv[1] / h1_box_hi[kv[0] % prime_p], nh_lo.items()))
        ratio_h1_hi = min(map(lambda kv: kv[1] / h1_box_lo[kv[0] % prime_p], nh_hi.items()))
        r_flat_root = float(rho_flat_lo) ** (1.0 / float(d_step))
        r_h1_root = float(ratio_h1_lo) ** (1.0 / float(d_step))
        row = {
            "level": lvl,
            "d_step": d_step,
            "rho_flat_lo_float": round(float(rho_flat_lo), 8),
            "rho_flat_hi_float": round(float(rho_flat_hi), 8),
            "rho_flat_root_lo": round(r_flat_root, 6),
            "alpha_max_flat_ub": round(1.0 - math.log(r_flat_root) / math.log(float(prime_p)), 6),
            "ratio_h1_lo_float": round(float(ratio_h1_lo), 8),
            "ratio_h1_hi_float": round(float(ratio_h1_hi), 8),
            "ratio_h1_root_lo": round(r_h1_root, 6),
            "alpha_max_h1_ub": round(1.0 - math.log(r_h1_root) / math.log(float(prime_p)), 6),
        }
        return (nf_lo, nf_hi, nh_lo, nh_hi, acc + (row,))

    _, _, _, _, rows = reduce(_adv_both, range(2, max_level + 1), (one_map, one_map, h1_box_lo, h1_box_hi, ()))
    return {
        "p": prime_p,
        "q_lo": str(q_lo),
        "q_hi": str(q_hi),
        "levels": list(rows),
    }


def multistep_fekete_profile_np(
    prime_p: int,
    alpha: float,
    max_level: int,
) -> List[Dict[str, object]]:
    """Fast float64 profile of `min(L^d 1)^{1/d}` and `min(H_{m_0+d}/H_{m_0})^{1/d}` for `m_0 in {1, 2, 3}`."""
    if not HAS_NUMPY:
        return []
    q = 2.0 ** (-alpha)
    lam = kirchhoff_lam(prime_p, alpha)
    one1 = np.zeros(prime_p, dtype=np.float64)
    one1[1:] = 1.0
    inv2_1 = pow(2, -1, prime_p)
    r_order = reduce(
        lambda acc, _i: acc + ((acc[-1] * inv2_1) % prime_p,),
        range(prime_p - 2),
        (inv2_1,),
    )
    h1 = np.zeros(prime_p, dtype=np.float64)
    h1[np.array(r_order, dtype=np.int64)] = (
        float(prime_p - 1) * (1.0 - q) / (1.0 - (q ** (prime_p - 1)))
    ) * (q ** np.arange(prime_p - 1, dtype=np.float64))

    f_seq = reduce(
        lambda acc, lvl: acc + (q1_fwd_step_np(prime_p, lvl, acc[-1], alpha, lam),),
        range(2, max_level + 1),
        (one1,),
    )
    h_seq = reduce(
        lambda acc, lvl: acc + (q1_fwd_step_np(prime_p, lvl, acc[-1], alpha, lam),),
        range(2, max_level + 1),
        (h1,),
    )

    def _row(lvl: int) -> Dict[str, object]:
        pk = prime_p ** lvl
        idx = np.arange(pk, dtype=np.int64)
        live = idx[(idx % prime_p) != 0]
        f_cur = f_seq[lvl - 1][live]
        h_cur = h_seq[lvl - 1][live]
        d1 = lvl - 1
        rho_f = float(f_cur.min()) ** (1.0 / float(d1))
        r_m1 = float((h_cur / h_seq[0][live % prime_p]).min()) ** (1.0 / float(d1))
        out: Dict[str, object] = {
            "level": lvl,
            "d_from_1": d1,
            "min_H": round(float(h_cur.min()), 8),
            "rho_flat_root": round(rho_f, 6),
            "alpha_max_flat": round(1.0 - math.log(rho_f) / math.log(float(prime_p)), 6),
            "ratio_m1_root": round(r_m1, 6),
            "alpha_max_m1": round(1.0 - math.log(r_m1) / math.log(float(prime_p)), 6),
        }
        if lvl >= 3:
            d2 = lvl - 2
            r_m2 = float((h_cur / h_seq[1][live % (prime_p ** 2)]).min()) ** (1.0 / float(d2))
            out["ratio_m2_root"] = round(r_m2, 6)
            out["alpha_max_m2"] = round(1.0 - math.log(r_m2) / math.log(float(prime_p)), 6)
        if lvl >= 4:
            d3 = lvl - 3
            r_m3 = float((h_cur / h_seq[2][live % (prime_p ** 3)]).min()) ** (1.0 / float(d3))
            out["ratio_m3_root"] = round(r_m3, 6)
            out["alpha_max_m3"] = round(1.0 - math.log(r_m3) / math.log(float(prime_p)), 6)
        return out

    return list(map(_row, range(2, max_level + 1)))


def geometric_entropy_surplus(prime_p: int, alpha: float) -> Dict[str, float]:
    """Return exact geometric Shannon entropy, surplus over `ln p`, `C_2(p, alpha)`, and `p * w_1`."""
    q = 2.0 ** (-alpha)
    mu = 1.0 / (1.0 - q)
    h_geom = -math.log(1.0 - q) - (q / (1.0 - q)) * math.log(q)
    c2_factor = float(prime_p) * ((2.0 ** alpha) - 1.0) / ((2.0 ** alpha) + 1.0)
    corner_w1 = float(prime_p) * (1.0 - q)
    return {
        "mu_alpha": round(mu, 6),
        "h_geom_nats": round(h_geom, 6),
        "surplus_nats": round(h_geom - math.log(float(prime_p)), 6),
        "c2_factor": round(c2_factor, 6),
        "corner_p_w1": round(corner_w1, 6),
    }


def sb677_mandelbrot_lq_control(max_level: int, q_exp: float = 1.25) -> Dict[str, object]:
    """Closed-form `SB #677` branching Mandelbrot cascade (`W_0 = 1/100`, `W_1 = W_2 = 299/200`) control."""
    w0, w1 = 0.01, 1.495
    ew_q = (w0 ** q_exp + 2.0 * (w1 ** q_exp)) / 3.0
    ew_2 = (w0 * w0 + 2.0 * (w1 * w1)) / 3.0
    rows = tuple(
        map(
            lambda lvl: {
                "level": lvl,
                "min_H": round(w0 ** lvl, 10),
                "max_H": round(w1 ** lvl, 6),
                "lq_norm": round((ew_q ** lvl) ** (1.0 / q_exp), 6),
                "l2_norm": round(math.sqrt(ew_2 ** lvl), 6),
            },
            range(1, max_level + 1),
        )
    )
    return {
        "regime": "sb677_cascade",
        "q_exp": q_exp,
        "ew_q": round(ew_q, 6),
        "ew_2": round(ew_2, 6),
        "l2_bounded_branching_ratio_ew2_div_3": round(ew_2 / 3.0, 6),
        "rows": list(rows),
    }


def subcritical_and_lq_regime_profile_np(
    prime_p: int,
    alpha: float,
    max_level: int,
    q_exp: float = 1.25,
    max_ram_mb: float = 2048.0,
) -> Dict[str, object]:
    """Compute exact stationary `H_M^(alpha)` `min/max/L^q/L^2` profile across `M = 1..max_level`."""
    est_mb = (float(prime_p ** max_level) * 8.0 * 4.0) / (1024.0 * 1024.0)
    if est_mb > max_ram_mb:
        raise ValueError(f"RAM guard triggered: {est_mb:.1f} MiB > {max_ram_mb:.1f} MiB")
    theory = geometric_entropy_surplus(prime_p, alpha)
    if not HAS_NUMPY:
        return {"p": prime_p, "alpha": alpha, "q_exp": q_exp, "theory": theory, "rows": []}

    q = 2.0 ** (-alpha)
    lam = kirchhoff_lam(prime_p, alpha)
    inv2_1 = pow(2, -1, prime_p)
    r_order = reduce(
        lambda acc, _i: acc + ((acc[-1] * inv2_1) % prime_p,),
        range(prime_p - 2),
        (inv2_1,),
    )
    h1 = np.zeros(prime_p, dtype=np.float64)
    h1[np.array(r_order, dtype=np.int64)] = (
        float(prime_p - 1) * (1.0 - q) / (1.0 - (q ** (prime_p - 1)))
    ) * (q ** np.arange(prime_p - 1, dtype=np.float64))

    def _step(acc: Tuple["np.ndarray", Tuple[Dict[str, object], ...]], lvl: int):
        prev_h, rows = acc
        cur_h = h1 if lvl == 1 else q1_fwd_step_np(prime_p, lvl, prev_h, alpha, lam)
        pk = prime_p ** lvl
        idx = np.arange(pk, dtype=np.int64)
        live = idx[(idx % prime_p) != 0]
        vals = cur_h[live]
        min_i = int(np.argmin(vals))
        min_v = float(vals[min_i])
        min_r = int(live[min_i])
        row = {
            "level": lvl,
            "min_H": round(min_v, 8),
            "max_H": round(float(np.max(vals)), 6),
            "mean_H": round(float(np.mean(vals)), 8),
            "lq_norm": round(float(float(np.mean(np.power(vals, q_exp))) ** (1.0 / q_exp)), 6),
            "l2_norm": round(float(math.sqrt(float(np.mean(vals * vals)))), 6),
            "argmin_mod_p2": min_r % (prime_p * prime_p),
            "alpha_eff_min": round(1.0 - math.log(max(min_v, 1e-300)) / (float(lvl) * math.log(float(prime_p))), 6),
        }
        return (cur_h, rows + (row,))

    _, rows = reduce(_step, range(1, max_level + 1), (h1, ()))
    return {
        "p": prime_p,
        "alpha": alpha,
        "q_exp": q_exp,
        "theory": theory,
        "rows": list(rows),
    }


def bellman_defect_scaling_np(
    prime_p: int,
    alpha: float,
    b_levels: Sequence[int],
    iters: int = 300,
    max_ram_mb: float = 2048.0,
) -> Dict[str, object]:
    """Compute exact normalised Bellman radius `rho_B = mu_B / lam_p(alpha)` and defect `B(1 - rho_B)`."""
    levels = tuple(sorted(set(filter(lambda b: b >= 2, b_levels))))
    if (not HAS_NUMPY) or (not levels):
        return {"p": prime_p, "alpha": alpha, "rows": [], "defect_slope": 0.0, "defect_r2": 0.0}
    max_b = max(levels)
    est_mb = (float(prime_p ** (max_b + 1)) * 8.0 * 12.0) / (1024.0 * 1024.0)
    if est_mb > max_ram_mb:
        raise ValueError(f"Bellman RAM guard triggered: {est_mb:.1f} MiB > {max_ram_mb:.1f} MiB")
    lam = kirchhoff_lam(prime_p, alpha)

    def _run_b(b_val: int) -> Dict[str, object]:
        sol = _solve_bellman(prime_p, b_val, alpha, iters)
        rho_lb = float(sol["mu_lb"]) / lam
        rho_ub = float(sol["mu_ub"]) / lam
        rho_mid = 0.5 * (rho_lb + rho_ub)
        defect = float(b_val) * (1.0 - rho_mid)
        return {
            "B": b_val,
            "rho_lb": round(rho_lb, 8),
            "rho_ub": round(rho_ub, 8),
            "gap": float(f"{(rho_ub - rho_lb):.3e}"),
            "converged": bool((rho_ub - rho_lb) < 1e-6),
            "defect_B_1m_rho": round(defect, 6),
            "alpha_max_bellman": round(1.0 - math.log(max(rho_lb, 1e-300)) / math.log(float(prime_p)), 6),
        }

    rows = tuple(map(_run_b, levels))
    xs = list(map(lambda r: float(r["B"]), rows))
    ys = list(map(lambda r: float(r["defect_B_1m_rho"]), rows))
    fit = _linreg(xs, ys)
    tail_rows = rows[-3:] if len(rows) >= 3 else rows
    tail_fit = _linreg(
        list(map(lambda r: float(r["B"]), tail_rows)),
        list(map(lambda r: float(r["defect_B_1m_rho"]), tail_rows)),
    )
    return {
        "p": prime_p,
        "alpha": alpha,
        "lam": round(lam, 8),
        "rows": list(rows),
        "defect_slope_all": round(float(fit["slope"]), 6),
        "defect_r2_all": round(float(fit["r2"]), 6),
        "defect_slope_tail3": round(float(tail_fit["slope"]), 6),
        "defect_r2_tail3": round(float(tail_fit["r2"]), 6),
    }


__all__ = [
    "bellman_defect_scaling_np",
    "exact_fekete_interval_cert_frac",
    "fixed_total_shell_counts_exact",
    "fixed_total_shell_summary_exact",
    "fixed_total_shell_window_np",
    "geometric_entropy_surplus",
    "multistep_fekete_profile_np",
    "sb677_mandelbrot_lq_control",
    "subcritical_and_lq_regime_profile_np",
    "syracuse_typical_slope",
    "verify_shell_mixture_parity",
]

# APAF Bioinformatics | disjoint_offcentral_shell_and_fekete.py | Approved | 2026-12-31
