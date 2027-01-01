"""Zero-loop pin-1-excised multinomial-type shell DP & L^2 ancestor falsifier.

Companion to `disjoint_offcentral_shell_and_fekete.py` testing two untested
`handle-synth` Wall 3 F2-A/F2-B corridors:
  - Corridor A: Letter-1-capped fixed-total composition shells U_{p, d, s}^{(n_1 <= N_1)}
    testing whether excising letter-1 pinning kills DE-0665(d)'s R_infty blow-up and
    flattens L^1 / L^2 mixing on p3_a050, p3_a080, p3_a1, and p5_twin vs. frozen controls.
  - Corridor B (F2-A): Exact backward-ancestor L^2 inner-product bound
    max_r ||mu_{r, T} - 1||_{L^2(Haar_m)} * ||H_m - 1||_{L^2(Haar_m)} on subcritical p = 3.

Strictly zero imperative loops (`for`/`while`), zero multi/filtered comprehensions,
Python `3.9.6`-safe, `HAS_NUMPY`-guarded with exact pure-stdlib `int` parity checks.
"""

from __future__ import annotations

from functools import reduce
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .disjoint_q1_primitives import (
    HAS_NUMPY,
    coprime_mod_p,
    kirchhoff_lam,
    q1_fwd_step_np,
)

if HAS_NUMPY:
    import numpy as np


def typical_p1_and_slope(alpha: float) -> Tuple[float, float]:
    """Return `(p_1, mu_alpha)` for Geom(2^-alpha) on `{1, 2, ...}`."""
    q0 = 2.0 ** (-alpha)
    return (1.0 - q0, 1.0 / (1.0 - q0))


def shannon_entropy_geom(alpha: float) -> float:
    """Return exact Shannon entropy (nats) of Geom(2^-alpha) on `{1, 2, ...}`."""
    q0 = 2.0 ** (-alpha)
    p1 = 1.0 - q0
    return -math.log(p1) - (q0 / p1) * math.log(q0)


def pin1_capped_shell_counts_exact(
    prime_p: int,
    d_steps: int,
    s_target: int,
    max_n1: int,
    mod_power: Optional[int] = None,
    a_max: Optional[int] = None,
) -> Dict[int, int]:
    """Exact pure-stdlib `int` counts of words in `T(d, s; n_1 <= max_n1)` mod `p^mod_power`."""
    if d_steps < 1 or s_target < d_steps or max_n1 < 0:
        return {}
    eff_pow = d_steps if mod_power is None else mod_power
    eff_amax = s_target if a_max is None else min(a_max, s_target)
    mod_final = prime_p ** eff_pow
    inv2_final = pow(2, -1, mod_final)
    inv2_pows = reduce(
        lambda acc, _i: acc + ((acc[-1] * inv2_final) % mod_final,),
        range(eff_amax),
        (1,),
    )
    # Track exact C(w) mod p^eff_pow via C(w, a) = 2^a * C_prev + p^{t-1}
    # so final residue u_d(w) = 2^{-s} * C(w) mod p^eff_pow!
    init_a_hi = min(eff_amax, s_target - d_steps + 1)

    def _init_entry(a_val: int) -> Tuple[Tuple[int, int], Dict[int, int]]:
        n1_val = 1 if a_val == 1 else 0
        return ((a_val, n1_val), {1 % mod_final: 1})

    init_dp: Dict[Tuple[int, int], Dict[int, int]] = dict(
        filter(
            lambda kv: kv[0][1] <= max_n1,
            map(_init_entry, range(1, init_a_hi + 1)),
        )
    )

    def _advance(
        dp_prev: Dict[Tuple[int, int], Dict[int, int]],
        step_idx: int,
    ) -> Dict[Tuple[int, int], Dict[int, int]]:
        p_pow = (prime_p ** (step_idx - 1)) % mod_final
        rem_steps = d_steps - step_idx
        s_lo = step_idx
        s_hi = s_target - rem_steps

        def _push_state(
            acc: Dict[Tuple[int, int], Dict[int, int]],
            item: Tuple[Tuple[int, int], Dict[int, int]],
        ) -> Dict[Tuple[int, int], Dict[int, int]]:
            (s_prev, n1_prev), c_map = item
            a_hi_cur = min(eff_amax, s_hi - s_prev)
            if a_hi_cur < 1:
                return acc

            def _push_a(
                acc2: Dict[Tuple[int, int], Dict[int, int]],
                a_val: int,
            ) -> Dict[Tuple[int, int], Dict[int, int]]:
                s_new = s_prev + a_val
                n1_new = n1_prev + (1 if a_val == 1 else 0)
                if s_new < s_lo or s_new > s_hi or n1_new > max_n1:
                    return acc2
                key = (s_new, n1_new)
                bucket = acc2.get(key)
                if bucket is None:
                    bucket = {}
                    acc2[key] = bucket
                shift = pow(2, a_val, mod_final)

                def _push_c(b_acc: Dict[int, int], c_pair: Tuple[int, int]) -> Dict[int, int]:
                    c_val, cnt = c_pair
                    c_new = (shift * c_val + p_pow) % mod_final
                    b_acc[c_new] = b_acc.get(c_new, 0) + cnt
                    return b_acc

                reduce(_push_c, c_map.items(), bucket)
                return acc2

            return reduce(_push_a, range(1, a_hi_cur + 1), acc)

        return reduce(_push_state, dp_prev.items(), {})

    final_dp = reduce(_advance, range(2, d_steps + 1), init_dp)
    mult_s = pow(inv2_final, s_target, mod_final)

    def _merge_n1(acc: Dict[int, int], item: Tuple[Tuple[int, int], Dict[int, int]]) -> Dict[int, int]:
        (s_val, _n1), c_map = item
        if s_val != s_target:
            return acc

        def _add_r(r_acc: Dict[int, int], c_pair: Tuple[int, int]) -> Dict[int, int]:
            c_val, cnt = c_pair
            r_val = (mult_s * c_val) % mod_final
            r_acc[r_val] = r_acc.get(r_val, 0) + cnt
            return r_acc

        return reduce(_add_r, c_map.items(), acc)

    return reduce(_merge_n1, final_dp.items(), {})


def pin1_capped_shell_counts_np(
    prime_p: int,
    d_steps: int,
    s_target: int,
    max_n1: int,
    mod_power: Optional[int] = None,
    a_max: Optional[int] = None,
) -> Tuple[object, int]:
    """Fast vectorised NumPy exact `int64` count array of `C(w) * 2^{-s} mod p^mod_power`."""
    eff_pow = d_steps if mod_power is None else mod_power
    mod_final = prime_p ** eff_pow
    if not HAS_NUMPY:
        cmap = pin1_capped_shell_counts_exact(prime_p, d_steps, s_target, max_n1, eff_pow, a_max)
        arr_py = tuple(map(lambda r: cmap.get(r, 0), range(mod_final)))
        return (arr_py, sum(arr_py))
    if d_steps < 1 or s_target < d_steps or max_n1 < 0:
        return (np.zeros(mod_final, dtype=np.int64), 0)
    eff_amax = s_target if a_max is None else min(a_max, s_target)
    idx_base = np.arange(mod_final, dtype=np.int64)
    init_a_hi = min(eff_amax, s_target - d_steps + 1)

    def _init_vec(a_val: int) -> Tuple[Tuple[int, int], object]:
        vec = np.zeros(mod_final, dtype=np.int64)
        vec[1 % mod_final] = 1
        return ((a_val, 1 if a_val == 1 else 0), vec)

    init_dp: Dict[Tuple[int, int], object] = dict(
        filter(lambda kv: kv[0][1] <= max_n1, map(_init_vec, range(1, init_a_hi + 1)))
    )

    def _advance(
        dp_prev: Dict[Tuple[int, int], object],
        step_idx: int,
    ) -> Dict[Tuple[int, int], object]:
        p_pow = (prime_p ** (step_idx - 1)) % mod_final
        rem_steps = d_steps - step_idx
        s_lo = step_idx
        s_hi = s_target - rem_steps

        def _push_state(
            acc: Dict[Tuple[int, int], object],
            item: Tuple[Tuple[int, int], object],
        ) -> Dict[Tuple[int, int], object]:
            (s_prev, n1_prev), vec = item
            a_hi_cur = min(eff_amax, s_hi - s_prev)
            if a_hi_cur < 1:
                return acc

            def _push_a(acc2: Dict[Tuple[int, int], object], a_val: int) -> Dict[Tuple[int, int], object]:
                s_new = s_prev + a_val
                n1_new = n1_prev + (1 if a_val == 1 else 0)
                if s_new < s_lo or s_new > s_hi or n1_new > max_n1:
                    return acc2
                key = (s_new, n1_new)
                shift = pow(2, a_val, mod_final)
                dst_idx = (shift * idx_base + p_pow) % mod_final
                target = acc2.get(key)
                if target is None:
                    target = np.zeros(mod_final, dtype=np.int64)
                    acc2[key] = target
                np.add.at(target, dst_idx, vec)
                return acc2

            return reduce(_push_a, range(1, a_hi_cur + 1), acc)

        return reduce(_push_state, dp_prev.items(), {})

    final_dp = reduce(_advance, range(2, d_steps + 1), init_dp)
    c_total = reduce(
        lambda acc, item: acc + item[1] if item[0][0] == s_target else acc,
        final_dp.items(),
        np.zeros(mod_final, dtype=np.int64),
    )
    mult_s = pow(pow(2, -1, mod_final), s_target, mod_final)
    r_arr = np.zeros(mod_final, dtype=np.int64)
    np.add.at(r_arr, (mult_s * idx_base) % mod_final, c_total)
    return (r_arr, int(r_arr.sum()))


def summarise_pin1_shell(
    prime_p: int,
    d_steps: int,
    s_target: int,
    max_n1: int,
    a_max: Optional[int] = None,
) -> Dict[str, object]:
    """Compute Corridor A diagnostics (`min_phiU`, `max_phiU = R_infty`, `l2_excess`, `tv_dist`)."""
    counts_obj, total_words = pin1_capped_shell_counts_np(prime_p, d_steps, s_target, max_n1, d_steps, a_max)
    units = coprime_mod_p(prime_p, d_steps)
    phi_val = len(units)
    if total_words == 0:
        return {
            "p": prime_p, "d": d_steps, "s": s_target, "max_n1": max_n1,
            "total_words": 0, "phi": phi_val, "zero_units": phi_val,
            "min_phiU": 0.0, "max_phiU": 0.0, "l2_excess": float("inf"), "tv_dist": 1.0,
        }
    if HAS_NUMPY:
        u_idx = np.array(units, dtype=np.int64)
        u_cnts = counts_obj[u_idx].astype(np.float64)  # type: ignore[index]
        phi_u = (float(phi_val) / float(total_words)) * u_cnts
        zero_units = int(np.sum(u_cnts == 0.0))
        min_v = float(np.min(phi_u))
        max_v = float(np.max(phi_u))
        l2_exc = float(np.sqrt(np.mean((phi_u - 1.0) ** 2)))
        tv = 0.5 * float(np.mean(np.abs(phi_u - 1.0)))
    else:
        scale = float(phi_val) / float(total_words)
        phi_vals = tuple(map(lambda u: scale * float(counts_obj[u]), units))  # type: ignore[index]
        zero_units = len(tuple(filter(lambda v: v == 0.0, phi_vals)))
        min_v = min(phi_vals)
        max_v = max(phi_vals)
        l2_exc = math.sqrt(sum(map(lambda v: (v - 1.0) ** 2, phi_vals)) / float(phi_val))
        tv = 0.5 * sum(map(lambda v: abs(v - 1.0), phi_vals)) / float(phi_val)
    return {
        "p": prime_p,
        "d": d_steps,
        "s": s_target,
        "max_n1": max_n1,
        "total_words": total_words,
        "phi": phi_val,
        "zero_units": zero_units,
        "min_phiU": round(min_v, 6),
        "max_phiU": round(max_v, 6),
        "l2_excess": round(l2_exc, 6),
        "tv_dist": round(tv, 6),
    }


def stationary_h_np(prime_p: int, alpha: float, m_level: int) -> Tuple[object, float]:
    """Compute stationary `H_m` (Haar mean `1` on units mod `p^m`) and exact `||H_m - 1||_2`."""
    lam = kirchhoff_lam(prime_p, alpha)
    q_step = 2.0 ** (-alpha)
    c_od = ((float(prime_p) / 2.0) ** alpha) / lam
    units_1 = coprime_mod_p(prime_p, 1)
    ord_p = len(units_1)
    denom = 1.0 - (q_step ** ord_p)

    def _seed_r(r_start: int) -> float:
        def _acc(state: Tuple[int, float], j: int) -> Tuple[int, float]:
            cur_r, tot = state
            imm = c_od if (((2 * cur_r - 1) % prime_p) == 0) else 0.0
            return ((2 * cur_r) % prime_p, tot + (q_step ** j) * imm)

        _, total = reduce(_acc, range(ord_p), (r_start, 0.0))
        return total / denom

    h1 = np.zeros(prime_p, dtype=np.float64)
    h1[np.array(units_1, dtype=np.int64)] = np.array(
        tuple(map(_seed_r, units_1)), dtype=np.float64
    )
    h_m = reduce(
        lambda cur, lv: q1_fwd_step_np(prime_p, lv, cur, alpha, lam),
        range(2, m_level + 1),
        h1,
    )
    units = np.array(coprime_mod_p(prime_p, m_level), dtype=np.int64)
    u_vals = h_m[units]
    u_vals = u_vals / float(np.mean(u_vals))
    h_norm = np.zeros_like(h_m)
    h_norm[units] = u_vals
    l2_exc = float(np.sqrt(np.mean((u_vals - 1.0) ** 2)))
    return (h_norm, l2_exc)


def evaluate_corridor_b_l2_ancestor(
    prime_p: int,
    alpha: float,
    m_coarse: int,
    d_block: int,
    s_target: int,
    max_n1: int,
) -> Dict[str, object]:
    """Exact Corridor B test: full-ring and unit-conditioned `L^2` ancestor Cauchy-Schwarz bounds."""
    mod_coarse = prime_p ** m_coarse
    mod_fine = prime_p ** d_block
    counts_full, total_words = pin1_capped_shell_counts_np(
        prime_p, d_block, s_target, max_n1, mod_power=m_coarse + d_block
    )
    h_m, h_l2_units = stationary_h_np(prime_p, alpha, m_coarse)
    mean_all = float(prime_p - 1) / float(prime_p)
    h_l2_all = float(np.sqrt(np.mean((h_m - mean_all) ** 2)))

    units_d = coprime_mod_p(prime_p, d_block)
    units_m = np.array(coprime_mod_p(prime_p, m_coarse), dtype=np.int64)
    phi_m = len(units_m)
    mult_2s = pow(2, s_target, mod_coarse)
    q_idx = np.arange(mod_coarse, dtype=np.int64)
    k_perm = (mult_2s * q_idx) % mod_coarse

    def _fibre_stats(r0: int) -> Tuple[int, float, float, float, float, float]:
        fib = counts_full[r0::mod_fine].astype(np.float64)  # type: ignore[index]
        n_tr = int(np.sum(fib))
        if n_tr == 0:
            return (0, float("inf"), 0.0, float("inf"), 0.0, 0.0)
        mu_vec = (float(mod_coarse) / float(n_tr)) * fib
        mu_l2_exc = float(np.sqrt(np.mean((mu_vec - 1.0) ** 2)))
        v_f = np.zeros(mod_coarse, dtype=np.float64)
        v_f[k_perm] = fib / float(n_tr)
        conv = np.fft.irfft(np.fft.rfft(v_f) * np.fft.rfft(h_m), n=mod_coarse)
        min_ev = float(np.min(conv))
        max_ev = float(np.max(conv))
        # Unit-conditioned CS over all shifts t in 0..p^m - 1:
        # for shift t, u = (t - k) mod p^m is a unit iff k != t (mod p).
        # Compute worst-case P_unit(t) and ||tilde_mu_t - 1||_{L^2(units)} over t mod p^m:
        cls_sums = np.array(
            tuple(map(lambda c: float(np.sum(v_f[c::prime_p])), range(prime_p))),
            dtype=np.float64,
        )
        cls_sq = np.array(
            tuple(map(lambda c: float(np.sum(v_f[c::prime_p] ** 2)), range(prime_p))),
            dtype=np.float64,
        )
        tot_sq = float(np.sum(cls_sq))
        p_units = 1.0 - cls_sums
        min_pu = float(np.min(p_units))
        if min_pu <= 0.0:
            return (n_tr, mu_l2_exc, 0.0, float("inf"), min_ev, max_ev)
        # On units for shift class c = t mod p: E_units[tilde_mu^2] = phi_m * (tot_sq - cls_sq[c]) / p_units[c]^2
        u_l2_arr = np.sqrt(np.maximum(0.0, (float(phi_m) * (tot_sq - cls_sq) / (p_units ** 2)) - 1.0))
        cs_u_arr = p_units * (1.0 - u_l2_arr * h_l2_units)
        min_cs_u = float(np.min(cs_u_arr))
        max_u_l2 = float(np.max(u_l2_arr))
        return (n_tr, mu_l2_exc, min_pu, max_u_l2, min_cs_u, min_ev)

    rows = tuple(map(_fibre_stats, units_d))
    min_tr = min(map(lambda t: t[0], rows))
    max_mu_l2 = max(map(lambda t: t[1], rows))
    min_p_unit = min(map(lambda t: t[2], rows))
    max_u_l2 = max(map(lambda t: t[3], rows))
    min_cs_unit_lb = min(map(lambda t: t[4], rows))
    min_actual_ev = min(map(lambda t: t[5], rows))
    cs_prod_max = max_mu_l2 * h_l2_all
    cs_lb_full = mean_all - cs_prod_max
    return {
        "p": prime_p,
        "alpha": alpha,
        "m_coarse": m_coarse,
        "d_block": d_block,
        "s_target": s_target,
        "max_n1": max_n1,
        "total_words": total_words,
        "min_fibre_words": min_tr,
        "h_l2_units": round(h_l2_units, 6),
        "h_l2_all": round(h_l2_all, 6),
        "max_mu_l2_full": round(max_mu_l2, 6),
        "min_p_unit": round(min_p_unit, 6),
        "max_mu_l2_units": round(max_u_l2, 6),
        "cs_lb_full": round(cs_lb_full, 6),
        "cs_lb_units": round(min_cs_unit_lb, 6),
        "actual_min_ancestor_avg": round(min_actual_ev, 6),
        "cs_closes_positive": bool(max(cs_lb_full, min_cs_unit_lb) > 0.0),
    }


__all__ = [
    "evaluate_corridor_b_l2_ancestor",
    "pin1_capped_shell_counts_exact",
    "pin1_capped_shell_counts_np",
    "shannon_entropy_geom",
    "summarise_pin1_shell",
    "stationary_h_np",
    "typical_p1_and_slope",
]

# APAF Bioinformatics | disjoint_multinomial_type_shell.py | Approved | 2027-01-01
