"""Exact multi-scale telescoping `T_lift` & Syracuse `min_h` microscope (`Wall 3 Stage 1`).

Zero-loop, Python 3.9.6-safe, `HAS_NUMPY`-guarded module extending `collatz-disjoint-set-lab`:
- Verifies the exact `Fraction` telescoping identity
      A_r(Lambda_M) - Lambda_M(r mod p^{k_0 + M - 1}) = g_M(r) - g_0(r mod p^{k_0})
  for any odd prime `p >= 3`, `p nmid c`, `k_0 >= 1`, `M >= 1` (`max_err == 0`).
- Scales `h_M^(s)(r) = g_M^(s)(r) / lambda_p(s)^M` up to `M = 13` (`|R_14| = 3,188,646` for `p = 3`)
  via zero-loop doubling `np.roll` cycle-sums, tracking `min_h(M)`, quantiles, ternary expansion
  of `r_min(M)`, candidate periodic `3`-adic points, and greedy worst-case `3`-adic descent.
- Tests typical-path spike excision (`1^B`-free truncation and capped step-operator truncation
  `T_cap`, preserving monotonicity `0 <= h_tilde_M <= h_M`) against the 2003 Krasikov-Lagarias
  `0.84` threshold `rho > 1 / lambda_3(0.84) ~= 0.94185`.
- Evaluates accelerated base vectors `g_0 = g_{k_0}` (`k_0 in {1, 2, 3, 4}`) across `s in [0.75, 0.88]`.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer
from .disjoint_krasikov_lp_ops import rational_pow_lower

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


def _exact_telescoping_check(
    prime_p: int = 3,
    c_offset: int = 1,
    k0: int = 1,
    steps_m: int = 3,
    p_num: int = 3,
    q_den: int = 5,
) -> Dict[str, object]:
    """Verify exact `Fraction` telescoping identity and unit average of `h_M`."""
    w_even = rational_pow_lower(1, 2, p_num, q_den)
    w_odd = rational_pow_lower(prime_p, 2, p_num, q_den)
    g0: Dict[int, Fraction] = dict(map(lambda r: (r, Fraction(1)), _coprime_mod_p(prime_p, k0)))

    def _iter_step(
        acc: Tuple[Dict[int, Fraction], ...], m: int
    ) -> Tuple[Dict[int, Fraction], ...]:
        lvl = k0 + m + 1
        return acc + (_exact_cycle_sum_step(prime_p, c_offset, lvl, acc[-1], w_even, w_odd),)

    chain = reduce(_iter_step, range(steps_m), (g0,))
    k_top = k0 + steps_m
    pm_top = prime_p ** (k_top - 1)
    pk0 = prime_p ** k0
    lam_vec: Dict[int, Fraction] = dict(
        map(
            lambda u: (
                u,
                reduce(
                    lambda tot, m: tot + chain[m][u % (prime_p ** (k0 + m))],
                    range(steps_m),
                    Fraction(0),
                ),
            ),
            _coprime_mod_p(prime_p, k_top - 1),
        )
    )
    a_lam = _exact_cycle_sum_step(prime_p, c_offset, k_top, lam_vec, w_even, w_odd)
    g_m = chain[steps_m]

    def _resid(r: int) -> Fraction:
        lhs = a_lam[r] - lam_vec[r % pm_top]
        rhs = g_m[r] - g0[r % pk0]
        return abs(lhs - rhs)

    resids = tuple(map(_resid, _coprime_mod_p(prime_p, k_top)))
    max_err = max(resids) if resids else Fraction(0)
    lam_eff = w_odd / (Fraction(prime_p) * (Fraction(1) - w_even))
    # Exact average conservation check: mean(g_m) == lam_eff^m * mean(g0).
    avg_gm = sum(g_m.values(), Fraction(0)) / Fraction(len(g_m))
    expected_avg = lam_eff ** steps_m
    avg_err = abs(avg_gm - expected_avg)
    min_gm = min(g_m.values())
    return {
        "prime_p": prime_p,
        "c_offset": c_offset,
        "k0": k0,
        "steps_m": steps_m,
        "alpha_approx": float(p_num) / float(q_den),
        "exact_max_telescoping_err": str(max_err),
        "exact_avg_conservation_err": str(avg_err),
        "exact_identity_ok": max_err == 0 and avg_err == 0,
        "min_g_m_float": float(min_gm),
        "telescoping_certifies_tmin": bool(min_gm > 1),
    }


def _to_base_p_lsb(val: int, base_p: int, n_digits: int) -> str:
    def _step(acc: Tuple[int, str], _i: int) -> Tuple[int, str]:
        cur, txt = acc
        return (cur // base_p, txt + str(cur % base_p))

    return reduce(_step, range(n_digits), (val, ""))[1]


def _build_pow2_cycle_np(pk: int, length: int) -> "np.ndarray":
    """Build `[1, 2, 4, ..., 2^(length-1)] mod pk` via vectorised doubling (zero loops)."""

    def _double(arr: "np.ndarray", _i: int) -> "np.ndarray":
        cur_len = int(arr.shape[0])
        if cur_len >= length:
            return arr
        mult = pow(2, cur_len, pk)
        return np.concatenate((arr, (arr * mult) % pk))[:length]

    n_steps = max(0, (length - 1).bit_length())
    return reduce(_double, range(n_steps), np.array([1], dtype=np.int64))


def _solve_cycle_sum_doubling_np(
    w_arr: "np.ndarray",
    two_s: float,
    max_terms: int = 128,
) -> "np.ndarray":
    """Solve `G[j] = w[j] + two_s * G[(j + 1) % D]` via O(log T) `np.roll` doubling."""
    d_len = int(w_arr.shape[0])
    target = d_len if d_len <= max_terms else max_terms

    def _exact_small_step(acc: Tuple["np.ndarray", float, int], _i: int) -> Tuple["np.ndarray", float, int]:
        s_vec, q_pow, width = acc
        rem = target - width
        if rem <= 0:
            return acc
        take = width if width <= rem else rem
        if take == width:
            return (s_vec + q_pow * np.roll(s_vec, -width), q_pow * q_pow, width + take)
        # Prefix tail of length `take` computed safely without overshoot.
        partial = reduce(
            lambda p_acc, step: (
                p_acc[0] + p_acc[1] * np.roll(w_arr, -(width + step)),
                p_acc[1] * two_s,
            ),
            range(take),
            (s_vec, q_pow),
        )
        return (partial[0], partial[1], width + take)

    n_rounds = max(0, (target - 1).bit_length()) + 1
    s_tot, q_tot, _ = reduce(_exact_small_step, range(n_rounds), (w_arr.copy(), two_s, 1))
    if d_len <= max_terms:
        return s_tot / (1.0 - q_tot)
    return s_tot


def _np_lift_step(
    prime_p: int,
    c_offset: int,
    level_k: int,
    g_prev: "np.ndarray",
    s_exp: float,
    cap_val: Optional[float] = None,
) -> "np.ndarray":
    """Apply exact `klCycleSum` from level `k - 1` to level `k` using zero-loop NumPy."""
    pk = prime_p ** level_k
    pm = prime_p ** (level_k - 1)
    d_cyc = (prime_p - 1) * pm
    two_s = 2.0 ** (-s_exp)
    p_half_s = (float(prime_p) / 2.0) ** s_exp
    max_t = 96 if s_exp >= 0.70 else 128
    cyc = _build_pow2_cycle_np(pk, d_cyc)
    r2c = (2 * cyc - c_offset) % pk
    mask = (r2c % prime_p) == 0
    u_vals = (r2c // prime_p) % pm
    w_arr = np.where(mask, p_half_s * g_prev[u_vals], 0.0)
    g_cyc = _solve_cycle_sum_doubling_np(w_arr, two_s, max_terms=max_t)
    if cap_val is not None:
        g_cyc = np.minimum(g_cyc, cap_val)
    out = np.zeros(pk, dtype=np.float64)
    out[cyc] = g_cyc
    return out


def _np_lift_step_one_run_free(
    prime_p: int,
    c_offset: int,
    level_k: int,
    g_prev_state: Tuple["np.ndarray", ...],
    s_exp: float,
    max_run_b: int,
) -> Tuple["np.ndarray", ...]:
    """Track `a = 1` trailing-run state `j in 0..max_run_b-1` excising `1^max_run_b` runs.

    State `j` stores the mass of trajectories whose most recent `j` consecutive steps all used
    `a = 1` (so taking another `a = 1` step moves `j -> j + 1` and drops if `j + 1 == max_run_b`,
    while taking any `a >= 2` step resets to state `0`).
    """
    pk = prime_p ** level_k
    pm = prime_p ** (level_k - 1)
    d_cyc = (prime_p - 1) * pm
    two_s = 2.0 ** (-s_exp)
    p_half_s = (float(prime_p) / 2.0) ** s_exp
    max_t = 96 if s_exp >= 0.70 else 128
    cyc = _build_pow2_cycle_np(pk, d_cyc)
    r2c = (2 * cyc - c_offset) % pk
    mask = (r2c % prime_p) == 0
    u_vals = (r2c // prime_p) % pm
    g_total_prev = reduce(lambda a, b: a + b, g_prev_state)
    # Solve a >= 2 tail: G_ge2(r) = two_s * G_all(2r) where G_all satisfies recurrence on g_total_prev.
    w_all = np.where(mask, p_half_s * g_total_prev[u_vals], 0.0)
    g_all_cyc = _solve_cycle_sum_doubling_np(w_all, two_s, max_terms=max_t)
    # State 0 receives contributions from a >= 2 steps: subtract the immediate a = 1 term.
    g_ge2_cyc = two_s * np.roll(g_all_cyc, -1)
    out0 = np.zeros(pk, dtype=np.float64)
    out0[cyc] = g_ge2_cyc

    def _build_run_state(j: int) -> "np.ndarray":
        # Immediate a = 1 step from previous run-length `j - 1` into run-length `j`.
        w_j = np.where(mask, p_half_s * g_prev_state[j - 1][u_vals], 0.0)
        out_j = np.zeros(pk, dtype=np.float64)
        out_j[cyc] = w_j
        return out_j

    return (out0,) + tuple(map(_build_run_state, range(1, max_run_b)))


def _named_padic_points(prime_p: int, pk: int) -> Dict[str, int]:
    """Build representative rational `p`-adic residue points mod `p^k`."""
    inv2 = pow(2, -1, pk)
    inv4 = pow(4, -1, pk)
    inv_neg = pow(prime_p + 2, -1, pk)  # 1/5 for p=3, 1/7 for p=5
    inv7 = pow(7 if prime_p != 7 else 11, -1, pk)
    return {
        "1": 1 % pk,
        "-1": (pk - 1) % pk,
        "1/2": inv2,
        "-1/2": (pk - inv2) % pk,
        "1/4": inv4,
        "1/q": inv_neg,
        "-1/q": (pk - inv_neg) % pk,
        "1/7": inv7,
        "-1/7": (pk - inv7) % pk,
        "7": 7 % pk,
        "79": 79 % pk,
    }


def _fourier_l1_mod_pk(arr_valid: "np.ndarray", pk: int) -> Dict[str, float]:
    """Compute normalised DFT `L^1` (Wiener), `L^2`, and max AC coeff on `Z/p^k Z` (small `k`)."""
    vec = np.zeros(pk, dtype=np.float64)
    idx = np.arange(pk)[(np.arange(pk) % 3) != 0]
    vec[idx] = arr_valid
    # Scale so mean over Z/p^k Z is 2/3.
    fhat = np.fft.rfft(vec) / float(pk)
    mags = np.abs(fhat)
    # Symmetrise rfft to full DFT L^1 norm.
    full_weights = np.full(mags.shape[0], 2.0, dtype=np.float64)
    full_weights[0] = 1.0
    if pk % 2 == 0:
        full_weights[-1] = 1.0
    l1 = float(np.sum(full_weights * mags))
    max_ac = float(np.max(mags[1:])) if mags.shape[0] > 1 else 0.0
    return {"wiener_l1": l1, "max_ac": max_ac}


class TelescopingSyracuseMinHEngine(BaseDomainAnalyzer):
    """Exact multi-scale telescoping `T_lift` & Syracuse `min_h` microscope (`Wall 3 Stage 1`)."""

    KL_2003_RHO_THRESHOLD: float = 1.0 / ((3.0 ** (0.84 - 1.0)) / (2.0 ** 0.84 - 1.0))

    @property
    def domain_name(self) -> str:
        return "disjoint_telescoping_min_h"

    def run_exact_fraction_checks(self) -> Dict[str, object]:
        """Certify exact `Fraction` telescoping & average conservation across maps."""
        specs = (
            (3, 1, 1, 3, 3, 5),
            (3, -1, 1, 3, 3, 5),
            (3, 5, 1, 3, 3, 5),
            (3, 1, 2, 2, 7, 10),
            (5, 1, 1, 2, 1, 2),
        )
        rows = tuple(map(lambda sp: _exact_telescoping_check(*sp), specs))
        return {
            "rows": rows,
            "all_exact_ok": all(map(lambda r: bool(r["exact_identity_ok"]), rows)),
        }

    def run_min_h_scaling_sweep(
        self,
        prime_p: int = 3,
        c_offset: int = 1,
        s_exp: float = 1.0,
        max_m: int = 12,
        save_levels: Tuple[int, ...] = (1, 2, 3, 4),
    ) -> Dict[str, object]:
        """Sweep `h_M^(s)` across `M = 1..max_m` and collect minimiser & accelerated ratios."""
        if not HAS_NUMPY:
            return {"skipped_no_numpy": True, "prime_p": prime_p, "c_offset": c_offset}
        lam = _kirchhoff_lam(prime_p, s_exp)
        g0 = np.zeros(prime_p, dtype=np.float64)
        g0[1:] = 1.0

        def _advance(
            state: Tuple["np.ndarray", Dict[int, "np.ndarray"], Tuple[Dict[str, object], ...], Optional[float]],
            m: int,
        ) -> Tuple["np.ndarray", Dict[int, "np.ndarray"], Tuple[Dict[str, object], ...], Optional[float]]:
            g_prev, saved, rows, prev_min = state
            g_cur = _np_lift_step(prime_p, c_offset, m + 1, g_prev, s_exp)
            pk = prime_p ** (m + 1)
            all_idx = np.arange(pk)
            valid_r = all_idx[(all_idx % prime_p) != 0]
            valid_g = g_cur[valid_r]
            h_vec = valid_g / (lam ** m)
            min_pos = int(np.argmin(h_vec))
            r_min = int(valid_r[min_pos])
            h_min = float(h_vec[min_pos])
            h_max = float(np.max(h_vec))
            h_mean = float(np.mean(h_vec))
            step_ratio = (h_min / prev_min) if (prev_min is not None and prev_min > 0.0) else 1.0
            pts = _named_padic_points(prime_p, pk)
            pt_vals = dict(map(lambda kv: (kv[0], float(g_cur[kv[1]] / (lam ** m))), pts.items()))
            new_saved = dict(saved)
            if m in save_levels:
                new_saved[m] = g_cur
            accel = dict(
                map(
                    lambda k0: (
                        f"g{m}_over_g{k0}",
                        float(np.min(valid_g / new_saved[k0][valid_r % (prime_p ** (k0 + 1))])),
                    ),
                    filter(lambda k0: k0 in new_saved and k0 < m, sorted(save_levels)),
                )
            )
            row: Dict[str, object] = {
                "m": m,
                "level_k": m + 1,
                "n_states": int(valid_r.shape[0]),
                "h_min": round(h_min, 6),
                "h_max": round(h_max, 4),
                "h_mean": round(h_mean, 8),
                "q001": round(float(np.quantile(h_vec, 0.001)), 6),
                "q01": round(float(np.quantile(h_vec, 0.01)), 6),
                "median": round(float(np.median(h_vec)), 6),
                "step_ratio": round(step_ratio, 5),
                "m_pow_067_min": round((float(m) ** 0.67) * h_min, 5),
                "log_min_over_m": round(math.log(max(h_min, 1e-300)) / float(m), 5),
                "g_min": round(float(np.min(valid_g)), 6),
                "r_min": r_min,
                "r_min_base_p_lsb": _to_base_p_lsb(r_min, prime_p, min(m + 1, 12)),
                "pts": dict(map(lambda kv: (kv[0], round(kv[1], 5)), pt_vals.items())),
                "accel_ratios": dict(map(lambda kv: (kv[0], round(kv[1], 6)), accel.items())),
            }
            return (g_cur, new_saved, rows + (row,), h_min)

        _, _, rows, _ = reduce(_advance, range(1, max_m + 1), (g0, {}, (), None))
        return {
            "prime_p": prime_p,
            "c_offset": c_offset,
            "s_exp": s_exp,
            "kirchhoff_lam": round(lam, 8),
            "kl_2003_rho_threshold": round(self.KL_2003_RHO_THRESHOLD, 6),
            "rows": rows,
        }

    def run_spike_excision_sweep(
        self,
        max_m: int = 8,
        run_caps_b: Tuple[int, ...] = (2, 3, 4),
        op_caps_c: Tuple[float, ...] = (2.0, 4.0, 8.0),
    ) -> Dict[str, object]:
        """Test monotonic spike excision (`1^B`-free and `T_cap`) at `p = 3, c = 1, s = 1`."""
        if not HAS_NUMPY:
            return {"skipped_no_numpy": True}
        lam = _kirchhoff_lam(3, 1.0)
        # First compute unexcised reference `g_ref[m]` for exact monotonicity check.
        g0 = np.zeros(3, dtype=np.float64)
        g0[1:] = 1.0
        ref_chain = reduce(
            lambda acc, m: acc + (_np_lift_step(3, 1, m + 1, acc[-1], 1.0),),
            range(1, max_m + 1),
            (g0,),
        )

        def _run_one_run_free(cap_b: int) -> Dict[str, object]:
            init_state = (g0.copy(),) + tuple(map(lambda _j: np.zeros(3, dtype=np.float64), range(1, cap_b)))

            def _step(
                acc: Tuple[Tuple["np.ndarray", ...], Tuple[Dict[str, object], ...], bool, Optional[float]],
                m: int,
            ) -> Tuple[Tuple["np.ndarray", ...], Tuple[Dict[str, object], ...], bool, Optional[float]]:
                st_vec, rows, mono_ok, prev_min = acc
                nxt_state = _np_lift_step_one_run_free(3, 1, m + 1, st_vec, 1.0, cap_b)
                g_tot = reduce(lambda a, b: a + b, nxt_state)
                pk = 3 ** (m + 1)
                valid_idx = np.arange(pk)[(np.arange(pk) % 3) != 0]
                ht = g_tot[valid_idx] / (lam ** m)
                href = ref_chain[m][valid_idx] / (lam ** m)
                is_mono = mono_ok and bool(np.all(ht <= href + 1e-12))
                h_min = float(np.min(ht))
                h_max = float(np.max(ht))
                h_mean = float(np.mean(ht))
                ratio = (h_min / prev_min) if (prev_min is not None and prev_min > 0.0) else 1.0
                f_info = _fourier_l1_mod_pk(ht, pk) if (m + 1) <= 7 else {"wiener_l1": -1.0, "max_ac": -1.0}
                row: Dict[str, object] = {
                    "m": m,
                    "h_min": round(h_min, 6),
                    "h_max": round(h_max, 4),
                    "h_mean": round(h_mean, 6),
                    "step_ratio": round(ratio, 5),
                    "wiener_l1": round(f_info["wiener_l1"], 4),
                    "max_ac": round(f_info["max_ac"], 4),
                    "mono_ok": is_mono,
                }
                return (nxt_state, rows + (row,), is_mono, h_min)

            _, rows, mono_ok, _ = reduce(_step, range(1, max_m + 1), (init_state, (), True, None))
            return {"kind": "1^B-free", "param": cap_b, "all_mono_ok": mono_ok, "rows": rows}

        def _run_capped_op(cap_c: float) -> Dict[str, object]:
            def _step(
                acc: Tuple["np.ndarray", Tuple[Dict[str, object], ...], bool, Optional[float]],
                m: int,
            ) -> Tuple["np.ndarray", Tuple[Dict[str, object], ...], bool, Optional[float]]:
                g_prev, rows, mono_ok, prev_min = acc
                g_cur = _np_lift_step(3, 1, m + 1, g_prev, 1.0, cap_val=cap_c * (lam ** m))
                pk = 3 ** (m + 1)
                valid_idx = np.arange(pk)[(np.arange(pk) % 3) != 0]
                ht = g_cur[valid_idx] / (lam ** m)
                href = ref_chain[m][valid_idx] / (lam ** m)
                is_mono = mono_ok and bool(np.all(ht <= href + 1e-12))
                h_min = float(np.min(ht))
                h_max = float(np.max(ht))
                h_mean = float(np.mean(ht))
                ratio = (h_min / prev_min) if (prev_min is not None and prev_min > 0.0) else 1.0
                f_info = _fourier_l1_mod_pk(ht, pk) if (m + 1) <= 7 else {"wiener_l1": -1.0, "max_ac": -1.0}
                row: Dict[str, object] = {
                    "m": m,
                    "h_min": round(h_min, 6),
                    "h_max": round(h_max, 4),
                    "h_mean": round(h_mean, 6),
                    "step_ratio": round(ratio, 5),
                    "wiener_l1": round(f_info["wiener_l1"], 4),
                    "max_ac": round(f_info["max_ac"], 4),
                    "mono_ok": is_mono,
                }
                return (g_cur, rows + (row,), is_mono, h_min)

            _, rows, mono_ok, _ = reduce(_step, range(1, max_m + 1), (g0.copy(), (), True, None))
            return {"kind": "T_cap", "param": cap_c, "all_mono_ok": mono_ok, "rows": rows}

        run_free_results = tuple(map(_run_one_run_free, run_caps_b))
        capped_results = tuple(map(_run_capped_op, op_caps_c))
        return {
            "max_m": max_m,
            "kl_2003_rho_threshold": round(self.KL_2003_RHO_THRESHOLD, 6),
            "one_run_free": run_free_results,
            "capped_op": capped_results,
            "all_mono_ok": all(
                map(lambda d: bool(d["all_mono_ok"]), run_free_results + capped_results)
            ),
        }

    def run_accelerated_base_sweep(
        self,
        max_m: int = 12,
        s_grid: Tuple[float, ...] = (0.75, 0.80, 0.85, 0.88),
    ) -> Dict[str, object]:
        """Measure crossing horizon where `min_r (g_M(r) / g_{k0}(r mod 3^{k0+1})) > 1`."""
        if not HAS_NUMPY:
            return {"skipped_no_numpy": True}

        def _for_s(s_exp: float) -> Dict[str, object]:
            sw = self.run_min_h_scaling_sweep(
                prime_p=3, c_offset=1, s_exp=s_exp, max_m=max_m, save_levels=(1, 2, 3, 4)
            )
            rows: Tuple[Dict[str, object], ...] = sw["rows"]  # type: ignore[assignment]
            last_row = rows[-1]
            return {
                "s_exp": s_exp,
                "kirchhoff_lam": sw["kirchhoff_lam"],
                "max_m": max_m,
                "final_g_min": last_row["g_min"],
                "final_step_ratio": last_row["step_ratio"],
                "final_accel_ratios": last_row["accel_ratios"],
                "any_crosses_one": bool(
                    float(last_row["g_min"]) > 1.0
                    or any(map(lambda v: float(v) > 1.0, last_row["accel_ratios"].values()))  # type: ignore[union-attr]
                ),
            }

        return {"rows": tuple(map(_for_s, s_grid))}

    def run_full_audit(self, max_m: int = 12) -> Dict[str, object]:
        """Run exact Fraction checks, `min_h` scaling, foil checks, spike excision, and accel bases."""
        exact = self.run_exact_fraction_checks()
        pos_s1 = self.run_min_h_scaling_sweep(prime_p=3, c_offset=1, s_exp=1.0, max_m=max_m)
        neg_s1 = self.run_min_h_scaling_sweep(prime_p=3, c_offset=-1, s_exp=1.0, max_m=min(max_m, 9))
        p5_s05 = self.run_min_h_scaling_sweep(prime_p=5, c_offset=1, s_exp=0.5, max_m=min(max_m, 6))
        excision = self.run_spike_excision_sweep(max_m=min(max_m, 8))
        accel = self.run_accelerated_base_sweep(max_m=max_m)
        odd_c_ok = True
        if HAS_NUMPY:
            m_cmp = min(max_m, 9)
            r_pos = pos_s1["rows"][m_cmp - 1]  # type: ignore[index]
            r_neg = neg_s1["rows"][m_cmp - 1]  # type: ignore[index]
            odd_c_ok = abs(float(r_pos["h_min"]) - float(r_neg["h_min"])) < 1e-10
        return {
            "exact_checks": exact,
            "pos_3x1_s1": pos_s1,
            "neg_3xm1_s1": neg_s1,
            "foil2_5x1_s05": p5_s05,
            "spike_excision": excision,
            "accelerated_bases": accel,
            "odd_c_min_h_invariance_ok": odd_c_ok,
            "collatz_conjecture_closed": False,
        }


__all__ = ["HAS_NUMPY", "TelescopingSyracuseMinHEngine"]

# APAF Bioinformatics | disjoint_telescoping_min_h_ops.py | Approved | 2026-12-24
