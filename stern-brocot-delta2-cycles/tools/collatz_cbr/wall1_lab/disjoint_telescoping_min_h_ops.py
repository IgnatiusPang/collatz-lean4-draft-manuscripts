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
from .disjoint_q1_primitives import (
    coprime_mod_p as _coprime_mod_p,
    exact_cycle_sum_step_frac as _exact_cycle_sum_step,
    kirchhoff_lam as _kirchhoff_lam,
    laplace_ultrametric_decomp_np as _laplace_decomp_np,
    pow2_cycle_np as _build_pow2_cycle_np,
    q1_fwd_step_np as _q1_fwd_step_np,
)

try:
    import numpy as np

    HAS_NUMPY = True
except ImportError:
    HAS_NUMPY = False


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

    def run_laplace_negative_moment_q1_audit(
        self,
        regimes: Optional[Sequence[Tuple[str, int, float, int]]] = None,
    ) -> Dict[str, object]:
        """Run Track M1 (Laplace/negative moments, deep-cylinder decoupling) and M3 calibration."""
        specs = tuple(regimes) if regimes is not None else (("p3_a1", 3, 1.0, 14), ("p5_twin", 5, 0.65091864, 9), ("p3_a2", 3, 2.0, 11), ("p5_a1", 5, 1.0, 9))
        if not HAS_NUMPY:
            return {"numpy_available": False, "regimes": list(map(lambda sp: {"regime": sp[0], "p": sp[1], "alpha": sp[2], "max_m": 1, "km1a_triggered": False}, specs)), "collatz_conjecture_closed": False}
        return {"numpy_available": True, "regimes": list(map(lambda sp: _run_m1_m3_regime_np(*sp), specs)), "collatz_conjecture_closed": False}


def _m1_pair_stats_np(v0: "np.ndarray", v1: "np.ndarray", ts: Sequence[float]) -> Dict[str, object]:
    m0, m1 = float(np.mean(v0)), float(np.mean(v1))
    l0, l1 = np.log(np.maximum(v0, 1e-300)), np.log(np.maximum(v1, 1e-300))
    corr = float(np.corrcoef(l0, l1)[0, 1]) if (len(v0) > 2 and np.std(l0) > 1e-15 and np.std(l1) > 1e-15) else 0.0
    n0, n1 = v0 / max(m0, 1e-300), v1 / max(m1, 1e-300)
    r_lap = dict(map(lambda t: (f"t_{t:g}", round(float(np.mean(np.exp(-t * (n0 + n1)))) / max(float(np.mean(np.exp(-t * n0))) * float(np.mean(np.exp(-t * n1))), 1e-300), 6)), ts))
    return {"n": int(len(v0)), "corr_log": round(corr, 6), "r_lap_norm": r_lap}


def _first_live_parent_exp(p: int, u_mod_p2: int) -> int:
    return next(filter(lambda a: ((1 << a) * u_mod_p2 - 1) % p == 0 and ((((1 << a) * u_mod_p2 - 1) // p) % p) != 0, range(1, p * (p - 1) + 1)))


def _run_m1_m3_regime_np(name: str, p: int, alpha: float, max_m: int) -> Dict[str, object]:
    lam, m_diag, thetas = _kirchhoff_lam(p, alpha), min(max_m, 12 if p == 3 else 7), (1.0, 2.0, 4.0, 8.0, 16.0)
    t_grid, c1 = (1.0, 5.0, 10.0, 20.0, 50.0, 100.0, 200.0, 500.0), (float(p) / (16.0 if p == 3 else 256.0)) ** alpha
    g0 = np.zeros(p, dtype=np.float64); g0[1:] = 1.0
    _lneg = lambda hv, th: (lambda x: (lambda xm: xm + math.log(float(np.mean(np.exp(x - xm)))))(float(x.max())))(-th * np.log(np.maximum(hv, 1e-300)))
    _nlp = lambda hv, t: round(-math.log(max(float(np.mean(np.exp(-t * hv))), 1e-300)), 6)

    def _adv(st, m: int):
        g_prev, kept, rows, prev_ln = st
        g_cur = _np_lift_step(p, 1, m + 1, g_prev, alpha)
        idx = np.arange(p ** (m + 1), dtype=np.int64)
        live = idx[(idx % p) != 0]
        hv = g_cur[live] / (lam ** m)
        lns = tuple(map(lambda th: _lneg(hv, th), thetas))
        dln = tuple(map(lambda i: round(lns[i] - prev_ln[i], 6), range(5))) if prev_ln is not None else (0.0,) * 5
        min_h = float(hv.min())
        row = {"M": m, "min_h": min_h, "min_h_root": round(min_h ** (1.0 / m), 6), "norm_inv_th": dict(map(lambda i: (f"th_{thetas[i]:g}", round(math.exp(lns[i] / thetas[i]), 5)), range(5))), "d_log_e": dict(map(lambda i: (f"th_{thetas[i]:g}", dln[i]), range(5))), "neg_log_phi": dict(map(lambda t: (f"t_{t:g}", _nlp(hv, t)), t_grid)), "neg_log_phi_res": dict(map(lambda kt: (kt[0], _nlp(hv, kt[1])), (("c1_20", c1 * 20.0), ("c1_100", c1 * 100.0), ("c1_200", c1 * 200.0), ("h_20", 10.0), ("h_100", 50.0), ("h_200", 100.0)))), "r_star": int(live[int(np.argmin(hv))])}
        nk = dict(kept)
        if m in (m_diag - 2, m_diag - 1, m_diag):
            nk[m] = g_cur / (lam ** m)
        return (g_cur, nk, rows + (row,), lns)

    _, kept, raw_rows, _ = reduce(_adv, range(1, max_m + 1), (g0, {0: g0.copy()}, (), None))
    c_vals = tuple(map(lambda i: (i + 1, (i + 2) * (1.0 - float(raw_rows[i + 1]["min_h"]) / max(float(raw_rows[i]["min_h"]), 1e-300))), range(len(raw_rows) - 1)))
    rows_out = list(map(lambda i: dict(raw_rows[i], C_M=round(c_vals[i][1], 6) if i < len(c_vals) else None), range(len(raw_rows))))
    win = tuple(filter(lambda mc: mc[0] >= 6, c_vals))
    slp6 = float(np.polyfit(tuple(map(lambda mc: float(mc[0]), win)), tuple(map(lambda mc: mc[1], win)), 1)[0]) if len(win) >= 2 else None
    t_fit = np.array((5.0, 10.0, 20.0, 50.0, 100.0, 200.0))
    beta_lap = float(np.polyfit(np.log(t_fit), np.log(np.array(tuple(map(lambda t: max(float(rows_out[-1]["neg_log_phi"][f"t_{t:g}"]), 1e-12), t_fit)))), 1)[0])
    gamma_k = dict(map(lambda k: (f"k_{k}", dict(map(lambda t: (f"t_{t}", round(float(rows_out[-1]["neg_log_phi"][f"t_{t}"]) / max(float(rows_out[-1 - k]["neg_log_phi_res"][f"c1_{t}"]), 1e-12), 5)), (20, 100, 200)))) if max_m > k else (f"k_{k}", {}), (1, 2, 3)))
    _th_stall = lambda th: (max_m >= 8) and (lambda ds: all(map(lambda i: ds[i + 1] > 0.02 and ds[i] > 1e-12 and (ds[i + 1] / ds[i]) > 0.95, range(3))))(tuple(map(lambda r: float(r["d_log_e"][f"th_{th:g}"]), rows_out[-4:])))
    cyl_specs = ((9, 7), (27, 25), (81, 79), (243, 79), (729, 565)) if p == 3 else ((25, 13), (125, 13), (625, 13))
    pm_d, pm_d2, h_d, h_p1, h_p2 = p ** m_diag, p ** max(1, m_diag - 1), kept[m_diag], kept[max(0, m_diag - 1)], kept[max(0, m_diag - 2)]
    x_all = np.arange(1, pm_d, dtype=np.int64)
    def _eval_cyl(spec: Tuple[int, int]) -> Optional[Dict[str, object]]:
        xc = x_all[(x_all % spec[0]) == spec[1]]
        if len(xc) < 25 or m_diag < 2:
            return None
        v0, a_base = h_p1[xc], (2 if p == 3 else 4)
        strides = dict(map(lambda a_s: (f"a_{a_s}", _m1_pair_stats_np(v0, h_p1[((1 << a_s) * xc + ((1 << a_s) - 1) // p) % pm_d], (1.0, 5.0, 20.0))), (2, 6, 8, 12) if p == 3 else (4, 8, 12)))
        u1 = ((1 << a_base) * xc + ((1 << a_base) - 1) // p) % pm_d
        a0, a1 = _first_live_parent_exp(p, spec[1] % (p * p)), _first_live_parent_exp(p, int(u1[0]) % (p * p))
        y0, y1 = (((1 << a0) * xc - 1) // p) % pm_d2, (((1 << a1) * u1 - 1) // p) % pm_d2
        mk = ((y0 % p) != 0) & ((y1 % p) != 0)
        return {"mod": spec[0], "res": spec[1], "n": int(len(xc)), "strides": strides, "cousin_2step": (_m1_pair_stats_np(h_p2[y0[mk]], h_p2[y1[mk]], (1.0, 5.0, 20.0)) if int(mk.sum()) >= 10 else None), "cousin_exps": [a0, a1]}
    live_d = np.arange(p ** (m_diag + 1), dtype=np.int64); live_d = live_d[(live_d % p) != 0]
    hd_v, hp_v = h_d[live_d], h_p1[live_d % pm_d]
    _cond = lambda q: (lambda thr: (lambda mk: (lambda rat: {"q": q, "thr": round(thr, 6), "n": int(mk.sum()), "mean_ratio": round(float(rat.mean()), 6), "min_ratio": round(float(rat.min()), 6), "lap_10": round(float(np.mean(np.exp(-10.0 * hd_v[mk]))) / max(float(np.mean(np.exp(-10.0 * hp_v[mk]))), 1e-300), 6), "lap_50": round(float(np.mean(np.exp(-50.0 * hd_v[mk]))) / max(float(np.mean(np.exp(-50.0 * hp_v[mk]))), 1e-300), 6)})(hd_v[mk] / np.maximum(hp_v[mk], 1e-300)))(hp_v <= thr))(float(np.quantile(hp_v, q)))
    return {"regime": name, "p": p, "alpha": alpha, "lam": round(lam, 8), "max_m": max_m, "m_diag": m_diag, "beta_lap": round(beta_lap, 6), "gamma_k_c1": gamma_k, "qa_summary": {"c_max": round(max(map(lambda mc: mc[1], c_vals), default=0.0), 6), "slope_6_max": round(slp6, 6) if slp6 is not None else None}, "km1a_triggered": bool((beta_lap < 0.15) or any(map(_th_stall, thetas))), "m1b_deep_cylinders": list(filter(None, map(_eval_cyl, cyl_specs))), "m1c_cond_tail": [_cond(0.05), _cond(0.01)], "rows": rows_out}


def build_syracuse_h_tower_np(p: int, alpha: float, max_b: int) -> Tuple["np.ndarray", ...]:
    """Build Syracuse density tower `(h_0, ..., h_{max_b + 1})` where `len(h_lvl) == p**lvl`."""
    lam = _kirchhoff_lam(p, alpha)
    return reduce(lambda ac, lv: ac + (_q1_fwd_step_np(p, lv, ac[-1], alpha, lam),), range(1, max_b + 2), (np.ones(1, dtype=np.float64),))


def eval_subquadratic_laplace_slice_np(p: int, b_lvl: int, alpha: float, hb_full: "np.ndarray", targets: Sequence[float], fixed_ts: Sequence[float], k0s: Sequence[int]) -> Dict[str, object]:
    """Evaluate `(WD_eps)`, coarse-cylinder `Theta_{k0}`, and `M-3` repulsion at level `b_lvl`."""
    lam, pm, r0s = _kirchhoff_lam(p, alpha), p ** b_lvl, _coprime_mod_p(p, 2)
    ai = dict(map(lambda r0: (r0, tuple(map(lambda a: (a, ((float(p) / (2.0 ** a)) ** alpha) / lam, (((1 << a) * r0 - 1) // p) % p), tuple(filter(lambda a: (((1 << a) * r0 - 1) % p == 0) and ((((1 << a) * r0 - 1) // p) % p != 0), range(1, 37)))[:2]))), r0s))
    ul = np.arange(pm, dtype=np.int64); ul = ul[(ul % p) != 0]; hb = hb_full[ul]; hb = hb / float(np.mean(hb))
    rtu = np.full(pm, -1, dtype=np.int64); rtu[ul] = np.arange(ul.shape[0], dtype=np.int64)
    pdata = tuple(map(lambda r0: (lambda b0, b1: (lambda td, ad, u1: (b0[1], b1[1], u1, hb[rtu[u1]], hb[rtu[(td * u1 + ad) % pm]], td, ad, b0[2]))(1 << (b1[0] - b0[0]), ((1 << (b1[0] - b0[0])) - 1) // p, ul[(ul % p) == b0[2]]))(ai[r0][0], ai[r0][1]), r0s))
    _lse = lambda x: (lambda mx: mx + math.log(float(np.mean(np.exp(x - mx)))))(float(x.max()))
    _phi = lambda tv: float(np.mean(np.exp(np.maximum(-tv * hb, -700.0))))
    _solve = lambda tgt: (1e6, _phi(1e6)) if _phi(1e6) > tgt else (lambda bd: (0.5 * (bd[0] + bd[1]), _phi(0.5 * (bd[0] + bd[1]))))(reduce(lambda bd, _i: (lambda m: (m, bd[1]) if _phi(m) > tgt else (bd[0], m))(0.5 * (bd[0] + bd[1])), range(36), (0.0, 1e6)))
    _theta = lambda tv, k0: max(map(lambda pd: (lambda pk0, x1, x2, ky: (lambda ct, ms, e1, e2: (lambda p1, p2: float(np.mean(np.sqrt(p1 * p2))) / max(math.sqrt(float(np.mean(p1)) * float(np.mean(p2))), 1e-300))((np.bincount(ky, weights=e1, minlength=pk0) / ct)[ms], (np.bincount(ky, weights=e2, minlength=pk0) / ct)[ms]))(np.maximum(np.bincount(ky, minlength=pk0), 1), (np.arange(pk0, dtype=np.int64) % p) == pd[7], np.exp(x1 - float(x1.max())), np.exp(x2 - float(x2.max()))))(p ** k0, -2.0 * tv * pd[0] * pd[3], -2.0 * tv * pd[1] * pd[4], pd[2] % (p ** k0)), pdata))
    _eval_tgt = lambda tgt: (lambda tq, ach: (lambda prs, um: {"target_phi": tgt, "t_q": round(tq, 4), "achieved_phi": round(ach, 7), "min_gamma_Lap": round(min(map(lambda z: z[0], prs)), 4), "max_r_ind": round(max(map(lambda z: z[1], prs)), 4), "max_ae": round(max(map(lambda z: z[2], prs)), 4), "max_umag_last": round(um, 4), "theta_by_k0": dict(map(lambda k: (str(k), round(_theta(tq, k), 4)), filter(lambda k: k <= b_lvl, k0s)))})(tuple(map(lambda pd: (lambda l1, l2, l12, l1_2, l2_2: (2.0 * l12 / (l1 + l2), math.exp(l12 - l1 - l2), math.exp(l12 - 0.5 * (l1_2 + l2_2))))(_lse(-tq * pd[0] * pd[3]), _lse(-tq * pd[1] * pd[4]), _lse(-tq * (pd[0] * pd[3] + pd[1] * pd[4])), _lse(-2.0 * tq * pd[0] * pd[3]), _lse(-2.0 * tq * pd[1] * pd[4])), pdata)), max(map(lambda pd: _laplace_decomp_np(p, b_lvl, pd[5], pd[6], pd[7], pd[2], np.exp(np.maximum(-tq * pd[0] * (pd[3] - float(pd[3].min())), -700.0)), np.exp(np.maximum(-tq * pd[1] * (pd[4] - float(pd[4].min())), -700.0)), (b_lvl,))[0]["unsigned_mag"], pdata))))(*_solve(tgt))
    f_rows = list(map(lambda tv: {"t": tv, "max_r_ind": round(max(map(lambda pd: math.exp(_lse(-tv * (pd[0] * pd[3] + pd[1] * pd[4])) - _lse(-tv * pd[0] * pd[3]) - _lse(-tv * pd[1] * pd[4])), pdata)), 4), "fixed_theta_by_k0": dict(map(lambda k: (str(k), round(_theta(tv, k), 4)), filter(lambda k: k <= b_lvl, k0s)))}, fixed_ts))
    mh = float(hb.min()); mm = min(map(lambda pd: float(np.maximum(pd[3], pd[4]).min()), pdata)); m2 = min(map(lambda pd: float((pd[0] * pd[3] + pd[1] * pd[4]).min()), pdata))
    return {"B": b_lvl, "min_h": round(mh, 6), "min_max": round(mm, 5), "min_2br": round(m2, 5), "min_max_ratio": round(mm / max(mh, 1e-300), 4), "quantile_rows": list(map(_eval_tgt, targets)), "fixed_rows": f_rows}


def eval_tao_fourier_and_kahane_np(p: int, alpha: float, q: float, bs_kahane: Sequence[int], b_fourier: int) -> Dict[str, object]:
    """Compute generalised Tao Prop 1.17 shell decay and exact 2-map Kahane `L^q` diagnostics."""
    hs = build_syracuse_h_tower_np(p, alpha, max(max(bs_kahane), b_fourier)); pmf = p ** b_fourier
    arr = hs[b_fourier].copy(); arr = arr / float(np.mean(arr[(np.arange(pmf) % p) != 0])); ft = np.abs(np.fft.fft(arr)) / float(pmf)
    shells = list(map(lambda k: (lambda idxs: {"k": k, "linf_shell": round(float(np.max(ft[idxs])), 5), "l2_shell": round(float(np.sqrt(np.sum(ft[idxs] ** 2))), 4)})(np.arange(p ** k, dtype=np.int64)[(np.arange(p ** k, dtype=np.int64) % p) != 0] * (p ** (b_fourier - k))), range(1, b_fourier + 1)))
    kap = (float(p) ** (q - 1.0)) * ((1.0 - 2.0 ** (-alpha)) ** q) / (1.0 - 2.0 ** (-alpha * q))
    def _one_b(b: int) -> Dict[str, object]:
        pk, pm, pm1 = p ** (b + 1), p ** b, p ** (b - 1)
        r = np.arange(pk, dtype=np.int64); r = r[(r % p) != 0]; hb = hs[b + 1][r]; hb = hb / float(np.mean(hb))
        u = np.arange(pm, dtype=np.int64); u = u[(u % p) != 0]; hp = np.zeros(pm, dtype=np.float64); hp[u] = hs[b][u] / float(np.mean(hs[b][u]))
        db = hb - (np.bincount(r % pm, weights=hb, minlength=pm) / float(p))[r % pm]
        dp = np.zeros(pm, dtype=np.float64); dp[u] = hp[u] - (np.bincount(u % pm1, weights=hp[u], minlength=pm1) / float(p))[u % pm1]
        ri = np.full(pk, -1, dtype=np.int64); ri[r] = np.arange(r.shape[0], dtype=np.int64); sh = ((2 * r - 1) % p) == 0; u1 = ((2 * r - 1) // p) % pm
        ah, bh = (2.0 ** (-alpha)) * hb[ri[(2 * r) % pk]], (float(p) * (1.0 - 2.0 ** (-alpha))) * np.where(sh, hp[u1], 0.0)
        ad, bd = (2.0 ** (-alpha)) * db[ri[(2 * r) % pk]], (float(p) * (1.0 - 2.0 ** (-alpha))) * np.where(sh, dp[u1], 0.0)
        hf = np.zeros(pk, dtype=np.float64); hf[r] = hb; hpu = hf[(p * u + 1) % pk]
        jnt, ind = float(np.mean(np.power(hpu, q - 1.0) * hp[u])), float(np.mean(np.power(hpu, q - 1.0))) * float(np.mean(hp[u]))
        return {"B": b, "eq_err_h": float(np.max(np.abs(hb - (ah + bh)))), "eq_err_d": float(np.max(np.abs(db - (ad + bd)))), "dLq_ratio": round(float(np.mean(np.power(np.abs(db), q))) / max(float(np.mean(np.power(np.abs(dp[u]), q))), 1e-300), 4), "cross_d_over_bdq": round(float(np.mean(np.power(np.abs(db), q) - np.power(np.abs(ad), q) - np.power(np.abs(bd), q))) / max(float(np.mean(np.power(np.abs(bd), q))), 1e-300), 4), "joint_over_indep": round(jnt / max(ind, 1e-300), 4)}
    return {"p": p, "alpha": alpha, "q": q, "kahane_ratio": round(kap, 6), "b_fourier": b_fourier, "tao_shells": shells, "kahane_rows": list(map(_one_b, bs_kahane))}


__all__ = ["HAS_NUMPY", "TelescopingSyracuseMinHEngine", "build_syracuse_h_tower_np", "eval_subquadratic_laplace_slice_np", "eval_tao_fourier_and_kahane_np"]

# APAF Bioinformatics | disjoint_telescoping_min_h_ops.py | Approved | 2026-12-25
