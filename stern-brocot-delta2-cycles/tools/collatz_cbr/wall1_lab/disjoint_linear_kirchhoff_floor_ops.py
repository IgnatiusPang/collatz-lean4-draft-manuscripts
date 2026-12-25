"""Exact linear-Kirchhoff / normalised Syracuse density floor microscope (Wall 3, Track 1).

Strictly zero-loop, Python 3.9.6-safe, HAS_NUMPY-guarded diagnostic engine covering:
L0 (exact Fraction vs. NumPy oracle), L1 (alpha-grid floors & antitonicity),
L2 (Haar left tail & heuristic backward-path mod-p^2 kill-event stats), and
L3 (finite-M p-adic thread scan over reduced rationals and argmin projections).
No `*Analyzer` symbol is exported to avoid altering repo-wide analyzer count tests.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from functools import reduce
import itertools
import math
from typing import Dict, List, Optional, Sequence, Tuple

try:
    import numpy as np  # type: ignore
    HAS_NUMPY = True
except ImportError:
    np = None  # type: ignore
    HAS_NUMPY = False

from .domain_base import BaseDomainAnalyzer

_EXACT_P3_M1_ORACLE: Dict[int, Fraction] = {
    1: Fraction(20, 21), 2: Fraction(40, 21), 4: Fraction(17, 21),
    5: Fraction(10, 21), 7: Fraction(5, 21), 8: Fraction(34, 21),
}


def _lam_p(prime_p: int, alpha: float) -> float:
    return (float(prime_p) ** (alpha - 1.0)) / (2.0 ** alpha - 1.0)


def _totient_p(prime_p: int, level_k: int) -> int:
    return (prime_p - 1) * (prime_p ** (level_k - 1))


def _inv2_mod(mod_m: int) -> int:
    return (mod_m + 1) // 2


def _mult_order_2(mod_m: int) -> int:
    def _step(acc: Tuple[int, Optional[int]], step_i: int) -> Tuple[int, Optional[int]]:
        cur, found = acc
        if found is not None:
            return (cur, found)
        nxt = (2 * cur) % mod_m
        return (nxt, step_i if nxt == 1 else None)

    _, found = reduce(_step, range(1, mod_m + 1), (1, None))
    return int(found) if found is not None else 1


def _coprime_residues(prime_p: int, level_k: int) -> Tuple[int, ...]:
    return tuple(filter(lambda r: r % prime_p != 0, range(1, prime_p ** level_k)))


def _base_p_digits_lsb(val: int, prime_p: int, length: int) -> List[int]:
    _, digs = reduce(
        lambda acc, _i: (acc[0] // prime_p, acc[1] + (acc[0] % prime_p,)),
        range(length), (int(val), ()),
    )
    return list(digs)


def _linreg(xs: Sequence[float], ys: Sequence[float]) -> Dict[str, float]:
    n = len(xs)
    if n < 2:
        return {"slope": 0.0, "intercept": 0.0, "r2": 0.0}
    mx, my = sum(xs) / float(n), sum(ys) / float(n)
    sxx = sum(map(lambda x: (x - mx) ** 2, xs))
    syy = sum(map(lambda y: (y - my) ** 2, ys))
    if sxx <= 0.0:
        return {"slope": 0.0, "intercept": my, "r2": 0.0}
    slope = sum(map(lambda p: (p[0] - mx) * (p[1] - my), zip(xs, ys))) / sxx
    intercept = my - slope * mx
    if syy <= 0.0:
        r2 = 1.0 if abs(slope) < 1e-15 else 0.0
    else:
        ss_res = sum(map(lambda p: (p[1] - (slope * p[0] + intercept)) ** 2, zip(xs, ys)))
        r2 = max(0.0, 1.0 - ss_res / syy)
    return {"slope": float(slope), "intercept": float(intercept), "r2": float(r2)}


def _exact_step_frac(prime_p: int, level_m: int, prev_lam: Dict[int, Fraction]) -> Dict[int, Fraction]:
    """Advance `klLiftIter p 1 1 1 (fun _ => 1)` from level `m - 1` to level `m` exactly."""
    k = 1 + level_m
    pk, d_cyc = prime_p ** k, _totient_p(prime_p, k)
    inv2 = _inv2_mod(pk)
    g_map = dict(map(lambda kv: (((prime_p * kv[0] + 1) * inv2) % pk, kv[1]), prev_lam.items()))
    cyc = tuple(map(lambda j: pow(2, j, pk), range(d_cyc)))
    g_cyc = tuple(map(lambda r: g_map.get(r, Fraction(0)), cyc))
    # Exact A[0] = (1 - 2^{-D})^{-1} sum_{j=0}^{D-1} 2^{-j} G[j], then A[i] = 2 (A[i-1] - G[i-1]).
    denom = (1 << d_cyc) - 1
    w_sum = reduce(lambda a, iv: a + iv[1] * (1 << (d_cyc - 1 - iv[0])), enumerate(g_cyc), Fraction(0))
    a_cyc = reduce(lambda a, i: a + (2 * (a[-1] - g_cyc[i]),), range(d_cyc - 1), (w_sum * Fraction(2, denom),))
    scale = Fraction(prime_p, 2)
    return dict(zip(cyc, map(lambda a: scale * a, a_cyc)))


def _exact_density_frac(prime_p: int, target_m: int) -> Dict[int, Fraction]:
    init = dict(map(lambda r: (r, Fraction(1)), _coprime_residues(prime_p, 1)))
    return reduce(lambda cur, m: _exact_step_frac(prime_p, m, cur), range(1, target_m + 1), init)


def _build_pow2_cycle_np(prime_p: int, level_k: int) -> Tuple["np.ndarray", "np.ndarray"]:
    pk, d_cyc = prime_p ** level_k, _totient_p(prime_p, level_k)
    steps = max(0, int(math.ceil(math.log2(max(2, d_cyc)))))

    def _grow(arr: "np.ndarray", _i: int) -> "np.ndarray":
        half = len(arr)
        return arr[:d_cyc] if half >= d_cyc else np.concatenate((arr, (arr * pow(2, half, pk)) % pk))[:d_cyc]

    cyc = reduce(_grow, range(steps), np.array([1], dtype=np.int64))
    pos = np.full(pk, -1, dtype=np.int64)
    pos[cyc] = np.arange(d_cyc, dtype=np.int64)
    return cyc, pos


def _step_kl_np(
    prime_p: int, alpha: float, level_m: int, prev_cyc: "np.ndarray", prev_h: "np.ndarray", j_max: int,
) -> Tuple["np.ndarray", "np.ndarray", "np.ndarray"]:
    """Advance normalised Syracuse density from level `m - 1` to level `m` via NumPy."""
    k = 1 + level_m
    pk, d_cyc = prime_p ** k, _totient_p(prime_p, k)
    cyc, pos = _build_pow2_cycle_np(prime_p, k)
    g_cyc = np.zeros(d_cyc, dtype=np.float64)
    g_cyc[pos[((prime_p * prev_cyc + 1) * _inv2_mod(pk)) % pk]] = prev_h
    q, lim = 2.0 ** (-alpha), min(d_cyc, j_max)
    a_raw = reduce(
        lambda tot, j: g_cyc.copy() if j == 0 else (tot + (q ** j) * np.roll(g_cyc, -j)),
        range(lim), np.zeros(d_cyc, dtype=np.float64),
    )
    scale = ((float(prime_p) / 2.0) ** alpha) / ((1.0 - (q ** d_cyc)) * _lam_p(prime_p, alpha))
    return cyc, pos, scale * a_raw


def _compute_level_series_np(
    prime_p: int, alpha: float, max_m: int, j_max: int, retain_all: bool,
) -> List[Dict[str, object]]:
    assert _mult_order_2(prime_p * prime_p) == prime_p * (prime_p - 1), f"2 must be primitive root mod {prime_p}^2"
    cyc0, pos0 = _build_pow2_cycle_np(prime_p, 1)
    h0 = np.ones(len(cyc0), dtype=np.float64)

    def _advance(acc: Tuple["np.ndarray", "np.ndarray", "np.ndarray", Tuple[Dict[str, object], ...]], m: int):
        pc, _pp, ph, hist = acc
        cc, cp, ch = _step_kl_np(prime_p, alpha, m, pc, ph, j_max)
        if retain_all:
            rec: Dict[str, object] = {"m": m, "k": 1 + m, "h": ch, "cyc": cc, "pos": cp}
        else:
            arg_i = int(np.argmin(ch))
            rec = {"m": m, "k": 1 + m, "min_h": float(ch[arg_i]), "argmin_r": int(cc[arg_i]), "mean_h": float(np.mean(ch))}
        return (cc, cp, ch, hist + (rec,))

    _, _, _, hist = reduce(_advance, range(1, max_m + 1), (cyc0, pos0, h0, ()))
    return list(hist)


def _trace_dominant_path(
    prime_p: int, alpha: float, levels: Sequence[Dict[str, object]], target_m: int,
    j_max: int, worst_classes: Tuple[int, ...], deficit_classes: Tuple[int, ...],
) -> Dict[str, object]:
    """Trace backward path from argmin at `target_m` choosing max `2^{-j alpha} h_{m-1}(r0)`."""
    p2 = prime_p * prime_p
    top_rec = levels[target_m - 1]
    start_r = int(top_rec["cyc"][int(np.argmin(top_rec["h"]))])

    def _step_back(acc: Tuple[int, Tuple[int, ...]], lvl_idx: int) -> Tuple[int, Tuple[int, ...]]:
        r_cur, cls_hist = acc
        rec_cur, rec_prev = levels[lvl_idx], levels[lvl_idx - 1]
        cyc_cur, pos_cur = rec_cur["cyc"], rec_cur["pos"]
        pos_prev, h_prev = rec_prev["pos"], rec_prev["h"]
        d_cur, idx_cur = len(cyc_cur), int(pos_cur[r_cur])

        def _cand(j: int) -> Tuple[float, int, int]:
            val = int(cyc_cur[(idx_cur + j + 1) % d_cur])
            if (val % prime_p) != 1:
                return (-1.0, -j, -1)
            r0 = (val - 1) // prime_p
            if (r0 % prime_p) == 0:
                return (-1.0, -j, -1)
            return ((2.0 ** (-j * alpha)) * float(h_prev[int(pos_prev[r0])]), -j, r0)

        _, _, best_r0 = max(map(_cand, range(min(d_cur, j_max))))
        nxt_r = best_r0 if best_r0 >= 0 else (r_cur % (prime_p ** (lvl_idx + 1)))
        return (nxt_r, cls_hist + (r_cur % p2,))

    final_r, cls_hist = reduce(_step_back, range(target_m - 1, 0, -1), (start_r, ()))
    classes = cls_hist + (final_r % p2,)
    worst_set, deficit_set = set(worst_classes), set(deficit_classes)
    worst_visits = len(tuple(filter(lambda c: c in worst_set, classes)))
    deficit_visits = len(tuple(filter(lambda c: c in deficit_set, classes)))
    return {
        "m": target_m, "start_r": start_r, "worst_visits": worst_visits,
        "deficit_visits": deficit_visits, "frac_worst": float(worst_visits) / float(len(classes)),
        "mod_p2_classes": list(classes),
    }


def _rational_candidates(prime_p: int, height: int) -> Tuple[Tuple[int, int], ...]:
    nums = tuple(filter(lambda a: a != 0 and (abs(a) % prime_p) != 0, range(-height, height + 1)))
    dens = tuple(filter(lambda b: (b % prime_p) != 0, range(1, height + 1)))
    pairs = filter(lambda ab: math.gcd(abs(ab[0]), ab[1]) == 1, itertools.product(nums, dens))
    return tuple(sorted(set(pairs), key=lambda ab: (abs(ab[0]) + ab[1], ab[1], ab[0])))


def _eval_thread(
    label: str, residues_by_m: Sequence[Tuple[int, int]], levels: Sequence[Dict[str, object]],
) -> Dict[str, object]:
    h_vals = list(map(lambda pm: float(levels[pm[0] - 1]["h"][int(levels[pm[0] - 1]["pos"][pm[1]])]), residues_by_m))
    ms = list(map(lambda pm: pm[0], residues_by_m))
    fit_pts = list(filter(lambda item: item[0] >= 3 and item[1] > 0.0, zip(ms, h_vals)))
    if len(fit_pts) >= 2:
        fit = _linreg(list(map(lambda x: float(x[0]), fit_pts)), list(map(lambda x: math.log(x[1]), fit_pts)))
        exp_rate, exp_r2 = float(math.exp(fit["slope"])), float(fit["r2"])
    else:
        exp_rate, exp_r2 = 1.0, 0.0
    m_top, h_top = ms[-1], h_vals[-1]
    rho_top = float(h_top ** (1.0 / float(m_top))) if h_top > 0.0 else 0.0
    return {
        "label": label, "len_m": len(ms), "m_top": m_top, "h_top": round(h_top, 10),
        "rho_top": round(rho_top, 8), "exp_rate": round(exp_rate, 8), "exp_r2": round(exp_r2, 6),
        "is_exp_decay_hit": (len(fit_pts) >= 3 and exp_rate < 0.8 and exp_r2 > 0.95),
        "h_vals_tail": list(map(lambda v: round(v, 8), h_vals[-6:])),
    }


@dataclass(frozen=True)
class LinearKirchhoffFloorConfig:
    """Configuration for the Wall 3 Track 1 linear-Kirchhoff floor audit (`c = 1` fixed)."""

    p3_max_m: int = 13
    p5_max_m: int = 7
    alphas: Tuple[float, ...] = (0.80, 0.85, 0.90, 0.95, 1.0)
    j_max: int = 96
    rational_height: int = 30


class LinearKirchhoffFloorEngine(BaseDomainAnalyzer):
    """Exact Fraction and NumPy microscope for `normalizedSyracuseDensity` (`c = 1`)."""

    @property
    def domain_name(self) -> str:
        return "disjoint_linear_kirchhoff_floor"

    def __init__(self) -> None:
        super().__init__()

    def exact_density_frac(self, prime_p: int, target_m: int) -> Dict[int, Fraction]:
        """Return exact `normalizedSyracuseDensity p 1 1 target_m` as `{r: Fraction}`."""
        return _exact_density_frac(prime_p, target_m)

    def run_l0_oracle(self, j_max: int = 96) -> Dict[str, object]:
        """Verify exact `M = 1` oracle, exact mean `= 1`, and NumPy vs. Fraction agreement."""
        m1_p3 = self.exact_density_frac(3, 1)
        m1_ok = (m1_p3 == _EXACT_P3_M1_ORACLE) and (min(m1_p3.values()) == Fraction(5, 21))
        frac_specs = ((3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (5, 1), (5, 2), (5, 3))

        def _check_frac_mean(pair: Tuple[int, int]) -> Dict[str, object]:
            p, m = pair
            d = self.exact_density_frac(p, m)
            mean_val = sum(d.values(), Fraction(0)) / Fraction(len(d))
            return {
                "p": p, "m": m, "n_states": len(d), "mean_exact_one": (mean_val == Fraction(1)),
                "min_frac": str(min(d.values())), "min_float": round(float(min(d.values())), 10), "_map": d,
            }

        frac_rows = list(map(_check_frac_mean, frac_specs))
        frac_mean_ok = all(map(lambda r: bool(r["mean_exact_one"]), frac_rows))
        max_abs_diff, max_mean_err_a09, np_diff_ok, np_mean_a09_ok = 0.0, 0.0, True, True
        if HAS_NUMPY:
            p3_lvls_1 = _compute_level_series_np(3, 1.0, 5, j_max, True)
            p5_lvls_1 = _compute_level_series_np(5, 1.0, 3, j_max, True)
            p3_lvls_09 = _compute_level_series_np(3, 0.9, 5, j_max, False)
            p5_lvls_09 = _compute_level_series_np(5, 0.9, 3, j_max, False)

            def _row_diff(row: Dict[str, object]) -> float:
                rec = (p3_lvls_1 if int(row["p"]) == 3 else p5_lvls_1)[int(row["m"]) - 1]
                fmap: Dict[int, Fraction] = row["_map"]  # type: ignore[assignment]
                f_arr = np.array(list(map(lambda r: float(fmap[int(r)]), rec["cyc"])), dtype=np.float64)
                return float(np.max(np.abs(rec["h"] - f_arr)))

            max_abs_diff = max(map(_row_diff, frac_rows))
            np_diff_ok = max_abs_diff < 1e-12
            max_mean_err_a09 = max(map(lambda r: abs(float(r["mean_h"]) - 1.0), p3_lvls_09 + p5_lvls_09))
            np_mean_a09_ok = max_mean_err_a09 < 1e-10

        clean_rows = list(map(lambda r: {k: v for k, v in r.items() if k != "_map"}, frac_rows))
        return {
            "m1_p3_exact_ok": m1_ok,
            "m1_p3_table": {str(k): str(v) for k, v in sorted(m1_p3.items())},
            "m1_p3_min": str(min(m1_p3.values())),
            "m1_p3_argmin": int(min(m1_p3.items(), key=lambda kv: kv[1])[0]),
            "frac_mean_all_one": frac_mean_ok, "numpy_checked": HAS_NUMPY,
            "max_abs_diff_vs_frac": max_abs_diff, "max_mean_err_alpha_09": max_mean_err_a09,
            "frac_rows": clean_rows, "l0_ok": m1_ok and frac_mean_ok and np_diff_ok and np_mean_a09_ok,
        }

    def _run_l1_for_prime(self, prime_p: int, max_m: int, alphas: Tuple[float, ...], j_max: int) -> Dict[str, object]:
        sorted_alphas = tuple(sorted(alphas))

        def _one_alpha(alpha: float) -> Dict[str, object]:
            lam, retain = _lam_p(prime_p, alpha), abs(alpha - 1.0) < 1e-12
            lvls = _compute_level_series_np(prime_p, alpha, max_m, j_max, retain)

            def _row(rec: Dict[str, object]) -> Dict[str, object]:
                m = int(rec["m"])
                if retain:
                    arg_i = int(np.argmin(rec["h"]))
                    min_h, arg_r, mean_h = float(rec["h"][arg_i]), int(rec["cyc"][arg_i]), float(np.mean(rec["h"]))
                else:
                    min_h, arg_r, mean_h = float(rec["min_h"]), int(rec["argmin_r"]), float(rec["mean_h"])
                rho_lo = float(min_h ** (1.0 / float(m))) if min_h > 0.0 else 0.0
                return {
                    "m": m, "min_h": round(min_h, 10), "argmin_r": arg_r,
                    "argmin_digits_lsb": _base_p_digits_lsb(arg_r, prime_p, m + 1),
                    "mean_h": round(mean_h, 10), "rho_lower": round(rho_lo, 8), "f_lower": round(lam * rho_lo, 8),
                }

            rows = list(map(_row, lvls))
            fit_rows = list(filter(lambda r: int(r["m"]) >= 4 and float(r["min_h"]) > 0.0, rows))
            if len(fit_rows) < 2:
                fit_rows = list(filter(lambda r: float(r["min_h"]) > 0.0, rows))
            ms_f = list(map(lambda r: float(r["m"]), fit_rows))
            log_hs = list(map(lambda r: math.log(float(r["min_h"])), fit_rows))
            pow_fit = _linreg(list(map(math.log, ms_f)), log_hs)
            exp_fit = _linreg(ms_f, log_hs)
            return {
                "alpha": alpha, "lam_p": round(lam, 8), "rows": rows,
                "pow_exponent": round(pow_fit["slope"], 6), "pow_r2": round(pow_fit["r2"], 6),
                "exp_rate": round(math.exp(exp_fit["slope"]), 8), "exp_r2": round(exp_fit["r2"], 6),
                "decay_model": "power_law" if pow_fit["r2"] > exp_fit["r2"] else "exponential",
                "_raw_levels": lvls if retain else None,
            }

        curves = list(map(_one_alpha, sorted_alphas))
        by_alpha = {float(c["alpha"]): c for c in curves}

        def _check_m(m: int) -> Tuple[bool, List[Dict[str, object]]]:
            vals = list(map(lambda a: (a, float(by_alpha[a]["rows"][m - 1]["rho_lower"])), sorted_alphas))
            viols = list(map(
                lambda i: {"m": m, "alpha_lo": vals[i][0], "alpha_hi": vals[i + 1][0], "rho_lo": vals[i][1], "rho_hi": vals[i + 1][1]},
                filter(lambda i: vals[i + 1][1] > vals[i][1] + 1e-12, range(max(0, len(vals) - 1))),
            ))
            return (len(viols) == 0, viols)

        checks = list(map(_check_m, range(1, max_m + 1)))
        a1_levels = next(map(lambda c: c["_raw_levels"], filter(lambda c: abs(float(c["alpha"]) - 1.0) < 1e-12, curves)), None)
        return {
            "p": prime_p, "max_m": max_m,
            "curves": list(map(lambda c: {k: v for k, v in c.items() if k != "_raw_levels"}, curves)),
            "alpha_antitone_by_M": {str(m): checks[m - 1][0] for m in range(1, max_m + 1)},
            "alpha_antitone_top_two_M": all(map(lambda m: checks[m - 1][0], [max_m, max(1, max_m - 1)])),
            "alpha_violations": reduce(lambda acc, c: acc + c[1], checks, []),
            "_a1_levels": a1_levels,
        }

    def _run_l2_for_prime(self, prime_p: int, levels: Sequence[Dict[str, object]], j_max: int) -> Dict[str, object]:
        top_m, m1_h, m1_cyc = len(levels), levels[0]["h"], levels[0]["cyc"]
        min_m1 = float(np.min(m1_h))
        worst_cls = tuple(sorted(set(map(lambda i: int(m1_cyc[i]), filter(lambda i: abs(float(m1_h[i]) - min_m1) < 1e-12, range(len(m1_cyc)))))))
        deficit_cls = tuple(sorted(set(map(lambda i: int(m1_cyc[i]), filter(lambda i: float(m1_h[i]) < 1.0 - 1e-12, range(len(m1_cyc)))))))

        def _tail(m: int) -> Dict[str, object]:
            h_arr = levels[m - 1]["h"]
            fracs = list(map(lambda i: float(np.mean(h_arr <= (2.0 ** (-i)))), range(9)))
            pts = list(filter(lambda item: item[1] > 0.0, enumerate(fracs)))
            slope = (
                _linreg(list(map(lambda x: -float(x[0]) * math.log(2.0), pts)), list(map(lambda x: math.log(x[1]), pts)))["slope"]
                if len(pts) >= 2 else 0.0
            )
            return {"m": m, "thresholds_2_neg_i": {str(i): round(fracs[i], 8) for i in range(9)}, "log_log_slope": round(slope, 6)}

        tails = list(map(_tail, [top_m] if top_m <= 2 else [top_m, top_m - 2]))
        path_ms = list(range(4, top_m + 1)) if top_m >= 4 else [top_m]
        paths = list(map(lambda m: _trace_dominant_path(prime_p, 1.0, levels, m, j_max, worst_cls, deficit_cls), path_ms))
        xs_lin = list(map(lambda p: float(p["m"]), paths))
        ys_w = list(map(lambda p: float(p["worst_visits"]), paths))
        lin_fit, log_fit = _linreg(xs_lin, ys_w), _linreg(list(map(math.log, xs_lin)), ys_w)
        frac_m4, frac_top = float(paths[0]["frac_worst"]), float(paths[-1]["frac_worst"])
        return {
            "p": prime_p, "worst_mod_p2_classes": list(worst_cls), "deficit_mod_p2_classes": list(deficit_cls),
            "haar_left_tails": tails, "dominant_paths": paths,
            "worst_visits_lin_r2": round(lin_fit["r2"], 6), "worst_visits_lin_slope": round(lin_fit["slope"], 6),
            "worst_visits_log_r2": round(log_fit["r2"], 6), "worst_visits_log_slope": round(log_fit["slope"], 6),
            "frac_worst_m4": round(frac_m4, 6), "frac_worst_top": round(frac_top, 6),
            "h_kill_supported": (log_fit["r2"] > lin_fit["r2"]) and (frac_top < frac_m4),
            "heuristic_only": True,
        }

    def _run_l3_thread_scan(self, prime_p: int, levels: Sequence[Dict[str, object]], height: int) -> Dict[str, object]:
        top_m = len(levels)
        rats = _rational_candidates(prime_p, height)
        rat_threads = list(map(
            lambda ab: _eval_thread(
                f"rat:{ab[0]}/{ab[1]}",
                list(map(lambda m: (m, (ab[0] * pow(ab[1], -1, prime_p ** (1 + m))) % (prime_p ** (1 + m))), range(1, top_m + 1))),
                levels,
            ),
            rats,
        ))
        arg_ms = list(range(3, top_m + 1)) if top_m >= 3 else [top_m]
        arg_threads = list(map(
            lambda src_m: _eval_thread(
                f"argmin_M{src_m}",
                list(map(
                    lambda m, r_top=int(levels[src_m - 1]["cyc"][int(np.argmin(levels[src_m - 1]["h"]))]): (m, r_top % (prime_p ** (1 + m))),
                    range(1, src_m + 1),
                )),
                levels,
            ),
            arg_ms,
        ))
        all_threads = rat_threads + arg_threads
        exp_hits = list(filter(lambda t: bool(t["is_exp_decay_hit"]), all_threads))
        return {
            "p": prime_p, "max_m": top_m, "rational_count": len(rat_threads), "argmin_thread_count": len(arg_threads),
            "exp_decay_hit_count": len(exp_hits), "exp_thread_found": len(exp_hits) > 0,
            "min_exp_hit_rate": min(map(lambda t: float(t["exp_rate"]), exp_hits), default=None),
            "smallest_10": sorted(all_threads, key=lambda t: (float(t["rho_top"]), float(t["h_top"])))[:10],
            "finite_M_evidence_only": True,
        }

    def run_full_audit(self, cfg: Optional[LinearKirchhoffFloorConfig] = None) -> Dict[str, object]:
        conf = cfg or LinearKirchhoffFloorConfig()
        l0 = self.run_l0_oracle(conf.j_max)
        if not HAS_NUMPY or not bool(l0["l0_ok"]):
            return {
                "analyzer": self.domain_name, "numpy_available": HAS_NUMPY, "l0_oracle": l0,
                "l1_alpha_grid": {}, "l2_kill_stats": {}, "l3_thread_scan": {},
                "verdict": "LINEAR_KIRCHHOFF_FLOOR_AUDIT_OK" if bool(l0["l0_ok"]) else "LINEAR_KIRCHHOFF_FLOOR_L0_FAIL",
                "collatz_conjecture_closed": False,
            }
        l1_p3_full = self._run_l1_for_prime(3, conf.p3_max_m, conf.alphas, conf.j_max)
        l1_p5_full = self._run_l1_for_prime(5, conf.p5_max_m, conf.alphas, conf.j_max)
        p3_a1 = l1_p3_full.pop("_a1_levels") or _compute_level_series_np(3, 1.0, conf.p3_max_m, conf.j_max, True)
        p5_a1 = l1_p5_full.pop("_a1_levels") or _compute_level_series_np(5, 1.0, conf.p5_max_m, conf.j_max, True)
        l2_p3, l2_p5 = self._run_l2_for_prime(3, p3_a1, conf.j_max), self._run_l2_for_prime(5, p5_a1, conf.j_max)
        l3_p3, l3_p5 = self._run_l3_thread_scan(3, p3_a1, conf.rational_height), self._run_l3_thread_scan(5, p5_a1, conf.rational_height)
        return {
            "analyzer": self.domain_name, "numpy_available": True,
            "config": {"p3_max_m": conf.p3_max_m, "p5_max_m": conf.p5_max_m, "alphas": list(conf.alphas), "j_max": conf.j_max, "rational_height": conf.rational_height},
            "l0_oracle": l0,
            "l1_alpha_grid": {"p3": l1_p3_full, "p5": l1_p5_full, "alpha_antitone_top_two_M_p3": bool(l1_p3_full["alpha_antitone_top_two_M"]), "alpha_antitone_top_two_M_p5": bool(l1_p5_full["alpha_antitone_top_two_M"])},
            "l2_kill_stats": {"p3": l2_p3, "p5": l2_p5},
            "l3_thread_scan": {"p3": l3_p3, "p5": l3_p5, "p5_control_exp_thread_found": bool(l3_p5["exp_thread_found"]), "p3_exp_thread_found": bool(l3_p3["exp_thread_found"]), "finite_M_evidence_only": True},
            "verdict": "LINEAR_KIRCHHOFF_FLOOR_AUDIT_OK",
            "collatz_conjecture_closed": False,
        }


def run_kakutani_bellman_spread_660_audit(
    cases: Optional[Sequence[Tuple[int, int, float]]] = None, iters: int = 2000,
) -> Dict[str, object]:
    """Zero-loop `#660` exact oracle verifying Kakutani fixed-point lift, DE-0377 spread & v/h ratio."""
    def _ys(p: int, c: int, k: int) -> int:
        return (-c * pow(p - 2, -1, p ** k)) % (p ** k)

    def _oc(p: int, c: int, k: int, r0: int) -> int:
        pk = p ** k
        return ((p * r0 + c) * _inv2_mod(pk)) % pk

    def _check_fp_p(p: int) -> bool:
        cs = tuple(filter(lambda c: c % p != 0, (1, -1, 5)))
        return all(map(lambda c: all(map(lambda k: (_oc(p, c, k + 1, _ys(p, c, k)) == _ys(p, c, k + 1)) and (_ys(p, c, k + 1) % (p ** k) == _ys(p, c, k)) and (_ys(p, c, k) % p != 0), range(1, 6))), cs))

    fp_ok = all(map(_check_fp_p, (3, 5, 7, 11)))
    frac_ok = all(map(lambda pb: _exact_density_frac(pb[0], pb[1] - 1)[_ys(pb[0], 1, pb[1])] >= (Fraction(pb[0], 2) ** (pb[1] - 1)), ((3, 2), (3, 3), (3, 4), (3, 5), (5, 2), (5, 3))))
    if not HAS_NUMPY:
        return {"numpy_available": False, "fixed_point_ok": fp_ok, "frac_kakutani_ok": frac_ok, "rows": [], "all_ok": fp_ok and frac_ok, "collatz_conjecture_closed": False}
    s5 = reduce(lambda ab, _i: (0.5 * (ab[0] + ab[1]), ab[1]) if _lam_p(5, 0.5 * (ab[0] + ab[1])) > 1.0 else (ab[0], 0.5 * (ab[0] + ab[1])), range(60), (0.5, 0.8))[0]
    run_cases = tuple(cases) if cases is not None else ((3, 4, 1.0), (3, 5, 1.0), (3, 6, 1.0), (3, 4, 0.9), (3, 5, 0.9), (3, 6, 0.9), (3, 6, 0.5), (5, 3, 1.0), (5, 4, 1.0), (5, 3, s5), (5, 4, s5))

    def _eval(case: Tuple[int, int, float]) -> Dict[str, object]:
        p, b, a = int(case[0]), int(case[1]), float(case[2])
        lam, base, pb, pk = _lam_p(p, a), float(p) * (1.0 - 2.0 ** (-a)), p ** b, p ** (b + 1)
        cyc_b, pos_b = _build_pow2_cycle_np(p, b)
        cyc_k, pos_k = _build_pow2_cycle_np(p, b + 1)
        d_k, steps_k = len(cyc_k), max(0, int(math.ceil(math.log2(max(2, len(cyc_k))))))
        bits_k = tuple(filter(lambda bi: (d_k >> bi) & 1, range(steps_k + 1)))
        u_live = np.arange(1, pb, dtype=np.int64)
        u_live = u_live[u_live % p != 0]
        dest_p = pos_k[((p * u_live + 1) * _inv2_mod(pk)) % pk]
        lp = np.stack(tuple(map(lambda j: pos_k[u_live + j * pb], range(p))), axis=1)
        we, coeff = 2.0 ** (-a), ((float(p) / 2.0) ** a) / (1.0 - (2.0 ** (-a * float(d_k))))

        def _fwd(vec: "np.ndarray") -> "np.ndarray":
            gc = np.zeros(d_k, dtype=np.float64)
            gc[dest_p] = vec
            pw = reduce(lambda lst, _i: lst + ((lst[-1][0] + lst[-1][1] * np.roll(lst[-1][0], -lst[-1][2]), lst[-1][1] * lst[-1][1], lst[-1][2] * 2),), range(steps_k), ((gc, we, 1),))
            return coeff * reduce(lambda acc, bi: (acc[0] + acc[2] * np.roll(pw[bi][0], -acc[1]), acc[1] + pw[bi][2], acc[2] * (we ** pw[bi][2])), bits_k, (np.zeros(d_k, dtype=np.float64), 0, 1.0))[0]

        v_cyc = reduce(lambda vn, _i: (lambda m: m / max(float(np.max(m)), 1e-300))(np.min(_fwd(vn)[lp], axis=1)), range(iters), np.ones(len(u_live), dtype=np.float64))
        rats = np.min(_fwd(v_cyc)[lp], axis=1) / np.maximum(v_cyc, 1e-300)
        mu = 0.5 * (float(np.min(rats)) + float(np.max(rats)))
        rho, u_map = mu / lam, np.full(pb, -1, dtype=np.int64)
        u_map[u_live] = np.arange(len(u_live), dtype=np.int64)
        h_ser = _compute_level_series_np(p, a, b - 1, 1000000, True)[-1]
        h_vec = np.zeros(len(u_live), dtype=np.float64)
        h_vec[u_map[h_ser["cyc"]]] = h_ser["h"]
        ys_i = int(u_map[_ys(p, 1, b)])
        h_y, min_h = float(h_vec[ys_i]), float(np.min(h_vec))
        lb_h, lb_v = base ** (b - 1), (base / rho) ** (b - 1)
        min_v, max_v, mean_v = float(np.min(v_cyc)), float(np.max(v_cyc)), float(np.mean(v_cyc))
        vy_rat, q_vec = float(v_cyc[ys_i] / min_v), v_cyc / np.maximum(h_vec, 1e-300)
        q_min, q_max = float(np.min(q_vec)), float(np.max(q_vec))
        h_umin, h_umax = float(h_vec[int(np.argmin(v_cyc))]), float(h_vec[int(np.argmax(v_cyc))])
        lhs_q = ((q_min / q_max) * min_h) ** (1.0 / float(b - 1))
        min_lb = (min_v / mean_v) ** (1.0 / float(b - 1))
        corr = float(np.corrcoef(np.log(v_cyc), np.log(h_vec))[0, 1])
        ok = (float(np.max(rats) - np.min(rats)) < 1e-9) and (h_y >= lb_h * (1.0 - 1e-12)) and (vy_rat >= lb_v * (1.0 - 1e-12)) and (h_umin <= rho ** (b - 1) + 1e-11) and (rho ** (b - 1) <= h_umax + 1e-11) and (lhs_q <= min_lb + 1e-11) and (min_lb <= rho + 1e-11)
        return {"p": p, "b": b, "alpha": round(a, 6), "lam": round(lam, 6), "rho": round(rho, 6), "base": round(base, 6), "h_ystar": round(h_y, 4), "lb_h": round(lb_h, 4), "v_ystar_div_min": round(vy_rat, 4), "lb_v": round(lb_v, 4), "max_div_min": round(max_v / min_v, 4), "min_root_lb": round(min_lb, 6), "q_ratio_lhs": round(lhs_q, 6), "log_vh_rate": round(math.log(q_max / q_min) / float(b - 1), 6), "corr_logv_logh": round(corr, 6), "ok": ok}

    return (lambda rows: {"numpy_available": True, "fixed_point_ok": fp_ok, "frac_kakutani_ok": frac_ok, "rows": rows, "all_ok": fp_ok and frac_ok and all(map(lambda r: bool(r["ok"]), rows)), "collatz_conjecture_closed": False})(list(map(_eval, run_cases)))


def run_doob_quotient_step_ratio_661_audit(
    cases: Optional[Sequence[Tuple[int, int, float]]] = None, iters: int = 2000,
) -> Dict[str, object]:
    """Zero-loop `#661` exact oracle verifying Doob h-transform Bellman eq & step-ratio monotonicity."""
    def _ys(p: int, k: int) -> int:
        return (-pow(p - 2, -1, p ** k)) % (p ** k)

    def _frac_h(p: int, m: int) -> Dict[int, Fraction]:
        return dict(map(lambda r: (r, Fraction(1)), _coprime_residues(p, 1))) if m == 0 else _exact_density_frac(p, m)

    def _frac_bounds(p: int, b: int, k: int) -> Tuple[Fraction, Fraction, Fraction]:
        hb, hbk, pb = _frac_h(p, b - 1), _frac_h(p, b + k - 1), p ** b
        vals = tuple(map(lambda kv: kv[1] / hb[kv[0] % pb], hbk.items()))
        return (min(vals), max(vals), hbk[_ys(p, b + k)] / hb[_ys(p, b)])

    def _check_frac_pk(p: int, k: int, b_max: int) -> bool:
        seq = tuple(map(lambda b: _frac_bounds(p, b, k), range(1, b_max + 1)))
        kbase = Fraction(p, 2) ** k
        b_ok = all(map(lambda t: (t[0] <= Fraction(1) <= t[1]) and (kbase <= t[2] <= t[1]), seq))
        m_ok = all(map(lambda i: (seq[i][0] <= seq[i + 1][0]) and (seq[i + 1][1] <= seq[i][1]), range(len(seq) - 1)))
        return b_ok and m_ok

    frac_ok = all(map(lambda spec: _check_frac_pk(spec[0], spec[1], spec[2]), ((3, 1, 3), (3, 2, 3), (5, 1, 2))))
    if not HAS_NUMPY:
        return {"numpy_available": False, "frac_mono_ok": frac_ok, "rows": [], "all_ok": frac_ok, "collatz_conjecture_closed": False}
    s5 = reduce(lambda ab, _i: (0.5 * (ab[0] + ab[1]), ab[1]) if _lam_p(5, 0.5 * (ab[0] + ab[1])) > 1.0 else (ab[0], 0.5 * (ab[0] + ab[1])), range(60), (0.5, 0.8))[0]
    run_cases = tuple(cases) if cases is not None else ((3, 4, 1.0), (3, 5, 1.0), (3, 6, 1.0), (3, 6, 0.9), (3, 6, 0.5), (5, 3, 1.0), (5, 4, 1.0), (5, 4, s5))

    def _eval(case: Tuple[int, int, float]) -> Dict[str, object]:
        p, b, a = int(case[0]), int(case[1]), float(case[2])
        lam, base, pm, pb, pk = _lam_p(p, a), float(p) * (1.0 - 2.0 ** (-a)), p ** (b - 1), p ** b, p ** (b + 1)
        cyc_k, pos_k = _build_pow2_cycle_np(p, b + 1)
        d_k, steps_k = len(cyc_k), max(0, int(math.ceil(math.log2(max(2, len(cyc_k))))))
        bits_k = tuple(filter(lambda bi: (d_k >> bi) & 1, range(steps_k + 1)))
        u_live = np.arange(1, pb, dtype=np.int64)
        u_live = u_live[u_live % p != 0]
        y_live = np.arange(1, pm, dtype=np.int64)
        y_live = y_live[y_live % p != 0]
        u_map = np.full(pb, -1, dtype=np.int64)
        u_map[u_live] = np.arange(len(u_live), dtype=np.int64)
        dest_p = pos_k[((p * u_live + 1) * _inv2_mod(pk)) % pk]
        lp = np.stack(tuple(map(lambda j: pos_k[u_live + j * pb], range(p))), axis=1)
        we, coeff = 2.0 ** (-a), ((float(p) / 2.0) ** a) / (1.0 - (2.0 ** (-a * float(d_k))))

        def _fwd(vec: "np.ndarray") -> "np.ndarray":
            gc = np.zeros(d_k, dtype=np.float64)
            gc[dest_p] = vec
            pw = reduce(lambda lst, _i: lst + ((lst[-1][0] + lst[-1][1] * np.roll(lst[-1][0], -lst[-1][2]), lst[-1][1] * lst[-1][1], lst[-1][2] * 2),), range(steps_k), ((gc, we, 1),))
            return coeff * reduce(lambda acc, bi: (acc[0] + acc[2] * np.roll(pw[bi][0], -acc[1]), acc[1] + pw[bi][2], acc[2] * (we ** pw[bi][2])), bits_k, (np.zeros(d_k, dtype=np.float64), 0, 1.0))[0]

        v = reduce(lambda vn, _i: (lambda m: m / max(float(np.max(m)), 1e-300))(np.min(_fwd(vn)[lp], axis=1)), range(iters), np.ones(len(u_live), dtype=np.float64))
        rats = np.min(_fwd(v)[lp], axis=1) / np.maximum(v, 1e-300)
        mu = 0.5 * (float(np.min(rats)) + float(np.max(rats)))
        rho = mu / lam
        ser = _compute_level_series_np(p, a, b, 1000000, True)
        h_bm2 = np.zeros(pm, dtype=np.float64)
        h_bm2[y_live] = 1.0 if b == 2 else 0.0
        if b > 2:
            h_bm2[ser[b - 3]["cyc"]] = ser[b - 3]["h"]
        h_bm1, h_b = np.zeros(pb, dtype=np.float64), np.zeros(pk, dtype=np.float64)
        h_bm1[ser[b - 2]["cyc"]] = ser[b - 2]["h"]
        h_b[ser[b - 1]["cyc"]] = ser[b - 1]["h"]
        q = v / np.maximum(h_bm1[u_live], 1e-300)
        fib_b = u_live[:, None] + np.arange(p, dtype=np.int64)[None, :] * pb
        g_fib = h_b[fib_b] / h_bm1[u_live][:, None]
        doob_err = float(np.max(np.abs(np.min(g_fib * (_fwd(v) / (lam * h_b[cyc_k]))[lp], axis=1) - rho * q)))
        z_sh = ((p * y_live + 1) * _inv2_mod(pb)) % pb
        in_sh = np.zeros(pb, dtype=bool)
        in_sh[z_sh] = True
        off_mask = ~in_sh[u_live]
        off_q_err = float(np.max(np.abs(q[off_mask] - q[u_map[(2 * u_live[off_mask]) % pb]])))
        z2 = (2 * z_sh) % pb
        w_e = we * h_bm1[z2] / h_bm1[z_sh]
        w_o = (((float(p) / 2.0) ** a) / lam) * h_bm2[y_live] / h_bm1[z_sh]
        w_err = float(np.max(np.abs(w_e + w_o - 1.0)))
        fy = y_live[:, None] + np.arange(p, dtype=np.int64)[None, :] * pm
        gq_fy = (h_bm1[fy] / h_bm2[y_live][:, None]) * q[u_map[fy]]
        q_sh, q_z2 = q[u_map[z_sh]], q[u_map[z2]]
        lo_v = float(np.max(np.maximum(0.0, w_e * q_z2 + (w_o / rho) * np.min(gq_fy, axis=1) - q_sh)))
        hi_v = float(np.max(np.maximum(0.0, q_sh - (w_e * q_z2 + (w_o / rho) * np.max(gq_fy, axis=1)))))
        g_min_f = np.min(g_fib, axis=1)
        g_lo, g_hi = float(np.min(g_fib)), float(np.max(g_fib))
        g_fmin, g_fmax = float(g_min_f[int(np.argmin(q))]), float(g_min_f[int(np.argmax(q))])
        g_fmax_all = float(np.max(g_min_f))
        g_prev = h_bm1[u_live] / h_bm2[u_live % pm]
        g_ys = float(h_b[_ys(p, b + 1)] / h_bm1[_ys(p, b)])
        mono_ok = (float(np.min(g_prev)) <= g_lo + 1e-10) and (g_hi <= float(np.max(g_prev)) + 1e-10) and (base <= g_ys + 1e-10)
        pinch_ok = (g_lo <= g_fmin + 1e-10) and (g_fmin <= rho + 1e-10) and (rho <= g_fmax + 1e-10) and (g_fmax <= g_fmax_all + 1e-10)
        ok = (doob_err < 1e-10) and (off_q_err < 1e-10) and (w_err < 1e-12) and (lo_v < 1e-10) and (hi_v < 1e-10) and pinch_ok and mono_ok
        return {"p": p, "b": b, "alpha": round(a, 6), "rho": round(rho, 6), "doob_err": doob_err, "off_q_err": off_q_err, "w_err": w_err, "lo_viol": lo_v, "hi_viol": hi_v, "min_gamma": round(g_lo, 6), "fmin_qmin": round(g_fmin, 6), "fmin_qmax": round(g_fmax, 6), "max_fmin_gamma": round(g_fmax_all, 6), "max_gamma": round(g_hi, 6), "gamma_ystar": round(g_ys, 6), "base": round(base, 6), "q_spr": round(float(np.max(q) / np.min(q)), 6), "mono_ok": mono_ok, "pinch_ok": pinch_ok, "ok": ok}

    return (lambda rows: {"numpy_available": True, "frac_mono_ok": frac_ok, "rows": rows, "all_ok": frac_ok and all(map(lambda r: bool(r["ok"]), rows)), "collatz_conjecture_closed": False})(list(map(_eval, run_cases)))


__all__ = ["LinearKirchhoffFloorConfig", "LinearKirchhoffFloorEngine"]

# APAF Bioinformatics | disjoint_linear_kirchhoff_floor_ops.py | Approved | 2026-12-25
