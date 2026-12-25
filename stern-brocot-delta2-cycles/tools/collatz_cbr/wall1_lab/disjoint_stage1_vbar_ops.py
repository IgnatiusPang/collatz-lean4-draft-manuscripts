"""Stage 1 `vBar`, `TopShellMaxEnv`, & starvation-escape discovery probe (`#423` pinhole).

Implements three strictly zero-loop, Python 3.9.6-safe sub-probes on top of `collatz-disjoint-set-lab`:
- **B1 (`LogarithmicPointwiseSeedCesaroTowerFloor` & Negative Moments):** Fast single-cycle
  backward doubling solver for `towerEigVec k` (`k = 1..max_k`, cross-checked against exact
  `Fraction` at `k = 1..4`), evaluating `vBar_D(w)` and `v^(k)(w) * (log_3 w + 2)` on `1/13`
  lifts, `DE-0142` `r_min(m)` lifts, `DE-0144` `a = 4` minimisers, and empirical negative moments
  `E_k[(v^(k))^{-p}]` plus coupled 1-step conditional fibre ratios.
- **B2 (`TopShellMaxEnvBoundedMeanHypothesis` & mod-`3^k` DFT):** Empirical mean and 95th/99th
  percentiles of `V_*^{(D)}(n)` over full trees and top shells `[2^{B-1}, 2^B)` (`B = 10..16`),
  plus exact mod-`3^k` DFT Wiener `L^1` norms and Parseval residuals against `DE-0136`'s `(3/2)^k`
  Kakutani spike.
- **B3 (Starvation-Seed Self-Correction):** Depth-layer mod-`9`/mod-`27` TV and `frac(7 mod 9)`
  relaxation starting directly from starvation seeds `(7, 25, 79, 241)` across `3x+1`, `3x-1`,
  and `3x+5`.
"""

from __future__ import annotations

import cmath
from collections import Counter
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import accumulate
import math
from typing import Dict, List, Sequence, Tuple

from .disjoint_branch_sampler_ops import DisjointBranchSetSampler
from .disjoint_q1_primitives import q1_fwd_step_np, q1_trans_step_np
from .domain_base import BaseDomainAnalyzer
from .symbolic import HAS_SYMPY

try:
    import numpy as np

    HAS_NUMPY = True
except ImportError:  # pragma: no cover - pure stdlib fallback
    HAS_NUMPY = False

if HAS_SYMPY:  # pragma: no cover - optional algebraic guard
    from sympy import Rational as _SympyRational
else:  # pragma: no cover - dual-interpreter fallback
    _SympyRational = None

_ONE_OVER_13_LIFTS: Tuple[int, ...] = (7, 25, 79, 241, 727, 2185, 6559, 19681, 59047, 177145)
_DE0142_RMIN_LIFTS: Tuple[int, ...] = (7, 25, 115, 79, 565, 2023, 34585, 264463, 973051)
_DE0144_A4_SEEDS: Tuple[int, ...] = (87316, 441610)
_TYPICAL_ROOTS: Tuple[int, ...] = (5, 11, 85, 341)
_STARVATION_ROOTS: Tuple[int, ...] = (7, 25, 79, 115, 241)


@lru_cache(maxsize=None)
def _exact_tower_eigvec_frac(k_level: int, r_val: int) -> Fraction:
    """Exact rational replica of Lean `#389` `towerEigVec k r` for `k <= 4` parity checks."""
    if k_level <= 0 or r_val % 3 == 0:
        return Fraction(0)
    if k_level == 1:
        return Fraction(7 if r_val % 3 == 1 else 14)
    mod_cur = 3 ** k_level
    mod_prev = 3 ** (k_level - 1)
    period = 2 * mod_prev
    scale = Fraction(1 << period, (1 << period) - 1)

    def _rhs(rm: int) -> Fraction:
        rm_m = rm % mod_cur
        if rm_m % 3 == 2 and ((2 * rm_m - 1) // 3) % 3 != 0:
            return Fraction(3, 2) * _exact_tower_eigvec_frac(k_level - 1, ((2 * rm_m - 1) // 3) % mod_prev)
        return Fraction(0)

    return scale * sum(
        map(lambda t: Fraction(1, 1 << t) * _rhs((r_val << t) % mod_cur), range(period)),
        Fraction(0),
    )


def _solve_next_tower_level(prev_vec: List[float], k_prev: int) -> List[float]:
    """Compute `towerEigVec (k_prev + 1)` in `O(3^{k_prev})` via one doubling cycle."""
    mod_prev = 3 ** k_prev
    mod_cur = mod_prev * 3
    period = 2 * mod_prev
    cycle_xs = tuple(accumulate(range(period - 1), lambda x, _i: (x * 2) % mod_cur, initial=1))
    rhs_cycle = tuple(
        map(
            lambda x: 1.5 * prev_vec[((2 * x - 1) // 3) % mod_prev]
            if (x % 9 in (2, 8))
            else 0.0,
            cycle_xs,
        )
    )
    n_terms = min(period, 64)
    scale = 1.0 if period >= 60 else (float(1 << period) / float((1 << period) - 1))
    v0 = scale * sum(
        map(lambda idx: math.ldexp(rhs_cycle[idx], -idx), range(n_terms))
    )
    # Propagate backwards along the cycle: `v(x_{t}) = rhs(x_{t}) + 0.5 * v(x_{t+1})`.
    rev_vals = tuple(
        accumulate(
            reversed(rhs_cycle[1:]),
            lambda nxt, r_val: r_val + 0.5 * nxt,
            initial=v0,
        )
    )
    # `rev_vals` holds `[v(x_0), v(x_{P-1}), v(x_{P-2}), ..., v(x_1)]`.
    out = [0.0] * mod_cur
    out[1] = v0

    def _assign(pair: Tuple[int, float]) -> None:
        out[pair[0]] = pair[1]

    tuple(map(_assign, zip(reversed(cycle_xs[1:]), rev_vals[1:])))
    return out


def _compute_tower_and_env(max_k: int) -> Tuple[List[List[float]], List[List[float]]]:
    """Return `(levels, max_envs)` indexed by `k = 0..max_k` (`levels[k]` has length `3^k`)."""
    v0 = [0.0]
    v1 = [0.0, 7.0, 14.0]
    e0 = [0.0]
    e1 = [0.0, 7.0, 14.0]

    def _step(
        acc: Tuple[List[List[float]], List[List[float]]],
        k_next: int,
    ) -> Tuple[List[List[float]], List[List[float]]]:
        levels, envs = acc
        prev_v = levels[-1]
        prev_e = envs[-1]
        mod_prev = len(prev_v)
        next_v = _solve_next_tower_level(prev_v, k_next - 1)
        next_e = list(
            map(
                lambda r: max(prev_e[r % mod_prev], next_v[r]),
                range(mod_prev * 3),
            )
        )
        return (levels + [next_v], envs + [next_e])

    return reduce(_step, range(2, max_k + 1), ([v0, v1], [e0, e1]))


def _vbar_value(levels: Sequence[Sequence[float]], d_horizon: int, w_val: int) -> float:
    max_d = min(d_horizon, len(levels) - 2)
    if max_d <= 0:
        return 0.0
    total = sum(map(lambda d: levels[d + 1][w_val % len(levels[d + 1])], range(1, max_d + 1)))
    return total / float(max_d)


def _quantile_sorted(sorted_vals: Sequence[float], frac: float) -> float:
    if not sorted_vals:
        return 0.0
    idx = min(len(sorted_vals) - 1, max(0, int(frac * float(len(sorted_vals) - 1))))
    return sorted_vals[idx]


def _mod3k_dft_stats(vec: Sequence[float], k_level: int) -> Dict[str, object]:
    """Exact DFT of `vec` over `Z / 3^k Z` (testing Wiener `L^1` growth & Parseval identity)."""
    mod_q = 3 ** k_level
    inv_n = 1.0 / float(mod_q)
    two_pi_over_n = -2.0 * math.pi * inv_n

    def _coeff(xi: int) -> complex:
        angle_step = two_pi_over_n * float(xi)
        return inv_n * sum(
            map(lambda r: vec[r] * cmath.rect(1.0, angle_step * float(r)), range(mod_q))
        )

    coeffs = tuple(map(_coeff, range(mod_q)))
    mags = tuple(map(abs, coeffs))
    wiener_l1 = sum(mags)
    l2_freq_sq = sum(map(lambda m: m * m, mags))
    l2_space_sq = sum(map(lambda v: v * v, vec)) * inv_n
    max_ac = max(mags[1:]) if mod_q > 1 else 0.0
    top_xi = max(range(1, mod_q), key=lambda i: mags[i]) if mod_q > 1 else 0
    return {
        "k_level": k_level,
        "mod_3k": mod_q,
        "dc_mean": mags[0],
        "wiener_l1": wiener_l1,
        "max_ac_coeff": max_ac,
        "top_ac_xi": top_xi,
        "parseval_defect": abs(l2_freq_sq - l2_space_sq),
        "wiener_over_dc": (wiener_l1 / mags[0]) if mags[0] > 0 else 0.0,
        "coeffs": coeffs,
    }


def _fourier_tree_residual(
    coeffs: Sequence[complex],
    members: Sequence[int],
    mod_q: int,
) -> Dict[str, float]:
    """Compare exact tree mean of `V_*` with AC Fourier sum `sum_{xi != 0} V_hat(xi) S_hat(-xi)`."""
    if not members:
        return {"ac_residual": 0.0, "abs_wiener_bound": 0.0}
    counts = Counter(map(lambda x: x % mod_q, members))
    inv_m = 1.0 / float(len(members))
    two_pi_over_n = 2.0 * math.pi / float(mod_q)
    items = tuple(counts.items())

    def _s_conj(xi: int) -> complex:
        step = two_pi_over_n * float(xi)
        return inv_m * sum(map(lambda kv: float(kv[1]) * cmath.rect(1.0, step * float(kv[0])), items))

    ac_sum = sum(map(lambda xi: coeffs[xi] * _s_conj(xi), range(1, mod_q)))
    wiener_ac = sum(map(abs, coeffs[1:]))
    return {
        "ac_residual": float(ac_sum.real),
        "abs_wiener_bound": float(wiener_ac),
    }


class Stage1VbarProbeEngine(BaseDomainAnalyzer):
    """Zero-loop Stage 1 probe for `#423`'s `vBar`, `TopShellMaxEnv`, & starvation escape."""

    def __init__(self, c_offset: int = 1) -> None:
        self.c_offset = int(c_offset)

    @property
    def domain_name(self) -> str:
        sign = "+" if self.c_offset >= 0 else "-"
        return f"stage1_vbar_probe_3x{sign}{abs(self.c_offset)}"

    def verify_solver_fraction_parity(self, max_check_k: int = 4) -> Dict[str, object]:
        """Cross-check single-cycle backward doubling solver against exact `Fraction` `#389`."""
        levels, _ = _compute_tower_and_env(max_check_k)

        def _level_err(k_lvl: int) -> float:
            mod_q = 3 ** k_lvl
            return max(
                map(
                    lambda r: abs(levels[k_lvl][r] - float(_exact_tower_eigvec_frac(k_lvl, r))),
                    range(mod_q),
                )
            )

        errs = tuple(map(_level_err, range(1, max_check_k + 1)))
        return {
            "max_check_k": max_check_k,
            "max_abs_err": max(errs) if errs else 0.0,
            "parity_ok": (max(errs) < 1e-12) if errs else True,
            "has_sympy": bool(HAS_SYMPY),
        }

    def probe_b1_vbar_and_negative_moments(self, max_k: int = 12) -> Dict[str, object]:
        """B1: Evaluate `vBar_D`, `DE-0142` log floor, negative moments, & coupled fibre ratios."""
        levels, _ = _compute_tower_and_env(max_k)
        d_top = max_k - 1

        def _seed_row(group: str, w_val: int) -> Dict[str, object]:
            mod_top = len(levels[max_k])
            vk = levels[max_k][w_val % mod_top]
            vb = _vbar_value(levels, d_top, w_val)
            log_fac = (math.log(float(w_val)) / math.log(3.0)) + 2.0
            return {
                "group": group,
                "seed": w_val,
                "mod_3_top": w_val % mod_top,
                "v_k": vk,
                "v_bar": vb,
                "v_k_times_log3_p2": vk * log_fac,
                "v_bar_times_log3_p2": vb * log_fac,
            }

        seed_rows = (
            tuple(map(lambda w: _seed_row("one_over_13", w), _ONE_OVER_13_LIFTS))
            + tuple(map(lambda w: _seed_row("de0142_rmin", w), _DE0142_RMIN_LIFTS))
            + tuple(map(lambda w: _seed_row("de0144_a4", w), _DE0144_A4_SEEDS))
            + tuple(map(lambda w: _seed_row("typical", w), _TYPICAL_ROOTS))
        )

        p_grid = (0.1, 0.25, 0.5, 1.0)

        def _level_moment_row(k_lvl: int) -> Dict[str, object]:
            vec = levels[k_lvl]
            mod_q = len(vec)
            coprime = tuple(filter(lambda r: r % 3 != 0, range(1, mod_q)))
            vals = tuple(map(lambda r: vec[r], coprime))
            n_c = float(len(vals))
            argmin_r = min(coprime, key=lambda r: vec[r])
            neg_m = dict(
                map(
                    lambda p: (f"p_{p}", sum(map(lambda v: v ** (-p), vals)) / n_c),
                    p_grid,
                )
            )
            tails = dict(
                map(
                    lambda eps: (
                        f"lt_{eps}",
                        float(sum(map(lambda v: 1 if v < eps else 0, vals))) / n_c,
                    ),
                    (1.0, 0.5, 0.25),
                )
            )
            out: Dict[str, object] = {
                "k_level": k_lvl,
                "n_coprime": len(vals),
                "min_v": min(vals),
                "max_v": max(vals),
                "argmin_r": argmin_r,
                "min_v_times_k": min(vals) * float(k_lvl),
                "neg_moments": neg_m,
                "lower_tails": tails,
            }
            if k_lvl < max_k:
                nxt = levels[k_lvl + 1]

                def _max_fibre_ratio(p: float) -> float:
                    return max(
                        map(
                            lambda r0: (
                                (
                                    (nxt[r0] ** (-p))
                                    + (nxt[r0 + mod_q] ** (-p))
                                    + (nxt[r0 + 2 * mod_q] ** (-p))
                                )
                                / 3.0
                            )
                            / (vec[r0] ** (-p)),
                            coprime,
                        )
                    )

                out["max_cond_fibre_ratio"] = dict(
                    map(lambda p: (f"p_{p}", _max_fibre_ratio(p)), p_grid)
                )
            return out

        level_rows = tuple(map(_level_moment_row, range(2, max_k + 1)))

        def _growth_ratio(p: float) -> Dict[str, object]:
            key = f"p_{p}"
            seq = tuple(map(lambda row: float(row["neg_moments"][key]), level_rows))
            ratios = tuple(map(lambda i: seq[i + 1] / seq[i], range(len(seq) - 1)))
            return {
                "p": p,
                "e_first": seq[0],
                "e_last": seq[-1],
                "all_strictly_increasing": all(map(lambda rt: rt > 1.0, ratios)),
                "ratio_last": ratios[-1] if ratios else 1.0,
                "min_ratio": min(ratios) if ratios else 1.0,
                "max_ratio": max(ratios) if ratios else 1.0,
            }

        neg_growth = tuple(map(_growth_ratio, p_grid))
        min_de0142_log_floor = min(
            map(
                lambda r: float(r["v_k_times_log3_p2"]),
                filter(lambda r: r["group"] in ("one_over_13", "de0142_rmin"), seed_rows),
            )
        )
        return {
            "max_k": max_k,
            "seed_rows": list(seed_rows),
            "level_rows": list(level_rows),
            "negative_moment_growth": list(neg_growth),
            "min_de0142_log_floor": min_de0142_log_floor,
            "all_neg_moments_submartingale": all(
                map(lambda g: bool(g["all_strictly_increasing"]), neg_growth)
            ),
        }

    def probe_b2_top_shell_and_fourier(
        self,
        bits_list: Sequence[int] = (10, 12, 14, 16),
        fourier_max_k: int = 6,
    ) -> Dict[str, object]:
        """B2: `TopShellMaxEnv` stats on actual trees & mod-`3^k` Wiener `L^1` Fourier barrier."""
        max_b = max(bits_list)
        max_d = max(fourier_max_k, int(math.floor(float(max_b) * math.log(2.0) / math.log(3.0))) + 1)
        _, envs = _compute_tower_and_env(max_d)
        dft_raw = tuple(map(lambda k: _mod3k_dft_stats(envs[k], k), range(2, fourier_max_k + 1)))
        dft_rows = tuple(
            map(lambda d: dict(filter(lambda kv: kv[0] != "coeffs", d.items())), dft_raw)
        )
        sampler = DisjointBranchSetSampler(a_mult=3, c_offset=1)
        roots_all = _TYPICAL_ROOTS + _STARVATION_ROOTS
        top_fourier = dft_raw[-1]
        top_k = int(top_fourier["k_level"])
        top_mod = int(top_fourier["mod_3k"])
        top_coeffs = top_fourier["coeffs"]

        def _for_bits(bits: int) -> Dict[str, object]:
            d_lvl = max(2, int(math.floor(float(bits) * math.log(2.0) / math.log(3.0))))
            env_d = envs[d_lvl]
            mod_d = len(env_d)
            coprime_d = tuple(filter(lambda r: r % 3 != 0, range(1, mod_d)))
            haar_mean = sum(map(lambda r: env_d[r], coprime_d)) / float(len(coprime_d))
            part = sampler.partition_odd_cube_fast(bits=bits, target_roots=roots_all, max_steps=400)
            half_lo = 1 << (bits - 1)

            def _root_stat(w_val: int) -> Dict[str, object]:
                members = tuple(part.get(w_val, frozenset()))
                top_shell = tuple(filter(lambda x: x >= half_lo, members))
                full_vals = tuple(sorted(map(lambda x: env_d[x % mod_d], members)))
                top_vals = tuple(sorted(map(lambda x: env_d[x % mod_d], top_shell)))
                fres = _fourier_tree_residual(top_coeffs, top_shell or members, top_mod)  # type: ignore[arg-type]
                return {
                    "seed": w_val,
                    "group": "typical" if w_val in _TYPICAL_ROOTS else "starvation",
                    "full_count": len(full_vals),
                    "top_shell_count": len(top_vals),
                    "full_mean_env": (sum(full_vals) / float(len(full_vals))) if full_vals else 0.0,
                    "top_mean_env": (sum(top_vals) / float(len(top_vals))) if top_vals else 0.0,
                    "top_p95_env": _quantile_sorted(top_vals, 0.95),
                    "top_p99_env": _quantile_sorted(top_vals, 0.99),
                    "fourier_ac_residual": fres["ac_residual"],
                    "fourier_wiener_bound": fres["abs_wiener_bound"],
                }

            r_rows = tuple(map(_root_stat, roots_all))
            nonempty = tuple(filter(lambda r: int(r["top_shell_count"]) > 0, r_rows))
            return {
                "bits": bits,
                "d_level": d_lvl,
                "haar_mean_env": haar_mean,
                "max_top_mean_env": max(map(lambda r: float(r["top_mean_env"]), nonempty)) if nonempty else 0.0,
                "roots": list(r_rows),
            }

        bits_rows = tuple(map(_for_bits, bits_list))
        wiener_growth = (
            float(dft_rows[-1]["wiener_l1"]) / float(dft_rows[0]["wiener_l1"])
            if len(dft_rows) >= 2 and float(dft_rows[0]["wiener_l1"]) > 0
            else 1.0
        )
        return {
            "dft_rows": list(dft_rows),
            "wiener_l1_growth_ratio": wiener_growth,
            "bits_rows": list(bits_rows),
            "max_parseval_defect": max(map(lambda r: float(r["parseval_defect"]), dft_rows)),
        }

    def probe_b3_starvation_self_correction(
        self,
        bits: int = 14,
        max_generations: int = 24,
    ) -> Dict[str, object]:
        """B3: Per-generation mod-`9`/mod-`27` escape from starvation seeds across 3 maps."""
        levels, _ = _compute_tower_and_env(4)
        maps = (("3x+1", 3, 1), ("3x-1", 3, -1), ("3x+5", 3, 5))
        seeds = (7, 25, 79, 241)
        cop9 = tuple(filter(lambda u: u % 3 != 0, range(1, 9)))
        cop27 = tuple(filter(lambda u: u % 3 != 0, range(1, 27)))

        def _tv_dist(layer: frozenset, mod_q: int, classes: Tuple[int, ...]) -> float:
            if not layer:
                return 0.0
            cnt = Counter(map(lambda x: x % mod_q, layer))
            n_f = float(len(layer))
            unif = 1.0 / float(len(classes))
            return 0.5 * sum(map(lambda u: abs(float(cnt.get(u, 0)) / n_f - unif), classes))

        def _run_one(label: str, a_mult: int, c_off: int, seed: int) -> Dict[str, object]:
            sampler = DisjointBranchSetSampler(a_mult=a_mult, c_offset=c_off)
            layers = sampler.sample_backward_depth_layers(
                root=seed,
                bits=bits,
                max_generations=max_generations,
            )
            log3_13w = math.log(float(13 * seed)) / math.log(3.0)

            def _layer_row(idx_layer: Tuple[int, frozenset]) -> Dict[str, object]:
                idx, lyr = idx_layer
                n_l = len(lyr)
                f7 = (
                    float(sum(map(lambda x: 1 if x % 9 == 7 else 0, lyr))) / float(n_l)
                    if n_l > 0
                    else 0.0
                )
                mean_v3 = (
                    sum(map(lambda x: levels[3][x % 27], lyr)) / float(n_l)
                    if n_l > 0
                    else 0.0
                )
                return {
                    "depth": idx,
                    "size": n_l,
                    "tv_mod9": _tv_dist(lyr, 9, cop9),
                    "tv_mod27": _tv_dist(lyr, 27, cop27),
                    "frac_7_mod9": f7,
                    "mean_v3": mean_v3,
                }

            rows = tuple(map(_layer_row, enumerate(layers)))
            escaped = tuple(
                map(
                    lambda r: int(r["depth"]),
                    filter(lambda r: int(r["size"]) >= 6 and float(r["tv_mod9"]) <= 0.15, rows),
                )
            )
            late = rows[-1] if rows else {"tv_mod9": 1.0, "tv_mod27": 1.0, "frac_7_mod9": 0.0, "mean_v3": 0.0}
            return {
                "label": label,
                "seed": seed,
                "log3_13w": log3_13w,
                "num_layers": len(rows),
                "escape_depth_tv015": escaped[0] if escaped else -1,
                "late_tv_mod9": late["tv_mod9"],
                "late_tv_mod27": late["tv_mod27"],
                "late_frac_7_mod9": late["frac_7_mod9"],
                "late_mean_v3": late["mean_v3"],
                "sample_depths": list(filter(lambda r: int(r["depth"]) in (1, 3, 6, 9, 12, 16, 20, len(rows) - 1), rows)),
            }

        all_rows = tuple(
            map(
                lambda spec: _run_one(spec[0][0], spec[0][1], spec[0][2], spec[1]),
                tuple(
                    reduce(
                        lambda acc, m: acc + tuple(map(lambda s: (m, s), seeds)),
                        maps,
                        (),
                    )
                ),
            )
        )
        return {"bits": bits, "max_generations": max_generations, "rows": list(all_rows)}

    def run_full_probe(
        self,
        max_k: int = 12,
        bits_list: Sequence[int] = (10, 12, 14, 16),
        fourier_max_k: int = 6,
        max_generations: int = 24,
    ) -> Dict[str, object]:
        """Execute B1, B2, B3 and exact solver parity check with honest Go/No-Go verdict."""
        parity = self.verify_solver_fraction_parity(max_check_k=4)
        b1 = self.probe_b1_vbar_and_negative_moments(max_k=max_k)
        b2 = self.probe_b2_top_shell_and_fourier(bits_list=bits_list, fourier_max_k=fourier_max_k)
        b3 = self.probe_b3_starvation_self_correction(
            bits=max(bits_list),
            max_generations=max_generations,
        )
        blocked_fourier = float(b2["wiener_l1_growth_ratio"]) > 2.0
        blocked_neg_moment = bool(b1["all_neg_moments_submartingale"])
        verdict = (
            "STAGE1_PINHOLE_BLOCKED_FOURIER_AND_JENSEN"
            if (blocked_fourier and blocked_neg_moment)
            else "STAGE1_PARTIAL_SIGNAL_NEEDS_PAPER_GATE"
        )
        return {
            "verdict": verdict,
            "solver_parity": parity,
            "b1_vbar_and_neg_moments": b1,
            "b2_top_shell_and_fourier": b2,
            "b3_starvation_self_correction": b3,
            "collatz_conjecture_closed": False,
        }

    def run_pushforward_kernel_mixing_q1_audit(
        self,
        specs: Sequence[Tuple[str, int, float, Tuple[Tuple[int, int], ...]]] = (
            ("p3_a1", 3, 1.0, ((4, 1), (4, 2), (6, 2), (8, 2), (6, 3), (8, 3))),
            ("p3_a2", 3, 2.0, ((4, 1), (4, 2), (6, 2), (8, 2), (6, 3), (8, 3))),
            ("p5_twin", 5, 0.65091864, ((3, 1), (4, 1), (5, 1), (4, 2), (5, 2))),
            ("p5_a1", 5, 1.0, ((3, 1), (4, 1), (5, 1), (4, 2), (5, 2))),
        ),
    ) -> Dict[str, object]:
        """Run Track M2 pushforward kernel TV-mixing, atom-share, and tau-split audit."""
        if not HAS_NUMPY:
            return {"numpy_available": False, "regimes": list(map(lambda sp: {"regime": sp[0], "p": sp[1], "alpha": sp[2], "rows": []}, specs)), "collatz_conjecture_closed": False}
        return {"numpy_available": True, "regimes": list(map(lambda sp: _run_m2_regime_np(*sp), specs)), "collatz_conjecture_closed": False}


def _run_m2_regime_np(name: str, p: int, alpha: float, pairs: Sequence[Tuple[int, int]]) -> Dict[str, object]:
    lam = (float(p) ** (alpha - 1.0)) / (2.0 ** alpha - 1.0)
    max_tot = max(map(lambda ab: ab[0] + ab[1], pairs))
    h0 = np.zeros(p, dtype=np.float64); h0[1:] = 1.0
    hs = reduce(lambda acc, m: acc + (q1_fwd_step_np(p, m + 1, acc[-1], alpha, lam),), range(1, max_tot + 1), (h0,))
    def _eval_pair(ab: Tuple[int, int]) -> Dict[str, object]:
        a_s, b_s = ab
        tot_m, pb, pm = a_s + b_s, p ** (b_s + 1), p ** (a_s + b_s + 1)
        pa = p ** (a_s + 1)
        live_b = np.arange(pb, dtype=np.int64); live_b = live_b[(live_b % p) != 0]
        live_t = np.arange(pm, dtype=np.int64); live_t = live_t[(live_t % p) != 0]
        hb_v, ht_v, ha_at_t = hs[b_s][live_b], hs[tot_m][live_t], hs[a_s][live_t % pa]
        min_a, haar_good = float(hs[a_s][(np.arange(pa) % p) != 0].min()), float(np.mean(hb_v >= 0.5))
        low_mk = ha_at_t <= 2.0 * min_a
        low_idx = np.where(low_mk)[0]
        targs = (("r_star", int(live_t[int(np.argmin(ht_v))])), ("r_max", int(live_t[int(np.argmax(ht_v))])), ("r_low_med", int(live_t[int(low_idx[len(low_idx) // 2])])))
        def _eval_t(lbl_r: Tuple[str, int]) -> Dict[str, object]:
            d_init = np.zeros(pm, dtype=np.float64); d_init[lbl_r[1]] = 1.0
            d_end, m_end = reduce(lambda st, lvl: q1_trans_step_np(p, lvl, st[0], st[1], alpha, lam), range(tot_m + 1, b_s + 1, -1), (d_init, d_init.copy()))
            d_v, m_v = d_end[live_b], m_end[live_b]
            mass = float(d_v.sum()); nu = d_v / max(mass, 1e-300); n_b = len(live_b)
            ha_r = float(hs[a_s][lbl_r[1] % pa])
            return {"kind": lbl_r[0], "r": lbl_r[1], "h_A": round(ha_r, 6), "h_AB": round(float(hs[tot_m][lbl_r[1]]), 6), "mass_err": abs(mass - ha_r), "dot_err": abs(float(np.dot(d_v, hb_v)) - float(hs[tot_m][lbl_r[1]])), "tv_haar": round(0.5 * float(np.abs(nu - 1.0 / n_b).sum()), 6), "nu_good_mass": round(float(nu[hb_v >= 0.5].sum()), 6), "haar_good_mass": round(haar_good, 6), "l2_collision": round(float((nu * nu).sum() * n_b), 4), "max_path_share": round(float(m_v.max()) / max(ha_r, 1e-300), 6)}
        t_rows = list(map(_eval_t, targs))
        return {"A": a_s, "B": b_s, "theta": round(float(a_s) / float(tot_m), 4), "haar_good_mass": round(haar_good, 6), "low_ratio": round(float(np.min(ht_v[low_mk] / ha_at_t[low_mk])), 6), "high_ratio_vs_min": (round(float(np.min(ht_v[~low_mk])) / min_a, 6) if bool(np.any(~low_mk)) else None), "global_min_ratio": round(float(ht_v.min()) / min_a, 6), "max_mass_err": max(map(lambda r: float(r["mass_err"]), t_rows)), "max_dot_err": max(map(lambda r: float(r["dot_err"]), t_rows)), "targets": t_rows}
    return {"regime": name, "p": p, "alpha": alpha, "rows": list(map(_eval_pair, pairs))}


__all__ = ["Stage1VbarProbeEngine"]

# APAF Bioinformatics | disjoint_stage1_vbar_ops.py | Approved | 2026-12-23
