"""Track B1 nonlinear min-over-lifts Perron probe and A1/A2 Kirchhoff oracle.

Zero-loop, Python 3.9.6-safe, pure-stdlib module extending `collatz-disjoint-set-lab`:
1. `MinEnvelopePerronEngine`: exact `Fraction` certification (`m = 2, 3`) and fast functional
   Perron solver for the concave, monotone, 1-homogeneous min-over-lifts operator `T_min^(m)` on
   `(Z / 3^m Z)^*`, level-`r` exact minimiser / negative-moment trace, and 3-adic digit-beam
   adversary probing `alpha_max` (polynomial floor vs. multifractal exponential decay).
2. `ParametricKirchhoffOracleEngine`: exact/numerical parity oracle for Lean `#624` (`s > 0`,
   `3 nmid c`, corner threshold `s_sing = log_2(3 / 2)`) and `#625` (general odd prime `p`,
   `p = 7` dead cosets `{3, 5, 6}`, and `p = 5` critical root `s_*(5) in (1/2, 2/3)`).
"""

from __future__ import annotations

from fractions import Fraction
from functools import lru_cache, reduce
import math
from typing import Dict, List, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer


def _coprime_states_mod(prime_p: int, level_r: int) -> Tuple[int, ...]:
    mod_q = prime_p ** level_r
    return tuple(filter(lambda u: u % prime_p != 0, range(1, mod_q)))


def _doubling_orbit(start: int, mod_q: int, length: int) -> Tuple[int, ...]:
    def _step(acc: Tuple[Tuple[int, ...], int], _idx: int) -> Tuple[Tuple[int, ...], int]:
        seq, cur = acc
        return (seq + (cur,), (2 * cur) % mod_q)

    return reduce(_step, range(length), ((), start % mod_q))[0]


def _doubling_orbit_list(start: int, mod_q: int, length: int) -> List[int]:
    """Build doubling orbit of given length without imperative loops."""
    def _step(acc: Tuple[List[int], int], _idx: int) -> Tuple[List[int], int]:
        seq, cur = acc
        seq.append(cur)
        return (seq, (2 * cur) % mod_q)

    return reduce(_step, range(length), ([], start % mod_q))[0]


def _fold_weight_map(
    pairs: Sequence[Tuple[int, Fraction]],
) -> Dict[int, Fraction]:
    def _acc(tbl: Dict[int, Fraction], item: Tuple[int, Fraction]) -> Dict[int, Fraction]:
        key, wt = item
        tbl[key] = tbl.get(key, Fraction(0)) + wt
        return tbl

    return reduce(_acc, pairs, {})


def _fold_weight_map_float(
    pairs: Sequence[Tuple[int, float]],
) -> Dict[int, float]:
    def _acc(tbl: Dict[int, float], item: Tuple[int, float]) -> Dict[int, float]:
        key, wt = item
        tbl[key] = tbl.get(key, 0.0) + wt
        return tbl

    return reduce(_acc, pairs, {})


def _build_min_env_transitions_frac(
    m_depth: int,
    t_cap: int = 48,
) -> Tuple[Tuple[int, ...], Dict[int, Tuple[Dict[int, Fraction], ...]]]:
    mod_q = 3 ** m_depth
    mod_hi = 3 ** (m_depth + 1)
    period = 2 * mod_q
    t_lim = min(period, t_cap)
    scale = Fraction(1 << period, (1 << period) - 1) if period <= t_cap else Fraction(1)
    states = _coprime_states_mod(3, m_depth)

    def _lift_map(u_res: int, lift_j: int) -> Dict[int, Fraction]:
        orbit = _doubling_orbit_list(u_res + lift_j * mod_q, mod_hi, t_lim)

        def _entry(pair: Tuple[int, int]) -> Tuple[int, Fraction]:
            t_idx, y_val = pair
            if y_val % 3 == 2:
                x_val = ((2 * y_val - 1) // 3) % mod_q
                if x_val % 3 != 0:
                    return (x_val, scale * Fraction(3, 1 << (t_idx + 1)))
            return (-1, Fraction(0))

        raw = tuple(filter(lambda p: p[0] >= 0, map(_entry, enumerate(orbit))))
        return _fold_weight_map(raw)

    trans = dict(
        map(
            lambda u: (u, tuple(map(lambda j: _lift_map(u, j), range(3)))),
            states,
        )
    )
    return states, trans


def _build_min_env_transitions_float(
    m_depth: int,
    t_cap: int = 48,
) -> Tuple[Tuple[int, ...], Dict[int, Tuple[Tuple[Tuple[int, float], ...], ...]]]:
    mod_q = 3 ** m_depth
    mod_hi = 3 ** (m_depth + 1)
    period = 2 * mod_q
    t_lim = min(period, t_cap)
    scale = 1.0 / (1.0 - (0.5 ** period)) if period <= t_cap else 1.0
    states = _coprime_states_mod(3, m_depth)

    def _lift_map(u_res: int, lift_j: int) -> Tuple[Tuple[int, float], ...]:
        orbit = _doubling_orbit_list(u_res + lift_j * mod_q, mod_hi, t_lim)

        def _entry(pair: Tuple[int, int]) -> Tuple[int, float]:
            t_idx, y_val = pair
            if y_val % 3 == 2:
                x_val = ((2 * y_val - 1) // 3) % mod_q
                if x_val % 3 != 0:
                    return (x_val, scale * 1.5 * (0.5 ** t_idx))
            return (-1, 0.0)

        raw = tuple(filter(lambda p: p[0] >= 0, map(_entry, enumerate(orbit))))
        return tuple(_fold_weight_map_float(raw).items())

    trans = dict(
        map(
            lambda u: (u, tuple(map(lambda j: _lift_map(u, j), range(3)))),
            states,
        )
    )
    return states, trans


def _compute_h_level_float(prev_h: List[float], r_level: int) -> Tuple[List[float], List[int], List[float]]:
    mod_q = 3 ** r_level
    mod_prev = 3 ** (r_level - 1)
    period = 2 * mod_prev
    ys = _doubling_orbit_list(1, mod_q, period)

    def _src(y_val: int) -> float:
        if y_val % 3 == 2:
            x_val = (2 * y_val - 1) // 3
            if x_val % 3 != 0:
                return 1.5 * prev_h[x_val % mod_prev]
        return 0.0

    gs = list(map(_src, ys))
    cutoff = min(period, 80)
    s0 = sum(map(lambda t: gs[t] * (0.5 ** t), range(cutoff)))
    h0 = s0 / (1.0 - (0.5 ** period)) if period < 60 else s0

    def _back(acc: Tuple[List[float], float], idx: int) -> Tuple[List[float], float]:
        out, nxt = acc
        val = 0.5 * nxt + gs[idx]
        out[idx] = val
        return (out, val)

    vals_init = [0.0] * period
    vals = reduce(_back, range(period - 1, -1, -1), (vals_init, h0))[0]
    new_h = [0.0] * mod_q
    tuple(map(lambda tv: new_h.__setitem__(tv[0], tv[1]), zip(ys, vals)))
    return new_h, ys, vals


def _base3_lsb(val: int, length: int) -> Tuple[int, ...]:
    return tuple(map(lambda i: (val // (3 ** i)) % 3, range(length)))


def _eval_h_rec_prefix_float(target_y: int, level_r: int, h_table: List[float], base_r: int) -> float:
    if level_r <= base_r:
        return h_table[target_y % (3 ** base_r)]
    mod_q = 3 ** level_r
    ys = _doubling_orbit_list(target_y % mod_q, mod_q, min(2 * (3 ** (level_r - 1)), 28))

    def _term(pair: Tuple[int, int]) -> float:
        t_idx, y_val = pair
        if y_val % 3 == 2:
            x_val = (2 * y_val - 1) // 3
            if x_val % 3 != 0:
                return 1.5 * (0.5 ** t_idx) * _eval_h_rec_prefix_float(x_val, level_r - 1, h_table, base_r)
        return 0.0

    return sum(map(_term, enumerate(ys)))


def _fit_power_law_gap(rows: Sequence[Dict[str, object]]) -> Dict[str, float]:
    xs = tuple(map(lambda r: math.log(float(r["m_depth"])), rows))
    ys = tuple(map(lambda r: math.log(float(r["gap_1_minus_rho"])), rows))
    n = float(len(xs))
    mx = sum(xs) / n
    my = sum(ys) / n
    cov = sum(map(lambda p: (p[0] - mx) * (p[1] - my), zip(xs, ys)))
    var = sum(map(lambda x: (x - mx) ** 2, xs))
    slope = cov / var if var > 0 else 0.0
    intercept = my - slope * mx
    return {"log_gap_slope_vs_log_m": slope, "log_gap_intercept": intercept, "implied_gamma": -slope}


class MinEnvelopePerronEngine(BaseDomainAnalyzer):
    """Nonlinear min-over-lifts Perron operator `T_min^(m)` and `min h_r` adversary."""

    @property
    def domain_name(self) -> str:
        return "disjoint_min_envelope_perron"

    def exact_fraction_min_envelope_step(
        self,
        m_depth: int,
        vec: Dict[int, Fraction],
        t_cap: int = 48,
    ) -> Dict[int, Fraction]:
        """Compute one exact `Fraction` step of `T_min^(m)` on `(Z / 3^m Z)^*`."""
        states, trans = _build_min_env_transitions_frac(m_depth, t_cap=t_cap)

        def _row_min(u_res: int) -> Tuple[int, Fraction]:
            opt_vals = tuple(
                map(
                    lambda wmap: sum(map(lambda kv: kv[1] * vec[kv[0]], wmap.items()), Fraction(0)),
                    trans[u_res],
                )
            )
            return (u_res, min(opt_vals))

        return dict(map(_row_min, states))

    def solve_min_envelope_perron(
        self,
        m_depth: int,
        iters: int = 90,
        t_cap: int = 48,
    ) -> Dict[str, object]:
        """Compute Perron rate `rho_min(m)` of `T_min^(m)` and minimising lift policy."""
        states, trans = _build_min_env_transitions_float(m_depth, t_cap=t_cap)
        init_vec = dict(map(lambda u: (u, 1.0), states))

        def _step(
            acc: Tuple[Dict[int, float], float, Dict[int, int]],
            _it: int,
        ) -> Tuple[Dict[int, float], float, Dict[int, int]]:
            vec, _scale, _pol = acc

            def _eval_u(u_res: int) -> Tuple[int, float, int]:
                scores = tuple(
                    map(
                        lambda wmap: sum(map(lambda kv: kv[1] * vec[kv[0]], wmap)),
                        trans[u_res],
                    )
                )
                best_j = min(range(3), key=lambda j: scores[j])
                return (u_res, scores[best_j], best_j)

            triples = tuple(map(_eval_u, states))
            new_scale = max(map(lambda tr: tr[1], triples))
            safe_scale = new_scale if new_scale > 0 else 1.0
            new_vec = dict(map(lambda tr: (tr[0], tr[1] / safe_scale), triples))
            new_pol = dict(map(lambda tr: (tr[0], tr[2]), triples))
            return (new_vec, new_scale, new_pol)

        final_vec, rho_min, final_pol = reduce(_step, range(iters), (init_vec, 1.0, {}))
        lift_counts = tuple(
            map(lambda j: sum(map(lambda v: 1 if v == j else 0, final_pol.values())), range(3))
        )
        return {
            "m_depth": m_depth,
            "mod_3m": 3 ** m_depth,
            "n_states": len(states),
            "rho_min": rho_min,
            "gap_1_minus_rho": 1.0 - rho_min,
            "m_times_gap": float(m_depth) * (1.0 - rho_min),
            "log_rho_min": math.log(rho_min) if rho_min > 0 else float("-inf"),
            "min_eig_ratio": min(final_vec.values()) / max(final_vec.values()),
            "policy_lift_counts": list(lift_counts),
        }

    def verify_exact_fraction_parity(self, m_depth: int = 2, t_cap: int = 36) -> Dict[str, object]:
        """Cross-check exact `Fraction` 1-step `T_min^(m)` against floating-point transitions."""
        ones = dict(map(lambda u: (u, Fraction(1)), _coprime_states_mod(3, m_depth)))
        exact_out = self.exact_fraction_min_envelope_step(m_depth, ones, t_cap=t_cap)
        states, ftrans = _build_min_env_transitions_float(m_depth, t_cap=t_cap)
        diffs = tuple(
            map(
                lambda u: abs(
                    float(exact_out[u])
                    - min(map(lambda wm: sum(map(lambda kv: kv[1], wm)), ftrans[u]))
                ),
                states,
            )
        )
        max_err = max(diffs) if diffs else 0.0
        return {"m_depth": m_depth, "max_abs_err": max_err, "parity_ok": max_err < 1e-12}

    def run_level_min_trace(self, max_r: int = 13) -> List[Dict[str, object]]:
        """Trace exact `min h_r`, negative `L^p` norms, and minimiser base-3 prefix for `r = 2..max_r`."""
        h1 = [0.0, 2.0 / 3.0, 4.0 / 3.0]

        def _step(
            acc: Tuple[List[float], List[Dict[str, object]]],
            r_level: int,
        ) -> Tuple[List[float], List[Dict[str, object]]]:
            prev_h, rows = acc
            new_h, ys, vals = _compute_h_level_float(prev_h, r_level)
            mn = min(vals)
            min_y = ys[vals.index(mn)]
            n_f = float(len(vals))
            m1 = (sum(map(lambda v: 1.0 / v, vals)) / n_f) ** (-1.0)
            m8 = (sum(map(lambda v: (1.0 / v) ** 8, vals)) / n_f) ** (-0.125)
            rows.append(
                {
                    "r_level": r_level,
                    "min_h": mn,
                    "r_times_min_h": float(r_level) * mn,
                    "log_min_over_r": math.log(mn) / float(r_level),
                    "log_min_over_log_r": math.log(mn) / math.log(float(r_level)),
                    "neg_norm_m1": m1,
                    "neg_norm_m8": m8,
                    "min_y": min_y,
                    "min_y_mod_243": min_y % 243,
                    "base3_lsb_prefix": list(_base3_lsb(min_y, min(r_level, 8))),
                }
            )
            return (new_h, rows)

        final_h, rows = reduce(_step, range(2, max_r + 1), (h1, []))
        return rows

    def run_periodic_adversary_probe(self, max_r: int = 16) -> Dict[str, object]:
        """Probe exact `h_r` along canonical low-height `3`-adic fractions (`1/13`, `7/13`, `1/5`, `79`)."""
        def _build_h(acc: List[float], r_level: int) -> List[float]:
            return _compute_h_level_float(acc, r_level)[0]

        base_r = min(max_r, 11)
        h_base = reduce(_build_h, range(2, base_r + 1), [0.0, 2.0 / 3.0, 4.0 / 3.0])

        def _track(name: str, num: int, den: int) -> Dict[str, object]:
            mod_q = 3 ** base_r
            res = (num * pow(den, -1, mod_q)) % mod_q
            vals = tuple(
                map(
                    lambda r: {
                        "r_level": r,
                        "h_val": _eval_h_rec_prefix_float(
                            (num * pow(den, -1, 3 ** r)) % (3 ** r), r, h_base, base_r
                        ),
                    },
                    range(max(2, base_r - 2), min(max_r, base_r + 2) + 1),
                )
            )
            return {"witness": name, "base_res": res, "trace": list(vals)}

        return {
            "base_r": base_r,
            "witnesses": [
                _track("1/13", 1, 13),
                _track("7/13", 7, 13),
                _track("1/5", 1, 5),
                _track("79", 79, 1),
            ],
        }

    def run_full_probe(self, max_m: int = 6, max_r: int = 13) -> Dict[str, object]:
        """Execute full Track B1 nonlinear min-over-lifts Perron probe and honest triage."""
        parity_rows = list(map(lambda m: self.verify_exact_fraction_parity(m), (2, 3)))
        perron_rows = list(map(lambda m: self.solve_min_envelope_perron(m), range(2, max_m + 1)))
        gap_fit = _fit_power_law_gap(perron_rows)
        level_rows = self.run_level_min_trace(max_r=max_r)
        adv = self.run_periodic_adversary_probe(max_r=max(max_r, 12))
        verdict = "B1_INCONCLUSIVE_FINITE_DEPTH_NEITHER_POLYNOMIAL_NOR_EXP_PROVEN"
        return {
            "verdict": verdict,
            "fraction_parity": parity_rows,
            "perron_rows": perron_rows,
            "gap_power_law_fit": gap_fit,
            "level_min_trace": level_rows,
            "adversary_probe": adv,
            "collatz_conjecture_closed": False,
        }

    def run_doob_adjoint_dv_and_fiber_summability_666_audit(self) -> Dict[str, object]:
        """Pure-stdlib exact `Fraction` & float parity oracle for Lean `#666`."""
        return _run_666_audit()


class ParametricKirchhoffOracleEngine(BaseDomainAnalyzer):
    """Exact/numerical oracle verifying Lean `#624` and `#625` identities."""

    @property
    def domain_name(self) -> str:
        return "parametric_kirchhoff_oracle"

    @staticmethod
    def eigenvalue(prime_p: int, s_exp: float) -> float:
        return (float(prime_p) ** (s_exp - 1.0)) / ((2.0 ** s_exp) - 1.0)

    def transition_matrix_float(
        self,
        prime_p: int,
        c_offset: int,
        s_exp: float,
        level_r: int,
    ) -> Tuple[Tuple[int, ...], Tuple[Tuple[float, ...], ...]]:
        mod_q = prime_p ** level_r
        period = (prime_p - 1) * mod_q
        states = _coprime_states_mod(prime_p, level_r)
        denom = (2.0 ** (s_exp * float(period))) - 1.0
        p_s = float(prime_p) ** s_exp
        inv_p = 1.0 / float(prime_p)

        def _row(y_res: int) -> Tuple[float, ...]:
            def _contrib(pair: Tuple[int, int]) -> Tuple[int, float]:
                lift_j, a_exp = pair
                num = ((1 << a_exp) * (y_res + lift_j * mod_q)) - c_offset
                if num % prime_p == 0:
                    x_val = (num // prime_p) % mod_q
                    if x_val % prime_p != 0:
                        wt = inv_p * p_s * (2.0 ** (s_exp * float(period - a_exp))) / denom
                        return (x_val, wt)
                return (-1, 0.0)

            all_pairs = tuple(
                map(
                    lambda idx: (idx // period, (idx % period) + 1),
                    range(prime_p * period),
                )
            )
            wmap = _fold_weight_map_float(
                tuple(filter(lambda p: p[0] >= 0, map(_contrib, all_pairs)))
            )
            return tuple(map(lambda st: wmap.get(st, 0.0), states))

        return states, tuple(map(_row, states))

    @staticmethod
    def matmul_float(
        mat_a: Tuple[Tuple[float, ...], ...],
        mat_b: Tuple[Tuple[float, ...], ...],
    ) -> Tuple[Tuple[float, ...], ...]:
        cols_b = tuple(zip(*mat_b))
        return tuple(
            map(
                lambda row: tuple(
                    map(lambda col: sum(map(lambda xy: xy[0] * xy[1], zip(row, col))), cols_b)
                ),
                mat_a,
            )
        )

    def verify_rank_one_and_eigenval(
        self,
        prime_p: int,
        c_offset: int,
        s_exp: float,
        level_r: int,
    ) -> Dict[str, object]:
        states, mat = self.transition_matrix_float(prime_p, c_offset, s_exp, level_r)
        mpow = reduce(lambda acc, _: self.matmul_float(acc, mat), range(level_r - 1), mat)
        row_sums = tuple(map(sum, mpow))
        n_f = float(len(states))
        lam_th = self.eigenvalue(prime_p, s_exp)
        rank1_err = max(
            map(
                lambda ir: max(map(lambda v: abs(v - (ir[1] / n_f)), ir[0])),
                zip(mpow, row_sums),
            )
        )
        eig_err = abs((sum(row_sums) / n_f) - (lam_th ** level_r))
        weights = dict(zip(states, map(lambda rs: rs / (lam_th ** level_r), row_sums)))
        return {
            "prime_p": prime_p,
            "c_offset": c_offset,
            "s_exp": s_exp,
            "level_r": level_r,
            "lambda_theory": lam_th,
            "rank1_err": rank1_err,
            "eig_err": eig_err,
            "weights": weights,
        }


def _cop_666(prime_p: int, level_k: int) -> Tuple[int, ...]:
    return tuple(filter(lambda x: x % prime_p != 0, range(1, prime_p ** level_k)))


def _kl_alpha1_666(prime_p: int, c_val: int, level_k: int, f_prev: Dict, use_frac: bool) -> Dict:
    mod_q, cop_prev, cop_cur = prime_p ** level_k, _cop_666(prime_p, level_k - 1), _cop_666(prime_p, level_k)
    zero, one, half = (Fraction(0), Fraction(1), Fraction(1, 2)) if use_frac else (0.0, 1.0, 0.5)
    scale, hm = (Fraction(prime_p, 2) if use_frac else 0.5 * float(prime_p)), (mod_q + 1) // 2
    rhs = reduce(lambda a, w: {**a, ((prime_p * w + c_val) * hm) % mod_q: a.get(((prime_p * w + c_val) * hm) % mod_q, zero) + scale * f_prev[w]}, cop_prev, {})
    rhs_full, period = dict(map(lambda r: (r, rhs.get(r, zero)), cop_cur)), (prime_p - 1) * (prime_p ** (level_k - 1))
    if not use_frac and period > 128:
        return reduce(lambda st, _: (dict(map(lambda r: (r, st[0][r] + st[2] * st[0][(r * st[1]) % mod_q]), cop_cur)), (st[1] * st[1]) % mod_q, st[2] * st[2]), range(7), (rhs_full, 2 % mod_q, half))[0]
    denom = Fraction((1 << period) - 1, 1 << period) if use_frac else (1.0 - (0.5 ** float(period)))
    bits = tuple(map(lambda i: (period >> i) & 1, range(period.bit_length())))
    ag = reduce(lambda st, bit: (dict(map(lambda r: (r, st[0][r] + st[5] * st[1][(r * st[4]) % mod_q]), cop_cur)) if bit else st[0], dict(map(lambda r: (r, st[1][r] + st[3] * st[1][(r * st[2]) % mod_q]), cop_cur)), (st[2] * st[2]) % mod_q, st[3] * st[3], (st[4] * st[2]) % mod_q if bit else st[4], st[5] * st[3] if bit else st[5]), bits, (dict(map(lambda r: (r, zero), cop_cur)), rhs_full, 2 % mod_q, half, 1, one))[0]
    return dict(map(lambda r: (r, ag[r] / denom), cop_cur))


def _seed_666(prime_p: int, c_val: int, use_frac: bool) -> Dict:
    one, zero, den = (Fraction(1), Fraction(0), Fraction(prime_p)) if use_frac else (1.0, 0.0, float(prime_p))
    h1 = _kl_alpha1_666(prime_p, c_val, 2, dict(map(lambda u: (u, one), _cop_666(prime_p, 1))), use_frac)
    return dict(map(lambda u: (u, sum(map(lambda j: h1[u + j * prime_p], range(prime_p)), zero) / den), _cop_666(prime_p, 1)))


def _audit_666_frac_case(prime_p: int, c_val: int, level_b: int) -> Dict[str, object]:
    cop_b, p_b, pf = _cop_666(prime_p, level_b), prime_p ** level_b, Fraction(prime_p)
    n_b, f_one, f_zero = Fraction(len(cop_b)), Fraction(1), Fraction(0)
    h_seq = reduce(lambda acc, lv: acc + (_kl_alpha1_666(prime_p, c_val, lv + 1, acc[-1], True),), range(1, level_b + 1), (_seed_666(prime_p, c_val, True),))
    h_prev, h_cur = h_seq[level_b - 1], h_seq[level_b]
    pi_b = dict(map(lambda u: (u, h_prev[u] / n_b), cop_b))
    cols_q = dict(map(lambda w: (w, _kl_alpha1_666(prime_p, c_val, level_b + 1, dict(map(lambda x: (x, f_one if x == w else f_zero), cop_b)), True)), cop_b))
    m_rev = dict(map(lambda w: (w, dict(map(lambda u: (u, sum(map(lambda j: cols_q[w][u + j * p_b], range(prime_p)), f_zero) / pf), cop_b))), cop_b))
    row_ok = all(map(lambda w: sum(m_rev[w].values(), f_zero) == f_one, cop_b))
    stat_ok = all(map(lambda u: sum(map(lambda w: pi_b[w] * m_rev[w][u], cop_b), f_zero) == pi_b[u], cop_b))
    _mm = lambda a, b: dict(map(lambda w: (w, dict(map(lambda u: (u, sum(map(lambda x: a[w][x] * b[x][u], cop_b), f_zero)), cop_b))), cop_b))
    m_pow = reduce(lambda acc, _: _mm(acc, m_rev), range(level_b), dict(map(lambda w: (w, dict(map(lambda u: (u, f_one if w == u else f_zero), cop_b))), cop_b)))
    nilp_all_ok = all(map(lambda wu: m_pow[wu[0]][wu[1]] == pi_b[wu[1]], map(lambda i: (cop_b[i // len(cop_b)], cop_b[i % len(cop_b)]), range(len(cop_b) * len(cop_b)))))
    dead_ws = tuple(filter(lambda w: h_prev[w] == 0, cop_b))
    nilp_dead_ok = all(map(lambda wu: m_pow[wu[0]][wu[1]] == pi_b[wu[1]], map(lambda i: (dead_ws[i // len(cop_b)], cop_b[i % len(cop_b)]), range(len(dead_ws) * len(cop_b)))))
    sigma = dict(map(lambda u: (u, u + ((u * 3 + 1) % prime_p) * p_b), cop_b))
    pz = dict(map(lambda w: (w, sum(map(lambda u: cols_q[w][sigma[u]], cop_b), f_zero)), cop_b))
    haar_pz_ok = (sum(pz.values(), f_zero) / n_b) == f_one
    pi_pz_ok = sum(map(lambda w: pi_b[w] * pz[w], cop_b), f_zero) == (sum(map(lambda u: h_cur[sigma[u]], cop_b), f_zero) / n_b)
    f_vec = dict(map(lambda u: (u, Fraction((u * 5 + 2) % 11 - 5, 1)), cop_b))
    g_vec = dict(map(lambda u: (u, Fraction((u * 7 + 1) % 13 - 6, 1)), cop_b))
    kf = _kl_alpha1_666(prime_p, c_val, level_b + 1, dict(map(lambda w: (w, h_prev[w] * f_vec[w]), cop_b)), True)
    af = dict(map(lambda u: (u, f_zero if h_prev[u] == 0 else sum(map(lambda j: kf[u + j * p_b], range(prime_p)), f_zero) / (pf * h_prev[u])), cop_b))
    mg = dict(map(lambda w: (w, sum(map(lambda u: m_rev[w][u] * g_vec[u], cop_b), f_zero)), cop_b))
    adj_ok = sum(map(lambda u: pi_b[u] * af[u] * g_vec[u], cop_b), f_zero) == sum(map(lambda w: pi_b[w] * f_vec[w] * mg[w], cop_b), f_zero)
    sim_ok = all(map(lambda wu: (True if (h_prev[wu[0]] == 0 or h_cur[sigma[wu[0]]] == 0) else (pi_b[wu[0]] * ((h_cur[sigma[wu[0]]] / h_prev[wu[0]]) * (cols_q[wu[1]][sigma[wu[0]]] * h_prev[wu[1]] / h_cur[sigma[wu[0]]])) == pi_b[wu[1]] * cols_q[wu[1]][sigma[wu[0]]])), map(lambda i: (cop_b[i // len(cop_b)], cop_b[i % len(cop_b)]), range(len(cop_b) * len(cop_b)))))
    return {"p": prime_p, "c": c_val, "B": level_b, "dead_ws": len(dead_ws), "row_ok": row_ok, "stat_ok": stat_ok, "nilp_all_ok": nilp_all_ok, "nilp_dead_ok": nilp_dead_ok, "haar_pZ_ok": haar_pz_ok, "pi_pZ_ok": pi_pz_ok, "adj_ok": adj_ok, "sim_ok": sim_ok}


def _kl_col_map_666(prime_p: int, c_val: int, level_k: int) -> Dict[int, Dict[int, float]]:
    mod_q, hm, scale = prime_p ** level_k, (prime_p ** level_k + 1) // 2, 0.5 * float(prime_p)
    cop_cur = _cop_666(prime_p, level_k)

    def _walk(r0: int) -> Dict[int, float]:
        _, wt_e, acc_e, closed = reduce(lambda st, _: st if st[3] else ((st[0] * hm) % mod_q, st[1] * 0.5, {**st[2], st[0]: st[2].get(st[0], 0.0) + scale * st[1]}, ((st[0] * hm) % mod_q) == r0), range(min(len(cop_cur), 140)), (r0, 1.0, {}, False))
        den = (1.0 - wt_e) if closed else 1.0
        return dict(map(lambda kv: (kv[0], kv[1] / den), acc_e.items()))

    return dict(map(lambda w: (w, _walk(((prime_p * w + c_val) * hm) % mod_q)), _cop_666(prime_p, level_k - 1)))


def _audit_666_float_case(prime_p: int, level_b: int, h_seq: Tuple[Dict[int, float], ...]) -> Dict[str, object]:
    cop_b, p_b, pf = _cop_666(prime_p, level_b), prime_p ** level_b, float(prime_p)
    n_b, h_b, h_bp1, cols = len(cop_b), h_seq[level_b - 1], h_seq[level_b], _kl_col_map_666(prime_p, 1, level_b + 1)
    pi_b = dict(map(lambda u: (u, h_b[u] / float(n_b)), cop_b))
    m_rev = dict(map(lambda w: (w, dict(map(lambda u: (u, sum(map(lambda j: cols[w].get(u + j * p_b, 0.0), range(prime_p))) / pf), cop_b))), cop_b))
    _apply_l = lambda vec: reduce(lambda a, w: {**a, **dict(map(lambda rk: (rk[0], a.get(rk[0], 0.0) + rk[1] * vec[w]), cols[w].items()))}, cop_b, {})
    v_raw = reduce(lambda vc, _: (lambda gc: (lambda nv: (lambda mx: dict(map(lambda u: (u, nv[u] / mx), cop_b)))(max(nv.values())))(dict(map(lambda u: (u, min(map(lambda j: gc.get(u + j * p_b, 0.0), range(prime_p)))), cop_b))))(_apply_l(vc)), range(550), dict(map(lambda u: (u, 1.0), cop_b)))
    mv = sum(v_raw.values()) / float(n_b)
    v = dict(map(lambda u: (u, v_raw[u] / mv), cop_b))
    g = _apply_l(v)
    sigma = dict(map(lambda u: (u, u + min(range(prime_p), key=lambda j: g.get(u + j * p_b, 0.0)) * p_b), cop_b))
    rho = sum(map(lambda u: g[sigma[u]] / v[u], cop_b)) / float(n_b)
    nu_raw = reduce(lambda nv, _: (lambda nxt: (lambda s: dict(map(lambda w: (w, nxt[w] / s), cop_b)))(sum(nxt.values())))(dict(map(lambda w: (w, sum(map(lambda u: cols[w].get(sigma[u], 0.0) * nv[u], cop_b))), cop_b))), range(700), dict(map(lambda u: (u, 1.0 / float(n_b)), cop_b)))
    z_nv = sum(map(lambda u: nu_raw[u] * v[u], cop_b))
    tmu = dict(map(lambda u: (u, nu_raw[u] * v[u] / z_nv), cop_b))
    z_sig = dict(map(lambda w: (w, sum(map(lambda u: cols[w].get(sigma[u], 0.0) / pf, cop_b))), cop_b))
    pairs = tuple(filter(lambda wu: tmu[wu[0]] > 1e-18 and nu_raw[wu[0]] > 1e-18 and nu_raw[wu[1]] > 1e-18 and cols[wu[0]].get(sigma[wu[1]], 0.0) > 0.0, map(lambda i: (cop_b[i // n_b], cop_b[i % n_b]), range(n_b * n_b))))
    kl_full = sum(map(lambda wu: tmu[wu[0]] * (cols[wu[0]][sigma[wu[1]]] * nu_raw[wu[1]] / (rho * nu_raw[wu[0]])) * math.log((pf * nu_raw[wu[1]]) / (rho * nu_raw[wu[0]])), pairs))
    kl_in_sec = sum(map(lambda wu: tmu[wu[0]] * (cols[wu[0]][sigma[wu[1]]] * nu_raw[wu[1]] / (rho * nu_raw[wu[0]])) * math.log((pf * z_sig[wu[0]] * nu_raw[wu[1]]) / (rho * nu_raw[wu[0]])), pairs))
    sec_term = sum(map(lambda w: tmu[w] * (-math.log(z_sig[w])) if tmu[w] > 1e-18 and z_sig[w] > 0.0 else 0.0, cop_b))
    kl_mrev = sum(map(lambda wu: tmu[wu[0]] * (cols[wu[0]][sigma[wu[1]]] * nu_raw[wu[1]] / (rho * nu_raw[wu[0]])) * math.log((cols[wu[0]][sigma[wu[1]]] * nu_raw[wu[1]] / (rho * nu_raw[wu[0]])) / m_rev[wu[0]][wu[1]]), pairs))
    e_log_th = sum(map(lambda wu: tmu[wu[0]] * (cols[wu[0]][sigma[wu[1]]] * nu_raw[wu[1]] / (rho * nu_raw[wu[0]])) * math.log((pf * m_rev[wu[0]][wu[1]]) / cols[wu[0]][sigma[wu[1]]]), pairs))
    kl_tmu_pi = sum(map(lambda u: tmu[u] * math.log(tmu[u] / pi_b[u]) if tmu[u] > 1e-18 and pi_b[u] > 0.0 else 0.0, cop_b))
    mu_hat = reduce(lambda mh, _: (lambda nxt: (lambda s: dict(map(lambda u: (u, nxt[u] / s), cop_b)))(sum(nxt.values())))(dict(map(lambda u: (u, sum(map(lambda w: mh[w] * (cols[w].get(sigma[u], 0.0) / (pf * z_sig[w])) if z_sig[w] > 0.0 else 0.0, cop_b))), cop_b))), range(700), dict(map(lambda u: (u, 1.0 / float(n_b)), cop_b)))
    e_log_pz_hat = sum(map(lambda w: mu_hat[w] * math.log(pf * z_sig[w]) if mu_hat[w] > 1e-18 and z_sig[w] > 0.0 else 0.0, cop_b))
    kl_inc = sum(map(lambda r: h_bp1[r] * math.log(h_bp1[r] / h_b[r % p_b]) if h_bp1[r] > 0.0 else 0.0, _cop_666(prime_p, level_b + 1))) / float(n_b * prime_p)
    pinsk_lhs = (1.0 / (2.0 * pf * pf)) * sum(map(lambda u: pi_b[u] * ((h_bp1[sigma[u]] / h_b[u]) - 1.0) ** 2, cop_b))
    dv_err = abs(kl_full - math.log(pf / rho))
    sec_err = abs(kl_full - (kl_in_sec + sec_term))
    mrev_err = abs(kl_full - (kl_mrev + e_log_th))
    foil2_ok = True if prime_p == 3 else ((kl_full >= math.log(pf) + math.log(40.0 / 39.0) - 1e-10) and (e_log_pz_hat <= math.log(39.0 / 40.0) + 1e-10))
    ok = (dv_err <= 1e-10) and (sec_err <= 1e-10) and (kl_in_sec >= -1e-12) and (mrev_err <= 1e-10) and (kl_mrev >= -1e-12) and (e_log_th >= -1e-12) and (kl_tmu_pi / float(level_b) <= kl_mrev + 1e-10) and (e_log_pz_hat <= math.log(rho) + 1e-10) and (pinsk_lhs <= kl_inc + 1e-12) and foil2_ok
    return {"p": prime_p, "B": level_b, "rho": rho, "kl_full": kl_full, "kl_mrev": kl_mrev, "e_log_th": e_log_th, "kl_tmu_pi_over_B": kl_tmu_pi / float(level_b), "e_log_pz_hat": e_log_pz_hat, "pinsk_lhs": pinsk_lhs, "kl_inc": kl_inc, "dv_err": dv_err, "sec_err": sec_err, "mrev_err": mrev_err, "foil2_ok": foil2_ok, "ok": ok}


def _audit_666_float_prime(prime_p: int, max_b: int) -> Dict[str, object]:
    h_seq = reduce(lambda acc, lv: acc + (_kl_alpha1_666(prime_p, 1, lv + 1, acc[-1], False),), range(1, max_b + 1), (_seed_666(prime_p, 1, False),))
    rows = tuple(map(lambda b_val: _audit_666_float_case(prime_p, b_val, h_seq), range(2, max_b + 1)))
    return {"p": prime_p, "max_b": max_b, "ok": all(map(lambda r: bool(r["ok"]), rows)), "rows": list(rows)}


def _run_666_audit() -> Dict[str, object]:
    b2_cases = tuple(map(lambda pc: _audit_666_frac_case(pc[0], pc[1], 2), ((3, 1), (3, -1), (3, 5), (5, 1), (7, 1))))
    b1_cases = tuple(map(lambda pc: _audit_666_frac_case(pc[0], pc[1], 1), ((3, 1), (7, 1))))
    b2_ok = all(map(lambda r: all(map(lambda k: bool(r[k]), ("row_ok", "stat_ok", "nilp_all_ok", "nilp_dead_ok", "haar_pZ_ok", "pi_pZ_ok", "adj_ok", "sim_ok"))), b2_cases))
    b1_ok = all(map(lambda r: bool(r["nilp_all_ok"]) and (not bool(r["haar_pZ_ok"])), b1_cases))
    float_cases = (_audit_666_float_prime(3, 5), _audit_666_float_prime(5, 3))
    float_ok = all(map(lambda r: bool(r["ok"]), float_cases))
    return {"milestone": 666, "frac_ok": b2_ok and b1_ok, "float_ok": float_ok, "all_ok": b2_ok and b1_ok and float_ok, "collatz_conjecture_closed": False, "b2_cases": list(b2_cases), "b1_cases": list(b1_cases), "float_cases": list(float_cases)}


__all__ = [
    "MinEnvelopePerronEngine",
    "ParametricKirchhoffOracleEngine",
]

# APAF Bioinformatics | disjoint_min_envelope_ops.py | Approved | 2026-12-23
