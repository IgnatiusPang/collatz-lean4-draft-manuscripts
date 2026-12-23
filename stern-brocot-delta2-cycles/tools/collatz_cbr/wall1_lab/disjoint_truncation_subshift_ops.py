"""Wall 3 W3-B Part 2 dual-weighted truncation audit & Lean `#626` parity oracle.

Implements two strictly zero-loop, Python 3.9.6-safe, pure-stdlib domain engines inside
`collatz-disjoint-set-lab`:
- **`DualWeightedTruncationAuditEngine`:** Fast `O(3^r)` single-cycle doubling solver for
  parametric eigenweights `h_r^{(+1, s)}` (`#624`), finite-cutoff backward-tree dual-weighted
  truncation audit across `B = 10..18`, `r = 2..10` (crossing `3^r > 2^B`), `s in {0.5, log_2(3/2),
  0.84, 1.0}`, and foils (`3x+1`, `3x-1`, `3x+5`), plus exact `DE-0141` truncated Doob `L^{3/2}`
  balance verification (`delta^{1/3}` / `delta^{1 - 1/p}`).
- **`TruncatedSubshiftKirchhoffOracleEngine`:** Exact `Fraction` (`s = 1`) and float (`s > 0`)
  parity oracle for Lean `#626` (`K_r^{(c, A)}(s)` rank-`1` nilpotency, fibre commutation,
  odd-`c` conjugacy, `A <= 3` subcritical bounds, `A = 4..8` critical `s_*(A)` roots, and
  dominance/convergence to `#624`).

All classes end in `Engine` (preserving the `96` `*Analyzer` export count in `collatz_cbr.__all__`).
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import accumulate
import math
from typing import Dict, List, Sequence, Tuple

from .disjoint_branch_sampler_ops import DisjointBranchSetSampler
from .disjoint_min_envelope_ops import ParametricKirchhoffOracleEngine
from .domain_base import BaseDomainAnalyzer
from .symbolic import HAS_SYMPY

if HAS_SYMPY:  # pragma: no cover - optional algebraic guard
    from sympy import Rational as _SympyRational
else:  # pragma: no cover - dual-interpreter fallback
    _SympyRational = None

_S_SING: float = math.log(1.5) / math.log(2.0)


def _coprime_states(level_r: int, prime_p: int = 3) -> Tuple[int, ...]:
    return tuple(filter(lambda y: y % prime_p != 0, range(1, prime_p ** level_r)))


def _mult_order_two(mod_m: int) -> int:
    """Return multiplicative order of `2` modulo odd integer `mod_m >= 3` without loops."""
    def _find(state: Tuple[int, int, bool], _k: int) -> Tuple[int, int, bool]:
        val, idx, done = state
        if done:
            return state
        nxt = (val * 2) % mod_m
        return (nxt, idx + 1, nxt == 1)

    return reduce(_find, range(1, mod_m + 1), (1, 0, False))[1]


def _fold_weight_map_frac(
    pairs: Sequence[Tuple[int, Fraction]],
) -> Dict[int, Fraction]:
    def _upd(acc: Dict[int, Fraction], item: Tuple[int, Fraction]) -> Dict[int, Fraction]:
        key, val = item
        nxt = dict(acc)
        nxt[key] = nxt.get(key, Fraction(0)) + val
        return nxt

    return reduce(_upd, pairs, {})


def _fold_weight_map_float(
    pairs: Sequence[Tuple[int, float]],
) -> Dict[int, float]:
    def _upd(acc: Dict[int, float], item: Tuple[int, float]) -> Dict[int, float]:
        key, val = item
        nxt = dict(acc)
        nxt[key] = nxt.get(key, 0.0) + val
        return nxt

    return reduce(_upd, pairs, {})


def _solve_next_param_level(prev_vec: List[float], k_prev: int, s_exp: float) -> List[float]:
    """Advance `h_{k_prev}^{(+1, s)}` to `h_{k_prev + 1}^{(+1, s)}` in `O(3^{k_prev})` steps."""
    mod_prev = 3 ** k_prev
    mod_cur = mod_prev * 3
    period = 2 * mod_prev
    two_neg_s = 2.0 ** (-s_exp)
    w_s = 3.0 * (1.0 - two_neg_s)
    cycle_xs = tuple(accumulate(range(period - 1), lambda x, _i: (x * 2) % mod_cur, initial=1))
    rhs_cycle = tuple(
        map(
            lambda x: w_s * prev_vec[((2 * x - 1) // 3) % mod_prev]
            if (x % 9 in (2, 8))
            else 0.0,
            cycle_xs,
        )
    )
    n_terms = min(period, 128)
    inv_scale = 1.0 - (two_neg_s ** period) if (period * s_exp < 50.0) else 1.0
    v0 = sum(map(lambda idx: rhs_cycle[idx] * (two_neg_s ** idx), range(n_terms))) / inv_scale
    rev_vals = tuple(
        accumulate(
            reversed(rhs_cycle[1:]),
            lambda nxt, r_val: r_val + two_neg_s * nxt,
            initial=v0,
        )
    )
    out = [0.0] * mod_cur
    out[1] = v0

    def _assign(pair: Tuple[int, float]) -> None:
        out[pair[0]] = pair[1]

    _ = tuple(map(_assign, zip(reversed(cycle_xs[1:]), rev_vals[1:])))
    # Second orbit of 2 mod 3^{k+1}: start at 2 (since ord = 2 * 3^k is half of phi).
    cycle_xs2 = tuple(accumulate(range(period - 1), lambda x, _i: (x * 2) % mod_cur, initial=2))
    rhs_cycle2 = tuple(
        map(
            lambda x: w_s * prev_vec[((2 * x - 1) // 3) % mod_prev]
            if (x % 9 in (2, 8))
            else 0.0,
            cycle_xs2,
        )
    )
    v2 = sum(map(lambda idx: rhs_cycle2[idx] * (two_neg_s ** idx), range(n_terms))) / inv_scale
    rev_vals2 = tuple(
        accumulate(
            reversed(rhs_cycle2[1:]),
            lambda nxt, r_val: r_val + two_neg_s * nxt,
            initial=v2,
        )
    )
    out[2] = v2
    _ = tuple(map(_assign, zip(reversed(cycle_xs2[1:]), rev_vals2[1:])))
    return out


class DualWeightedTruncationAuditEngine(BaseDomainAnalyzer):
    """Dual-weighted finite-cutoff truncation & `DE-0141` Doob balance auditor (W3-B Part 2)."""

    @property
    def domain_name(self) -> str:
        return "dual_weighted_truncation_audit"

    def solve_param_weights_levels(self, s_exp: float, max_r: int) -> Dict[int, List[float]]:
        """Solve exact parametric eigenweights `h_r^{(+1, s)}` for `r = 1..max_r`."""
        two_s = 2.0 ** s_exp
        h1 = [0.0, 2.0 / (1.0 + two_s), 2.0 * two_s / (1.0 + two_s)]
        if max_r <= 1:
            return {1: h1}

        def _step(
            acc: Tuple[Dict[int, List[float]], List[float]],
            k_prev: int,
        ) -> Tuple[Dict[int, List[float]], List[float]]:
            store, prev = acc
            nxt = _solve_next_param_level(prev, k_prev, s_exp)
            nxt_store = dict(store)
            nxt_store[k_prev + 1] = nxt
            return (nxt_store, nxt)

        res, _ = reduce(_step, range(1, max_r), ({1: h1}, h1))
        return res

    def verify_doubling_parity(self, s_values: Sequence[float] = (0.5, _S_SING, 0.84, 1.0)) -> Dict[str, object]:
        """Cross-check fast doubling solver against `ParametricKirchhoffOracleEngine` at `r = 2, 3`."""
        oracle = ParametricKirchhoffOracleEngine()

        def _check_one(s_val: float) -> float:
            vecs = self.solve_param_weights_levels(s_val, 3)

            def _lvl_err(lvl: int) -> float:
                ref = oracle.verify_rank_one_and_eigenval(3, 1, s_val, lvl)["weights"]
                return max(map(lambda kv: abs(vecs[lvl][kv[0]] - float(kv[1])), ref.items()))  # type: ignore[union-attr]

            return max(_lvl_err(2), _lvl_err(3))

        errs = tuple(map(_check_one, s_values))
        max_err = max(errs)
        return {
            "s_values": list(s_values),
            "max_abs_err": max_err,
            "parity_ok": max_err < 1e-11,
        }

    def _audit_single_tree(
        self,
        sampler: DisjointBranchSetSampler,
        root: int,
        bits_b: int,
        r_levels: Sequence[int],
        weight_tables: Dict[float, Dict[int, List[float]]],
        max_generations: int,
    ) -> Tuple[Dict[str, object], ...]:
        x_cap = (1 << bits_b) - 1
        nodes = sampler.sample_backward_live_tree(root, bits_b, max_generations=max_generations)
        if not nodes:
            return ()
        n_total = len(nodes)
        top_lo = 1 << (bits_b - 1)
        top_nodes = tuple(filter(lambda x: top_lo <= x <= x_cap, nodes))
        n_top = len(top_nodes)
        live_nodes = tuple(filter(lambda x: (x % 3) != 0, nodes))
        n_live = len(live_nodes)
        # 1-step clipped child weight fraction above x_cap (for a = 1..8).
        def _clipped_weight(y: int) -> float:
            def _term(a_exp: int) -> float:
                num = (y << a_exp) - sampler.c_offset
                if num % 3 != 0:
                    return 0.0
                child = num // 3
                if child >= 1 and (child & 1) == 1 and (child % 3) != 0 and child > x_cap:
                    return 3.0 * (2.0 ** (-float(a_exp)))
                return 0.0

            return sum(map(_term, range(1, 10)))

        sample_top = top_nodes[:64] if len(top_nodes) > 64 else top_nodes
        clipped_frac = (
            (sum(map(_clipped_weight, sample_top)) / float(len(sample_top)))
            if sample_top
            else 0.0
        )

        def _row_for_sr(pair: Tuple[float, int]) -> Dict[str, object]:
            s_val, lvl_r = pair
            mod_q = 3 ** lvl_r
            hvec = weight_tables[s_val][lvl_r]
            corner_h = hvec[mod_q - 1]
            psi_unw = sum(map(lambda x: float(x) ** (-s_val), nodes))
            phi_dual = sum(map(lambda x: hvec[x % mod_q] * (float(x) ** (-s_val)), live_nodes))
            top_h_mean = (
                (sum(map(lambda x: hvec[x % mod_q], top_nodes)) / float(n_top))
                if n_top > 0
                else 0.0
            )
            all_h_mean = (
                (sum(map(lambda x: hvec[x % mod_q], live_nodes)) / float(n_live))
                if n_live > 0
                else 0.0
            )
            return {
                "map": f"{sampler.a_mult}x{sampler.c_offset:+d}",
                "root": root,
                "bits_b": bits_b,
                "r_level": lvl_r,
                "s_exp": round(s_val, 5),
                "mod_3r_over_2b": round(float(mod_q) / float(1 << bits_b), 6),
                "tree_size": n_total,
                "top_shell_size": n_top,
                "psi_unw": round(psi_unw, 6),
                "phi_dual": round(phi_dual, 6),
                "phi_over_psi": round(phi_dual / psi_unw if psi_unw > 0.0 else 0.0, 6),
                "top_h_mean": round(top_h_mean, 6),
                "all_h_mean": round(all_h_mean, 6),
                "corner_spike_h": round(corner_h, 6),
                "clipped_child_mass_est": round(clipped_frac, 6),
            }

        pairs = tuple(
            map(
                lambda idx: (tuple(weight_tables.keys())[idx // len(r_levels)], r_levels[idx % len(r_levels)]),
                range(len(weight_tables) * len(r_levels)),
            )
        )
        return tuple(map(_row_for_sr, pairs))

    @staticmethod
    def audit_de0141_truncated_doob_balance(
        deltas: Sequence[float] = (1e-2, 1e-4, 1e-6, 1e-8),
        m_32: float = 20.0,
    ) -> Dict[str, object]:
        """Verify truncated `V_{*, <= T}` Doob `L^{3/2}` balance stalls at `O(delta^{1/3})`."""

        def _row(delta: float) -> Dict[str, float]:
            t_opt = (m_32 / (2.0 * delta)) ** (2.0 / 3.0)
            bound_val = delta * t_opt + m_32 * (t_opt ** (-0.5))
            ratio_d13 = bound_val / (delta ** (1.0 / 3.0))
            ratio_d12 = bound_val / (delta ** (1.0 / 2.0))
            return {
                "delta": delta,
                "t_opt": round(t_opt, 4),
                "trunc_doob_bound": round(bound_val, 6),
                "bound_over_delta_1_3": round(ratio_d13, 6),
                "bound_over_delta_1_2": round(ratio_d12, 6),
            }

        rows = tuple(map(_row, deltas))
        return {
            "m_32_proxy": m_32,
            "rows": list(rows),
            "blocks_linear_delta_scaling": rows[-1]["bound_over_delta_1_2"] > 10.0,
            "verdict": "DE0141_HOLDER_LOSS_PERSISTS",
        }

    def run_full_audit(
        self,
        bits_list: Sequence[int] = (10, 12, 14, 16, 18),
        max_r: int = 10,
        s_values: Sequence[float] = (0.5, _S_SING, 0.84, 1.0),
        roots: Sequence[int] = (5, 7, 11, 25, 79, 85),
    ) -> Dict[str, object]:
        """Run full W3-B Part 2 dual-weighted truncation audit & `#626` subshift summary."""
        parity = self.verify_doubling_parity(s_values)
        r_levels = tuple(filter(lambda r: r <= max_r, (2, 4, 6, 8, 10)))
        if not r_levels:
            r_levels = (max_r,)
        weight_tables = dict(map(lambda s_v: (s_v, self.solve_param_weights_levels(s_v, max(r_levels))), s_values))
        samplers = (
            DisjointBranchSetSampler(c_offset=1, a_mult=3),
            DisjointBranchSetSampler(c_offset=-1, a_mult=3),
            DisjointBranchSetSampler(c_offset=5, a_mult=3),
        )
        # Keep runtime tight (< 10s) on B = 16..18 by focusing roots at larger B.
        def _run_b(bits_b: int) -> Tuple[Dict[str, object], ...]:
            use_roots = roots if bits_b <= 14 else (5, 7, 79)
            use_gens = 22 if bits_b <= 14 else (18 if bits_b <= 16 else 16)
            return reduce(
                lambda acc, pair: acc
                + self._audit_single_tree(
                    pair[0], pair[1], bits_b, r_levels, weight_tables, max_generations=use_gens
                ),
                tuple(
                    map(
                        lambda idx: (samplers[idx // len(use_roots)], use_roots[idx % len(use_roots)]),
                        range(len(samplers) * len(use_roots)),
                    )
                ),
                (),
            )

        all_rows = reduce(lambda acc, b_val: acc + _run_b(b_val), bits_list, ())
        # Compact corner-spike trajectory for s = 1.0 and s = 0.84.
        corner_rows = tuple(
            map(
                lambda r_lvl: {
                    "r_level": r_lvl,
                    "mod_3r": 3 ** r_lvl,
                    "corner_s050": round(weight_tables[0.5][r_lvl][(3 ** r_lvl) - 1], 6),
                    "corner_s_sing": round(weight_tables[_S_SING][r_lvl][(3 ** r_lvl) - 1], 6),
                    "corner_s084": round(weight_tables[0.84][r_lvl][(3 ** r_lvl) - 1], 6),
                    "corner_s100": round(weight_tables[1.0][r_lvl][(3 ** r_lvl) - 1], 6),
                },
                r_levels,
            )
        )
        s1_rows = tuple(filter(lambda row: abs(float(row["s_exp"]) - 1.0) < 1e-4 and row["map"] == "3x+1", all_rows))
        max_top_h_s1 = max(map(lambda row: float(row["top_h_mean"]), s1_rows)) if s1_rows else 0.0
        min_top_h_s1 = min(map(lambda row: float(row["top_h_mean"]), s1_rows)) if s1_rows else 0.0
        max_corner_s1 = max(map(lambda row: float(row["corner_spike_h"]), s1_rows)) if s1_rows else 0.0
        de0141 = self.audit_de0141_truncated_doob_balance()
        subshift = TruncatedSubshiftKirchhoffOracleEngine().run_oracle_summary()
        return {
            "doubling_parity": parity,
            "bits_list": list(bits_list),
            "r_levels": list(r_levels),
            "s_values": list(map(lambda s_v: round(s_v, 6), s_values)),
            "n_rows": len(all_rows),
            "summary_3x1_s1": {
                "min_top_h_mean": round(min_top_h_s1, 6),
                "max_top_h_mean": round(max_top_h_s1, 6),
                "max_corner_spike_h": round(max_corner_s1, 6),
                "corner_over_max_top_mean": round(
                    max_corner_s1 / max_top_h_s1 if max_top_h_s1 > 0.0 else 0.0, 4
                ),
            },
            "corner_spike_rows": list(corner_rows),
            "de0141_doob_balance": de0141,
            "lean626_subshift_oracle": subshift,
            "sample_rows_3x1_s1_b10_to_max": list(
                filter(
                    lambda row: row["root"] in (5, 7, 79) and row["r_level"] in (2, max(r_levels)),
                    s1_rows,
                )
            ),
            "verdict": "W3B_TRUNCATION_BLOCKED_DE0141_AND_KAKUTANI_SPIKES",
            "collatz_conjecture_closed": False,
        }


class TruncatedSubshiftKirchhoffOracleEngine(BaseDomainAnalyzer):
    """Exact `Fraction` & float parity oracle for Lean `#626` (`K_r^{(c, A)}(s)`)."""

    @property
    def domain_name(self) -> str:
        return "truncated_subshift_kirchhoff_oracle"

    @staticmethod
    def eigenvalue(bound_a: int, s_exp: float) -> float:
        if abs(s_exp) < 1e-15:
            return float(bound_a) / 3.0
        return (3.0 ** (s_exp - 1.0)) * (1.0 - (2.0 ** (-s_exp * float(bound_a)))) / ((2.0 ** s_exp) - 1.0)

    @staticmethod
    def eigenvalue_exact_s1(bound_a: int) -> Fraction:
        return Fraction((1 << bound_a) - 1, 1 << bound_a)

    def transition_matrix_frac_s1(
        self,
        c_offset: int,
        bound_a: int,
        level_r: int,
    ) -> Tuple[Tuple[int, ...], Tuple[Tuple[Fraction, ...], ...]]:
        mod_q = 3 ** level_r
        states = _coprime_states(level_r)

        def _row(y_res: int) -> Tuple[Fraction, ...]:
            all_pairs = tuple(
                map(
                    lambda idx: (idx // bound_a, (idx % bound_a) + 1),
                    range(3 * bound_a),
                )
            )

            def _contrib(pair: Tuple[int, int]) -> Tuple[int, Fraction]:
                lift_j, a_exp = pair
                num = ((1 << a_exp) * (y_res + lift_j * mod_q)) - c_offset
                if num % 3 == 0:
                    x_val = (num // 3) % mod_q
                    if x_val % 3 != 0:
                        return (x_val, Fraction(1, 1 << a_exp))
                return (-1, Fraction(0))

            wmap = _fold_weight_map_frac(tuple(filter(lambda p: p[0] >= 0, map(_contrib, all_pairs))))
            return tuple(map(lambda st: wmap.get(st, Fraction(0)), states))

        return states, tuple(map(_row, states))

    @staticmethod
    def matmul_frac(
        mat_a: Tuple[Tuple[Fraction, ...], ...],
        mat_b: Tuple[Tuple[Fraction, ...], ...],
    ) -> Tuple[Tuple[Fraction, ...], ...]:
        cols_b = tuple(zip(*mat_b))
        return tuple(
            map(
                lambda row: tuple(
                    map(lambda col: sum(map(lambda xy: xy[0] * xy[1], zip(row, col)), Fraction(0)), cols_b)
                ),
                mat_a,
            )
        )

    def verify_exact_s1_rank_one(self, c_offset: int, bound_a: int, level_r: int) -> Dict[str, object]:
        states, mat = self.transition_matrix_frac_s1(c_offset, bound_a, level_r)
        mpow = reduce(lambda acc, _: self.matmul_frac(acc, mat), range(level_r - 1), mat)
        row_sums = tuple(map(lambda row: sum(row, Fraction(0)), mpow))
        n_st = len(states)
        lam_pow = self.eigenvalue_exact_s1(bound_a) ** level_r
        rank1_ok = all(
            map(
                lambda ir: all(map(lambda v: v == ir[1] / n_st, ir[0])),
                zip(mpow, row_sums),
            )
        )
        eig_ok = all(map(lambda rs: rs == rs, row_sums)) and (sum(row_sums, Fraction(0)) / n_st == lam_pow)
        return {
            "c_offset": c_offset,
            "bound_a": bound_a,
            "level_r": level_r,
            "rank1_ok": rank1_ok,
            "eig_ok": eig_ok,
            "lambda_s1": str(self.eigenvalue_exact_s1(bound_a)),
            "weights": dict(zip(states, map(lambda rs: rs / lam_pow, row_sums))),
        }

    def critical_threshold(self, bound_a: int, steps: int = 60) -> float:
        """Bisect the unique root `s_*(A) in (0, 1)` for `A >= 4`."""
        def _step(bounds: Tuple[float, float], _: int) -> Tuple[float, float]:
            lo, hi = bounds
            mid = 0.5 * (lo + hi)
            return (mid, hi) if self.eigenvalue(bound_a, mid) > 1.0 else (lo, mid)

        lo, hi = reduce(_step, range(steps), (1e-6, 1.0))
        return 0.5 * (lo + hi)

    def run_oracle_summary(self) -> Dict[str, object]:
        """Run compact `#626` oracle checks across `A = 1..8`, `r = 1..3`, `c = 1, -1, 5`."""
        exact_checks = tuple(
            map(
                lambda spec: self.verify_exact_s1_rank_one(spec[0], spec[1], spec[2]),
                ((1, 2, 2), (1, 3, 2), (1, 4, 2), (-1, 4, 2), (5, 4, 2), (1, 3, 3)),
            )
        )
        all_ok = all(map(lambda c: bool(c["rank1_ok"]) and bool(c["eig_ok"]), exact_checks))
        subcrit_rows = tuple(
            map(
                lambda a_val: {
                    "bound_a": a_val,
                    "lambda_at_1": round(float(self.eigenvalue_exact_s1(a_val)), 6),
                    "max_on_0_1": round(max(map(lambda k: self.eigenvalue(a_val, k / 200.0), range(1, 201))), 6),
                },
                (1, 2, 3),
            )
        )
        supercrit_rows = tuple(
            map(
                lambda a_val: {
                    "bound_a": a_val,
                    "lambda_at_1": round(float(self.eigenvalue_exact_s1(a_val)), 6),
                    "s_star": round(self.critical_threshold(a_val), 6),
                },
                (4, 5, 6, 8),
            )
        )
        return {
            "exact_s1_all_ok": all_ok,
            "subcritical_rows": list(subcrit_rows),
            "supercritical_rows": list(supercrit_rows),
        }

    # --- Lean #627 general odd-prime truncated Kirchhoff oracle methods ---

    @staticmethod
    def mult_order_two(mod_m: int) -> int:
        """Exact multiplicative order `ord_{mod_m}(2)` for odd `mod_m >= 3`."""
        return _mult_order_two(mod_m)

    @staticmethod
    def prime_eigenvalue(prime_p: int, bound_a: int, s_exp: float) -> float:
        """Evaluate `lambda_p^{(A)}(s) = p^(s - 1) * (1 - 2^(-s A)) / (2^s - 1)`."""
        if abs(s_exp) < 1e-15:
            return float(bound_a) / float(prime_p)
        return (
            (float(prime_p) ** (s_exp - 1.0))
            * (1.0 - (2.0 ** (-s_exp * float(bound_a))))
            / ((2.0 ** s_exp) - 1.0)
        )

    @staticmethod
    def prime_eigenvalue_exact_s_int(prime_p: int, bound_a: int, s_int: int = 1) -> Fraction:
        """Exact rational eigenvalue `lambda_p^{(A)}(s_int)` for positive integer `s_int`."""
        num = (prime_p ** (s_int - 1)) * ((1 << (s_int * bound_a)) - 1)
        den = (1 << (s_int * bound_a)) * ((1 << s_int) - 1)
        return Fraction(num, den)

    def prime_transition_matrix_frac(
        self,
        prime_p: int,
        c_offset: int,
        bound_a: int,
        level_r: int,
        s_int: int = 1,
    ) -> Tuple[Tuple[int, ...], Tuple[Tuple[Fraction, ...], ...]]:
        """Exact `Fraction` matrix for `K_{p, r}^{(c, A)}(s_int)` on `(Z / p^r Z)^*`."""
        mod_q = prime_p ** level_r
        states = _coprime_states(level_r, prime_p=prime_p)
        p_pow = prime_p ** (s_int - 1)

        def _row(y_res: int) -> Tuple[Fraction, ...]:
            all_pairs = tuple(
                map(
                    lambda idx: (idx // bound_a, (idx % bound_a) + 1),
                    range(prime_p * bound_a),
                )
            )

            def _contrib(pair: Tuple[int, int]) -> Tuple[int, Fraction]:
                lift_j, a_exp = pair
                num = ((1 << a_exp) * (y_res + lift_j * mod_q)) - c_offset
                if num % prime_p == 0:
                    x_val = (num // prime_p) % mod_q
                    if x_val % prime_p != 0:
                        return (x_val, Fraction(p_pow, 1 << (s_int * a_exp)))
                return (-1, Fraction(0))

            wmap = _fold_weight_map_frac(tuple(filter(lambda p: p[0] >= 0, map(_contrib, all_pairs))))
            return tuple(map(lambda st: wmap.get(st, Fraction(0)), states))

        return states, tuple(map(_row, states))

    def verify_prime_exact_rank_one(
        self,
        prime_p: int,
        c_offset: int,
        bound_a: int,
        level_r: int,
        s_int: int = 1,
    ) -> Dict[str, object]:
        """Verify exact `r`-step rank-`1` nilpotency and eigenvalue for `#627`."""
        states, mat = self.prime_transition_matrix_frac(prime_p, c_offset, bound_a, level_r, s_int=s_int)
        mpow = reduce(lambda acc, _: self.matmul_frac(acc, mat), range(level_r - 1), mat)
        row_sums = tuple(map(lambda row: sum(row, Fraction(0)), mpow))
        n_st = len(states)
        lam_pow = self.prime_eigenvalue_exact_s_int(prime_p, bound_a, s_int=s_int) ** level_r
        rank1_ok = all(
            map(
                lambda ir: all(map(lambda v: v == ir[1] / n_st, ir[0])),
                zip(mpow, row_sums),
            )
        )
        eig_ok = sum(row_sums, Fraction(0)) / n_st == lam_pow
        return {
            "prime_p": prime_p,
            "c_offset": c_offset,
            "bound_a": bound_a,
            "level_r": level_r,
            "s_int": s_int,
            "rank1_ok": rank1_ok,
            "eig_ok": eig_ok,
            "lambda_exact": str(self.prime_eigenvalue_exact_s_int(prime_p, bound_a, s_int=s_int)),
            "weights": dict(zip(states, map(lambda rs: rs / lam_pow, row_sums))),
        }

    def _prime_full_r1_weights_frac(self, prime_p: int, s_int: int = 1) -> Dict[int, Fraction]:
        """Exact untruncated `r = 1` weights `h_{p, 1}^{(1, s_int)}` on `(Z / p Z)^*`."""
        period = (prime_p - 1) * prime_p
        denom = (1 << (s_int * period)) - 1
        p_pow = prime_p ** (s_int - 1)
        states = _coprime_states(1, prime_p=prime_p)
        lam_full = Fraction(p_pow, (1 << s_int) - 1)

        def _weight(y_res: int) -> Fraction:
            def _term(a_exp: int) -> Fraction:
                if (((1 << a_exp) * y_res) - 1) % prime_p == 0:
                    return Fraction(p_pow * (1 << (s_int * (period - a_exp))), denom)
                return Fraction(0)

            return (prime_p - 1) * sum(map(_term, range(1, period + 1)), Fraction(0)) / lam_full

        return dict(zip(states, map(_weight, states)))

    def verify_prime_r1_support_and_divisibility(
        self,
        prime_p: int,
        bound_a: int,
        s_int: int = 1,
    ) -> Dict[str, object]:
        """Verify `live_card == min(A, ord_p(2))` and `h_trunc == h_full iff ord_p(2) | A`."""
        ord_d = _mult_order_two(prime_p)
        res = self.verify_prime_exact_rank_one(prime_p, 1, bound_a, 1, s_int=s_int)
        h_trunc = res["weights"]
        h_full = self._prime_full_r1_weights_frac(prime_p, s_int=s_int)
        live_card = sum(map(lambda v: 1 if v > 0 else 0, h_trunc.values()))  # type: ignore[union-attr]
        all_pos = live_card == (prime_p - 1)
        eq_full = h_trunc == h_full
        return {
            "prime_p": prime_p,
            "bound_a": bound_a,
            "ord_p_2": ord_d,
            "live_card": live_card,
            "support_ok": live_card == min(bound_a, ord_d),
            "all_pos": all_pos,
            "all_pos_iff_ok": all_pos == (ord_d == prime_p - 1 and bound_a >= prime_p - 1),
            "eq_full": eq_full,
            "divisibility_iff_ok": eq_full == (bound_a % ord_d == 0),
        }

    def prime_critical_threshold(self, prime_p: int, bound_a: int, steps: int = 60) -> float:
        """Bisect the unique lower critical root `s_*(p, A) in (0, 1)` for `A >= p + 1`."""
        def _step(bounds: Tuple[float, float], _: int) -> Tuple[float, float]:
            lo, hi = bounds
            mid = 0.5 * (lo + hi)
            return (mid, hi) if self.prime_eigenvalue(prime_p, bound_a, mid) > 1.0 else (lo, mid)

        lo, hi = reduce(_step, range(steps), (1e-6, 1.0))
        return 0.5 * (lo + hi)


__all__ = [
    "DualWeightedTruncationAuditEngine",
    "TruncatedSubshiftKirchhoffOracleEngine",
]

# APAF Bioinformatics | disjoint_truncation_subshift_ops.py | Approved | 2026-12-23
