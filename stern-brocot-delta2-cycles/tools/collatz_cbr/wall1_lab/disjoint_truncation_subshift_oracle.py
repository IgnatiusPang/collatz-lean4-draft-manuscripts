"""Exact `Fraction` & float parity oracle for Lean `#626` and `#627` (`K_{p, r}^{(c, A)}(s)`).

Extracted from `disjoint_truncation_subshift_ops.py` to keep both modules cleanly `< 400` lines.
Strictly zero imperative loops (`for`/`while`), zero comprehensions, and Python `3.9.6`-safe.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from typing import Dict, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer


def coprime_states_mod_p(level_r: int, prime_p: int = 3) -> Tuple[int, ...]:
    """Return all integers in `[1, p^r)` coprime to `prime_p`."""
    return tuple(filter(lambda y: y % prime_p != 0, range(1, prime_p ** level_r)))


def mult_order_two_odd(mod_m: int) -> int:
    """Return multiplicative order of `2` modulo odd integer `mod_m >= 3` without loops."""

    def _find(state: Tuple[int, int, bool], _k: int) -> Tuple[int, int, bool]:
        val, idx, done = state
        if done:
            return state
        nxt = (val * 2) % mod_m
        return (nxt, idx + 1, nxt == 1)

    return reduce(_find, range(1, mod_m + 1), (1, 0, False))[1]


def fold_weight_map_frac(
    pairs: Sequence[Tuple[int, Fraction]],
) -> Dict[int, Fraction]:
    """Sum `(state, Fraction)` pairs into a dictionary without imperative loops."""

    def _upd(acc: Dict[int, Fraction], item: Tuple[int, Fraction]) -> Dict[int, Fraction]:
        key, val = item
        nxt = dict(acc)
        nxt[key] = nxt.get(key, Fraction(0)) + val
        return nxt

    return reduce(_upd, pairs, {})


class TruncatedSubshiftKirchhoffOracleEngine(BaseDomainAnalyzer):
    """Exact `Fraction` & float parity oracle for Lean `#626` (`K_r^{(c, A)}(s)`)."""

    @property
    def domain_name(self) -> str:
        return "truncated_subshift_kirchhoff_oracle"

    @staticmethod
    def eigenvalue(bound_a: int, s_exp: float) -> float:
        if abs(s_exp) < 1e-15:
            return float(bound_a) / 3.0
        return (
            (3.0 ** (s_exp - 1.0))
            * (1.0 - (2.0 ** (-s_exp * float(bound_a))))
            / ((2.0 ** s_exp) - 1.0)
        )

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
        states = coprime_states_mod_p(level_r)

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

            wmap = fold_weight_map_frac(
                tuple(filter(lambda p: p[0] >= 0, map(_contrib, all_pairs)))
            )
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
                    map(
                        lambda col: sum(map(lambda xy: xy[0] * xy[1], zip(row, col)), Fraction(0)),
                        cols_b,
                    )
                ),
                mat_a,
            )
        )

    def verify_exact_s1_rank_one(
        self,
        c_offset: int,
        bound_a: int,
        level_r: int,
    ) -> Dict[str, object]:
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
        eig_ok = sum(row_sums, Fraction(0)) / n_st == lam_pow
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
                    "max_on_0_1": round(
                        max(map(lambda k: self.eigenvalue(a_val, k / 200.0), range(1, 201))), 6
                    ),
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

    @staticmethod
    def mult_order_two(mod_m: int) -> int:
        """Exact multiplicative order `ord_{mod_m}(2)` for odd `mod_m >= 3`."""
        return mult_order_two_odd(mod_m)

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
        states = coprime_states_mod_p(level_r, prime_p=prime_p)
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

            wmap = fold_weight_map_frac(
                tuple(filter(lambda p: p[0] >= 0, map(_contrib, all_pairs)))
            )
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
        states, mat = self.prime_transition_matrix_frac(
            prime_p, c_offset, bound_a, level_r, s_int=s_int
        )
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
            "lambda_exact": str(
                self.prime_eigenvalue_exact_s_int(prime_p, bound_a, s_int=s_int)
            ),
            "weights": dict(zip(states, map(lambda rs: rs / lam_pow, row_sums))),
        }

    def _prime_full_r1_weights_frac(self, prime_p: int, s_int: int = 1) -> Dict[int, Fraction]:
        period = (prime_p - 1) * prime_p
        denom = (1 << (s_int * period)) - 1
        p_pow = prime_p ** (s_int - 1)
        states = coprime_states_mod_p(1, prime_p=prime_p)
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
        ord_d = mult_order_two_odd(prime_p)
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


__all__ = (
    "TruncatedSubshiftKirchhoffOracleEngine",
    "coprime_states_mod_p",
    "fold_weight_map_frac",
    "mult_order_two_odd",
)

# APAF Bioinformatics | disjoint_truncation_subshift_oracle.py | Approved | 2026-12-26
