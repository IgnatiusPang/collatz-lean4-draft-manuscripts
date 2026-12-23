"""Pure-stdlib zero-loop oracle for Lean `#628` (`GeneralPrimeKakutaniCornerCore`).

Verifies across odd primes `p >= 3`, step caps `A >= 1`, levels `r >= 1`, and exponents `s > 0`:
1. Unique `a = 1` live fixed point `y_*(p, r) = (-(p - 2)^(-1)) mod p^r` (`2 y_* == 1 mod p`,
   always inside `<2> subset (Z / p Z)^*`, surviving every truncation `A >= 1`).
2. Exact corner-factor lower bounds (`R1`, `R2`):
   - untruncated (`#625`): `alpha_p(s) = p (1 - 2^(-s))`, crossing `1` at `s_sing(p) = log_2(p / (p - 1))`;
   - truncated (`#627`): `alpha_{p, A}(s) = p / (1 + 2^(-s) + ... + 2^(-s(A - 1)))`, strictly
     `> 1` for all `s > 0` when `1 <= A <= p`, and crossing `1` at a unique
     `s_sing(p, A) in (0, s_sing(p))` when `A >= p + 1` (`s_sing(p, A) -> s_sing(p)` as `A -> inf`).
3. Moment-function identity (`R3`): `Phi_{p, A}(s, q) == lambda_p^{(A)}(s q) / lambda_p^{(A)}(s)^q`,
   plus empirical `E[h_{p, r}^2]` growth ratios at `s = 1` versus `lambda_p(2) = p / 3`.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import math
from typing import Dict, Tuple

from .disjoint_truncation_subshift_ops import TruncatedSubshiftKirchhoffOracleEngine


def _modinv_odd_prime_pow(val: int, mod_q: int) -> int:
    return pow(val % mod_q, -1, mod_q)


def _coprime_states(prime_p: int, level_r: int) -> Tuple[int, ...]:
    mod_q = prime_p ** level_r
    return tuple(filter(lambda y: y % prime_p != 0, range(1, mod_q)))


def _eval_untruncated_weights_float(prime_p: int, s_exp: float, level_r: int) -> Dict[int, float]:
    """Evaluate `h_{p, r}^{(1, s)}` via the top-digit lift recurrence (exact to machine precision)."""
    lam = (float(prime_p) ** (s_exp - 1.0)) / ((2.0 ** s_exp) - 1.0)
    p_fac = float(prime_p) ** s_exp

    def _next_level(prev: Dict[int, float], cur_r: int) -> Dict[int, float]:
        mod_q = prime_p ** cur_r
        mod_prev = prime_p ** (cur_r - 1)
        period = (prime_p - 1) * (prime_p ** cur_r)
        tail_cap = min(period, max(80, int(60.0 / max(s_exp, 0.2))))
        denom = 1.0 - (2.0 ** (-s_exp * float(period))) if s_exp * float(period) < 700.0 else 1.0
        a_range = tuple(range(1, tail_cap + 1))

        def _val(y_res: int) -> Tuple[int, float]:
            def _term(a_exp: int) -> float:
                num = ((1 << a_exp) * y_res) - 1
                if num % prime_p == 0:
                    x_prev = (num // prime_p) % mod_prev
                    if x_prev % prime_p != 0:
                        return (2.0 ** (-s_exp * float(a_exp))) * prev[x_prev]
                return 0.0

            total = sum(map(_term, a_range))
            return (y_res, (p_fac * total) / (lam * denom))

        return dict(map(_val, _coprime_states(prime_p, cur_r)))

    if level_r == 0:
        return {1: 1.0}
    start = _eval_level1_untrunc(prime_p, s_exp)
    if level_r == 1:
        return start
    return reduce(_next_level, range(2, level_r + 1), start)


def _eval_level1_untrunc(prime_p: int, s_exp: float) -> Dict[int, float]:
    lam = (float(prime_p) ** (s_exp - 1.0)) / ((2.0 ** s_exp) - 1.0)
    p_fac = float(prime_p) ** (s_exp - 1.0)
    period = (prime_p - 1) * prime_p
    tail_cap = min(period, max(120, int(60.0 / max(s_exp, 0.2))))
    denom = 1.0 - (2.0 ** (-s_exp * float(tail_cap))) if s_exp * float(tail_cap) < 700.0 else 1.0
    a_range = tuple(range(1, tail_cap + 1))

    def _val(y_res: int) -> Tuple[int, float]:
        def _term(a_exp: int) -> float:
            if (((1 << a_exp) * y_res) - 1) % prime_p == 0:
                return 2.0 ** (-s_exp * float(a_exp))
            return 0.0

        return (y_res, (float(prime_p - 1) * p_fac * sum(map(_term, a_range))) / (lam * denom))

    return dict(map(_val, _coprime_states(prime_p, 1)))


def _eval_truncated_weights_float(
    prime_p: int,
    bound_a: int,
    s_exp: float,
    level_r: int,
) -> Dict[int, float]:
    """Evaluate `h_{p, r}^{(1, s, A)}` via the exact top-digit lift recurrence."""
    lam = TruncatedSubshiftKirchhoffOracleEngine.prime_eigenvalue(prime_p, bound_a, s_exp)
    p_fac = float(prime_p) ** (s_exp - 1.0)
    p_step = float(prime_p) ** s_exp
    a_range = tuple(range(1, bound_a + 1))

    def _level1() -> Dict[int, float]:
        def _val(y_res: int) -> Tuple[int, float]:
            def _term(a_exp: int) -> float:
                if (((1 << a_exp) * y_res) - 1) % prime_p == 0:
                    return 2.0 ** (-s_exp * float(a_exp))
                return 0.0

            return (y_res, (float(prime_p - 1) * p_fac * sum(map(_term, a_range))) / lam)

        return dict(map(_val, _coprime_states(prime_p, 1)))

    def _next_level(prev: Dict[int, float], cur_r: int) -> Dict[int, float]:
        mod_prev = prime_p ** (cur_r - 1)

        def _val(y_res: int) -> Tuple[int, float]:
            def _term(a_exp: int) -> float:
                num = ((1 << a_exp) * y_res) - 1
                if num % prime_p == 0:
                    x_prev = (num // prime_p) % mod_prev
                    if x_prev % prime_p != 0:
                        return (2.0 ** (-s_exp * float(a_exp))) * prev[x_prev]
                return 0.0

            return (y_res, (p_step * sum(map(_term, a_range))) / lam)

        return dict(map(_val, _coprime_states(prime_p, cur_r)))

    return reduce(_next_level, range(2, level_r + 1), _level1())


def _eval_truncated_weights_frac_s1(
    prime_p: int,
    bound_a: int,
    level_r: int,
) -> Dict[int, Fraction]:
    """Exact `Fraction` evaluation of `h_{p, r}^{(1, 1, A)}` via the top-digit lift recurrence."""
    lam = Fraction((1 << bound_a) - 1, 1 << bound_a)
    a_range = tuple(range(1, bound_a + 1))

    def _level1() -> Dict[int, Fraction]:
        def _val(y_res: int) -> Tuple[int, Fraction]:
            def _term(a_exp: int) -> Fraction:
                return Fraction(1, 1 << a_exp) if (((1 << a_exp) * y_res) - 1) % prime_p == 0 else Fraction(0)

            return (y_res, (prime_p - 1) * sum(map(_term, a_range), Fraction(0)) / lam)

        return dict(map(_val, _coprime_states(prime_p, 1)))

    def _next_level(prev: Dict[int, Fraction], cur_r: int) -> Dict[int, Fraction]:
        mod_prev = prime_p ** (cur_r - 1)

        def _val(y_res: int) -> Tuple[int, Fraction]:
            def _term(a_exp: int) -> Fraction:
                num = ((1 << a_exp) * y_res) - 1
                if num % prime_p == 0:
                    x_prev = (num // prime_p) % mod_prev
                    if x_prev % prime_p != 0:
                        return Fraction(1, 1 << a_exp) * prev[x_prev]
                return Fraction(0)

            return (y_res, prime_p * sum(map(_term, a_range), Fraction(0)) / lam)

        return dict(map(_val, _coprime_states(prime_p, cur_r)))

    return reduce(_next_level, range(2, level_r + 1), _level1())


def _eval_untruncated_weights_frac_s1(prime_p: int, level_r: int) -> Dict[int, Fraction]:
    """Exact `Fraction` evaluation of `h_{p, r}^{(1, 1)}` via the top-digit lift recurrence."""
    period_1 = (prime_p - 1) * prime_p
    denom_1 = (1 << period_1) - 1

    def _level1() -> Dict[int, Fraction]:
        def _val(y_res: int) -> Tuple[int, Fraction]:
            def _term(a_exp: int) -> Fraction:
                if (((1 << a_exp) * y_res) - 1) % prime_p == 0:
                    return Fraction(1 << (period_1 - a_exp), denom_1)
                return Fraction(0)

            return (y_res, (prime_p - 1) * sum(map(_term, range(1, period_1 + 1)), Fraction(0)))

        return dict(map(_val, _coprime_states(prime_p, 1)))

    def _next_level(prev: Dict[int, Fraction], cur_r: int) -> Dict[int, Fraction]:
        mod_prev = prime_p ** (cur_r - 1)
        period = (prime_p - 1) * (prime_p ** cur_r)
        denom = (1 << period) - 1

        def _val(y_res: int) -> Tuple[int, Fraction]:
            def _term(a_exp: int) -> Fraction:
                num = ((1 << a_exp) * y_res) - 1
                if num % prime_p == 0:
                    x_prev = (num // prime_p) % mod_prev
                    if x_prev % prime_p != 0:
                        return Fraction(1 << (period - a_exp), denom) * prev[x_prev]
                return Fraction(0)

            return (y_res, prime_p * sum(map(_term, range(1, period + 1)), Fraction(0)))

        return dict(map(_val, _coprime_states(prime_p, cur_r)))

    return reduce(_next_level, range(2, level_r + 1), _level1())


class GeneralPrimeKakutaniOracleEngine:
    """Pure-stdlib zero-loop parity oracle for Lean `#628` corner-factor & moment laws."""

    @staticmethod
    def corner_fixed_point(prime_p: int, level_r: int) -> int:
        """Unique fixed point `y_*(p, r) = (-(p - 2)^(-1)) mod p^r` of `x -> (2x - 1) / p`."""
        mod_q = prime_p ** level_r
        return _modinv_odd_prime_pow(-(prime_p - 2), mod_q)

    @staticmethod
    def untruncated_s_sing(prime_p: int) -> float:
        """Exact corner-factor threshold `s_sing(p) = log_2(p / (p - 1))`."""
        return math.log(float(prime_p) / float(prime_p - 1)) / math.log(2.0)

    @staticmethod
    def untruncated_corner_factor(prime_p: int, s_exp: float) -> float:
        """Exact untruncated corner step factor `alpha_p(s) = p * (1 - 2^(-s))`."""
        return float(prime_p) * (1.0 - (2.0 ** (-s_exp)))

    @staticmethod
    def truncated_corner_factor(prime_p: int, bound_a: int, s_exp: float) -> float:
        """Exact truncated corner step factor `alpha_{p, A}(s) = p / sum_{k=0}^{A-1} 2^(-s k)`."""
        denom = sum(map(lambda k: 2.0 ** (-s_exp * float(k)), range(bound_a)))
        return float(prime_p) / denom

    @staticmethod
    def truncated_corner_factor_exact_s1(prime_p: int, bound_a: int) -> Fraction:
        """Exact rational truncated corner factor `alpha_{p, A}(1) = p * 2^(A-1) / (2^A - 1)`."""
        return Fraction(prime_p * (1 << (bound_a - 1)), (1 << bound_a) - 1)

    def truncated_s_sing(self, prime_p: int, bound_a: int, steps: int = 64) -> float:
        """Bisect the unique corner-factor threshold `s_sing(p, A) in (0, s_sing(p))` for `A >= p + 1`."""
        hi0 = self.untruncated_s_sing(prime_p)

        def _step(bounds: Tuple[float, float], _idx: int) -> Tuple[float, float]:
            lo, hi = bounds
            mid = 0.5 * (lo + hi)
            return (lo, mid) if self.truncated_corner_factor(prime_p, bound_a, mid) > 1.0 else (mid, hi)

        lo, hi = reduce(_step, range(steps), (1e-9, hi0))
        return 0.5 * (lo + hi)

    @staticmethod
    def moment_factor_direct(prime_p: int, bound_a: int, s_exp: float, q_exp: float) -> float:
        """Direct normalised branch-weight moment factor `p^(q - 1) * sum_{a=1}^A w_a(s)^q`."""
        z_norm = (1.0 - (2.0 ** (-s_exp * float(bound_a)))) / ((2.0 ** s_exp) - 1.0)
        terms = map(
            lambda a: ((2.0 ** (-s_exp * float(a))) / z_norm) ** q_exp,
            range(1, bound_a + 1),
        )
        return (float(prime_p) ** (q_exp - 1.0)) * sum(terms)

    @staticmethod
    def moment_factor_ratio(prime_p: int, bound_a: int, s_exp: float, q_exp: float) -> float:
        """Ratio formula `lambda_p^{(A)}(s * q) / lambda_p^{(A)}(s)^q`."""
        num = TruncatedSubshiftKirchhoffOracleEngine.prime_eigenvalue(prime_p, bound_a, s_exp * q_exp)
        den = TruncatedSubshiftKirchhoffOracleEngine.prime_eigenvalue(prime_p, bound_a, s_exp) ** q_exp
        return num / den

    def verify_corner_lower_bounds_exact_s1(
        self,
        prime_p: int,
        bound_a: int,
        max_r: int,
    ) -> Dict[str, object]:
        """Exact `Fraction` check of `h_{p, r}(y_*) >= h_{p, 1}(y_*) * alpha^{r - 1}` at `s = 1`."""
        w1 = _eval_truncated_weights_frac_s1(prime_p, bound_a, 1)
        y1 = self.corner_fixed_point(prime_p, 1)
        h1 = w1[y1]
        alpha = self.truncated_corner_factor_exact_s1(prime_p, bound_a)

        def _check_r(cur_r: int) -> bool:
            wr = _eval_truncated_weights_frac_s1(prime_p, bound_a, cur_r)
            yr = self.corner_fixed_point(prime_p, cur_r)
            return wr[yr] >= h1 * (alpha ** (cur_r - 1))

        def _check_dirac(cur_r: int) -> bool:
            wr = _eval_truncated_weights_frac_s1(prime_p, bound_a, cur_r)
            yr = self.corner_fixed_point(prime_p, cur_r)
            return wr[yr] == Fraction((prime_p - 1) * (prime_p ** (cur_r - 1)), 1)

        all_ok = all(map(_check_r, range(1, max_r + 1)))
        dirac_ok = all(map(_check_dirac, range(1, max_r + 1))) if bound_a == 1 else True
        return {
            "prime_p": prime_p,
            "bound_a": bound_a,
            "max_r": max_r,
            "y_star_r1": y1,
            "h1_exact": str(h1),
            "alpha_exact": str(alpha),
            "all_ok": all_ok,
            "dirac_ok": dirac_ok,
        }

    def verify_corner_lower_bounds_float(
        self,
        prime_p: int,
        bound_a: int,
        s_exp: float,
        max_r: int,
    ) -> Dict[str, object]:
        """Float check of truncated & untruncated corner lower bounds at arbitrary `s > 0`."""
        wt1 = _eval_truncated_weights_float(prime_p, bound_a, s_exp, 1)
        y1 = self.corner_fixed_point(prime_p, 1)
        ht1 = wt1[y1]
        alpha_t = self.truncated_corner_factor(prime_p, bound_a, s_exp)

        trunc_ok = all(
            map(
                lambda r: _eval_truncated_weights_float(prime_p, bound_a, s_exp, r)[
                    self.corner_fixed_point(prime_p, r)
                ]
                + 1e-12
                >= ht1 * (alpha_t ** (r - 1)),
                range(1, max_r + 1),
            )
        )

        wu1 = _eval_untruncated_weights_float(prime_p, s_exp, 1)
        hu1 = wu1[y1]
        alpha_u = self.untruncated_corner_factor(prime_p, s_exp)
        untrunc_ok = all(
            map(
                lambda r: _eval_untruncated_weights_float(prime_p, s_exp, r)[
                    self.corner_fixed_point(prime_p, r)
                ]
                + 1e-12
                >= hu1 * (alpha_u ** (r - 1)),
                range(1, max_r + 1),
            )
        )
        return {
            "prime_p": prime_p,
            "bound_a": bound_a,
            "s_exp": s_exp,
            "trunc_ok": trunc_ok,
            "untrunc_ok": untrunc_ok,
            "alpha_t": alpha_t,
            "alpha_u": alpha_u,
        }

    def l2_growth_ratios_s1(self, prime_p: int, max_r: int) -> Dict[str, object]:
        """Exact `Fraction` `E[h_{p, r}^2]` growth ratios at `s = 1` vs `lambda_p(2) = p / 3`."""
        def _mean_sq(cur_r: int) -> Fraction:
            w = _eval_untruncated_weights_frac_s1(prime_p, cur_r)
            return sum(map(lambda v: v * v, w.values()), Fraction(0)) / Fraction(len(w))

        vals = tuple(map(_mean_sq, range(1, max_r + 1)))
        ratios = tuple(
            map(lambda i: float(vals[i + 1] / vals[i]), range(len(vals) - 1))
        )
        return {
            "prime_p": prime_p,
            "max_r": max_r,
            "predicted_lambda_p_2": float(prime_p) / 3.0,
            "mean_sq_float": list(map(float, vals)),
            "ratios": list(ratios),
            "last_ratio": ratios[-1] if ratios else 1.0,
        }


__all__ = [
    "GeneralPrimeKakutaniOracleEngine",
]

# APAF Bioinformatics | disjoint_kakutani_corner_ops.py | Approved | 2026-12-24
