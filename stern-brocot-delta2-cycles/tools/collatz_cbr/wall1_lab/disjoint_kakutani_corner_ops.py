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

    def run_operator_l2_sandwich_and_doob_kl_663_audit(self) -> Dict[str, object]:
        """Exact `Fraction` & float parity oracle for Lean `#663` at `alpha = 1`."""
        return _run_663_audit()

    def run_doob_rank1_mixing_and_dirichlet_664_audit(self) -> Dict[str, object]:
        """Exact `Fraction` & float parity oracle for Lean `#664` at `alpha = 1`."""
        return _run_664_audit()


def _odd_child_mod_p(prime_p: int, c_val: int, level_k: int, w_val: int) -> int:
    mod_q = prime_p ** level_k
    return ((prime_p * w_val + c_val) * ((mod_q + 1) // 2)) % mod_q


def _kl_step_alpha1_generic(prime_p: int, c_val: int, level_k: int, f_prev: Dict, use_frac: bool) -> Dict:
    """Exact `Fraction` or machine-exact float evaluation of `klCycleSum / lam` at `alpha = 1`."""
    mod_q = prime_p ** level_k
    cop_prev, cop_cur = _coprime_states(prime_p, level_k - 1), _coprime_states(prime_p, level_k)
    zero, one, half = (Fraction(0), Fraction(1), Fraction(1, 2)) if use_frac else (0.0, 1.0, 0.5)
    scale = Fraction(prime_p, 2) if use_frac else 0.5 * float(prime_p)
    rhs = reduce(
        lambda acc, w: {**acc, _odd_child_mod_p(prime_p, c_val, level_k, w): acc.get(_odd_child_mod_p(prime_p, c_val, level_k, w), zero) + scale * f_prev[w]},
        cop_prev,
        {},
    )
    rhs_full = dict(map(lambda r: (r, rhs.get(r, zero)), cop_cur))
    period = (prime_p - 1) * (prime_p ** (level_k - 1))
    if not use_frac and period > 128:
        cur_final, _, _ = reduce(
            lambda st, _: (dict(map(lambda r: (r, st[0][r] + st[2] * st[0][(r * st[1]) % mod_q]), cop_cur)), (st[1] * st[1]) % mod_q, st[2] * st[2]),
            range(7),
            (rhs_full, 2 % mod_q, half),
        )
        return cur_final
    denom = Fraction((1 << period) - 1, 1 << period) if use_frac else (1.0 - (0.5 ** float(period)))
    bits = tuple(map(lambda i: (period >> i) & 1, range(period.bit_length())))

    def _dbl(st: Tuple, bit: int) -> Tuple:
        acc_g, cur, sh, fac, ash, afac = st
        new_acc = dict(map(lambda r: (r, acc_g[r] + afac * cur[(r * ash) % mod_q]), cop_cur)) if bit else acc_g
        new_ash, new_afac = ((ash * sh) % mod_q, afac * fac) if bit else (ash, afac)
        nxt = dict(map(lambda r: (r, cur[r] + fac * cur[(r * sh) % mod_q]), cop_cur))
        return (new_acc, nxt, (sh * sh) % mod_q, fac * fac, new_ash, new_afac)

    acc_g, _, _, _, _, _ = reduce(_dbl, bits, (dict(map(lambda r: (r, zero), cop_cur)), rhs_full, 2 % mod_q, half, 1, one))
    return dict(map(lambda r: (r, acc_g[r] / denom), cop_cur))


def _stat_seed_alpha1(prime_p: int, c_val: int, use_frac: bool) -> Dict:
    one, zero = (Fraction(1), Fraction(0)) if use_frac else (1.0, 0.0)
    h1 = _kl_step_alpha1_generic(prime_p, c_val, 2, dict(map(lambda u: (u, one), _coprime_states(prime_p, 1))), use_frac)
    denom = Fraction(prime_p) if use_frac else float(prime_p)
    return dict(map(lambda u: (u, sum(map(lambda j: h1[u + j * prime_p], range(prime_p)), zero) / denom), _coprime_states(prime_p, 1)))


def _audit_663_frac_case(prime_p: int, c_val: int) -> Dict[str, object]:
    m_chain, k_op = (2, 3) if prime_p == 3 else (3, 2)
    cop_prev, cop_cur = _coprime_states(prime_p, k_op), _coprime_states(prime_p, k_op + 1)
    f_sgn = dict(map(lambda u: (u, Fraction((u % 5) - 2, 1)), cop_prev))
    g_sgn = _kl_step_alpha1_generic(prime_p, c_val, k_op + 1, f_sgn, True)
    ef = sum(map(lambda u: f_sgn[u] * f_sgn[u], cop_prev), Fraction(0)) / Fraction(len(cop_prev))
    eg = sum(map(lambda r: g_sgn[r] * g_sgn[r], cop_cur), Fraction(0)) / Fraction(len(cop_cur))
    u_pow, c_p = 1 << m_chain, Fraction(prime_p, 3)
    lo_fac, hi_fac = c_p * Fraction(u_pow - 1, u_pow + 1), c_p * Fraction(u_pow + 1, u_pow - 1)
    sand_ok = (lo_fac * ef <= eg) and (eg <= hi_fac * ef)
    exp_ok = True if prime_p == 3 else (eg >= Fraction(7 * prime_p, 27) * ef)

    h0 = _stat_seed_alpha1(prime_p, c_val, True)
    h1 = _kl_step_alpha1_generic(prime_p, c_val, 2, h0, True)
    h2 = _kl_step_alpha1_generic(prime_p, c_val, 3, h1, True)
    cop1, cop2, cop3 = _coprime_states(prime_p, 1), _coprime_states(prime_p, 2), _coprime_states(prime_p, 3)
    if prime_p == 3:
        p3_seed_ok = all(map(lambda u: h0[u] == (Fraction(2, 3) if u % 3 == c_val % 3 else Fraction(4, 3)), cop1))
        kw1 = _eval_untruncated_weights_frac_s1(3, 2) if c_val == 1 else None
        p3_kw_ok = True if kw1 is None else all(map(lambda r: h1[r] == kw1[r], cop2))
    else:
        p3_seed_ok, p3_kw_ok = True, True

    f_t = dict(map(lambda u: (u, Fraction((u % 7) - 3, 1)), cop2))
    l_fh = _kl_step_alpha1_generic(prime_p, c_val, 3, dict(map(lambda u: (u, f_t[u] * h1[u]), cop2)), True)
    pf = dict(map(lambda r: (r, Fraction(0) if h2[r] == 0 else l_fh[r] / h2[r]), cop3))
    mp_ok = (sum(map(lambda r: h2[r] * pf[r], cop3), Fraction(0)) / Fraction(len(cop3))) == (sum(map(lambda u: h1[u] * f_t[u], cop2), Fraction(0)) / Fraction(len(cop2)))
    l2_contr_ok = (sum(map(lambda r: h2[r] * pf[r] * pf[r], cop3), Fraction(0)) / Fraction(len(cop3))) <= (sum(map(lambda u: h1[u] * f_t[u] * f_t[u], cop2), Fraction(0)) / Fraction(len(cop2)))
    ed0, ed1, inc_ok = Fraction(0), Fraction(0), True
    if prime_p >= 5:
        ed0 = sum(map(lambda r: (h1[r] - h0[r % prime_p]) ** 2, cop2), Fraction(0)) / Fraction(len(cop2))
        ed1 = sum(map(lambda r: (h2[r] - h1[r % (prime_p * prime_p)]) ** 2, cop3), Fraction(0)) / Fraction(len(cop3))
        inc_ok = (ed0 >= Fraction(prime_p - 3, 3)) and (ed1 >= Fraction(prime_p - 3, 3) * Fraction(7 * prime_p, 27))
    return {"p": prime_p, "c": c_val, "m_chain": m_chain, "eg_over_ef": float(eg / ef), "lo_fac": str(lo_fac), "hi_fac": str(hi_fac), "sand_ok": sand_ok, "exp_ok": exp_ok, "p3_seed_ok": p3_seed_ok, "p3_kw_ok": p3_kw_ok, "mp_ok": mp_ok, "l2_contr_ok": l2_contr_ok, "inc_ok": inc_ok, "ed0": float(ed0), "ed1": float(ed1)}


def _audit_663_float_series(prime_p: int, max_b: int) -> Dict[str, object]:
    def _kl(m_val: int, h_v: Dict[int, float]) -> float:
        cop = _coprime_states(prime_p, 1 + m_val)
        return sum(map(lambda r: h_v[r] * math.log(h_v[r]) if h_v[r] > 0.0 else 0.0, cop)) / float(len(cop))

    def _step(st: Tuple[Dict[int, float], Tuple[Dict[str, object], ...]], lv: int) -> Tuple[Dict[int, float], Tuple[Dict[str, object], ...]]:
        h_prev, rows = st
        h_cur = _kl_step_alpha1_generic(prime_p, 1, lv + 1, h_prev, False)
        mod_p, cop_p, cop_c = prime_p ** lv, _coprime_states(prime_p, lv), _coprime_states(prime_p, lv + 1)
        dkl = _kl(lv, h_cur) - _kl(lv - 1, h_prev)

        def _fib(u_val: int) -> Tuple[float, float, float]:
            hu = h_prev[u_val]
            if hu <= 0.0:
                return (0.0, 0.0, 0.0)
            gams = tuple(map(lambda j: h_cur[u_val + j * mod_p] / hu, range(prime_p)))
            fm = min(gams)
            return (hu * sum(map(lambda g: g * math.log(g) if g > 0.0 else 0.0, gams)) / float(prime_p), hu * fm, hu * ((1.0 - fm) ** 2))

        infos = tuple(map(_fib, cop_p))
        inv_n = 1.0 / float(len(cop_p))
        dkl_fib, e_pi_fmin, e_pi_def = sum(map(lambda x: x[0], infos)) * inv_n, sum(map(lambda x: x[1], infos)) * inv_n, sum(map(lambda x: x[2], infos)) * inv_n
        max_fmin = max(map(lambda u: min(map(lambda j: h_cur[u + j * mod_p] / h_prev[u], range(prime_p))), filter(lambda u: h_prev[u] > 0.0, cop_p)))
        l95_val = sum(map(lambda r: (h_cur[r] ** 1.8) if h_cur[r] > 0.0 else 0.0, cop_c)) / float(len(cop_c))
        l95_lb = 0.0 if prime_p == 3 else (1.0 / float(prime_p - 1)) * (((float(prime_p) ** 0.8) / (2.0 ** 1.8)) ** lv)
        row = {"B": lv, "kl": _kl(lv, h_cur), "dkl": dkl, "dkl_err": abs(dkl - dkl_fib), "quad_lb": e_pi_def / (2.0 * float(prime_p)), "quad_ok": (e_pi_def / (2.0 * float(prime_p))) <= dkl + 1e-13, "e_pi_fmin": e_pi_fmin, "max_fmin": max_fmin, "l95": l95_val, "l95_lb": l95_lb, "l95_ok": (l95_val + 1e-12 >= l95_lb)}
        return (h_cur, rows + (row,))

    _, rows = reduce(_step, range(1, max_b + 1), (_stat_seed_alpha1(prime_p, 1, False), ()))
    ok = all(map(lambda r: (float(r["dkl_err"]) <= 1e-12) and bool(r["quad_ok"]) and bool(r["l95_ok"]), rows))
    fmin_rising = all(map(lambda i: float(rows[i + 1]["e_pi_fmin"]) > float(rows[i]["e_pi_fmin"]), range(len(rows) - 1))) and (float(rows[-1]["max_fmin"]) > float(rows[0]["max_fmin"]))
    return {"p": prime_p, "max_b": max_b, "ok": ok and (fmin_rising if prime_p == 3 else True), "fmin_rising": fmin_rising, "rows": list(rows)}


def _run_663_audit() -> Dict[str, object]:
    frac_cases = tuple(map(lambda pc: _audit_663_frac_case(pc[0], pc[1]), ((3, 1), (3, -1), (3, 5), (5, 1), (7, 1))))
    frac_ok = all(map(lambda r: all(map(lambda k: bool(r[k]), ("sand_ok", "exp_ok", "p3_seed_ok", "p3_kw_ok", "mp_ok", "l2_contr_ok", "inc_ok"))), frac_cases))
    float_cases = tuple(map(lambda pm: _audit_663_float_series(pm[0], pm[1]), ((3, 6), (5, 4), (7, 3))))
    float_ok = all(map(lambda r: bool(r["ok"]), float_cases))
    return {"milestone": 663, "frac_ok": frac_ok, "float_ok": float_ok, "all_ok": frac_ok and float_ok, "collatz_conjecture_closed": False, "frac_cases": list(frac_cases), "float_cases": list(float_cases)}


def _fiber_avg_664(prime_p: int, level_k: int, vals: Dict, use_frac: bool) -> Dict:
    mod_p = prime_p ** level_k
    zero, denom = (Fraction(0), Fraction(prime_p)) if use_frac else (0.0, float(prime_p))
    return dict(map(lambda u: (u, sum(map(lambda j: vals[u + j * mod_p], range(prime_p)), zero) / denom), _coprime_states(prime_p, level_k)))


def _audit_664_frac_case(prime_p: int, c_val: int) -> Dict[str, object]:
    cop1, cop2, cop3 = _coprime_states(prime_p, 1), _coprime_states(prime_p, 2), _coprime_states(prime_p, 3)
    seed = _stat_seed_alpha1(prime_p, c_val, True)
    g1 = dict(map(lambda u: (u, Fraction((u * 3 + 1) % 7 - 2, 1)), cop1))
    mean_g1 = sum(g1.values(), Fraction(0)) / Fraction(len(cop1))
    lhs1 = _fiber_avg_664(prime_p, 1, _kl_step_alpha1_generic(prime_p, c_val, 2, g1, True), True)
    id1_ok = all(map(lambda u: lhs1[u] == seed[u] * mean_g1, cop1))
    f2 = dict(map(lambda u: (u, Fraction((u * 5 + 2) % 11 - 5, 1)), cop2))
    lhs2 = _fiber_avg_664(prime_p, 2, _kl_step_alpha1_generic(prime_p, c_val, 3, f2, True), True)
    rhs2 = _kl_step_alpha1_generic(prime_p, c_val, 2, _fiber_avg_664(prime_p, 1, f2, True), True)
    id2_ok = all(map(lambda u: lhs2[u] == rhs2[u], cop2))
    h1 = _kl_step_alpha1_generic(prime_p, c_val, 2, seed, True)
    if prime_p <= 5:
        l4l3 = _kl_step_alpha1_generic(prime_p, c_val, 4, _kl_step_alpha1_generic(prime_p, c_val, 3, f2, True), True)
        favg2 = _fiber_avg_664(prime_p, 2, _fiber_avg_664(prime_p, 3, l4l3, True), True)
        mean_f2 = sum(f2.values(), Fraction(0)) / Fraction(len(cop2))
        id3_ok = all(map(lambda u: favg2[u] == h1[u] * mean_f2, cop2))
    else:
        l3l2 = _kl_step_alpha1_generic(prime_p, c_val, 3, _kl_step_alpha1_generic(prime_p, c_val, 2, g1, True), True)
        favg12 = _fiber_avg_664(prime_p, 1, _fiber_avg_664(prime_p, 2, l3l2, True), True)
        id3_ok = all(map(lambda u: favg12[u] == seed[u] * mean_g1, cop1))
    h2 = _kl_step_alpha1_generic(prime_p, c_val, 3, h1, True)
    l_fh = _kl_step_alpha1_generic(prime_p, c_val, 3, dict(map(lambda u: (u, f2[u] * h1[u]), cop2)), True)
    l_f2h = _kl_step_alpha1_generic(prime_p, c_val, 3, dict(map(lambda u: (u, f2[u] * f2[u] * h1[u]), cop2)), True)
    pf = dict(map(lambda r: (r, Fraction(0) if h2[r] == 0 else l_fh[r] / h2[r]), cop3))
    pf2 = dict(map(lambda r: (r, Fraction(0) if h2[r] == 0 else l_f2h[r] / h2[r]), cop3))
    eq2 = sum(map(lambda u: h1[u] * f2[u] * f2[u], cop2), Fraction(0)) / Fraction(len(cop2))
    epf2 = sum(map(lambda r: h2[r] * pf[r] * pf[r], cop3), Fraction(0)) / Fraction(len(cop3))
    evar = sum(map(lambda r: h2[r] * (pf2[r] - pf[r] * pf[r]), cop3), Fraction(0)) / Fraction(len(cop3))
    dead_cnt = sum(map(lambda u: 1 if seed[u] == 0 else 0, cop1))
    return {"p": prime_p, "c": c_val, "id1_ok": id1_ok, "id2_ok": id2_ok, "id3_ok": id3_ok, "var_ok": (eq2 - epf2 == evar) and (evar >= 0), "dead_cnt_l1": dead_cnt, "dead_ok": dead_cnt == (3 if prime_p == 7 else 0)}


def _audit_664_float_case(prime_p: int, level_b: int, h_b: Dict[int, float], h_bp1: Dict[int, float]) -> Dict[str, object]:
    cop_b, cop_bp1, p_b = _coprime_states(prime_p, level_b), _coprime_states(prime_p, level_b + 1), prime_p ** level_b
    n_b, n_bp1, p_f = float(len(cop_b)), float(len(cop_bp1)), float(prime_p)

    def _pstep(v_cur: Dict[int, float], _: int) -> Dict[int, float]:
        g_cur = _kl_step_alpha1_generic(prime_p, 1, level_b + 1, v_cur, False)
        nv = dict(map(lambda u: (u, min(map(lambda j: g_cur[u + j * p_b], range(prime_p)))), cop_b))
        mx = max(nv.values())
        return dict(map(lambda u: (u, nv[u] / mx), cop_b))

    v_raw = reduce(_pstep, range(350), dict(map(lambda u: (u, 1.0), cop_b)))
    mv = sum(v_raw.values()) / n_b
    v = dict(map(lambda u: (u, v_raw[u] / mv), cop_b))
    g = _kl_step_alpha1_generic(prime_p, 1, level_b + 1, v, False)
    nv = dict(map(lambda u: (u, min(map(lambda j: g[u + j * p_b], range(prime_p)))), cop_b))
    ratios = tuple(map(lambda u: nv[u] / v[u], cop_b))
    rho = 0.5 * (min(ratios) + max(ratios))
    q = dict(map(lambda u: (u, v[u] / h_b[u]), cop_b))
    pq = dict(map(lambda r: (r, g[r] / h_bp1[r]), cop_bp1))
    l1_slack = sum(map(lambda u: (sum(map(lambda j: g[u + j * p_b], range(prime_p))) / p_f) - nv[u], cop_b)) / n_b
    eq2 = sum(map(lambda u: h_b[u] * q[u] * q[u], cop_b)) / n_b
    epq2 = sum(map(lambda r: h_bp1[r] * pq[r] * pq[r], cop_bp1)) / n_bp1
    dir_e = (eq2 - epq2) / eq2
    harm_e = sum(map(lambda u: h_b[u] * q[u] * q[u] * ((sum(map(lambda j: h_b[u] / h_bp1[u + j * p_b], range(prime_p))) / p_f) - 1.0), cop_b)) / (n_b * eq2)
    eq3 = sum(map(lambda u: h_b[u] * (q[u] ** 3), cop_b)) / n_b
    ls3_lhs = (rho ** 3) * sum(map(lambda u: h_b[u] * (q[u] ** 3) * (sum(map(lambda j: (h_b[u] / h_bp1[u + j * p_b]) ** 2, range(prime_p))) / p_f), cop_b)) / n_b
    qmax, rho_inv_b = max(q.values()), rho ** (-level_b)
    kl_val = sum(map(lambda u: h_b[u] * q[u] * math.log(q[u]), cop_b)) / n_b
    tv_val = 0.5 * sum(map(lambda u: h_b[u] * abs(q[u] - 1.0), cop_b)) / n_b
    b_log_inv = float(level_b) * math.log(1.0 / rho)
    l15_v = (sum(map(lambda u: v[u] ** 1.5, cop_b)) / n_b) ** (2.0 / 3.0)
    l15_h = (sum(map(lambda u: h_b[u] ** 1.5, cop_b)) / n_b) ** (2.0 / 3.0)
    tol = 1e-11
    ok = (abs((1.0 - rho) - l1_slack) <= tol) and ((rho * rho * harm_e + dir_e) <= (1.0 - rho * rho) + tol) and (ls3_lhs <= eq3 + tol) and (qmax <= rho_inv_b + tol) and (2.0 * tv_val * tv_val <= kl_val + tol) and (kl_val <= b_log_inv + tol) and (l15_v <= rho_inv_b * l15_h + tol)
    return {"p": prime_p, "B": level_b, "rho": rho, "gap": max(ratios) - min(ratios), "l1_slack_err": abs((1.0 - rho) - l1_slack), "dir_e": dir_e, "harm_e": harm_e, "qmax": qmax, "rho_inv_b": rho_inv_b, "kl": kl_val, "tv": tv_val, "b_log_inv_rho": b_log_inv, "l15_v": l15_v, "l15_h": l15_h, "ok": ok}


def _audit_664_float_prime(prime_p: int, max_b: int) -> Dict[str, object]:
    h_seq = reduce(lambda acc, lv: acc + (_kl_step_alpha1_generic(prime_p, 1, lv + 1, acc[-1], False),), range(1, max_b + 1), (_stat_seed_alpha1(prime_p, 1, False),))
    rows = tuple(map(lambda b_val: _audit_664_float_case(prime_p, b_val, h_seq[b_val - 1], h_seq[b_val]), range(2, max_b + 1)))
    return {"p": prime_p, "max_b": max_b, "ok": all(map(lambda r: bool(r["ok"]), rows)), "rows": list(rows)}


def _run_664_audit() -> Dict[str, object]:
    frac_cases = tuple(map(lambda pc: _audit_664_frac_case(pc[0], pc[1]), ((3, 1), (3, -1), (3, 5), (5, 1), (7, 1))))
    frac_ok = all(map(lambda r: all(map(lambda k: bool(r[k]), ("id1_ok", "id2_ok", "id3_ok", "var_ok", "dead_ok"))), frac_cases))
    float_cases = tuple(map(lambda pm: _audit_664_float_prime(pm[0], pm[1]), ((3, 6), (5, 4))))
    float_ok = all(map(lambda r: bool(r["ok"]), float_cases))
    return {"milestone": 664, "frac_ok": frac_ok, "float_ok": float_ok, "all_ok": frac_ok and float_ok, "collatz_conjecture_closed": False, "frac_cases": list(frac_cases), "float_cases": list(float_cases)}


__all__ = [
    "GeneralPrimeKakutaniOracleEngine",
]

# APAF Bioinformatics | disjoint_kakutani_corner_ops.py | Approved | 2026-12-24
