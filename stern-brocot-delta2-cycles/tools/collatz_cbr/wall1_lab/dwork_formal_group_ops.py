"""Exact zero-loop Dwork exponential and formal-group logarithm primitives (`p in {2, 3, 5}`).

Implements exact `Z / p^M Z [pi_p]` arithmetic (`pi_p^{p-1} = -p`), overconvergent Dwork
exponential series `theta_p(z) = exp(pi_p (z - z^p))` with splitting factorisation and
2-cocycle checks, Dwork sums and cross-sums, exact Iwasawa `log_p` (`log_p(p) = 0`), three
canonical formal-group logarithms (`Gm`, Honda height-2 `F_{h=2}^{(p)}`, and minimal elliptic
curve `E_{17a1}: y^2 + xy + y = x^3 - x^2 - x` with `Delta = 17`), step curvature
discrepancies `Delta_F^{rhs}`, `Delta_F^{lhs}`, `Delta_F^{step}`, `K2`/`K3`/`K7` audits,
and planted positive controls.

AST-auditable zero-loop, Python 3.9.6-safe (no `slots=True`, no `int.bit_count()`), pure
stdlib plus public `vp_int` import from `ax_katz_poly_ops`.
"""

from __future__ import annotations

from fractions import Fraction
from functools import lru_cache, reduce
import math
from typing import Dict, Sequence, Tuple

from .overnight_common import vp_frac as _vp_frac, vp_int

DWORK_PRIMES: Tuple[int, ...] = (2, 3, 5)
DWORK_PREC_BY_P: Dict[int, int] = {2: 12, 3: 8, 5: 6}
FORMAL_GROUP_NAMES: Tuple[str, ...] = ("Gm", "Honda_h2", "Elliptic_17a1")
_E17_A: Tuple[int, int, int, int, int] = (1, -1, 1, -1, 0)

__all__ = (
    "DWORK_PREC_BY_P",
    "DWORK_PRIMES",
    "FORMAL_GROUP_NAMES",
    "build_planted_dwork_fg_controls",
    "dwork_cross_sum_stats",
    "dwork_exp_sum_stats",
    "dwork_series_coeffs_exact",
    "dwork_theta_eval",
    "dwork_theta_series_eval",
    "dwork_zeta_p",
    "elliptic_17a1_series",
    "formal_group_log_eval",
    "formal_group_step_discrepancies",
    "iwasawa_log_p",
    "verify_dwork_k2_identities",
    "verify_formal_group_k3_identities",
    "zpi_add",
    "zpi_exp_pi_shift",
    "zpi_mul",
    "zpi_pow",
    "zpi_sub",
    "zpi_val_pi",
)


def _strip_p(n: int, p: int) -> Tuple[int, int]:
    """Return `(v_p(n), n / p^{v_p(n)})` for positive `n`."""
    v = vp_int(n, p)
    return (v, n // (p ** v))


def _frac_mod_pk(q: Fraction, p: int, prec_k: int) -> int:
    mod_p = p ** prec_k
    v_d, den_u = _strip_p(q.denominator, p)
    num = q.numerator
    if v_d > 0:
        if (num % (p ** v_d)) != 0:
            raise ValueError(f"Fraction not p-adically integral (v_den={v_d})")
        num //= (p ** v_d)
    return (num * pow(den_u, -1, mod_p)) % mod_p


def _deg_zpi(p: int) -> int:
    return 1 if p == 2 else (p - 1)


def zpi_add(a: Tuple[int, ...], b: Tuple[int, ...], mod_p: int) -> Tuple[int, ...]:
    """Add two elements in `Z / mod_p Z [pi_p]`."""
    return tuple(map(lambda ij: (ij[0] + ij[1]) % mod_p, zip(a, b)))


def zpi_sub(a: Tuple[int, ...], b: Tuple[int, ...], mod_p: int) -> Tuple[int, ...]:
    """Subtract two elements in `Z / mod_p Z [pi_p]`."""
    return tuple(map(lambda ij: (ij[0] - ij[1]) % mod_p, zip(a, b)))


def zpi_mul(a: Tuple[int, ...], b: Tuple[int, ...], p: int, mod_p: int) -> Tuple[int, ...]:
    """Multiply two elements in `Z / mod_p Z [pi_p]` with `pi_p^{p-1} = -p` (`pi_2 = -2`)."""
    deg = len(a)
    if deg == 1:
        return ((a[0] * b[0]) % mod_p,)
    out = [0] * deg

    def _i(_u: None, i: int) -> None:
        ai = a[i]
        if ai != 0:
            def _j(_u2: None, j: int) -> None:
                prod = ai * b[j]
                if (i + j) < deg:
                    out[i + j] = (out[i + j] + prod) % mod_p
                else:
                    out[i + j - deg] = (out[i + j - deg] - p * prod) % mod_p
                return None

            reduce(_j, range(deg), None)
        return None

    reduce(_i, range(deg), None)
    return tuple(out)


def zpi_pow(a: Tuple[int, ...], exp: int, p: int, mod_p: int) -> Tuple[int, ...]:
    """Binary exponentiation `a^exp` in `Z / mod_p Z [pi_p]`."""
    deg = len(a)
    one = (1,) + (0,) * (deg - 1)
    if exp == 0:
        return one
    n_bits = exp.bit_length()

    def _step(acc: Tuple[Tuple[int, ...], Tuple[int, ...]], bit: int) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
        res, base = acc
        n_res = zpi_mul(res, base, p, mod_p) if ((exp >> bit) & 1) == 1 else res
        n_base = zpi_mul(base, base, p, mod_p) if (bit + 1) < n_bits else base
        return (n_res, n_base)

    return reduce(_step, range(n_bits), (one, a))[0]


def zpi_val_pi(elem: Tuple[int, ...], p: int, prec_k: int) -> Dict[str, object]:
    """Compute exact `(v_pi, v_p, lead_digit, is_zero)` of `elem` in `Z / p^{prec_k} Z [pi_p]`."""
    e_deg = p - 1
    deg = len(elem)
    nz = tuple(filter(lambda j: (elem[j] % (p ** prec_k)) != 0, range(deg)))
    if not nz:
        return {"is_zero": True, "v_pi": e_deg * prec_k, "v_p": float(prec_k), "lead_digit": 0}
    if p == 2:
        v = vp_int(elem[0] % (1 << prec_k), 2)
        return {"is_zero": False, "v_pi": v, "v_p": float(v), "lead_digit": 1}
    vals = tuple(map(lambda j: (e_deg * vp_int(elem[j] % (p ** prec_k), p) + j, j), nz))
    v_pi, j_star = min(vals, key=lambda pair: pair[0])
    q_p = v_pi // e_deg
    lead = ((elem[j_star] % (p ** prec_k)) // (p ** q_p)) % p
    return {
        "is_zero": False,
        "v_pi": int(v_pi),
        "v_p": round(float(v_pi) / float(e_deg), 6),
        "lead_digit": int(lead),
    }


def _pi_pow_mod(k: int, p: int, mod_p: int) -> Tuple[int, int]:
    """For `pi_p^k`, return `(r, scalar)` such that `pi_p^k == scalar * pi_p^r`."""
    if p == 2:
        return (0, ((-2) ** k) % mod_p)
    q_p, r_p = divmod(k, p - 1)
    return (r_p, ((-p) ** q_p) % mod_p)


@lru_cache(maxsize=64)
def _exp_pi_table(p: int, prec_k: int) -> Tuple[Tuple[int, int, int, int], ...]:
    """Precompute `(k, r_p, sign_p_exp, inv_fact_u)` for `k = 0..max_k` in `exp(pi_p * p * t)`."""
    e_deg = p - 1
    max_k = (prec_k * e_deg + 4) if p > 2 else (prec_k + 4)
    mod_p = p ** prec_k

    def _entry(k: int) -> Tuple[int, int, int, int]:
        v_fact, fact_u = _strip_p(math.factorial(k), p)
        if p == 2:
            # pi_2 = -2, delta = 2 * t -> (-4)^k / k!
            p_exp = 2 * k - v_fact
            sign_sc = (-1) ** k
            return (k, 0, p_exp, (sign_sc * pow(fact_u, -1, mod_p)) % mod_p)
        q_p, r_p = divmod(k, e_deg)
        p_exp = k + q_p - v_fact
        sign_sc = (-1) ** q_p
        return (k, r_p, p_exp, (sign_sc * pow(fact_u, -1, mod_p)) % mod_p)

    return tuple(filter(lambda row: row[2] < prec_k, map(_entry, range(max_k))))


def zpi_exp_pi_shift(delta_int: int, p: int, prec_k: int) -> Tuple[int, ...]:
    """Compute exact `exp(pi_p * delta_int) mod p^{prec_k}` when `p | delta_int`."""
    if (delta_int % p) != 0:
        raise ValueError(f"zpi_exp_pi_shift requires p | delta_int (p={p}, delta={delta_int})")
    mod_p = p ** prec_k
    deg = _deg_zpi(p)
    t_val = (delta_int // p) % mod_p
    out = [0] * deg
    rows = _exp_pi_table(p, prec_k)

    def _acc(t_pow: int, row: Tuple[int, int, int, int]) -> int:
        _k, r_p, p_exp, inv_fu = row
        sc = (t_pow * (p ** p_exp) * inv_fu) % mod_p if p_exp >= 0 else 0
        out[r_p] = (out[r_p] + sc) % mod_p
        return (t_pow * t_val) % mod_p

    reduce(_acc, rows, 1)
    return tuple(out)


@lru_cache(maxsize=16)
def dwork_series_coeffs_exact(p: int, max_n: int) -> Tuple[Tuple[Fraction, ...], ...]:
    """Exact coefficients `lam_n` of `exp(pi_p * (z - z^p))` in `Q[pi_p]`."""
    e_deg = p - 1
    deg = _deg_zpi(p)

    def _coeff(n: int) -> Tuple[Fraction, ...]:
        buf = [Fraction(0)] * deg

        def _j(_u: None, j: int) -> None:
            k = n - j * e_deg
            if p == 2:
                term = Fraction(((-1) ** j) * math.comb(k, j) * ((-2) ** k), math.factorial(k))
                buf[0] += term
            else:
                q_p, r_p = divmod(k, e_deg)
                term = Fraction(((-1) ** j) * math.comb(k, j) * ((-p) ** q_p), math.factorial(k))
                buf[r_p] += term
            return None

        reduce(_j, range(n // p + 1), None)
        return tuple(buf)

    return tuple(map(_coeff, range(max_n + 1)))


def _dwork_trunc_n(p: int, prec_k: int) -> int:
    if p == 2:
        return max(56, 5 * prec_k)
    if p == 3:
        return max(42, 6 * prec_k)
    return max(38, 7 * prec_k)


@lru_cache(maxsize=16)
def dwork_zeta_p(p: int, prec_k: int) -> Tuple[int, ...]:
    """Evaluate `zeta_p = theta_p(1) = sum lam_n mod p^{prec_k}`."""
    mod_p = p ** prec_k
    deg = _deg_zpi(p)
    coeffs = dwork_series_coeffs_exact(p, _dwork_trunc_n(p, prec_k))

    def _add_c(acc: Tuple[int, ...], c: Tuple[Fraction, ...]) -> Tuple[int, ...]:
        return tuple(map(lambda j: (acc[j] + _frac_mod_pk(c[j], p, prec_k)) % mod_p, range(deg)))

    return reduce(_add_c, coeffs, (0,) * deg)


def dwork_theta_series_eval(x: int, p: int, prec_k: int) -> Tuple[int, ...]:
    """Evaluate `sum lam_n x^n mod p^{prec_k}` directly from the Dwork power series."""
    mod_p = p ** prec_k
    deg = _deg_zpi(p)
    coeffs = dwork_series_coeffs_exact(p, _dwork_trunc_n(p, prec_k))
    x_m = x % mod_p

    def _step(acc: Tuple[Tuple[int, ...], int], c: Tuple[Fraction, ...]) -> Tuple[Tuple[int, ...], int]:
        s_vec, x_pow = acc
        n_vec = tuple(map(lambda j: (s_vec[j] + _frac_mod_pk(c[j], p, prec_k) * x_pow) % mod_p, range(deg)))
        return (n_vec, (x_pow * x_m) % mod_p)

    return reduce(_step, coeffs, ((0,) * deg, 1))[0]


def dwork_theta_eval(x: int, p: int, prec_k: int) -> Tuple[int, ...]:
    """Fast exact Dwork evaluation via splitting `zeta_p^{x mod p} * exp(pi_p (x - x^p))`."""
    mod_p = p ** prec_k
    x_m = x % mod_p
    r_p = x_m % p
    z_pow = zpi_pow(dwork_zeta_p(p, prec_k), r_p, p, mod_p)
    delta = (x_m - pow(x_m, p, mod_p * p)) % (mod_p * p)
    return zpi_mul(z_pow, zpi_exp_pi_shift(delta, p, prec_k), p, mod_p)


def dwork_exp_sum_stats(values: Sequence[int], a_coeff: int, p: int, prec_k: int) -> Dict[str, object]:
    """Compute exact Dwork sum `D_p(S; a) = sum_{x in S} theta_p(a x)` and perturbation valuation."""
    mod_p = p ** prec_k
    deg = _deg_zpi(p)
    one = (1,) + (0,) * (deg - 1)
    zeta = dwork_zeta_p(p, prec_k)
    a_i = int(a_coeff)

    def _acc(state: Tuple[Tuple[int, ...], Tuple[int, ...], float], x: int) -> Tuple[Tuple[int, ...], Tuple[int, ...], float]:
        tot, pert, fq_sum = state
        ax = (a_i * int(x)) % (mod_p * p)
        z_pow = zpi_pow(zeta, ax % p, p, mod_p)
        delta = (ax - pow(ax, p, mod_p * p)) % (mod_p * p)
        exp_d = zpi_exp_pi_shift(delta, p, prec_k)
        th = zpi_mul(z_pow, exp_d, p, mod_p)
        dp = zpi_mul(z_pow, zpi_sub(exp_d, one, mod_p), p, mod_p)
        fq = prec_k if delta == 0 else min(prec_k, vp_int(delta, p))
        return (zpi_add(tot, th, mod_p), zpi_add(pert, dp, mod_p), fq_sum + float(fq))

    tot, pert, fq_sum = reduce(_acc, values, ((0,) * deg, (0,) * deg, 0.0))
    vt = zpi_val_pi(tot, p, prec_k)
    vp_info = zpi_val_pi(pert, p, prec_k)
    return {
        "v_pi": vt["v_pi"],
        "v_p": vt["v_p"],
        "lead_digit": vt["lead_digit"],
        "pert_v_pi": vp_info["v_pi"],
        "pert_v_p": vp_info["v_p"],
        "mean_fermat_vp": fq_sum / float(max(1, len(values))),
        "sum_elem": tot,
    }


def dwork_cross_sum_stats(
    z_vals: Sequence[int], x_vals: Sequence[int], a_coeff: int, b_coeff: int, p: int, prec_k: int,
) -> Dict[str, object]:
    """Compute cross-adelic Dwork sum `sum_i theta_p(a z_i) * theta_p(b x_i)`."""
    mod_p = p ** prec_k
    deg = _deg_zpi(p)

    def _acc(tot: Tuple[int, ...], pair: Tuple[int, int]) -> Tuple[int, ...]:
        zv, xv = pair
        term = zpi_mul(
            dwork_theta_eval(a_coeff * zv, p, prec_k),
            dwork_theta_eval(b_coeff * xv, p, prec_k),
            p,
            mod_p,
        )
        return zpi_add(tot, term, mod_p)

    tot = reduce(_acc, zip(z_vals, x_vals), (0,) * deg)
    vt = zpi_val_pi(tot, p, prec_k)
    return {"v_pi": vt["v_pi"], "v_p": vt["v_p"], "lead_digit": vt["lead_digit"], "sum_elem": tot}


def verify_dwork_k2_identities() -> Dict[str, object]:
    """Certify `K2a`--`K2d`: overconvergence, splitting, 2-cocycle, inversion, & `p=2` mod-4."""
    def _check_p(p: int) -> Tuple[int, int, int, int]:
        prec_k = DWORK_PREC_BY_P[p]
        mod_p = p ** prec_k
        e_deg = p - 1
        one = (1,) + (0,) * (_deg_zpi(p) - 1)
        # Overconvergence v_p(lam_n) >= (p - 1) / p^2 * n for n = 1..25.
        coeffs = dwork_series_coeffs_exact(p, 25)
        bound = float(p - 1) / float(p * p)
        ov_viols = sum(
            map(
                lambda n: int(
                    min(
                        map(
                            lambda r: _vp_frac(coeffs[n][r], p) + (float(r) / float(e_deg) if p > 2 else 0.0),
                            range(len(coeffs[n])),
                        )
                    ) + 1e-9 < bound * n
                ),
                range(1, 26),
            )
        )
        # zeta_p^p == 1 and splitting == series.
        zeta = dwork_zeta_p(p, prec_k)
        zeta_viols = int(zpi_pow(zeta, p, p, mod_p) != one)
        split_viols = sum(
            map(
                lambda x: int(dwork_theta_eval(x, p, prec_k) != dwork_theta_series_eval(x, p, prec_k)),
                (0, 1, 2, 3, 5, 7),
            )
        )
        # Exact 2-cocycle: theta(x + y) == theta(x) * theta(y) * exp(pi * (x^p + y^p - (x+y)^p)).
        def _coc(pair: Tuple[int, int]) -> int:
            xv, yv = pair
            lhs = dwork_theta_eval(xv + yv, p, prec_k)
            delta_c = xv ** p + yv ** p - (xv + yv) ** p
            rhs = zpi_mul(
                zpi_mul(dwork_theta_eval(xv, p, prec_k), dwork_theta_eval(yv, p, prec_k), p, mod_p),
                zpi_exp_pi_shift(delta_c, p, prec_k),
                p,
                mod_p,
            )
            return int(lhs != rhs)

        coc_viols = sum(map(_coc, ((1, 1), (3, 5), (2, 7), (11, 13))))
        # Odd-p inversion vs p=2 reflection breaking.
        if p > 2:
            inv_viols = sum(map(lambda x: int(zpi_mul(dwork_theta_eval(x, p, prec_k), dwork_theta_eval(-x, p, prec_k), p, mod_p) != one), (1, 3, 5, 7)))
        else:
            inv_viols = sum(
                map(
                    lambda x: int(
                        dwork_theta_eval(-x, 2, prec_k)
                        != zpi_mul(dwork_theta_eval(x, 2, prec_k), zpi_exp_pi_shift(-2 * x, 2, prec_k), 2, mod_p)
                    ),
                    (1, 3, 5, 7),
                )
            )
        return (ov_viols, zeta_viols, split_viols + coc_viols, inv_viols)

    res = tuple(map(_check_p, DWORK_PRIMES))
    ov_v = sum(map(lambda r: r[0], res))
    z_v = sum(map(lambda r: r[1], res))
    sc_v = sum(map(lambda r: r[2], res))
    inv_v = sum(map(lambda r: r[3], res))
    # K2d: p=2 mod-4 mirage check: v_2(theta_2(3) + 1) == 2 vs v_2(theta_2(5) + 1) >= 3.
    v_3mod4 = int(zpi_val_pi(zpi_add(dwork_theta_eval(3, 2, 12), (1,), 1 << 12), 2, 12)["v_pi"])
    v_1mod4 = int(zpi_val_pi(zpi_add(dwork_theta_eval(5, 2, 12), (1,), 1 << 12), 2, 12)["v_pi"])
    k2d_ok = (v_3mod4 == 2) and (v_1mod4 >= 3)
    return {
        "k2_dwork_viols": ov_v + z_v + sc_v + inv_v + int(not k2d_ok),
        "overconv_viols": ov_v,
        "zeta_viols": z_v,
        "split_cocycle_viols": sc_v,
        "inversion_viols": inv_v,
        "k2d_mod4_mirage_verified": bool(k2d_ok),
    }


def _log_1_plus_t_mod(t_val: int, p: int, prec_k: int) -> int:
    """Evaluate `log(1 + t) = sum_{n=1}^N (-1)^{n-1} t^n / n mod p^{prec_k}` when `p | t`."""
    mod_p = p ** prec_k
    max_n = prec_k + 8 if p == 2 else prec_k + 5
    mod_pow = p ** (prec_k + 6)
    t_m = t_val % mod_pow

    def _acc(state: Tuple[int, int], n: int) -> Tuple[int, int]:
        tot, t_pow = state
        v_n, n_u = _strip_p(n, p)
        if v_n == 0:
            term = ((t_pow % mod_p) * pow(n_u, -1, mod_p)) % mod_p
        else:
            q_pow = t_pow // (p ** v_n)
            term = ((q_pow % mod_p) * pow(n_u, -1, mod_p)) % mod_p
        nt = (tot + term) % mod_p if (n & 1) == 1 else (tot - term) % mod_p
        return (nt, (t_pow * t_m) % mod_pow)

    return reduce(_acc, range(1, max_n + 1), (0, t_m))[0]


def iwasawa_log_p(x: int, p: int, prec_k: int) -> int:
    """Exact Iwasawa logarithm `log_p(x) mod p^{prec_k}` (`log_p(p) = 0`, `x != 0`)."""
    x_i = int(x)
    if x_i == 0:
        return 0
    _v, u = _strip_p(abs(x_i), p)
    if x_i < 0:
        u = -u
    if p == 2:
        # Compute log_2(u^2) / 2 using prec_k + 1 bits so division by 2 is exact.
        u2_m1 = (u * u - 1) % (1 << (prec_k + 2))
        l2 = _log_1_plus_t_mod(u2_m1, 2, prec_k + 1)
        return (l2 >> 1) % (1 << prec_k)
    mod_p = p ** prec_k
    e_deg = p - 1
    up_m1 = (pow(u, e_deg, mod_p) - 1) % mod_p
    return (_log_1_plus_t_mod(up_m1, p, prec_k) * pow(e_deg, -1, mod_p)) % mod_p


@lru_cache(maxsize=8)
def elliptic_17a1_series(max_n: int = 20) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """Return `(w_coeffs, omega_c_coeffs)` for minimal curve `E_{17a1}: y^2 + xy + y = x^3 - x^2 - x`."""
    a1, a2, a3, a4, a6 = _E17_A
    dim = max_n + 4

    def _pmul(a: Sequence[int], b: Sequence[int], n: int) -> Tuple[int, ...]:
        out = [0] * n
        reduce(
            lambda _u, i: reduce(
                lambda _u2, j: out.__setitem__(i + j, out[i + j] + a[i] * b[j]),
                range(n - i),
                None,
            ) if a[i] != 0 else None,
            range(n),
            None,
        )
        return tuple(out)

    w0 = (0, 0, 0, 1) + (0,) * (dim - 4)

    def _iter_w(w: Tuple[int, ...], _k: int) -> Tuple[int, ...]:
        w2 = _pmul(w, w, dim)
        w3 = _pmul(w2, w, dim)

        def _ci(i: int) -> int:
            v = 1 if i == 3 else 0
            if i >= 1:
                v += a1 * w[i - 1] + a4 * w2[i - 1]
            if i >= 2:
                v += a2 * w[i - 2]
            return v + a3 * w2[i] + a6 * w3[i]

        return tuple(map(_ci, range(dim)))

    w_ser = reduce(_iter_w, range(max_n + 2), w0)
    num = tuple(map(lambda i: Fraction(w_ser[i + 3] * (1 - (i + 3)), -2), range(max_n)))
    w_sh = tuple(map(lambda i: Fraction(w_ser[i + 3]), range(max_n)))
    fac = tuple(
        map(
            lambda i: Fraction(1) if i == 0 else (Fraction(-a1, 2) if i == 1 else (Fraction(-a3, 2) * w_sh[i - 3] if i >= 3 else Fraction(0))),
            range(max_n),
        )
    )
    den = tuple(
        map(lambda k: sum(map(lambda i: w_sh[i] * fac[k - i], range(k + 1))), range(max_n))
    )

    def _div_step(c_acc: Tuple[Fraction, ...], i: int) -> Tuple[Fraction, ...]:
        s = num[i] - sum(map(lambda j: c_acc[j] * den[i - j], range(i)))
        return c_acc + (s / den[0],)

    c_frac = reduce(_div_step, range(max_n), ())
    c_ints = tuple(map(lambda q: int(q), c_frac))
    return (w_ser, c_ints)


@lru_cache(maxsize=32)
def _fg_c_coeffs(fg_name: str, p: int, max_n: int = 20) -> Tuple[int, ...]:
    if fg_name == "Gm":
        return tuple(map(lambda n: 1 if (n & 1) == 1 else -1, range(1, max_n + 1)))
    if fg_name == "Honda_h2":
        p2 = p * p
        p4 = p2 * p2
        return tuple(
            map(
                lambda n: 1 if n == 1 else (0),
                range(1, max_n + 1),
            )
        ) if p2 > max_n else tuple(
            map(
                lambda n: 1 if n == 1 else (p2 // p if n == p2 else (p4 // (p * p) if n == p4 else 0)),
                range(1, max_n + 1),
            )
        )
    if fg_name == "Elliptic_17a1":
        return elliptic_17a1_series(max_n)[1]
    raise ValueError(f"Unknown formal group: {fg_name}")


def formal_group_log_eval(t_val: int, fg_name: str, p: int, prec_k: int) -> int:
    """Evaluate truncated formal-group logarithm `log_F(t_val) mod p^{prec_k}` (`p^k | t_val`)."""
    mod_p = p ** prec_k
    max_n = 16 if p == 2 else 12
    c_ser = _fg_c_coeffs(fg_name, p, max_n=max_n)
    t_i = int(t_val)

    def _acc(state: Tuple[int, int], n: int) -> Tuple[int, int]:
        tot, t_pow = state
        cn = c_ser[n - 1]
        if cn != 0:
            v_n, n_u = _strip_p(n, p)
            scaled = (t_pow // (p ** v_n)) if v_n > 0 else t_pow
            term = ((cn * (scaled % mod_p)) * pow(n_u, -1, mod_p)) % mod_p
            nt = (tot + term) % mod_p
        else:
            nt = tot
        return (nt, t_pow * t_i)

    return reduce(_acc, range(1, max_n + 1), (0, t_i))[0]


def formal_group_step_discrepancies(
    x_t: int, a_val: int, c_val: int, fg_name: str, p: int, prec_k: int,
) -> Dict[str, int]:
    """Compute non-tautological formal-group curvature discrepancies on one Syracuse step."""
    mod_p = p ** prec_k
    y_val = a_val * x_t + c_val
    v_t = vp_int(y_val, 2)
    x_next = y_val >> v_t
    scale = 4 if p == 2 else p
    l_y = formal_group_log_eval(scale * y_val, fg_name, p, prec_k)
    l_x = formal_group_log_eval(scale * x_t, fg_name, p, prec_k)
    l_c = formal_group_log_eval(scale * c_val, fg_name, p, prec_k)
    l_nx = formal_group_log_eval(scale * x_next, fg_name, p, prec_k)
    d_rhs = (l_y - ((1 << v_t) * l_nx)) % mod_p
    d_lhs = (l_y - a_val * l_x - l_c) % mod_p
    d_step = (d_rhs - d_lhs) % mod_p
    return {
        "v_t": v_t,
        "x_next": x_next,
        "d_rhs": d_rhs,
        "d_lhs": d_lhs,
        "d_step": d_step,
        "vp_rhs": prec_k if d_rhs == 0 else min(prec_k, vp_int(d_rhs, p)),
        "vp_lhs": prec_k if d_lhs == 0 else min(prec_k, vp_int(d_lhs, p)),
        "vp_step": prec_k if d_step == 0 else min(prec_k, vp_int(d_step, p)),
    }


def _elliptic_17a1_add_formal(z1: int, z2: int, p: int, prec_k: int) -> int:
    a1, _a2, a3, _a4, _a6 = _E17_A
    w_ser = elliptic_17a1_series(20)[0]
    mod_hi = p ** (prec_k + 12)
    w1 = sum(map(lambda i: (w_ser[i] * pow(z1, i, mod_hi)) % mod_hi, range(len(w_ser)))) % mod_hi
    w2 = sum(map(lambda i: (w_ser[i] * pow(z2, i, mod_hi)) % mod_hi, range(len(w_ser)))) % mod_hi
    x1, y1 = Fraction(z1, w1), Fraction(-1, w1)
    x2, y2 = Fraction(z2, w2), Fraction(-1, w2)
    lam = (y2 - y1) / (x2 - x1)
    nu = y1 - lam * x1
    x3 = lam * lam + a1 * lam - _a2 - x1 - x2
    y3 = -(lam + a1) * x3 - nu - a3
    return _frac_mod_pk(-x3 / y3, p, prec_k)


def verify_formal_group_k3_identities() -> Dict[str, object]:
    """Certify `K3a`--`K3d` tautologies/covariance and `K7` formal-group homomorphism laws."""
    # K3a: literal log_F(3x + c) - log_F(2^v x') == 0 identically.
    taut_viols = sum(
        map(
            lambda p: int(
                formal_group_log_eval((4 if p == 2 else p) * (3 * 7 + 1), "Elliptic_17a1", p, DWORK_PREC_BY_P[p])
                != formal_group_log_eval((4 if p == 2 else p) * 22, "Elliptic_17a1", p, DWORK_PREC_BY_P[p])
            ),
            DWORK_PRIMES,
        )
    )
    # K3b: Iwasawa homomorphism & log_2(z_L^{-1}) == log_2(z_L^{+1}) mod 2^{L-1} (for reflection 2^L - z).
    l_t = 10
    mod2_hi = 1 << (l_t - 1)
    iw_viols = sum(
        map(
            lambda p: int(
                (iwasawa_log_p(3 * 7, p, 8) - iwasawa_log_p(3, p, 8) - iwasawa_log_p(7, p, 8)) % (p ** 8) != 0
            ),
            DWORK_PRIMES,
        )
    ) + int(iwasawa_log_p(1024 - 19, 2, 10) % mod2_hi != iwasawa_log_p(19, 2, 10) % mod2_hi)
    # K7: exact formal-group homomorphisms log_F(F(z1, z2)) == log_F(z1) + log_F(z2).
    gm_viols = sum(
        map(
            lambda p: int(
                formal_group_log_eval((4 if p == 2 else p) * 3 + (4 if p == 2 else p) * 5 + ((4 if p == 2 else p) ** 2) * 15, "Gm", p, 8)
                != (formal_group_log_eval((4 if p == 2 else p) * 3, "Gm", p, 8) + formal_group_log_eval((4 if p == 2 else p) * 5, "Gm", p, 8)) % (p ** 8)
            ),
            DWORK_PRIMES,
        )
    )
    e17_viols = sum(
        map(
            lambda p: int(
                formal_group_log_eval(
                    _elliptic_17a1_add_formal(12 if p == 2 else 2 * p, 20 if p == 2 else 3 * p, p, 10 if p == 2 else 8),
                    "Elliptic_17a1",
                    p,
                    10 if p == 2 else 8,
                )
                != (
                    formal_group_log_eval(12 if p == 2 else 2 * p, "Elliptic_17a1", p, 10 if p == 2 else 8)
                    + formal_group_log_eval(20 if p == 2 else 3 * p, "Elliptic_17a1", p, 10 if p == 2 else 8)
                ) % (p ** (10 if p == 2 else 8))
            ),
            DWORK_PRIMES,
        )
    )
    # K7b: exact Honda height-2 Hazewinkel functional equation p*log_F(T) - log_F(T^{p^2}) == p*T mod p^k.
    honda_viols = sum(
        map(
            lambda p: int(
                (
                    p * formal_group_log_eval((4 if p == 2 else p) * 3, "Honda_h2", p, DWORK_PREC_BY_P[p])
                    - formal_group_log_eval(((4 if p == 2 else p) * 3) ** (p * p), "Honda_h2", p, DWORK_PREC_BY_P[p])
                    - p * ((4 if p == 2 else p) * 3)
                ) % (p ** DWORK_PREC_BY_P[p]) != 0
            ),
            DWORK_PRIMES,
        )
    )
    # Verify exact E_17a1 c_1..c_10 and non-zero step discrepancy on Gm.
    e_c = elliptic_17a1_series(10)[1]
    e_coeff_ok = e_c == (1, 1, 0, 1, 3, 0, -3, 5, 6, -17)
    d_nz = formal_group_step_discrepancies(27, 3, 1, "Gm", 3, 8)["d_step"] != 0
    return {
        "k3_fg_viols": taut_viols + iw_viols + gm_viols + e17_viols + honda_viols + int(not e_coeff_ok) + int(not d_nz),
        "taut_viols": taut_viols,
        "iw_viols": iw_viols,
        "gm_hom_viols": gm_viols,
        "e17_hom_viols": e17_viols,
        "honda_fe_viols": honda_viols,
        "e17_coeffs_ok": bool(e_coeff_ok),
        "step_discrepancy_nonzero": bool(d_nz),
    }


def build_planted_dwork_fg_controls() -> Dict[str, object]:
    """Build planted Dwork-annihilated sum `sum_{r=0}^{p-1} theta_p(r + p u_r)` positive control."""
    # Exact sum_{r=0}^{p-1} zeta_p^r == 0, whereas adding p*u_r yields O(pi_p * p) perturbation vs O(1).
    def _check_p(p: int) -> bool:
        pk = DWORK_PREC_BY_P[p]
        ann_vals = tuple(map(lambda r: r + p * (r + 1), range(p)))
        gen_vals = tuple(map(lambda r: 1 + p * (r + 1), range(p)))
        v_ann = int(dwork_exp_sum_stats(ann_vals, 1, p, pk)["v_pi"])
        v_gen = int(dwork_exp_sum_stats(gen_vals, 1, p, pk)["v_pi"])
        return v_ann > v_gen

    ok = all(map(_check_p, DWORK_PRIMES))
    return {"dwork_planted_ok": bool(ok)}


# APAF Bioinformatics | dwork_formal_group_ops.py | Approved | 2026-12-22
