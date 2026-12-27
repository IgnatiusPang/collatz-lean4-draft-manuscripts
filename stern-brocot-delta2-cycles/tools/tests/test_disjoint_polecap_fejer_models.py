"""Dual-interpreter exact `Fraction`/`Decimal` parity tests for `SB #708`."""

from __future__ import annotations

import ast
from decimal import Decimal, getcontext
from fractions import Fraction
from functools import reduce
from itertools import product
from pathlib import Path
from typing import Dict, Tuple
import unittest

from . import TOOLS_DIR

getcontext().prec = 50

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_polecap_fejer_models.py"
_FracVec = Tuple[Fraction, ...]
_DecComplex = Tuple[Decimal, Decimal]


def _dec(fr: Fraction) -> Decimal:
    return Decimal(fr.numerator) / Decimal(fr.denominator)


def _dec_atan(x: Decimal) -> Decimal:
    x2 = x * x

    def _step(acc: Tuple[Decimal, Decimal], k: int) -> Tuple[Decimal, Decimal]:
        total, term = acc
        nxt = -term * x2
        return (total + nxt / Decimal(2 * k + 1), nxt)

    return reduce(_step, range(1, 55), (x, x))[0]


_TWO_PI: Decimal = Decimal(8) * (Decimal(4) * _dec_atan(Decimal(1) / Decimal(5)) - _dec_atan(Decimal(1) / Decimal(239)))


def _dec_cis(theta: Decimal) -> _DecComplex:
    """High-precision `exp(i * theta)` in `Decimal` without imperative loops."""
    k = (theta / _TWO_PI).to_integral_value()
    t = theta - k * _TWO_PI

    def _step(acc: Tuple[Decimal, Decimal, Decimal], n: int) -> Tuple[Decimal, Decimal, Decimal]:
        re_s, im_s, term_r = acc
        nr = -term_r * t * t / Decimal((2 * n - 1) * (2 * n))
        ni = nr * t / Decimal(2 * n + 1)
        return (re_s + nr, im_s + ni, nr)

    re_v, im_v, _ = reduce(_step, range(1, 45), (Decimal(1), t, Decimal(1)))
    return (re_v, im_v)


def _c_abs(z: _DecComplex) -> Decimal:
    return (z[0] * z[0] + z[1] * z[1]).sqrt()


def _c_abs_sq(z: _DecComplex) -> Decimal:
    return z[0] * z[0] + z[1] * z[1]


def _c_add(a: _DecComplex, b: _DecComplex) -> _DecComplex:
    return (a[0] + b[0], a[1] + b[1])


def _c_mul(a: _DecComplex, b: _DecComplex) -> _DecComplex:
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def _c_sub(a: _DecComplex, b: _DecComplex) -> _DecComplex:
    return (a[0] - b[0], a[1] - b[1])


def _c_div(a: _DecComplex, b: _DecComplex) -> _DecComplex:
    d = _c_abs_sq(b)
    return ((a[0] * b[0] + a[1] * b[1]) / d, (a[1] * b[0] - a[0] * b[1]) / d)


def _cyc_dist(n: int, m: int) -> int:
    v = m % n
    return min(v, n - v)


def _real_conv_q(n: int, k: _FracVec, f: _FracVec) -> _FracVec:
    return tuple(
        map(lambda c: sum(map(lambda m: k[m] * f[(c - m) % n], range(n)), Fraction(0)), range(n))
    )


def _rev_kernel_q(n: int, k: _FracVec) -> _FracVec:
    return tuple(map(lambda m: k[(-m) % n], range(n)))


def _boxcar_kernel_q(n: int, j: int) -> _FracVec:
    inv_j = Fraction(1, j)
    return tuple(map(lambda m: inv_j if m < j else Fraction(0), range(n)))


def _fejer_kernel_q(n: int, j: int) -> _FracVec:
    b = _boxcar_kernel_q(n, j)
    return _real_conv_q(n, b, _rev_kernel_q(n, b))


def _fejer_triangular_q(n: int, j: int) -> _FracVec:
    j2 = Fraction(j * j)
    return tuple(map(lambda m: Fraction(max(0, j - _cyc_dist(n, m))) / j2, range(n)))


def _fejer_causal_q(j: int) -> _FracVec:
    j2 = Fraction(j * j)
    return tuple(map(lambda idx: Fraction(min(idx + 1, 2 * j - 1 - idx)) / j2, range(2 * j - 1)))


def _geom_kernel_q(n: int, q: Fraction) -> _FracVec:
    denom = Fraction(1) - (q ** n)
    num_c = Fraction(1) - q
    return tuple(map(lambda m: num_c * (q ** m) / denom, range(n)))


def _geom_causal_conv_q(n: int, q: Fraction, f: _FracVec, n0: int) -> Fraction:
    denom = Fraction(1) - (q ** n)
    return sum(map(lambda j: (q ** j) * f[(n0 + j) % n], range(n)), Fraction(0)) / denom


def _prob_add_ft(n: int, f: _FracVec, r: int) -> _DecComplex:
    return reduce(
        lambda acc, m: _c_add(acc, _c_mul((_dec(f[m]), Decimal(0)), _dec_cis(-_TWO_PI * Decimal((r * m) % n) / Decimal(n)))),
        range(n),
        (Decimal(0), Decimal(0)),
    )


def _real_add_dft(n: int, f: _FracVec, r: int) -> _DecComplex:
    z = _prob_add_ft(n, f, r)
    dn = Decimal(n)
    return (z[0] / dn, z[1] / dn)


def _fejer_hat_vals(n: int, j: int) -> Tuple[Decimal, ...]:
    b = _boxcar_kernel_q(n, j)
    return tuple(map(lambda r: _c_abs_sq(_prob_add_ft(n, b, r)), range(n)))


def _fejer_discrepancy(n: int, f: _FracVec, j: int) -> Decimal:
    mu = _dec(sum(f, Fraction(0)) / Fraction(n))
    kh = _fejer_hat_vals(n, j)
    tail = sum(map(lambda r: _c_abs(_real_add_dft(n, f, r)) * kh[r], range(1, n)), Decimal(0))
    return tail / mu


def _fejer_discrepancy_cs(n: int, f: _FracVec, j: int) -> Decimal:
    mu = _dec(sum(f, Fraction(0)) / Fraction(n))
    kh = _fejer_hat_vals(n, j)
    nf = sum(map(lambda r: _c_abs_sq(_real_add_dft(n, f, r)), range(1, n)), Decimal(0)).sqrt()
    nk = sum(map(lambda r: kh[r] * kh[r], range(1, n)), Decimal(0)).sqrt()
    return (nf * nk) / mu


def _geom_wiener_ratio(n: int, f: _FracVec, q: Fraction) -> Decimal:
    mu = _dec(sum(f, Fraction(0)) / Fraction(n))
    dq = _dec(q)
    tail = sum(
        map(
            lambda r: _c_abs(_real_add_dft(n, f, r)) / _c_abs(_c_sub((Decimal(1), Decimal(0)), _c_mul((dq, Decimal(0)), _dec_cis(-_TWO_PI * Decimal(r) / Decimal(n))))),
            range(1, n),
        ),
        Decimal(0),
    )
    return ((Decimal(1) - dq) / mu) * tail


def _mult_order(a: int, mod: int) -> int:
    return next(filter(lambda k: pow(a, k, mod) == 1, range(1, mod + 1)))


def _affine_shift_mod(p: int, m: int, delta: int, v: int) -> int:
    mod = p ** m
    return (pow(2, delta, mod) * v + ((2 ** delta - 1) // p)) % mod


def _odometer_iter_mod(p: int, m: int, d: int, j: int, v: int) -> int:
    mod = p ** m
    return reduce(lambda cur, _i: _affine_shift_mod(p, m, d, cur), range(j), v % mod)


def _syr_step_val(p: int, mod: int, x: int, a: int) -> int:
    return ((1 + p * x) * pow(pow(2, -1, mod), a + 1, mod)) % mod


def _syr_haar_density(p: int, m: int, alpha: int) -> Dict[int, Fraction]:
    mod = p ** m
    q = Fraction(1, 2 ** alpha)
    ord_m = _mult_order(2, mod)
    denom = Fraction(1) - (q ** ord_m)
    gw = tuple(map(lambda r: (Fraction(1) - q) * (q ** r) / denom, range(ord_m)))

    def _one_step(dist: Dict[int, Fraction], _idx: int) -> Dict[int, Fraction]:
        def _accum(acc: Dict[int, Fraction], item: Tuple[Tuple[int, Fraction], int]) -> Dict[int, Fraction]:
            (x, prob), a = item
            w = prob * gw[a]
            if w == 0:
                return acc
            key = _syr_step_val(p, mod, x, a)
            return {**acc, key: acc.get(key, Fraction(0)) + w}

        return reduce(_accum, product(dist.items(), range(ord_m)), {})

    nu = reduce(_one_step, range(m), {0: Fraction(1)})
    phi = (p - 1) * (p ** (m - 1))
    return dict(map(lambda u: (u, Fraction(phi) * nu.get(u, Fraction(0)) if u % p != 0 else Fraction(0)), range(mod)))


def _pole_cap(vec: _FracVec, tau: Fraction) -> _FracVec:
    return tuple(map(lambda x: min(x, tau), vec))


class TestDisjointPolecapFejerModels(unittest.TestCase):
    """Exact `Fraction`/`Decimal` parity tests for `SB #708`."""

    def test_sb708_fejer_kernel_exact_rational_certified_identities(self) -> None:
        certified = (
            (9, 2, Fraction(3, 8)),
            (9, 3, Fraction(19, 81)),
            (9, 4, Fraction(11, 64)),
            (25, 2, Fraction(3, 8)),
            (25, 3, Fraction(19, 81)),
        )

        def _check_pair(spec: Tuple[int, int, Fraction]) -> None:
            n, j, expected_l2 = spec
            b = _boxcar_kernel_q(n, j)
            self.assertTrue(all(map(lambda x: x >= 0, b)))
            self.assertEqual(sum(b, Fraction(0)), Fraction(1))
            k_conv = _fejer_kernel_q(n, j)
            k_tri = _fejer_triangular_q(n, j)
            self.assertEqual(k_conv, k_tri)
            self.assertTrue(all(map(lambda x: x >= 0, k_conv)))
            self.assertEqual(k_conv, _rev_kernel_q(n, k_conv))
            self.assertEqual(sum(k_conv, Fraction(0)), Fraction(1))
            l2_formula = Fraction(2 * j * j + 1, 3 * j * j * j)
            self.assertEqual(l2_formula, expected_l2)
            self.assertEqual(sum(map(lambda x: x * x, k_conv), Fraction(0)), expected_l2)

        tuple(map(_check_pair, certified))

    def test_sb708_causal_shift_dft_parseval_and_discrepancy_bounds(self) -> None:
        def _check_shift_and_dft(spec: Tuple[int, int]) -> None:
            n, j = spec
            f = tuple(map(lambda idx: Fraction((idx * idx + 3 * idx + 2) % 11 + 1, 7), range(n)))
            kc = _fejer_causal_q(j)
            k_sym = _fejer_kernel_q(n, j)
            conv_sym = _real_conv_q(n, k_sym, f)

            # Exact causal-to-symmetric shift identity: fejer_causal_eq_sym_conv.
            def _check_n0(n0: int) -> None:
                lhs = sum(map(lambda idx: kc[idx] * f[(n0 + idx) % n], range(2 * j - 1)), Fraction(0))
                self.assertEqual(lhs, conv_sym[(n0 + j - 1) % n])

            tuple(map(_check_n0, (0, 1, n // 2, n - 1)))

            # Non-negative DFT K_J_hat(r) = |B_J_hat(r)|^2 >= 0 and K_J_hat(0) = 1.
            kh = _fejer_hat_vals(n, j)
            self.assertTrue(all(map(lambda v: v >= Decimal(0), kh)))
            self.assertLess(abs(kh[0] - Decimal(1)), Decimal("1e-40"))
            tuple(map(
                lambda r: self.assertLess(_c_abs(_c_sub(_prob_add_ft(n, k_sym, r), (kh[r], Decimal(0)))), Decimal("1e-40")),
                range(n),
            ))

            # Exact Parseval identity for f and for K_J_hat off zero mode.
            lhs_p = sum(map(lambda r: _c_abs_sq(_real_add_dft(n, f, r)), range(n)), Decimal(0))
            rhs_p = _dec(sum(map(lambda x: x * x, f), Fraction(0)) / Fraction(n))
            self.assertLess(abs(lhs_p - rhs_p), Decimal("1e-40"))
            lhs_k2 = sum(map(lambda r: kh[r] * kh[r], range(1, n)), Decimal(0))
            rhs_k2 = _dec(Fraction(n * (2 * j * j + 1), 3 * j * j * j) - Fraction(1))
            self.assertLess(abs(lhs_k2 - rhs_k2), Decimal("1e-40"))

            # Fejer discrepancy & Cauchy-Schwarz lower bounds.
            mu = _dec(sum(f, Fraction(0)) / Fraction(n))
            d_val = _fejer_discrepancy(n, f, j)
            d_cs = _fejer_discrepancy_cs(n, f, j)
            self.assertLessEqual(d_val, d_cs + Decimal("1e-40"))
            lb = (Decimal(1) - d_val) * mu
            tuple(map(lambda c: self.assertLessEqual(lb, _dec(conv_sym[c]) + Decimal("1e-40")), range(n)))

        tuple(map(_check_shift_and_dft, ((9, 2), (9, 3), (9, 4), (25, 2), (25, 3))))

    def test_sb708_polecap_odometer_geom_fejer_and_wiener_lower_bounds(self) -> None:
        cases = (
            (3, 2, 2, 1, 2, Fraction(1, 2)),
            (3, 2, 2, 1, 3, Fraction(2, 5)),
            (3, 3, 2, 1, 3, Fraction(1, 2)),
            (5, 2, 4, 1, 3, Fraction(1, 2)),
        )

        def _check_case(spec: Tuple[int, int, int, int, int, Fraction]) -> None:
            p, m, d, alpha, j, tau = spec
            mod = p ** m
            q_d = Fraction(1, 2 ** (alpha * d))
            h_prev = _syr_haar_density(p, m, alpha)
            h_next = _syr_haar_density(p, m + 1, alpha)
            h_tilde = tuple(map(lambda idx: h_prev[_odometer_iter_mod(p, m, d, idx, 0)], range(mod)))
            f_tau = _pole_cap(h_tilde, tau)

            # Signal invariants: 0 <= poleCapSignal <= min(H_tilde, tau).
            self.assertTrue(all(map(lambda i: Fraction(0) <= f_tau[i] <= tau and f_tau[i] <= h_tilde[i], range(mod))))

            # Exact geomKernel unit mass and DFT identity g_hat(r) = (1 - q) / (1 - q * addCharNeg(N, r)).
            gk = _geom_kernel_q(mod, q_d)
            self.assertEqual(sum(gk, Fraction(0)), Fraction(1))
            dq = _dec(q_d)
            tuple(map(
                lambda r: self.assertLess(
                    _c_abs(_c_sub(
                        _prob_add_ft(mod, gk, r),
                        _c_div((Decimal(1) - dq, Decimal(0)), _c_sub((Decimal(1), Decimal(0)), _c_mul((dq, Decimal(0)), _dec_cis(-_TWO_PI * Decimal(r) / Decimal(mod))))),
                    )),
                    Decimal("1e-40"),
                ),
                (0, 1, mod // 2, mod - 1),
            ))

            # Pick a unit r mod p^{m+1} with exact T_d orbit position n0.
            r_unit = next(filter(lambda r: r % p != 0, range(1, p ** (m + 1))))
            k0 = next(filter(lambda k: (pow(2, k, p) * r_unit - 1) % p == 0, range(1, d + 1)))
            v0 = ((2 ** k0 * r_unit - 1) // p) % mod
            n0 = next(filter(lambda idx: _odometer_iter_mod(p, m, d, idx, 0) == v0, range(mod)))
            factor_p = Fraction(p * (2 ** alpha - 1))
            gc_orig = _geom_causal_conv_q(mod, q_d, h_tilde, n0)
            self.assertEqual(factor_p * Fraction(1, 2 ** (alpha * k0)) * gc_orig, h_next[r_unit])

            # 1-step pole-capped geometric lower bound.
            gc_cap = _geom_causal_conv_q(mod, q_d, f_tau, n0)
            self.assertLessEqual(factor_p * q_d * gc_cap, h_next[r_unit])

            # Exact Fejer-to-geometric bound: fejer_causal_le_geomCausalConv.
            kc = _fejer_causal_q(j)
            fejer_sum = sum(map(lambda idx: kc[idx] * f_tau[(n0 + idx) % mod], range(2 * j - 1)), Fraction(0))
            self.assertLessEqual((q_d ** (2 * j - 2)) * Fraction(j) * fejer_sum, gc_cap)

            # Pole-capped Fejer, Cauchy-Schwarz Fejer, and Wiener lower bounds on H_{M+1}(r).
            mu_tau = _dec(sum(f_tau, Fraction(0)) / Fraction(mod))
            self.assertGreater(mu_tau, Decimal(0))
            d_val = _fejer_discrepancy(mod, f_tau, j)
            d_cs = _fejer_discrepancy_cs(mod, f_tau, j)
            w_val = _geom_wiener_ratio(mod, f_tau, q_d)
            pref_f = _dec(factor_p * (q_d ** (2 * j - 1)) * Fraction(j))
            self.assertLessEqual(pref_f * (Decimal(1) - d_val) * mu_tau, _dec(h_next[r_unit]) + Decimal("1e-40"))
            self.assertLessEqual(pref_f * (Decimal(1) - d_cs) * mu_tau, _dec(h_next[r_unit]) + Decimal("1e-40"))
            pref_w = _dec(factor_p * q_d / (Fraction(1) - q_d))
            self.assertLessEqual(pref_w * (Decimal(1) - w_val) * mu_tau, _dec(h_next[r_unit]) + Decimal("1e-40"))

        tuple(map(_check_case, cases))

    def test_polecap_fejer_ast_hygiene_and_apaf(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertLess(len(src.splitlines()), 380)
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        nodes = tuple(ast.walk(ast.parse(src, filename=str(_SELF_PATH))))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, ast.ClassDef) and n.name.endswith("Analyzer"), nodes)), ())


# APAF Bioinformatics | test_disjoint_polecap_fejer_models.py | Approved | 2026-12-27
