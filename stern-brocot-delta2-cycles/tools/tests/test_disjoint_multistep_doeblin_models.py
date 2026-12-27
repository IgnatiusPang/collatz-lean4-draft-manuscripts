"""Dual-interpreter exact `Fraction` parity tests for Family `#105` / `DE-0544`."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from pathlib import Path
from typing import Dict, Tuple
import unittest

from . import TOOLS_DIR

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_multistep_doeblin_models.py"
_IntMat = Tuple[Tuple[int, ...], ...]
_FracVec = Tuple[Fraction, ...]
_FracMat = Tuple[_FracVec, ...]


def _pow_int(base: int, exp: int) -> int:
    return reduce(lambda acc, _i: acc * base, range(exp), 1)


def _pow2_cycle(mod: int, length: int) -> Tuple[int, ...]:
    return tuple(map(lambda k: pow(2, k, mod), range(length)))


def _inv_pos(cyc: Tuple[int, ...]) -> Dict[int, int]:
    return dict(map(lambda item: (item[1], item[0]), enumerate(cyc)))


def _sum_frac(vals: Tuple[Fraction, ...]) -> Fraction:
    return reduce(lambda s, x: s + x, vals, Fraction(0))


def _mat_mul_int(a: _IntMat, b: _IntMat) -> _IntMat:
    n = len(b)
    b_cols = tuple(map(lambda j: tuple(map(lambda i: b[i][j], range(n))), range(len(b[0]))))
    return tuple(map(lambda ra: tuple(map(lambda cb: sum(map(lambda pair: pair[0] * pair[1], zip(ra, cb))), b_cols)), a))


def _mat_pow_int(mat: _IntMat, exp: int) -> _IntMat:
    return reduce(lambda acc, _i: _mat_mul_int(acc, mat), range(exp - 1), mat)


def _build_syracuse_q_int(p: int, m: int, alpha_int: int) -> Tuple[_IntMat, int, Tuple[int, ...]]:
    pm = _pow_int(p, m)
    d_m = (p - 1) * (pm // p)
    cyc = _pow2_cycle(pm, d_m)
    inv_c = _inv_pos(cyc)
    r_step = _pow_int(2, alpha_int)
    denom = _pow_int(r_step, d_m) - 1
    rm1 = r_step - 1
    w_lut = tuple(map(lambda k: rm1 * _pow_int(r_step, d_m - k), range(1, d_m + 1)))

    def _row(x: int) -> Tuple[int, ...]:
        bp = inv_c[(p * x + 1) % pm]
        return tuple(map(lambda j: w_lut[(((bp - j) % d_m) or d_m) - 1], range(d_m)))

    return tuple(map(_row, cyc)), denom, cyc


def _syracuse_r_step_int(
    p: int,
    m: int,
    alpha_int: int,
    r_prev: Tuple[int, ...],
    prev_den: int,
    cyc_prev: Tuple[int, ...],
) -> Tuple[Tuple[int, ...], int, Tuple[int, ...]]:
    pm = _pow_int(p, m)
    d_m = (p - 1) * (pm // p)
    cyc = _pow2_cycle(pm, d_m)
    inv_c = _inv_pos(cyc)
    r_step = _pow_int(2, alpha_int)
    den_m = _pow_int(r_step, d_m) - 1
    rm1 = r_step - 1
    w_lut = tuple(map(lambda k: rm1 * _pow_int(r_step, d_m - k), range(1, d_m + 1)))
    bi_list = tuple(map(lambda pair: (inv_c[(p * pair[0] + 1) % pm], pair[1]), zip(cyc_prev, r_prev)))
    r_cur = tuple(map(lambda j: sum(map(lambda pair: pair[1] * w_lut[(((pair[0] - j) % d_m) or d_m) - 1], bi_list)), range(d_m)))
    return r_cur, prev_den * den_m, cyc


def _build_syracuse_r_rows(p: int, m: int, d: int, alpha_int: int) -> Tuple[_FracMat, Tuple[int, ...]]:
    pd = _pow_int(p, d)
    d_d = (p - 1) * (pd // p)
    cyc_d = _pow2_cycle(pd, d_d)

    def _one_a(a_idx: int) -> _FracVec:
        init_r = tuple(map(lambda i: 1 if i == a_idx else 0, range(d_d)))
        r_int, den, _ = reduce(
            lambda st, mm: _syracuse_r_step_int(p, mm, alpha_int, st[0], st[1], st[2]),
            range(d + 1, m + 1),
            (init_r, 1, cyc_d),
        )
        return tuple(map(lambda v: Fraction(v, den), r_int))

    return tuple(map(_one_a, range(d_d))), cyc_d


def _syracuse_h_chain(p: int, max_m: int, alpha_int: int) -> Tuple[Dict[int, Fraction], ...]:
    d1 = next(filter(lambda k: pow(2, k, p) == 1, range(1, p)))
    cyc1 = _pow2_cycle(p, d1)
    inv1 = _inv_pos(cyc1)
    r_step = _pow_int(2, alpha_int)
    denom1 = _pow_int(r_step, d1) - 1
    c1 = Fraction((p - 1) * (r_step - 1), denom1)
    b_emit = inv1[pow(2, p - 2, p)]
    h1 = dict(map(lambda j: (cyc1[j], c1 * _pow_int(r_step, d1 - (((b_emit - j) % d1) + 1))), range(d1)))

    def _step(acc: Tuple[Dict[int, Fraction], ...], mm: int) -> Tuple[Dict[int, Fraction], ...]:
        pm = _pow_int(p, mm)
        pm1 = pm // p
        d_m = (p - 1) * pm1
        cyc = _pow2_cycle(pm, d_m)
        inv_c = _inv_pos(cyc)
        den_m = _pow_int(r_step, d_m) - 1
        rm1 = r_step - 1
        w_lut = tuple(map(lambda k: Fraction(rm1 * _pow_int(r_step, d_m - k), den_m), range(1, d_m + 1)))
        d_prev = (p - 1) * (pm1 // p)
        cyc_prev = _pow2_cycle(pm1, d_prev)
        h_prev = acc[-1]
        bi_list = tuple(map(lambda v: (inv_c[(p * v + 1) % pm], h_prev[v]), cyc_prev))
        h_cur = dict(map(lambda j: (cyc[j], _sum_frac(tuple(map(lambda pair: pair[1] * w_lut[(((pair[0] - j) % d_m) or d_m) - 1], bi_list))) * p), range(d_m)))
        return acc + (h_cur,)

    return reduce(_step, range(2, max_m + 1), (h1,))


def _gram_similar(nu_d: _FracVec, nu_m: _FracVec, r_rows: _FracMat) -> _FracMat:
    d_d, n = len(nu_d), len(nu_m)

    def _sraw(a: int, b: int) -> Fraction:
        return _sum_frac(tuple(map(lambda y: (r_rows[a][y] * r_rows[b][y]) / nu_m[y], range(n))))

    return tuple(map(lambda a: tuple(map(lambda b: nu_d[a] * _sraw(a, b), range(d_d))), range(d_d)))


def _trace(mat: _FracMat) -> Fraction:
    return _sum_frac(tuple(map(lambda i: mat[i][i], range(len(mat)))))


def _build_sb677_multistep(p: int, m: int, d: int, mode: str) -> Tuple[_FracVec, _FracVec, _FracMat]:
    c_bad = Fraction(1, 100)
    w_hi = (Fraction(p) - c_bad) / Fraction(p - 1)
    if mode == "det1":
        pi_vec = tuple(map(lambda j: (c_bad if j == 0 else w_hi) / Fraction(p), range(p)))
        q_m = tuple(map(lambda _a: pi_vec, range(p)))
    else:
        q_m = tuple(map(lambda a: tuple(map(lambda j: (c_bad if j == ((a + 1) % p) else w_hi) / Fraction(p), range(p))), range(p)))
        pi_vec = tuple(map(lambda _a: Fraction(1, p), range(p)))

    def _push(prev: _FracVec, _mm: int) -> _FracVec:
        return tuple(map(lambda y: prev[y // p] * q_m[(y // p) % p][y % p], range(len(prev) * p)))

    nu_d = reduce(_push, range(2, d + 1), pi_vec)
    nu_m = reduce(_push, range(d + 1, m + 1), nu_d)
    pd = _pow_int(p, d)

    def _r_row(a: int) -> _FracVec:
        init = tuple(map(lambda i: Fraction(1) if i == a else Fraction(0), range(pd)))
        return reduce(_push, range(d + 1, m + 1), init)

    return nu_d, nu_m, tuple(map(_r_row, range(pd)))


class TestDisjointMultistepDoeblinModels(unittest.TestCase):
    """Exact `Fraction` parity tests for `DE-0544` / Family `#105`."""

    def _check_syracuse_case(self, p: int, m: int, d: int, alpha_int: int) -> Tuple[Fraction, Fraction]:
        q_int, q_den, cyc_m = _build_syracuse_q_int(p, m, alpha_int)
        n = len(cyc_m)
        pd = _pow_int(p, d)
        qm_int = _mat_pow_int(q_int, m - d)
        qm_den = _pow_int(q_den, m - d)

        r_rows, cyc_d = _build_syracuse_r_rows(p, m, d, alpha_int)
        inv_d = _inv_pos(cyc_d)
        d_d = len(cyc_d)

        # 1. Exact (M - d)-step row projection invariance Q_M^{M-d}(x, y) == r_{x mod p^d}^{(M, d)}(y).
        tuple(map(lambda i: tuple(map(lambda j: self.assertEqual(Fraction(qm_int[i][j], qm_den), r_rows[inv_d[cyc_m[i] % pd]][j]), range(n))), range(n)))

        # 2. Exact stationary H_M, harmonic-mean normalisation E_{nu_M}[H_M^{-1}] == 1, and mixture identity.
        h_chain = _syracuse_h_chain(p, m, alpha_int)
        h_d, h_m = h_chain[d - 1], h_chain[m - 1]
        nu_d = tuple(map(lambda a: h_d[a] / d_d, cyc_d))
        nu_m = tuple(map(lambda y: h_m[y] / n, cyc_m))
        self.assertEqual(_sum_frac(nu_d), Fraction(1))
        self.assertEqual(_sum_frac(nu_m), Fraction(1))
        self.assertEqual(_sum_frac(tuple(map(lambda i: nu_m[i] / h_m[cyc_m[i]], range(n)))), Fraction(1))
        tuple(map(lambda j: self.assertEqual(_sum_frac(tuple(map(lambda a: nu_d[a] * r_rows[a][j], range(d_d)))), nu_m[j]), range(n)))

        # 3. Exact Gram trace and chi^2 parity: Tr(G) - 1 == sum_a nu_d(a) * chi^2(r_a || nu_M).
        w_gram = _gram_similar(nu_d, nu_m, r_rows)
        tr_g = _trace(w_gram)
        chi2_sum = _sum_frac(tuple(map(lambda a: nu_d[a] * _sum_frac(tuple(map(lambda j: ((r_rows[a][j] - nu_m[j]) ** 2) / nu_m[j], range(n)))), range(d_d))))
        self.assertEqual(tr_g - Fraction(1), chi2_sum)
        tr_k = _sum_frac(tuple(map(lambda j: _sum_frac(tuple(map(lambda i: (nu_m[i] / nu_m[j]) * (Fraction(qm_int[i][j], qm_den) ** 2), range(n)))), range(n))))
        self.assertEqual(tr_g, tr_k)

        # 4. Exact p = 3, d = 1 closed form: sigma_2(Q_M^{M-1})^2 == nu_1(1) nu_1(2) sum_y (r_1 - r_2)^2 / nu_M.
        if p == 3 and d == 1:
            chi_diff = nu_d[0] * nu_d[1] * _sum_frac(
                tuple(map(lambda j: ((r_rows[0][j] - r_rows[1][j]) ** 2) / nu_m[j], range(n)))
            )
            self.assertEqual(tr_g - Fraction(1), chi_diff)

        # 5. Exact Doeblin floor delta_{M, d} and upper envelope M_{M, d}.
        ratios = tuple(map(lambda a: tuple(map(lambda j: r_rows[a][j] / nu_m[j], range(n))), range(d_d)))
        delta_md = min(map(min, ratios))
        ceil_md = max(map(max, ratios))
        self.assertGreater(delta_md, Fraction(0))
        self.assertLessEqual(delta_md, Fraction(1))
        self.assertGreaterEqual(ceil_md, Fraction(1))
        return delta_md, ceil_md

    def test_fam105_syracuse_projection_gram_and_monotonicity(self) -> None:
        # p = 3, M in (2, 3, 4), d in (1, 2); p = 5, M = 2, d = 1.
        d1_a1 = tuple(map(lambda m: self._check_syracuse_case(3, m, 1, 1), (2, 3, 4)))
        d1_a2 = tuple(map(lambda m: self._check_syracuse_case(3, m, 1, 2), (2, 3)))
        d2_a1 = tuple(map(lambda m: self._check_syracuse_case(3, m, 2, 1), (3, 4)))
        _ = self._check_syracuse_case(3, 3, 2, 2)
        _ = self._check_syracuse_case(5, 2, 1, 1)
        _ = self._check_syracuse_case(5, 2, 1, 2)

        # Data-processing monotonicity: 0 < delta_{d+1, d} <= delta_{M, d} <= 1 <= M_{M, d} <= M_{d+1, d}.
        self.assertLessEqual(d1_a1[0][0], d1_a1[1][0])
        self.assertLessEqual(d1_a1[1][0], d1_a1[2][0])
        self.assertLessEqual(d1_a1[2][1], d1_a1[1][1])
        self.assertLessEqual(d1_a1[1][1], d1_a1[0][1])

        self.assertLessEqual(d1_a2[0][0], d1_a2[1][0])
        self.assertLessEqual(d1_a2[1][1], d1_a2[0][1])

        self.assertLessEqual(d2_a1[0][0], d2_a1[1][0])
        self.assertLessEqual(d2_a1[1][1], d2_a1[0][1])

    def test_fam105_sb677_disjoint_support_contrast(self) -> None:
        specs = (
            (3, 2, 1, "det1"),
            (3, 3, 1, "det1"),
            (3, 3, 2, "det1"),
            (3, 2, 1, "iid"),
            (3, 3, 1, "iid"),
            (3, 3, 2, "iid"),
            (5, 2, 1, "det1"),
            (5, 2, 1, "iid"),
        )

        def _check_sb(spec: Tuple[int, int, int, str]) -> None:
            p, m, d, mode = spec
            nu_d, nu_m, r_rows = _build_sb677_multistep(p, m, d, mode)
            pd, pm = _pow_int(p, d), _pow_int(p, m)
            block = pm // pd
            # Exact mixture identity and disjoint support supp(r_a) subseteq [a*block, (a+1)*block).
            tuple(map(lambda y: self.assertEqual(_sum_frac(tuple(map(lambda a: nu_d[a] * r_rows[a][y], range(pd)))), nu_m[y]), range(pm)))
            tuple(map(lambda a: tuple(map(lambda y: self.assertEqual(r_rows[a][y], Fraction(0)) if (y // block) != a else None, range(pm))), range(pd)))
            # Exact Gram matrix G == I_{p^d}, delta_{M, d} == 0, sigma_2 == 1 (Tr(G) - 1 == p^d - 1).
            w_gram = _gram_similar(nu_d, nu_m, r_rows)
            tuple(map(lambda a: tuple(map(lambda b: self.assertEqual(w_gram[a][b], Fraction(1) if a == b else Fraction(0)), range(pd))), range(pd)))
            self.assertEqual(_trace(w_gram) - Fraction(1), Fraction(pd - 1))
            delta_md = min(map(lambda a: min(map(lambda y: r_rows[a][y] / nu_m[y], range(pm))), range(pd)))
            self.assertEqual(delta_md, Fraction(0))

        tuple(map(_check_sb, specs))

    def test_fam105_ast_hygiene_and_apaf_watermark(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertLess(len(src.splitlines()), 350)
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        nodes = tuple(ast.walk(ast.parse(src, filename=str(_SELF_PATH))))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())


# APAF Bioinformatics | test_disjoint_multistep_doeblin_models.py | Approved | 2026-12-27
