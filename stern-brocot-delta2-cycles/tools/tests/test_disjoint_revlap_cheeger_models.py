"""Dual-interpreter exact `Fraction` parity tests for `SB #710` / `DE-0543`."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from pathlib import Path
from typing import Dict, FrozenSet, Tuple
import unittest

from . import TOOLS_DIR

_SELF_PATH = Path(TOOLS_DIR) / "tests" / "test_disjoint_revlap_cheeger_models.py"
_FracVec = Tuple[Fraction, ...]
_FracMat = Tuple[_FracVec, ...]


def _pow_int(base: int, exp: int) -> int:
    return reduce(lambda acc, _i: acc * base, range(exp), 1)


def _pow2_cycle(mod: int, length: int) -> Tuple[int, ...]:
    return reduce(lambda acc, _i: acc + ((acc[-1] * 2) % mod,), range(length - 1), (1,))


def _mat_mul(a: _FracMat, b: _FracMat) -> _FracMat:
    n, m, k_len = len(a), len(b[0]), len(b)
    return tuple(
        map(
            lambda i: tuple(
                map(
                    lambda j: reduce(lambda s, t: s + a[i][t] * b[t][j], range(k_len), Fraction(0)),
                    range(m),
                )
            ),
            range(n),
        )
    )


def _mat_pow(mat: _FracMat, exp: int) -> _FracMat:
    return reduce(lambda acc, _i: _mat_mul(acc, mat), range(exp - 1), mat)


def _mat_vec(mat: _FracMat, vec: _FracVec) -> _FracVec:
    return tuple(
        map(
            lambda row: reduce(lambda s, iv: s + row[iv[0]] * iv[1], enumerate(vec), Fraction(0)),
            mat,
        )
    )


def _build_syracuse(p: int, m: int, alpha_int: int) -> Tuple[Tuple[int, ...], _FracVec, _FracMat]:
    pm = _pow_int(p, m)
    d_m = (p - 1) * _pow_int(p, m - 1)
    q = Fraction(1, _pow_int(2, alpha_int))
    states = _pow2_cycle(pm, d_m)
    pos_of = dict(map(lambda item: (item[1], item[0]), enumerate(states)))
    norm = (Fraction(1) - q) / (Fraction(1) - (q ** d_m))
    w_lut = tuple(map(lambda k: norm * (q ** (k - 1)), range(1, d_m + 1)))

    def _row(x: int) -> _FracVec:
        bp = pos_of[(p * x + 1) % pm]
        return tuple(map(lambda j: w_lut[((bp - j) % d_m or d_m) - 1], range(d_m)))

    def _nu_rec(lvl: int) -> Dict[int, Fraction]:
        pl = _pow_int(p, lvl)
        dl = (p - 1) * _pow_int(p, lvl - 1)
        cyc_l = _pow2_cycle(pl, dl)
        den = Fraction(1) - (q ** dl)
        w_pows = tuple(map(lambda r: q ** r, range(dl)))
        if lvl == 1:
            ems1 = dict(map(lambda u: (u, (Fraction(1) - q) if ((2 * u - 1) % p == 0) else Fraction(0)), cyc_l))
            return dict(
                map(
                    lambda pos: (
                        cyc_l[pos],
                        reduce(lambda acc, r: acc + w_pows[r] * ems1[cyc_l[(pos + r) % dl]], range(dl), Fraction(0)) / den,
                    ),
                    range(dl),
                )
            )
        prev = _nu_rec(lvl - 1)
        pm_prev = pl // p

        def _em(u: int) -> Fraction:
            rem = (2 * u - 1) % pl
            if rem % p != 0:
                return Fraction(0)
            v = (rem // p) % pm_prev
            return (Fraction(1) - q) * prev[v] if v % p != 0 else Fraction(0)

        ems = dict(map(lambda u: (u, _em(u)), cyc_l))
        return dict(
            map(
                lambda pos: (
                    cyc_l[pos],
                    reduce(lambda acc, r: acc + w_pows[r] * ems[cyc_l[(pos + r) % dl]], range(dl), Fraction(0)) / den,
                ),
                range(dl),
            )
        )

    nu_map = _nu_rec(m)
    return states, tuple(map(lambda u: nu_map[u], states)), tuple(map(_row, states))


def _build_sb677(p: int, m: int, mode: str) -> Tuple[Tuple[int, ...], _FracVec, _FracMat]:
    c_bad = Fraction(1, 100)
    w_hi = (Fraction(p) - c_bad) / Fraction(p - 1)
    if mode == "det1":
        base_row = (c_bad / Fraction(p),) + tuple(map(lambda _d: w_hi / Fraction(p), range(1, p)))
        q_m = tuple(map(lambda _a: base_row, range(p)))
        pi_vec = base_row
    else:
        q_m = tuple(
            map(
                lambda a: tuple(
                    map(lambda d: (c_bad / Fraction(p)) if d == ((a + 1) % p) else (w_hi / Fraction(p)), range(p))
                ),
                range(p),
            )
        )
        pi_vec = tuple(map(lambda _d: Fraction(1, p), range(p)))

    def _build(lvl: int) -> Tuple[_FracVec, _FracMat]:
        if lvl == 1:
            return pi_vec, (pi_vec,)
        nu_prev, _ = _build(lvl - 1)
        q_rows = tuple(map(lambda v: q_m[v % p], range(len(nu_prev))))
        nu_cur = reduce(
            lambda acc, v: acc + tuple(map(lambda d: nu_prev[v] * q_rows[v][d], range(p))),
            range(len(nu_prev)),
            (),
        )
        return nu_cur, q_rows

    nu_vec, q_dig = _build(m)
    pm = _pow_int(p, m)
    pm1 = pm // p
    states = tuple(range(pm))
    q_mat = tuple(
        map(
            lambda x: tuple(
                map(
                    lambda y: q_dig[x % pm1][y - p * (x % pm1)] if p * (x % pm1) <= y < p * (x % pm1) + p else Fraction(0),
                    range(pm),
                )
            ),
            states,
        )
    )
    return states, nu_vec, q_mat


def _adjoint(nu: _FracVec, q_mat: _FracMat) -> _FracMat:
    n = len(nu)
    return tuple(map(lambda y: tuple(map(lambda x: (nu[x] / nu[y]) * q_mat[x][y], range(n))), range(n)))


def _cheeger_conductance(nu: _FracVec, mat: _FracMat, s_set: FrozenSet[int]) -> Fraction:
    n = len(nu)
    nu_s = reduce(lambda s, i: s + nu[i], s_set, Fraction(0))
    leave = reduce(
        lambda s, i: s + nu[i] * reduce(lambda t, j: t + (mat[i][j] if j not in s_set else Fraction(0)), range(n), Fraction(0)),
        s_set,
        Fraction(0),
    )
    return leave / nu_s


class TestDisjointRevlapCheegerModels(unittest.TestCase):
    """Exact `Fraction` parity tests for `SB #710` / `DE-0543`."""

    def _assert_chain_identities(
        self,
        p: int,
        m: int,
        states: Tuple[int, ...],
        nu: _FracVec,
        q_mat: _FracMat,
        expect_nilpotent: bool,
    ) -> _FracMat:
        n = len(states)
        pm1 = _pow_int(p, m - 1)
        # 1. Q_M row sums == 1 and non-negative.
        tuple(map(lambda r: self.assertEqual(reduce(lambda s, x: s + x, r, Fraction(0)), Fraction(1)), q_mat))
        self.assertTrue(all(map(lambda r: all(map(lambda x: x >= 0, r)), q_mat)))

        # 2. Fibre invariance: Q_M(x, y) == Q_M(x mod p^{M-1}, y).
        by_mod: Dict[int, Tuple[int, ...]] = reduce(
            lambda d, item: {**d, item[1] % pm1: d.get(item[1] % pm1, ()) + (item[0],)},
            enumerate(states),
            {},
        )
        tuple(
            map(
                lambda grp: tuple(map(lambda idx: self.assertEqual(q_mat[idx], q_mat[grp[0]]), grp[1:])),
                by_mod.values(),
            )
        )

        # 3. Unique stationarity nu_M Q_M == nu_M and sum(nu_M) == 1.
        self.assertEqual(reduce(lambda s, x: s + x, nu, Fraction(0)), Fraction(1))
        self.assertTrue(all(map(lambda x: x > 0, nu)))
        tuple(
            map(
                lambda j: self.assertEqual(
                    reduce(lambda s, i: s + nu[i] * q_mat[i][j], range(n), Fraction(0)),
                    nu[j],
                ),
                range(n),
            )
        )

        # 4. M-step rank-1 nilpotency Q_M^M == 1 * nu_M^T when expected.
        if expect_nilpotent:
            q_pow_m = _mat_pow(q_mat, m)
            tuple(map(lambda row: self.assertEqual(row, nu), q_pow_m))

        # 5. nu_M-adjoint Q_M^* and reversible kernel K_M = Q_M^* Q_M detailed balance.
        q_star = _adjoint(nu, q_mat)
        tuple(map(lambda r: self.assertEqual(reduce(lambda s, x: s + x, r, Fraction(0)), Fraction(1)), q_star))
        k_mat = _mat_mul(q_star, q_mat)
        tuple(map(lambda r: self.assertEqual(reduce(lambda s, x: s + x, r, Fraction(0)), Fraction(1)), k_mat))
        tuple(
            map(
                lambda i: tuple(
                    map(
                        lambda j: self.assertEqual(nu[i] * k_mat[i][j], nu[j] * k_mat[j][i]),
                        range(i + 1, n),
                    )
                ),
                range(n),
            )
        )

        # 6. Cheeger symmetry Phi_M^*(S) == Phi_M(S) across three proper subsets.
        ordered = sorted(range(n), key=lambda i: nu[i])
        subsets = (
            frozenset((ordered[0],)),
            frozenset(ordered[: max(1, n // 4)]),
            frozenset(ordered[-(max(1, n // 4)) :]),
        )
        tuple(
            map(
                lambda s_set: self.assertEqual(
                    _cheeger_conductance(nu, q_mat, s_set),
                    _cheeger_conductance(nu, q_star, s_set),
                ),
                subsets,
            )
        )

        # 7. Exact L^2(nu_M) identity: ||Q_M^*(y, .)/nu_M - 1||^2 == K_M(y, y)/nu_M(y) - 1.
        def _check_l2(y: int) -> None:
            lhs = reduce(
                lambda s, x: s + nu[x] * ((q_star[y][x] / nu[x] - Fraction(1)) ** 2),
                range(n),
                Fraction(0),
            )
            rhs = (k_mat[y][y] / nu[y]) - Fraction(1)
            self.assertEqual(lhs, rhs)
            self.assertGreaterEqual(rhs, Fraction(0))

        tuple(map(_check_l2, range(n)))
        return k_mat

    def test_sb710_syracuse_chain_identities_p3_p5(self) -> None:
        specs = ((3, 2, 1), (3, 3, 1), (3, 2, 2), (3, 3, 2), (5, 2, 1))

        def _check_syr(spec: Tuple[int, int, int]) -> None:
            p, m, alpha_int = spec
            states, nu, q_mat = _build_syracuse(p, m, alpha_int)
            k_mat = self._assert_chain_identities(p, m, states, nu, q_mat, expect_nilpotent=True)
            # Syracuse K_M is strictly positive everywhere (irreducible, single component -> gap_K > 0).
            self.assertTrue(all(map(lambda r: all(map(lambda x: x > 0, r)), k_mat)))

        tuple(map(_check_syr, specs))

    def test_sb710_sb677_disjoint_fibre_gap_zero_contrast(self) -> None:
        specs = (
            (3, 2, "det1", True),
            (3, 3, "det1", True),
            (5, 2, "det1", True),
            (3, 2, "iid", False),
            (5, 2, "iid", False),
        )

        def _check_sb677(spec: Tuple[int, int, str, bool]) -> None:
            p, m, mode, expect_nilp = spec
            states, nu, q_mat = _build_sb677(p, m, mode)
            k_mat = self._assert_chain_identities(p, m, states, nu, q_mat, expect_nilpotent=expect_nilp)
            n = len(states)
            n_fibres = _pow_int(p, m - 1)
            # Block-diagonal disjoint fibres: K_M 1_{fibre(v)} == 1_{fibre(v)} for all v in 0..p^{M-1}-1.
            def _check_fibre_eigvec(v: int) -> None:
                lo, hi = p * v, p * v + p
                vec = tuple(map(lambda i: Fraction(1) if lo <= i < hi else Fraction(0), range(n)))
                self.assertEqual(_mat_vec(k_mat, vec), vec)

            tuple(map(_check_fibre_eigvec, range(n_fibres)))
            # Off-block entries of K_M vanish identically, proving multiplicity(1) >= p^{M-1} >= 2 (gap_K == 0).
            self.assertGreaterEqual(n_fibres, 2)
            tuple(
                map(
                    lambda i: tuple(
                        map(
                            lambda j: self.assertEqual(k_mat[i][j], Fraction(0)) if (i // p) != (j // p) else None,
                            range(n),
                        )
                    ),
                    range(n),
                )
            )
            # Verify Cheeger conductance of a single fibre under K_M is exactly 0.
            self.assertEqual(_cheeger_conductance(nu, k_mat, frozenset(range(p))), Fraction(0))

        tuple(map(_check_sb677, specs))

    def test_sb710_ast_hygiene_and_apaf_watermark(self) -> None:
        src = _SELF_PATH.read_text(encoding="utf-8")
        self.assertLess(len(src.splitlines()), 360)
        self.assertNotIn("\u2014", src)
        self.assertIn(f"# APAF Bioinformatics | {_SELF_PATH.name} | Approved |", src)
        nodes = tuple(ast.walk(ast.parse(src, filename=str(_SELF_PATH))))
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())
        self.assertEqual(tuple(filter(lambda n: isinstance(n, ast.ClassDef) and n.name.endswith("Analyzer"), nodes)), ())


# APAF Bioinformatics | test_disjoint_revlap_cheeger_models.py | Approved | 2026-12-27
