"""Dual-interpreter zero-loop oracle tests for Lean 4 theorems #618 and #619.

Verifies exact alignment between the Lean 4 formalisations (`ModQCollatzQuotientIsomorphismBase`,
`BruhatTitsPgl2AndHashimotoBarrierCore`, `OrientedMatroidFullAdderSignBase`, and
`OrientedMatroidBlandMintyBarrierCore`) and the Python reference primitives in `wall1_lab`.

Strictly zero-loop (zero `for`/`while`, zero comprehensions/generators), Python 3.9.6-safe.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import product
import pathlib
import sys
import unittest
from typing import Tuple

_TOOLS_DIR = pathlib.Path(__file__).resolve().parent.parent
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

from collatz_cbr.wall1_lab.bruhat_tits_ops import (  # noqa: E402
    bt_commutator_audit,
    pgl2_mul,
    syracuse_pgl2_matrix,
)
from collatz_cbr.wall1_lab.ihara_hashimoto_ops import (  # noqa: E402
    build_modq_collatz_digraph,
    directed_hashimoto_traces_exact,
    verify_debruijn_parity_isomorphism,
    verify_phi_c_digraph_isomorphism,
)
from collatz_cbr.wall1_lab.oriented_matroid_ops import (  # noqa: E402
    build_compact_carry_ballot_arrangement,
)

Mat2 = Tuple[Tuple[Fraction, Fraction], Tuple[Fraction, Fraction]]


def _diag_c(c_val: Fraction) -> Mat2:
    return ((c_val, Fraction(0)), (Fraction(0), Fraction(1)))


def _word_mat(a_val: int, c_val: int, vs: Tuple[int, ...]) -> Mat2:
    ident: Mat2 = ((Fraction(1), Fraction(0)), (Fraction(0), Fraction(1)))
    return reduce(
        lambda acc, v: pgl2_mul(acc, syracuse_pgl2_matrix(a_val, c_val, v)),
        vs,
        ident,
    )


def _parity_vec_lean(a_val: int, c_val: int, k_bits: int, x_val: int) -> int:
    def _rec(rem: int, cur: int) -> int:
        if rem == 0:
            return 0
        bit = cur % 2
        nxt = (a_val * cur + c_val) // 2 if bit == 1 else cur // 2
        return (1 << (rem - 1) if bit == 1 else 0) + _rec(rem - 1, nxt)

    return _rec(k_bits, x_val)


def _real_sign(x_val: Fraction) -> int:
    if x_val > 0:
        return 1
    if x_val < 0:
        return -1
    return 0


def _sign_orthogonal(xs: Tuple[int, ...], ys: Tuple[int, ...]) -> bool:
    prods = tuple(map(lambda xy: xy[0] * xy[1], zip(xs, ys)))
    return all(map(lambda p: p == 0, prods)) or (
        any(map(lambda p: p > 0, prods)) and any(map(lambda p: p < 0, prods))
    )


def _full_adder_hull_ok(a: int, b: int, k: int, s: int, kp: int) -> bool:
    return (
        0 <= s <= 1
        and 0 <= kp <= 1
        and a + b + k == s + 2 * kp
        and kp <= a + b
        and kp <= a + k
        and kp <= b + k
        and a + b - 1 <= kp
        and a + k - 1 <= kp
        and b + k - 1 <= kp
    )


def _full_adder_sign_abs_ok(a: int, b: int, k: int, s: int, kp: int) -> bool:
    row_sign = (1, 1, 1, -1, -1)
    vec_sign = tuple(map(lambda v: _real_sign(Fraction(v)), (a, b, k, s, kp)))
    return (
        0 <= s <= 1
        and 0 <= kp <= 1
        and _sign_orthogonal(row_sign, vec_sign)
        and kp <= a + b
        and kp <= a + k
        and kp <= b + k
        and a + b - 1 <= kp
        and a + k - 1 <= kp
        and b + k - 1 <= kp
    )


class TestLean618And619Oracles(unittest.TestCase):
    """Exact pure-stdlib & wall1_lab cross-checks for Lean 4 theorems #618 and #619."""

    def test_lean618_phi_c_iso_and_hashimoto_traces(self) -> None:
        cases = (
            (5, (-1, 2, 3, 4, 7)),
            (6, (-1, 5, 7, 17)),
            (7, (-1, 5, 17, -23)),
            (8, (-1, 5, 7, 17, -23)),
            (9, (-1, 5, 7, 17, -23)),
            (10, (-1, 3, 7, 9)),
            (12, (-1, 5, 7, 11)),
            (16, (-1, 5, 7, 17, -23)),
        )

        def _chk_q(q_cs: Tuple[int, Tuple[int, ...]]) -> None:
            q, cs = q_cs
            tr1 = directed_hashimoto_traces_exact(build_modq_collatz_digraph(3, 1, q), k_max=6)

            def _chk_c(c_val: int) -> None:
                self.assertTrue(verify_phi_c_digraph_isomorphism(3, c_val, q))
                trc = directed_hashimoto_traces_exact(build_modq_collatz_digraph(3, c_val, q), k_max=6)
                self.assertEqual(trc, tr1)

            tuple(map(_chk_c, cs))

        tuple(map(_chk_q, cases))

        def _chk_sharp(q: int) -> None:
            tr1 = directed_hashimoto_traces_exact(build_modq_collatz_digraph(3, 1, q), k_max=2)
            trq = directed_hashimoto_traces_exact(build_modq_collatz_digraph(3, q, q), k_max=2)
            self.assertEqual(tr1[1], 2)
            self.assertEqual(trq[1], 4)

        tuple(map(_chk_sharp, (3, 5, 7, 9, 15)))

    def test_lean618_debruijn_parity_iso(self) -> None:
        ac_pairs = ((3, 1), (3, -1), (3, 5), (5, 1), (3, -23))

        def _chk_one(args: Tuple[Tuple[int, int], int]) -> None:
            (a_val, c_val), n_bits = args
            self.assertTrue(verify_debruijn_parity_isomorphism(a_val, c_val, n_bits))
            q = 1 << n_bits
            vals = tuple(map(lambda x: _parity_vec_lean(a_val, c_val, n_bits, x), range(q)))
            self.assertEqual(len(set(vals)), q)
            self.assertTrue(all(map(lambda v: 0 <= v < q, vals)))

        tuple(map(_chk_one, product(ac_pairs, (1, 2, 3, 4))))

    def test_lean618_pgl2_conjugacy_and_commutator(self) -> None:
        words = ((), (1,), (2, 1, 3), (1, 1, 2, 4, 1))
        cs = (-23, -1, 5, 9, 17)

        def _chk_conj(args: Tuple[Tuple[int, ...], int]) -> None:
            vs, c_val = args
            w1 = _word_mat(3, 1, vs)
            wc = _word_mat(3, c_val, vs)
            conj = pgl2_mul(pgl2_mul(_diag_c(Fraction(1, c_val)), wc), _diag_c(Fraction(c_val)))
            self.assertEqual(conj, w1)
            self.assertEqual(wc[0][0], Fraction(3 ** len(vs)))
            self.assertEqual(wc[1][0], Fraction(0))
            self.assertEqual(wc[1][1], Fraction(2 ** sum(vs)))

        tuple(map(_chk_conj, product(words, cs)))

        def _chk_comm(args: Tuple[int, int, int]) -> None:
            c_val, v1, v2 = args
            res = bt_commutator_audit(3, c_val, v1, v2)
            self.assertEqual(res["comm_viols"], 0)
            self.assertTrue(res["upper_right_matches"])

        tuple(map(_chk_comm, ((1, 1, 2), (-1, 2, 5), (5, 3, 3), (17, 1, 4))))

    def test_lean619_full_adder_sign_collapse(self) -> None:
        def _chk_valid(abk: Tuple[int, int, int]) -> None:
            a, b, k = abk
            s = (a + b + k) % 2
            kp = (a + b + k) // 2
            self.assertTrue(_full_adder_hull_ok(a, b, k, s, kp))
            self.assertTrue(_full_adder_sign_abs_ok(a, b, k, s, kp))

        tuple(map(_chk_valid, product((0, 1), repeat=3)))
        self.assertTrue(_full_adder_sign_abs_ok(1, 1, 1, 0, 1))
        self.assertFalse(_full_adder_hull_ok(1, 1, 1, 0, 1))
        self.assertTrue(_full_adder_sign_abs_ok(1, 1, 0, 1, 1))
        self.assertFalse(_full_adder_hull_ok(1, 1, 0, 1, 1))

    def test_lean619_reorientation_and_config1a_mod8(self) -> None:
        ref = build_compact_carry_ballot_arrangement(3, 1, 4, 7)

        def _chk_same(ac: Tuple[int, int]) -> None:
            a_val, c_val = ac
            cur = build_compact_carry_ballot_arrangement(a_val, c_val, 4, 7)
            self.assertEqual(cur["c_in"], 1)
            self.assertEqual(cur["d_hi_bit"], 0)
            self.assertEqual(cur["cfg1a_n_bases"], ref["cfg1a_n_bases"])
            self.assertEqual(cur["cfg1a_gp"], ref["cfg1a_gp"])
            self.assertEqual(cur["cfg1a_n_circuits"], ref["cfg1a_n_circuits"])
            self.assertEqual(cur["cfg1a_n_cocircuits"], ref["cfg1a_n_cocircuits"])
            self.assertEqual(cur["cfg1a_reorient_viols"], 0)
            self.assertEqual(cur["gp_axiom_viols"], 0)
            self.assertEqual(cur["ortho_viols"], 0)

        tuple(map(_chk_same, ((3, 1), (3, 9), (3, 17), (5, 1))))
        neg = build_compact_carry_ballot_arrangement(3, -1, 4, 7)
        self.assertEqual(neg["c_in"], 0)
        self.assertNotEqual(neg["c_in"], ref["c_in"])


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean618_619_oracles.py | Approved | 2026-12-22
