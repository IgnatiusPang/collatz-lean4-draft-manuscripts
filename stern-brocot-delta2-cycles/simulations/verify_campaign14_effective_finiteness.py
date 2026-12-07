"""Campaign 14 Track 14A Verifier (AST Loop-Free): Dual (2^m2, 3^m3) Valuation Pinch,
Bezout-Pade Effective Finiteness, Catalan Exclusion, & Single-Run Transpositions.

Checks (zero for/while/comprehension AST nodes):
1. Dual (2^m2, 3^m3) pinch on all coprime (S, A, c) with 3^A < 2^S < 2 * 3^A up to S <= 80:
   Y_tilde2 != 0, exact 2^m2 stripping identity, |Y_tilde2| < 4 * 2^(S - m2), and 0 Collatz
   divisibility hits D | Y_tilde2. Explicitly verifies all 9 Campaign 13 survivors satisfy
   |Y_tilde2| < D and D ∤ Y_tilde2.
2. Bezout-Pade threshold inequalities (31^15 < 2 * 30^15 and 15 * 10^55 * (28*420 + 422)^15 < 2^420).
3. Exhaustive verification of abs_pow2_sub_pow3_ne_one_of_four_le (|2^r - 3^k| != 1) for all
   4 <= r <= 120, 0 <= k <= 120, plus r = 3, k = 2 sharpness (|8 - 9| = 1).
4. Single-run 1-run (b in {1..4}) and 0-run (a in {1..4}) transpositions up to S <= 40: exact
   wordC identity, Y_run_tilde2 != 0 (for r >= 4 on 0-runs), dual-pinch bound, and 0 Collatz hits.
"""
from __future__ import annotations

import ast
from functools import reduce
import math
import pathlib
import time


FORBIDDEN_AST_NODES = (
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)

CAMPAIGN13_NINE_SURVIVORS = (
    (8, 5, 2, 1),
    (27, 17, 9, 1),
    (46, 29, 16, 1),
    (65, 41, 23, 1),
    (65, 41, 47, -1),
    (111, 70, 82, 1),
    (111, 70, 56, -1),
    (176, 111, 131, 1),
    (176, 111, 61, -1),
)


def assert_loop_free_ast(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    bad = tuple(filter(lambda n: isinstance(n, FORBIDDEN_AST_NODES), ast.walk(tree)))
    assert not bad, f"Forbidden loop/comprehension AST nodes in {path}: {bad}"


def is_mech_one(a: int, s: int, c: int, k: int) -> bool:
    return (k * a + (s - 1 - c)) % s + a >= s


def mech_pos(a: int, s: int, c: int, j: int) -> int:
    return (j * s + c) // a


def word_c_bits(bits: tuple[bool, ...]) -> int:
    ones = tuple(map(lambda iv: iv[0], filter(lambda iv: iv[1], enumerate(bits))))
    m = len(ones)
    return sum(map(lambda idx: (3 ** (m - 1 - idx[0])) * (1 << idx[1]), enumerate(ones)))


def rot_prefix_right(s: int, length: int, bits: tuple[bool, ...]) -> tuple[bool, ...]:
    return tuple(
        map(
            lambda k: bits[(k + 1) % s] if k < length else (bits[0] if k == length else bits[k]),
            range(s),
        )
    )


def rot_prefix_left(s: int, length: int, bits: tuple[bool, ...]) -> tuple[bool, ...]:
    return tuple(
        map(
            lambda k: bits[length] if k == 0 else (bits[(k - 1) % s] if k <= length else bits[k]),
            range(s),
        )
    )


def verify_dual_pinch_streaming(max_s: int = 80) -> tuple[int, int, int]:
    """Verify dual (2^m2, 3^m3) strip up to S <= max_s for 3^A < 2^S < 2 * 3^A."""
    def s_stats(s: int) -> tuple[int, int, int]:
        a_lo = int(math.ceil(s * math.log(2) / math.log(3))) - 2
        a_hi = int(math.floor(s * math.log(2) / math.log(3))) + 1
        valid_a = tuple(
            filter(
                lambda a: 2 <= a < s and math.gcd(a, s) == 1 and (3 ** a) < (1 << s) < 2 * (3 ** a),
                range(max(2, a_lo), min(s, a_hi) + 1),
            )
        )

        def a_stats(a: int) -> tuple[int, int, int]:
            d = (1 << s) - (3 ** a)
            r = next(filter(lambda k: (k * a) % s == s - 1, range(1, s)))
            ar = (r * a + 1) // s
            j_inv = pow(s % a, -1, a)

            def c_step(c: int) -> tuple[int, int, int]:
                w0 = is_mech_one(a, s, c, 0)
                w1 = is_mech_one(a, s, c, 1)
                if w0 == w1:
                    return (0, 0, 0)
                eps = 1 if (w0 and not w1) else -1
                jstar = ((a - 1 - (c % a)) * j_inv) % a
                sj = mech_pos(a, s, c, jstar)
                m2 = min(sj, s - r)
                y_val = (3 ** (a - jstar)) * (1 << sj) + eps * ((1 << (s - r)) * (3 ** ar) - (3 ** a))
                y_tilde2 = (3 ** (a - jstar)) * (1 << (sj - m2)) + eps * (
                    (1 << (s - r - m2)) * (3 ** ar) - (1 << (s - m2))
                )
                assert y_val - eps * d == (1 << m2) * y_tilde2
                assert y_tilde2 != 0
                assert abs(y_tilde2) < 4 * (1 << (s - m2))
                assert (y_val % d == 0) == (y_tilde2 % d == 0)
                assert y_tilde2 % d != 0
                lt_d = 1 if abs(y_tilde2) < d else 0
                return (1, lt_d, 1 if y_tilde2 % d == 0 else 0)

            return reduce(
                lambda p, q: (p[0] + q[0], p[1] + q[1], p[2] + q[2]),
                map(c_step, range(0, s - 1)),
                (0, 0, 0),
            )

        return reduce(
            lambda p, q: (p[0] + q[0], p[1] + q[1], p[2] + q[2]),
            map(a_stats, valid_a),
            (0, 0, 0),
        )

    return reduce(
        lambda p, q: (p[0] + q[0], p[1] + q[1], p[2] + q[2]),
        map(s_stats, range(3, max_s + 1)),
        (0, 0, 0),
    )


def verify_nine_survivors() -> int:
    def check_one(item: tuple[int, int, int, int]) -> int:
        s, a, c, eps = item
        d = (1 << s) - (3 ** a)
        assert math.gcd(a, s) == 1 and (3 ** a) < (1 << s) < 2 * (3 ** a)
        r = next(filter(lambda k: (k * a) % s == s - 1, range(1, s)))
        ar = (r * a + 1) // s
        jstar = ((a - 1 - (c % a)) * pow(s % a, -1, a)) % a
        sj = mech_pos(a, s, c, jstar)
        m2 = min(sj, s - r)
        y_tilde2 = (3 ** (a - jstar)) * (1 << (sj - m2)) + eps * (
            (1 << (s - r - m2)) * (3 ** ar) - (1 << (s - m2))
        )
        assert y_tilde2 != 0
        assert abs(y_tilde2) < d
        assert y_tilde2 % d != 0
        return 1

    return sum(map(check_one, CAMPAIGN13_NINE_SURVIVORS))


def verify_bezout_pade_and_catalan() -> None:
    assert 31 ** 15 < 2 * (30 ** 15)
    assert 15 * (10 ** 55) * (28 * 420 + 422) ** 15 < (1 << 420)
    assert 15 * (10 ** 55) * (28 * 436 + 428) ** 15 < (1 << 436)
    assert abs((1 << 3) - (3 ** 2)) == 1
    checked = reduce(
        lambda acc, r: acc + len(tuple(filter(lambda k: abs((1 << r) - (3 ** k)) != 1, range(121)))),
        range(4, 121),
        0,
    )
    assert checked == 117 * 121


def verify_single_run_transpositions(max_s: int = 40) -> tuple[int, int]:
    """Verify 1-run (b in 1..4) and 0-run (a in 1..4) transpositions up to S <= max_s."""
    def s_step(s: int) -> tuple[int, int]:
        valid_a = tuple(
            filter(
                lambda a: 2 <= a < s and math.gcd(a, s) == 1 and (3 ** a) < (1 << s) < 2 * (3 ** a),
                range(2, s),
            )
        )

        def a_step(a: int) -> tuple[int, int]:
            d = (1 << s) - (3 ** a)
            r = next(filter(lambda k: (k * a) % s == s - 1, range(1, s)))
            ar = (r * a + 1) // s
            j_inv = pow(s % a, -1, a)

            def check_c(c: int) -> tuple[int, int]:
                wc = tuple(map(lambda k: is_mech_one(a, s, c, k % s), range(s)))
                jstar = ((a - 1 - (c % a)) * j_inv) % a
                sj = mech_pos(a, s, c, jstar)
                m2 = min(sj, s - r)

                def check_b(b: int) -> int:
                    if b > a or b + 1 > s:
                        return 0
                    right_ok = all(map(lambda i: wc[i], range(b))) and (not wc[b])
                    left_ok = (not wc[0]) and all(map(lambda i: wc[i], range(1, b + 1)))
                    if not right_ok and not left_ok:
                        return 0
                    w_rot = rot_prefix_right(s, b, wc) if right_ok else rot_prefix_left(s, b, wc)
                    eps = 1 if right_ok else -1
                    cw = word_c_bits(w_rot)
                    y_run = (3 ** (a + b - 1 - jstar)) * (1 << sj) + eps * (
                        (1 << (s - r)) * (3 ** ar) - (3 ** a)
                    ) * ((3 ** b) - (1 << b))
                    y_t2 = (3 ** (a + b - 1 - jstar)) * (1 << (sj - m2)) + eps * (
                        (1 << (s - r - m2)) * (3 ** ar) - (1 << (s - m2))
                    ) * ((3 ** b) - (1 << b))
                    assert y_run - eps * ((3 ** b) - (1 << b)) * d == (1 << m2) * y_t2
                    assert y_t2 != 0
                    assert abs(y_t2) < 8 * (3 ** b) * (1 << (s - m2))
                    assert (cw % d == 0) == (y_run % d == 0) == (y_t2 % d == 0)
                    assert cw % d != 0
                    return 1

                def check_a(a_len: int) -> int:
                    if a_len + 1 > s:
                        return 0
                    left_ok = wc[0] and all(map(lambda i: not wc[i], range(1, a_len + 1)))
                    right_ok = all(map(lambda i: not wc[i], range(a_len))) and wc[a_len]
                    if not left_ok and not right_ok:
                        return 0
                    w_rot = rot_prefix_left(s, a_len, wc) if left_ok else rot_prefix_right(s, a_len, wc)
                    eps = 1 if left_ok else -1
                    cw = word_c_bits(w_rot)
                    y_run = (3 ** (a - jstar)) * (1 << sj) + eps * (
                        (1 << (s - r)) * (3 ** ar) - (3 ** a)
                    ) * ((1 << a_len) - 1)
                    assert y_run != 0
                    assert (cw % d == 0) == (y_run % d == 0)
                    assert cw % d != 0
                    if r >= 4:
                        y_t2 = (3 ** (a - jstar)) * (1 << (sj - m2)) + eps * (
                            (1 << (s - r - m2)) * (3 ** ar) - (1 << (s - m2))
                        ) * ((1 << a_len) - 1)
                        assert y_run - eps * ((1 << a_len) - 1) * d == (1 << m2) * y_t2
                        assert y_t2 != 0
                        assert abs(y_t2) < 8 * (1 << a_len) * (1 << (s - m2))
                        assert (cw % d == 0) == (y_t2 % d == 0)
                    return 1

                cnt1 = sum(map(check_b, range(1, 5)))
                cnt0 = sum(map(check_a, range(1, 5)))
                return (cnt1, cnt0)

            return reduce(lambda p, q: (p[0] + q[0], p[1] + q[1]), map(check_c, range(0, s - 1)), (0, 0))

        return reduce(lambda p, q: (p[0] + q[0], p[1] + q[1]), map(a_step, valid_a), (0, 0))

    return reduce(lambda p, q: (p[0] + q[0], p[1] + q[1]), map(s_step, range(3, max_s + 1)), (0, 0))


def main() -> None:
    t0 = time.time()
    assert_loop_free_ast(pathlib.Path(__file__).resolve())
    adj_count, lt_d_count, adj_hits = verify_dual_pinch_streaming(80)
    surv_ok = verify_nine_survivors()
    verify_bezout_pade_and_catalan()
    run1_cnt, run0_cnt = verify_single_run_transpositions(40)
    assert adj_count > 0 and adj_hits == 0 and surv_ok == 9
    assert run1_cnt > 0 and run0_cnt > 0
    print(
        f"CAMPAIGN14_TRACK14A_EFFECTIVE_FINITENESS_PASSED: "
        f"adj_triples_S_le_80={adj_count} (lt_D={lt_d_count}, hits={adj_hits}), "
        f"nine_survivors_cleared={surv_ok}/9, "
        f"single_run_checked=(1run:{run1_cnt}, 0run:{run0_cnt}), "
        f"AST=loop_free, elapsed={time.time() - t0:.2f}s"
    )


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign14_effective_finiteness.py | Approved | 2026-12-07
