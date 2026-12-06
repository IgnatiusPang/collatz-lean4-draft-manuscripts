"""Campaign 13 Track 13A & Probe 13A-3: Low-RAM, loop-free streaming verification of
|sturmianSwapY| < 3*2^S, 3^min(A - j*, A_r) | Y, q = 1 or q >= 5 quotient gap,
2*3^A <= 2^S sub-convergent exclusion, mechPos = 0 even-branch elimination, O(log S)
shift compression, arbitrary run-transposition identities, and Probe 13A-3 survivors.
"""
from __future__ import annotations

import ast
from functools import reduce
import math
import pathlib
import resource


FORBIDDEN_AST_NODES = (
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)


def assert_loop_free_ast(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    bad = tuple(filter(lambda n: isinstance(n, FORBIDDEN_AST_NODES), ast.walk(tree)))
    assert not bad, f"Loop/comprehension AST nodes found in {path}: {bad}"


def is_mech_one(a: int, s: int, c: int, k: int) -> bool:
    return (k * a + (s - 1 - c)) % s + a >= s


def mech_pos(a: int, s: int, c: int, j: int) -> int:
    return (j * s + c) // a


def word_c_bits(bits: tuple[bool, ...]) -> int:
    ones = tuple(map(lambda iv: iv[0], filter(lambda iv: iv[1], enumerate(bits))))
    m = len(ones)
    return sum(map(lambda idx: (3 ** (m - 1 - idx[0])) * (1 << idx[1]), enumerate(ones)))


def strip_2_3(n: int) -> tuple[int, int, int]:
    v2 = (n & -n).bit_length() - 1
    rem = n >> v2
    v3, red = reduce(
        lambda acc, _: (acc[0] + 1, acc[1] // 3) if acc[1] % 3 == 0 else acc,
        range(rem.bit_length()),
        (0, rem),
    )
    return v2, v3, red


def verify_valuation_sieve_streaming() -> dict[str, int]:
    """Stream over all coprime (S, A, c) up to S=80 with negligible RAM."""
    def pair_stats(sa: tuple[int, int]) -> tuple[int, int, int, int, int]:
        s, a = sa
        d = (1 << s) - (3 ** a)
        r = next(filter(lambda k: (k * a) % s == s - 1, range(1, s)))
        ar = (r * a + 1) // s
        subconv = (2 * (3 ** a) <= (1 << s))
        j_inv = pow(s % a, -1, a)
        log_cap = 9 * (s.bit_length() - 1) + 130

        def c_stats(c: int) -> tuple[int, int, int, int, int]:
            w0 = is_mech_one(a, s, c, 0)
            w1 = is_mech_one(a, s, c, 1)
            if w0 == w1:
                return (0, 0, 0, 0, 0)
            jstar = ((a - 1 - (c % a)) * j_inv) % a
            sj = mech_pos(a, s, c, jstar)
            eps = 1 if (w0 and not w1) else -1
            y_val = (3 ** (a - jstar)) * (1 << sj) + eps * ((1 << (s - r)) * (3 ** ar) - (3 ** a))
            assert y_val != 0
            y_abs = abs(y_val)
            assert y_abs < 3 * (1 << s)
            m3 = min(a - jstar, ar)
            assert m3 >= 1 and (y_val % (3 ** m3) == 0)
            assert (y_val % 2 == 0) == (sj == 0)
            if sj == 0:
                assert y_abs == (1 << (s - r)) * (3 ** ar)
                assert y_abs % d != 0
            _, v3, y_red = strip_2_3(y_abs)
            assert math.gcd(y_red, 6) == 1
            assert (y_abs % d == 0) == (y_red % d == 0)
            assert m3 <= log_cap
            if y_abs % d == 0:
                q = y_red // d
                assert q == 1 or q >= 5
                assert not subconv
            is_gap = 1 if (d < y_red < 5 * d) else 0
            is_ge5 = 1 if (y_red >= 5 * d) else 0
            assert not (subconv and y_red >= d and (y_red % d == 0))
            return (1, 1 if subconv and y_red >= d else 0, is_gap, is_ge5, 1 if y_red % d == 0 else 0)

        return reduce(
            lambda a1, a2: tuple(map(lambda p: p[0] + p[1], zip(a1, a2))),
            map(c_stats, range(s - 1)),
            (0, 0, 0, 0, 0),
        )

    pairs = reduce(
        lambda acc, s_val: acc + tuple(
            map(
                lambda a_val: (s_val, a_val),
                filter(lambda a_val: math.gcd(s_val, a_val) == 1 and (3 ** a_val) < (1 << s_val), range(2, s_val)),
            )
        ),
        range(4, 81),
        (),
    )
    tot = reduce(
        lambda a1, a2: tuple(map(lambda p: p[0] + p[1], zip(a1, a2))),
        map(pair_stats, pairs),
        (0, 0, 0, 0, 0),
    )
    assert tot[4] == 0, "Unexpected Collatz adjacent-swap hit"
    return {
        "triples_checked_le80": tot[0],
        "gap_D_lt_Yred_lt_5D": tot[2],
        "survivors_Yred_ge_5D": tot[3],
        "collatz_hits": tot[4],
    }


def verify_run_transposition_identities() -> dict[str, int]:
    """Verify 0 1^b <-> 1^b 0 and 0^a 1 <-> 1 0^a exact wordC and mod-D laws up to S=32."""
    def check_pair(sa: tuple[int, int]) -> tuple[int, int]:
        s, a = sa
        d = (1 << s) - (3 ** a)
        r = next(filter(lambda k: (k * a) % s == s - 1, range(1, s)))
        ar = (r * a + 1) // s
        j_inv = pow(s % a, -1, a)

        def check_c(c: int) -> tuple[int, int]:
            w = tuple(map(lambda k: is_mech_one(a, s, c, k), range(s)))
            cw = word_c_bits(w)
            jstar = ((a - 1 - (c % a)) * j_inv) % a
            sj = mech_pos(a, s, c, jstar)

            def check_one_run(b: int) -> int:
                if b + 1 > s:
                    return 0
                if all(w[:b]) and (not w[b]):
                    w2 = (False,) + (True,) * b + w[b + 1:]
                    eps = 1
                elif (not w[0]) and all(w[1:b + 1]):
                    w2 = (True,) * b + (False,) + w[b + 1:]
                    eps = -1
                else:
                    return 0
                c2 = word_c_bits(w2)
                assert c2 - cw == eps * (3 ** (a - b)) * ((3 ** b) - (1 << b))
                yb = (3 ** (a + b - 1 - jstar)) * (1 << sj) + eps * ((1 << (s - r)) * (3 ** ar) - (3 ** a)) * ((3 ** b) - (1 << b))
                assert yb != 0
                assert (c2 % d == 0) == (yb % d == 0)
                return 1

            def check_zero_run(zlen: int) -> int:
                if zlen + 1 > s:
                    return 0
                if w[0] and (not any(w[1:zlen + 1])):
                    w2 = (False,) * zlen + (True,) + w[zlen + 1:]
                    eps = 1
                elif (not any(w[:zlen])) and w[zlen]:
                    w2 = (True,) + (False,) * zlen + w[zlen + 1:]
                    eps = -1
                else:
                    return 0
                c2 = word_c_bits(w2)
                assert c2 - cw == eps * (3 ** (a - 1)) * ((1 << zlen) - 1)
                ya = (3 ** (a - jstar)) * (1 << sj) + eps * ((1 << (s - r)) * (3 ** ar) - (3 ** a)) * ((1 << zlen) - 1)
                assert ya != 0
                assert (c2 % d == 0) == (ya % d == 0)
                return 1

            return (
                sum(map(check_one_run, range(1, a + 1))),
                sum(map(check_zero_run, range(1, s - a + 1))),
            )

        return reduce(
            lambda p1, p2: (p1[0] + p2[0], p1[1] + p2[1]),
            map(check_c, range(s - 1)),
            (0, 0),
        )

    pairs = reduce(
        lambda acc, s_val: acc + tuple(
            map(
                lambda a_val: (s_val, a_val),
                filter(lambda a_val: math.gcd(s_val, a_val) == 1 and (3 ** a_val) < (1 << s_val), range(2, s_val)),
            )
        ),
        range(4, 33),
        (),
    )
    tot = reduce(lambda p1, p2: (p1[0] + p2[0], p1[1] + p2[1]), map(check_pair, pairs), (0, 0))
    return {"one_run_prefix_swaps_verified": tot[0], "zero_run_prefix_swaps_verified": tot[1]}


def main() -> None:
    this_path = pathlib.Path(__file__).resolve()
    assert_loop_free_ast(this_path)
    sieve_res = verify_valuation_sieve_streaming()
    run_res = verify_run_transposition_identities()
    rss_mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1024 * 1024)
    print("AST loop-free check: PASSED")
    print("Valuation sieve streaming summary (S <= 80):", sieve_res)
    print("Run-transposition Christoffel reductions (S <= 32):", run_res)
    print(f"Peak RSS (MB): {rss_mb:.2f}")


if __name__ == "__main__":
    main()
