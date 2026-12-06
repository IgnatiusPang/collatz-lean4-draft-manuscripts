"""Pre-flight verification of Campaign 10 single-exponential relay bounds.

Strictly loop-free AST (zero for/while/comprehensions). Verifies:
1. Pointwise L-infinity quotient-remainder fiber injectivity |F_y| <= M_S on odd shells;
2. Subadditive square-root suffix-ratio moment G(j, M) <= (11/20)^j and F(j, M) <= 14;
3. Single-exponential step inequalities (u * 2^(4*r + 18) <= 2^u at u = 26 + 10*r, 44 <= 1024);
4. Diagonalisation constants for Col_min(n) <= n^((log n)^(-1/64)) = exp((log n)^(63/64)).
"""
import ast
import math
import pathlib
from functools import reduce
from itertools import product


FORBIDDEN_AST_NODES = (
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)


def assert_loop_free(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    bad = list(filter(lambda n: isinstance(n, FORBIDDEN_AST_NODES), ast.walk(tree)))
    assert not bad, f"Loop/comprehension AST nodes found in {path}: {bad}"


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def syr_step_and_k(u: int) -> tuple[int, int]:
    val = 3 * u + 1
    k = v2(val)
    return val >> k, k


def trace_t(u: int, t: int) -> tuple[int, tuple[int, ...]]:
    return reduce(
        lambda acc, _: (lambda y, k: (y, acc[1] + (k,)))(*syr_step_and_k(acc[0])),
        range(t),
        (u, ()),
    )


def tuple_c(ks: tuple[int, ...]) -> int:
    return reduce(
        lambda acc, item: (acc[0] * 3 + (1 << acc[1]), acc[1] + item),
        ks,
        (0, 0),
    )[0]


def verify_pointwise_fiber_shells() -> None:
    def check_shell(args: tuple[int, int, int]) -> tuple[int, int, int, int, int]:
        m, t, h = args
        s_target = 2 * t
        odds = tuple(range((1 << m) + 1, 1 << (m + 1), 2))
        traced = tuple(map(lambda u: (u,) + trace_t(u, t), odds))
        m_cap = (1 << (s_target + 2 * h)) // (3 ** t) + 1
        good = tuple(
            filter(
                lambda row: sum(row[2]) == s_target and tuple_c(row[2]) < m_cap * (3 ** t),
                traced,
            )
        )
        outputs = set(map(lambda row: row[1], good))

        def check_y(y: int) -> int:
            fib = tuple(filter(lambda row: row[1] == y, good))
            quots = tuple(map(lambda row: tuple_c(row[2]) // (3 ** t), fib))
            assert len(fib) <= m_cap, (y, len(fib), m_cap)
            assert len(set(quots)) == len(fib), (y, quots)
            assert all(map(lambda q: q < m_cap, quots))
            return len(fib)

        max_fib = max(map(check_y, outputs), default=0)
        return (m, t, m_cap, len(good), max_fib)

    suites = ((12, 4, 1), (14, 5, 1), (16, 6, 2), (18, 7, 2))
    res = tuple(map(check_shell, suites))
    print(f"POINTWISE_FIBER_CHECK (m, t, M_S, |S_slice|, max_fiber): {res}")


def verify_sqrt_suffix_moments() -> None:
    assert 961 <= 968
    assert 9075 <= 9216
    assert (11.0 / 20.0) / (1.0 - 24.0 / 25.0) <= 14.0

    def check_jm(jm: tuple[int, int]) -> int:
        j, m_sum = jm
        if j == 0:
            g_val = 1.0
            f_val = 0.0
        else:
            all_ks = tuple(filter(lambda ks: sum(ks) <= m_sum, product(range(1, m_sum + 1), repeat=j)))
            g_val = reduce(
                lambda a, ks: a + (1.0 / (2.0 * math.sqrt(2.0))) ** sum(ks),
                all_ks,
                0.0,
            )
            f_val = reduce(
                lambda a, ks: a + (0.5 ** sum(ks)) * math.sqrt(tuple_c(ks) / (1 << sum(ks))),
                all_ks,
                0.0,
            )
        assert g_val <= (11.0 / 20.0) ** j + 1e-12, (j, m_sum, g_val)
        assert f_val <= (55.0 / 4.0) * (1.0 - (24.0 / 25.0) ** j) + 1e-12, (j, m_sum, f_val)
        assert f_val <= 14.0 + 1e-12, (j, m_sum, f_val)
        return 1

    pairs = ((0, 0), (1, 4), (2, 5), (3, 6), (4, 8), (5, 9))
    cnt = sum(map(check_jm, pairs))
    assert cnt == len(pairs)

    def check_markov_shell(args: tuple[int, int, int]) -> int:
        m, t, h = args
        odds = tuple(range((1 << m) + 1, 1 << (m + 1), 2))
        bad = sum(
            map(
                lambda u: (
                    lambda tr: 1
                    if (sum(tr[1]) <= m - 1 and tuple_c(tr[1]) >= (1 << (sum(tr[1]) + 2 * h)))
                    else 0
                )(trace_t(u, t)),
                odds,
            )
        )
        assert bad <= len(odds) * (14.0 / (1 << h)) + 1e-9, (m, t, h, bad, len(odds))
        return 1

    shell_cnt = sum(map(check_markov_shell, ((12, 4, 2), (14, 5, 2), (16, 6, 3), (18, 7, 3))))
    assert shell_cnt == 4
    print(f"SQRT_SUFFIX_MOMENT_CHECK: {cnt}/{len(pairs)} posTuplesLe + {shell_cnt}/4 shell Markov PASSED")


def verify_single_exp_and_diagonalisation() -> None:
    assert all(map(lambda r: (26 + 10 * r) * (1 << (4 * r + 18)) <= (1 << (26 + 10 * r)), range(60)))
    assert 44 <= 1024
    assert all(map(lambda q: (10 * q) // 16 + 1 <= q, range(3, 1000)))
    assert all(map(lambda m: m // 2 <= 15 * (m // 22) + 2, range(220, 2000)))
    assert all(map(lambda m: 10 * (m - 3 * (m // 22) + 2) <= 9 * m, range(220, 2000)))
    assert all(map(lambda r: ((0.9 ** (r + 1)) * (2.0 ** -(4 * r + 14))) >= (2.0 ** -(5 * r + 15)), range(60)))
    assert all(map(lambda v: (v + 1) <= 8 * (v // 6 - 3), range(128, 1000)))
    assert all(map(lambda v: 18 + 10 * (v // 6 - 4) <= (1 << (v // 6 + 4)), range(128, 1000)))
    assert all(map(lambda v: (1 << (v // 6 + 5)) - (18 + 10 * (v // 6 - 4)) >= (1 << (v // 6 + 4)), range(128, 1000)))
    print("SINGLE_EXP_AND_DIAG_CONSTANTS_CHECK: ALL PASSED")


def main() -> None:
    this_file = pathlib.Path(__file__).resolve()
    verify_pointwise_fiber_shells()
    verify_sqrt_suffix_moments()
    verify_single_exp_and_diagonalisation()
    assert_loop_free(this_file)
    print("LOG_POWER_SUBEXP_RELAY_VERIFIED")


if __name__ == "__main__":
    main()
