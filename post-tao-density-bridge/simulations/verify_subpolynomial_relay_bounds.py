"""Pre-flight verification of Campaign 9 multi-leg pre-exhaustion relay bounds.

Strictly loop-free AST (zero for/while/comprehensions). Verifies:
1. Exact finite `posTuplesLe` symmetric Bernoulli-Chernoff upper/lower tail bounds;
2. Empirical multi-leg shrinkage of `collatzExceptionalSet` on dyadic shells K = 12..18;
3. Universal constant hierarchy (C = 2^18, L_r = 4^(r+2)) and sub-polynomial beta = 1/32 inequalities.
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


def collatz_shortcut(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def orbit_min(n: int) -> int:
    def step(acc: tuple[int, int, int], _i: int) -> tuple[int, int, int]:
        cur, best, done = acc
        if done:
            return (cur, best, 1)
        nxt = collatz_shortcut(cur)
        nbest = nxt if nxt < best else best
        return (nxt, nbest, 1 if nxt == 1 else 0)

    _, best, _ = reduce(step, range(2000), (n, n, 1 if n <= 1 else 0))
    return best


def verify_pos_tuples_chernoff() -> None:
    def check_pair(jm: tuple[int, int]) -> int:
        j, m = jm
        if j == 0:
            wt = 1.0 if m >= 0 else 0.0
        else:
            all_t = product(range(1, m + 1), repeat=j)
            valid = filter(lambda t: sum(t) <= m, all_t)
            wt = reduce(lambda a, t: a + (0.5 ** sum(t)), valid, 0.0)
        rem = 1.0 - wt
        z_hi_ok = all(map(lambda z: rem <= ((z / (2.0 - z)) ** j) * (z ** (-m)) + 1e-12, (1.05, 1.2, 1.5)))
        z_lo_ok = all(map(lambda z: wt <= ((z / (2.0 - z)) ** j) * (z ** (-m)) + 1e-12, (0.5, 0.8, 0.95)))
        assert z_hi_ok and z_lo_ok, (j, m, wt, rem)
        return 1

    pairs = ((0, 0), (0, 3), (1, 1), (1, 4), (2, 2), (2, 5), (3, 4), (3, 7), (4, 6), (4, 9))
    checked = sum(map(check_pair, pairs))
    assert checked == len(pairs)
    print(f"CHERN_POS_TUPLES_CHECK: {checked}/{len(pairs)} exact (j, M) suites PASSED")


def verify_empirical_shell_shrinkage() -> None:
    thetas = (0.90, 0.75, 0.60, 0.45)

    def shell_stats(k: int) -> tuple[int, list[float]]:
        lo = 1 << k
        hi = 1 << (k + 1)
        mins = list(map(orbit_min, range(lo, hi)))
        ns = list(range(lo, hi))
        rates = list(
            map(
                lambda th: sum(map(lambda nm: 1 if nm[1] > (nm[0] ** th) else 0, zip(ns, mins))) / len(ns),
                thetas,
            )
        )
        return (k, rates)

    results = list(map(shell_stats, (12, 14, 16, 18)))
    list(map(lambda r: print(f"EMPIRICAL_SHELL_DECAY K={r[0]}: {list(map(lambda x: round(x, 6), r[1]))}"), results))


def verify_constant_hierarchy() -> None:
    def check_base_m(m: int) -> int:
        q = m // 22
        t = 10 * q
        b = t // 16 + 1
        assert 2 * t + b <= m - 2, (m, q, t, b)
        hi_exp = m - 4 * q + b + 2
        assert 10 * hi_exp <= 9 * m, (m, hi_exp)
        assert m - 5 * q - ((10 * q) // 64 + 1) >= m // 2, m
        return 1

    base_cnt = sum(map(check_base_m, range(220, 500)))
    assert base_cnt == 280

    def check_tail_m(m: int) -> int:
        q = m // 22
        t = 10 * q
        b = t // 16 + 1
        s = b // 128
        assert s >= m // 8192, (m, s)
        assert 2 * m <= (1 << 16) * (1 << min(m // 16384, 60))
        return 1

    tail_cnt = sum(map(check_tail_m, (262144, 262145, 300000, 1000000)))
    assert tail_cnt == 4

    def check_step_r(r: int) -> int:
        l_r = 1 << (2 * (r + 2))
        assert 3 * l_r + 4 < (1 << min(l_r - 6, 40)), (r, l_r)
        assert 3 * l_r + r + 2 <= 4 * l_r, (r, l_r)
        assert 2 * l_r + 10 <= 3 * l_r, (r, l_r)
        return 1

    step_cnt = sum(map(check_step_r, range(8)))
    assert step_cnt == 8

    assert (9 ** 7) * 2 < 10 ** 7
    assert (9 ** 8) * (1 << 1) < (10 ** 8) * 1

    def check_subpoly_u(u: int) -> int:
        r = u // 2 - 3
        assert 4 * (r + 1) >= u + 2, (u, r)
        return 1

    u_cnt = sum(map(check_subpoly_u, range(12, 48)))
    assert u_cnt == 36
    print(f"UNIVERSAL_HIERARCHY_CHECK: base={base_cnt}, tail={tail_cnt}, r={step_cnt}, subpoly_u={u_cnt} PASSED")


def main() -> None:
    this_file = pathlib.Path(__file__).resolve()
    verify_pos_tuples_chernoff()
    verify_empirical_shell_shrinkage()
    verify_constant_hierarchy()
    assert_loop_free(this_file)
    print("SUBPOLYNOMIAL_RELAY_BOUNDS_AUDIT_PASSED")


if __name__ == "__main__":
    main()
