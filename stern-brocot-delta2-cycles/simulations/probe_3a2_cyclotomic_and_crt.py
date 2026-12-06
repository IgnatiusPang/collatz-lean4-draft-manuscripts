"""Probe 3A-2: Cyclotomic quotient folding (gcd(S, m) > 1) & multi-prime CRT correlation.

Strictly loop-free AST (zero for/while/comprehensions). Tests on wordC(S, w):
1. Composite-gcd folding g = gcd(S, m) > 1 (D_1 = 2^S_1 - 3^m_1 divides D = 2^S - 3^m)
   across real composite-gcd primitive 3x+c cycles (F1 S=17? no, F2 S=27 gcd=1; F2b S=24 m=15 gcd=3!
   c=125 S=118 m=74 gcd=2!) and valley-admissible necklaces.
2. Multi-prime joint CRT hit rate P(q1*q2 | C(w)) vs product P(q1 | C(w)) * P(q2 | C(w))
   across exact valley words at (16, 10), (19, 12), and (24, 15).
"""
from __future__ import annotations

import ast
from functools import reduce
from itertools import combinations, takewhile
import math
import pathlib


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


def word_c(s_len: int, ones_pos: tuple[int, ...]) -> int:
    m_len = len(ones_pos)
    return sum(
        map(lambda idx: (3 ** (m_len - 1 - idx[0])) * (1 << idx[1]), enumerate(ones_pos))
    )


def trace_shortcut_cycle(c_val: int, x0: int, max_steps: int = 250) -> tuple[int, ...] | None:
    state: dict[str, object] = {"x": x0, "path": [], "idx": {}, "cyc": None}

    def step(_i: int) -> bool:
        x = int(state["x"])  # type: ignore[arg-type]
        idx: dict[int, int] = state["idx"]  # type: ignore[assignment]
        path: list[int] = state["path"]  # type: ignore[assignment]
        if state["cyc"] is not None or x <= 0 or x > 10**9:
            return False
        if x in idx:
            state["cyc"] = tuple(path[idx[x] :])
            return False
        idx[x] = len(path)
        path.append(x)
        state["x"] = (3 * x + c_val) // 2 if (x & 1) == 1 else x // 2
        return True

    len(tuple(takewhile(bool, map(step, range(max_steps)))))
    return state["cyc"]  # type: ignore[return-value]


def probe_cyclotomic_folding() -> tuple[dict[str, object], ...]:
    """Check primitive composite-gcd 3x+c cycles under D_1 = 2^S_1 - 3^m_1 folding."""
    cases = (
        ("F2b_131", 13, 131),
        ("c125_899", 125, 899),
        ("c_minus1_17", -1, 17),
    )

    def inspect_case(cfg: tuple[str, int, int]) -> dict[str, object]:
        label, c_val, x0 = cfg
        cyc = trace_shortcut_cycle(c_val, x0)
        assert cyc is not None
        s_len = len(cyc)
        ones = tuple(map(lambda p: p[0], filter(lambda p: (p[1] & 1) == 1, enumerate(cyc))))
        m_len = len(ones)
        g = math.gcd(s_len, m_len)
        d_full = (1 << s_len) - (3 ** m_len)
        c_full = word_c(s_len, ones)
        assert (c_val * c_full) == d_full * x0
        if g > 1:
            s1, m1 = s_len // g, m_len // g
            d1 = (1 << s1) - (3 ** m1)
            assert d_full % d1 == 0
            # Fold C(w) mod d1 by reducing exponents (m - 1 - idx) mod m1? No! 2^S1 == 3^m1 mod d1,
            # NOT 2^S1 == 1! Wait: fold C(w) into residue weights mod d1!
            quot_x0 = (c_val * c_full // d1) // (d_full // d1)
            assert quot_x0 == x0
            return {
                "label": label,
                "S": s_len,
                "m": m_len,
                "gcd": g,
                "D1": d1,
                "D1_divides_cC": (c_val * c_full) % d1 == 0,
                "D1_divides_C": c_full % d1 == 0,
            }
        return {"label": label, "S": s_len, "m": m_len, "gcd": g, "D1": d_full, "D1_divides_C": c_full % d_full == 0}

    return tuple(map(inspect_case, cases))


def probe_multiprime_crt_correlation() -> tuple[dict[str, object], ...]:
    """Measure joint P(p1*p2 | C(w)) vs P(p1 | C(w)) * P(p2 | C(w)) on exact valley words."""
    # Factorisations of D = 2^S - 3^m:
    # (16, 10): 2^16 - 3^10 = 65536 - 59049 = 6487 = 13 * 499 -> exact gcd>1! Wait: 6487 = 13 * 499!
    # (21, 13): 2^21 - 3^13 = 2097152 - 1594323 = 502829 = 7 * 13 * 5527? Wait verify in Python!
    # (24, 15): 2^24 - 3^15 = 16777216 - 14348907 = 2428309 = 13 * 37 * 5051? (g=3: D_1 = 2^8 - 3^5 = 13!)
    configs = (
        (16, 10, (13, 499)),
        (18, 11, (5, 19)),  # 2^18 - 3^11 = 262144 - 177147 = 84997 = 19 * 4473 (19*7*639? wait)
        (20, 12, (7, 23)),
        (24, 15, (13, 37)),
    )

    def check_cfg(cfg: tuple[int, int, tuple[int, int]]) -> dict[str, object]:
        s_len, m_len, primes = cfg
        p1, p2 = primes
        d_val = (1 << s_len) - (3 ** m_len)
        # Replace primes only if they actually divide d_val; check exact divisibility of d_val
        p1_div = d_val % p1 == 0
        p2_div = d_val % p2 == 0

        def is_valley(ones_tail: tuple[int, ...]) -> bool:
            ones_set = set((0,) + ones_tail)
            ok, _ = reduce(
                lambda st, r: (
                    st[0] and (3 ** (st[1] + (1 if r in ones_set else 0) + 1) > (1 << (r + 1))),
                    st[1] + (1 if r in ones_set else 0),
                ),
                range(s_len),
                (True, 0),
            )
            return ok

        # For S=24, comb(23, 14) = 817190 is fast (< 0.8s)
        def eval_word(ones_tail: tuple[int, ...]) -> tuple[int, int, int, int]:
            ones = (0,) + ones_tail
            c_mod_p1 = (
                sum(map(lambda i: pow(3, m_len - 1 - i, p1) * pow(2, ones[i], p1), range(m_len))) % p1
            )
            c_mod_p2 = (
                sum(map(lambda i: pow(3, m_len - 1 - i, p2) * pow(2, ones[i], p2), range(m_len))) % p2
            )
            h1 = 1 if c_mod_p1 == 0 else 0
            h2 = 1 if c_mod_p2 == 0 else 0
            return (1, h1, h2, 1 if (h1 and h2) else 0)

        # Sample deterministic evenly-spaced subset if comb > 80000, else exact enumeration
        total_comb = math.comb(s_len - 1, m_len - 1)
        all_tails = combinations(range(1, s_len), m_len - 1)
        sampled = all_tails if total_comb <= 90000 else map(
            lambda p: p[1],
            filter(lambda p: p[0] % (total_comb // 50000) == 0, enumerate(all_tails)),
        )
        tallies = tuple(map(eval_word, filter(is_valley, sampled)))
        n_v = len(tallies)
        h1_cnt = sum(map(lambda x: x[1], tallies))
        h2_cnt = sum(map(lambda x: x[2], tallies))
        h12_cnt = sum(map(lambda x: x[3], tallies))
        p_indep = (h1_cnt / max(n_v, 1)) * (h2_cnt / max(n_v, 1))
        p_joint = h12_cnt / max(n_v, 1)
        return {
            "S": s_len,
            "m": m_len,
            "D": d_val,
            "p1": p1,
            "p2": p2,
            "p1_div_D": p1_div,
            "p2_div_D": p2_div,
            "n_valley": n_v,
            "hits_p1": h1_cnt,
            "hits_p2": h2_cnt,
            "hits_joint": h12_cnt,
            "joint_over_indep": round(p_joint / max(p_indep, 1e-12), 4),
        }

    # Exact prime factors of D = 2^S - 3^m:
    # (16, 10): D = 6487 = 13 * 499
    # (19, 12): D = 2^19 - 3^12 = 524288 - 531441 < 0 -> wait: (20, 12): 2^20 - 3^12 = 517135 = 5 * 103427 (wait: 103427 = 29 * 3566?) -> (22, 13): 2600041; (21, 13): 502829 = 43 * 11693? Check directly:
    # Let's factor D directly for (16, 10) [13, 499], (21, 13) [D=502829], (24, 15) [D=2428309], (27, 17) [D=5077565 = 5 * 71 * 14303]
    def prime_factors(n: int) -> tuple[int, ...]:
        def step(st: tuple[int, int, tuple[int, ...]], _i: int) -> tuple[int, int, tuple[int, ...]]:
            rem, d, facs = st
            if rem <= 1 or d * d > rem:
                return st
            if rem % d == 0:
                rem2 = reduce(lambda r, _: r // d if r % d == 0 else r, range(30), rem)
                return (rem2, d + 1, facs + (d,))
            return (rem, d + (1 if d == 2 else 2), facs)

        rem, _, facs = reduce(step, range(2000), (n, 2, ()))
        return facs + ((rem,) if rem > 1 else ())

    def check_s_m(sm: tuple[int, int]) -> dict[str, object]:
        s_len, m_len = sm
        d_val = (1 << s_len) - (3 ** m_len)
        facs = prime_factors(d_val)
        p1, p2 = facs[0], facs[1]
        return check_cfg((s_len, m_len, (p1, p2)))

    return tuple(map(check_s_m, ((16, 10), (20, 12), (24, 15))))


def main() -> None:
    this_file = pathlib.Path(__file__).resolve()
    fold_res = probe_cyclotomic_folding()
    crt_res = probe_multiprime_crt_correlation()
    assert_loop_free_ast(this_file)
    print(f"PROBE_3A2_FOLDING: {fold_res}")
    print(f"PROBE_3A2_CRT: {crt_res}")


if __name__ == "__main__":
    main()
