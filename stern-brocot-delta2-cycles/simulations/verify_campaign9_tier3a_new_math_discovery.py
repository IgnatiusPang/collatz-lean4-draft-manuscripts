"""Campaign 9 Discovery & Adversarial Falsification Suite for Tier 3A New Math.

Strictly loop-free AST (zero `for`, `while`, or comprehensions). Verifies:
1. Probe 9A (PASS -> Side A): Mersenne climb telescoping + coupled {2, 3}-unit pinch
   killing 100% of primitive cycles with x_min >= 3 across odd c in [-99, 99] \\ {1}.
2. Probe 9B (PASS -> Side A): Subtraction-free wordC cyclic shift recurrence and
   single-divisibility Bohm-Sontacchi cycle equivalence, rejecting wEvader65 (F3).
3. Probe 9C (REFUTED -> DE-0029, DE-0030): Positional Kummer moment coboundary /
   sign-indefinite drift and calibrated SL_2(Z) carry-transducer collision H_cal(5) = I.
4. Probe 9D (REFUTED -> DE-0031): Valley-admissible Zsigmondy zero-avoidance failure
   on (16, 10, 499) and (19, 12, 311).
"""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from itertools import combinations, product, takewhile
import json
import math
from pathlib import Path


FORBIDDEN_AST_NODES = (
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.ListComp,
    ast.DictComp,
    ast.SetComp,
    ast.GeneratorExp,
)


def assert_loop_free_ast(path: Path) -> None:
    """Assert that a Python file contains zero loop or comprehension AST nodes."""
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    bad = tuple(filter(lambda n: isinstance(n, FORBIDDEN_AST_NODES), ast.walk(tree)))
    if bad:
        raise AssertionError(f"Loop/comprehension AST node found in {path.name}: {bad[0]}")


def word_c(s_len: int, word: tuple[int, ...]) -> int:
    """Compute exact Collatz numerator wordC(S, w) matching TwoSwapCutRotation.wordC."""
    return sum(
        map(
            lambda k: (3 ** sum(word[k + 1 : s_len])) * (1 << k) if word[k] == 1 else 0,
            range(s_len),
        )
    )


def trace_primitive_cycle(c_val: int, x0: int, max_steps: int = 350) -> tuple[int, ...] | None:
    """Trace an orbit under 3x+c shortcut map up to max_steps without loops."""
    state: dict[str, object] = {"x": x0, "path": [], "idx": {}, "cyc": None}

    def advance(_step: int) -> bool:
        x = int(state["x"])  # type: ignore[arg-type]
        idx_map: dict[int, int] = state["idx"]  # type: ignore[assignment]
        path: list[int] = state["path"]  # type: ignore[assignment]
        if state["cyc"] is not None or x <= 0 or x > 10**8:
            return False
        if x in idx_map:
            state["cyc"] = tuple(path[idx_map[x] :])
            return False
        idx_map[x] = len(path)
        path.append(x)
        state["x"] = (3 * x + c_val) // 2 if (x & 1) == 1 else x // 2
        return True

    len(tuple(takewhile(bool, map(advance, range(max_steps)))))
    return state["cyc"]  # type: ignore[return-value]


def collect_cycles_for_c(c_val: int) -> tuple[tuple[int, int, tuple[int, ...]], ...]:
    """Enumerate distinct primitive positive cycles for fixed odd c over odd x0 < 3000."""
    seeds = filter(
        lambda x0: not (x0 % 3 == 0 and c_val % 3 == 0),
        range(1, 3000, 2),
    )
    raw = filter(
        lambda cyc: cyc is not None,
        map(lambda x0: trace_primitive_cycle(c_val, x0), seeds),
    )

    def dedup(
        acc: tuple[set[int], list[tuple[int, int, tuple[int, ...]]]],
        cyc: tuple[int, ...],
    ) -> tuple[set[int], list[tuple[int, int, tuple[int, ...]]]]:
        seen, out = acc
        xmin = min(cyc)
        if xmin not in seen:
            seen.add(xmin)
            out.append((c_val, xmin, cyc))
        return acc

    _, unique_cycles = reduce(dedup, raw, (set(), []))
    return tuple(unique_cycles)


def check_mersenne_identity_one(x0: int) -> bool:
    """Verify 2^r(x_r+1) = 3^r(x_0+1) and exact odd-step product identity for odd x0."""
    r = ((x0 + 1) & -(x0 + 1)).bit_length() - 1

    def step(st: tuple[list[int], int], _i: int) -> tuple[list[int], int]:
        xs, y = st
        assert (y & 1) == 1
        return (xs + [y], (3 * y + 1) // 2)

    xs, xr = reduce(step, range(r), ([], x0))
    id1 = (1 << r) * (xr + 1) == (3**r) * (x0 + 1)
    lhs = x0 * math.prod(map(lambda y: 3 * y + 1, xs))
    rhs = ((3**r) * (x0 + 1) - (1 << r)) * math.prod(xs)
    return id1 and (lhs == rhs)


def is_killed_by_two_sided_pinch(rec: tuple[int, int, tuple[int, ...]]) -> bool:
    """Return True if a shortcut cycle violates any 3x+1 two-sided {2,3}-unit pinch."""
    _, xmin, cyc = rec
    s_len = len(cyc)
    m_len = sum(map(lambda x: x & 1, cyc))
    pow2 = 1 << s_len
    pow3 = 3**m_len
    if pow3 >= pow2:
        return True
    if xmin >= 3 and not (9 * xmin * (pow2 - pow3) > 5 * pow3):
        return True
    upper_ok = Fraction(pow2, pow3) <= Fraction(3 * xmin + 1, 3 * xmin) ** m_len
    return not upper_ok


def probe_9a_coupled_unit_pinch() -> dict[str, object]:
    """Verify Probe 9A (Mersenne climb telescoping + coupled {2,3}-unit pinch)."""
    mersenne_ok = all(map(check_mersenne_identity_one, range(3, 256, 2)))
    assert mersenne_ok

    c_values = tuple(filter(lambda v: v == 1 or v % 3 != 0, range(-99, 101, 2)))
    all_cycles = reduce(lambda a, b: a + b, map(collect_cycles_for_c, c_values), ())
    non_collatz = tuple(filter(lambda rec: rec[0] != 1, all_cycles))
    non_collatz_ge3 = tuple(filter(lambda rec: rec[1] >= 3, non_collatz))
    killed_all = tuple(filter(is_killed_by_two_sided_pinch, non_collatz))
    killed_ge3 = tuple(filter(is_killed_by_two_sided_pinch, non_collatz_ge3))
    survivors = tuple(
        map(
            lambda rec: {"c": rec[0], "x_min": rec[1], "S": len(rec[2])},
            filter(lambda rec: not is_killed_by_two_sided_pinch(rec), non_collatz),
        )
    )

    assert len(non_collatz) == 302, f"Expected 302 non-Collatz cycles, got {len(non_collatz)}"
    assert len(killed_all) == 300, f"Expected 300 killed cycles overall, got {len(killed_all)}"
    assert len(killed_ge3) == len(non_collatz_ge3) and len(non_collatz_ge3) > 0

    assert 256 > 3 * 81
    floor_ok = all(
        map(
            lambda s_val: (math.log(3.0) / (2.0 * s_val))
            / (1.0 - math.log(3.0) / (2.0 * s_val))
            < 10.0 / (13.0 * s_val),
            range(5, 201),
        )
    )
    assert floor_ok

    return {
        "status": "PASS",
        "mersenne_odds_verified": len(range(3, 256, 2)),
        "total_non_collatz_cycles": len(non_collatz),
        "non_collatz_ge3": len(non_collatz_ge3),
        "killed_ge3": len(killed_ge3),
        "killed_total": len(killed_all),
        "remaining_xmin_lt_3_survivors": survivors,
        "convergent_13S_lt_18xmin_bound_verified": floor_ok,
    }


def check_wordc_recurrence_for_word(s_len: int, word: tuple[int, ...]) -> bool:
    """Verify exact subtraction-free cyclic shift identity for wordC."""
    m_len = sum(word)
    wc0 = word_c(s_len, word)
    wc1 = word_c(s_len, word[1:] + word[:1])
    if word[0] == 0:
        return 2 * wc1 == wc0
    return 2 * wc1 + (3**m_len) == 3 * wc0 + (1 << s_len)


def check_single_div_sm(sm: tuple[int, int]) -> dict[str, object]:
    """Verify D | wordC(w) forces divisibility & parity across all cyclic shifts."""
    s_len, m_len = sm
    d_val = (1 << s_len) - (3**m_len)
    abs_d = abs(d_val)

    def test_ones(ones: tuple[int, ...]) -> tuple[int, bool]:
        one_set = set(ones)
        w = tuple(map(lambda k: 1 if k in one_set else 0, range(s_len)))
        c0 = word_c(s_len, w)
        if c0 % abs_d != 0:
            return (0, True)

        def check_shift(t: int) -> bool:
            rot = w[t:] + w[:t]
            ct = word_c(s_len, rot)
            if ct % abs_d != 0:
                return False
            xt = ct // d_val
            return (xt & 1) == w[t]

        return (1, all(map(check_shift, range(s_len))))

    outcomes = tuple(map(test_ones, combinations(range(s_len), m_len)))
    assert all(map(lambda item: item[1], outcomes))
    hits = sum(map(lambda item: item[0], outcomes))
    return {"S": s_len, "m": m_len, "D": d_val, "divisible_words": hits}


def probe_9b_bohm_sontacchi_single_div() -> dict[str, object]:
    """Verify Probe 9B (subtraction-free recurrence, single-divisibility equivalence, F3 rejection)."""
    rec_ok = all(
        map(
            lambda sw: check_wordc_recurrence_for_word(sw[0], sw[1]),
            reduce(
                lambda acc, s_len: acc + tuple(map(lambda w: (s_len, w), product((0, 1), repeat=s_len))),
                range(1, 8),
                (),
            ),
        )
    )
    assert rec_ok

    sm_results = tuple(map(check_single_div_sm, ((2, 1), (4, 2), (6, 3), (8, 5), (11, 7), (16, 10))))

    # Construct perturbed balanced word wEvader65 at (65, 41)
    w65_base = list(map(lambda k: 1 if ((k * 41) % 65) + 41 >= 65 else 0, range(65)))
    swap_idx = next(filter(lambda idx: w65_base[idx] == 0 and w65_base[idx + 1] == 1, range(64)))
    w65_evader = tuple(
        map(
            lambda idx: 1 if idx == swap_idx else (0 if idx == swap_idx + 1 else w65_base[idx]),
            range(65),
        )
    )
    d65 = (1 << 65) - (3**41)
    evader65_mod = word_c(65, w65_evader) % d65
    assert evader65_mod != 0

    return {
        "status": "PASS",
        "recurrence_words_checked_S_1_to_7": sum(map(lambda s: 1 << s, range(1, 8))),
        "single_div_tables": sm_results,
        "wEvader65_rejected": evader65_mod != 0,
    }


def m1_bit_index_sum(n: int) -> int:
    """Compute positional bit-index weight M1(n) = sum j * b_j(n)."""
    return sum(filter(lambda j: ((n >> j) & 1) == 1, range(n.bit_length())))


def carry_stats(x: int) -> tuple[int, int, int]:
    """Return (C0, C1, M1(x)) for ripple addition x + (2x + 1)."""
    a_val = x
    b_val = 2 * x + 1
    max_b = (a_val + b_val).bit_length() + 1

    def cout_at(j: int) -> int:
        mask = 1 << (j + 1)
        return 1 if (a_val % mask) + (b_val % mask) >= mask else 0

    couts = tuple(map(cout_at, range(max_b)))
    c0 = sum(couts)
    c1 = sum(map(lambda j: j * couts[j], range(max_b)))
    return (c0, c1, m1_bit_index_sum(x))


def mat2_mul(lhs: tuple[int, int, int, int], rhs: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    """Multiply two 2x2 integer matrices represented as 4-tuples."""
    return (
        lhs[0] * rhs[0] + lhs[1] * rhs[2],
        lhs[0] * rhs[1] + lhs[1] * rhs[3],
        lhs[2] * rhs[0] + lhs[3] * rhs[2],
        lhs[2] * rhs[1] + lhs[3] * rhs[3],
    )


def sl2_holonomy_calibrated(y: int) -> tuple[int, int, int, int]:
    """Evaluate calibrated SL_2(Z) carry-transducer holonomy H_cal(y) on y + (2y + 1)."""
    ident = (1, 0, 0, 1)
    u_mat = (1, 1, 0, 1)
    u_inv = (1, -1, 0, 1)
    v_mat = (1, 0, 1, 1)
    table = {(0, 0): ident, (1, 1): u_mat, (0, 1): u_inv, (1, 0): v_mat}
    max_b = (3 * y + 1).bit_length() + 1
    a_val, b_val = y, 2 * y + 1

    def step(st: tuple[tuple[int, int, int, int], int], j: int) -> tuple[tuple[int, int, int, int], int]:
        h_mat, cin = st
        aj = (a_val >> j) & 1
        bj = (b_val >> j) & 1
        cout = 1 if (aj + bj + cin) >= 2 else 0
        return (mat2_mul(h_mat, table[(aj, cout)]), cout)

    h_final, _ = reduce(step, range(max_b), (ident, 0))
    return h_final


def probe_9c_positional_and_nonabelian_carry_barriers() -> dict[str, object]:
    """Verify Probe 9C failures (DE-0029 positional coboundary & DE-0030 SL_2(Z) collision)."""
    # DE-0029 identity check
    def check_m1_id(x: int) -> int:
        c0, c1, m1x = carry_stats(x)
        lhs = m1_bit_index_sum(3 * x + 1)
        rhs = m1x + m1_bit_index_sum(2 * x + 1) + c0 - c1
        return abs(lhs - rhs)

    max_err = max(map(check_m1_id, range(1, 201, 2)))
    assert max_err == 0

    def cycle_m1_delta(cfg: tuple[str, int, int, int]) -> tuple[str, int]:
        label, c_val, x0, steps = cfg

        def step(st: tuple[int, int], _i: int) -> tuple[int, int]:
            x, acc = st
            nxt = (3 * x + c_val) // 2 if (x & 1) == 1 else x // 2
            return (nxt, acc + m1_bit_index_sum(nxt) - m1_bit_index_sum(x))

        xf, total_delta = reduce(step, range(steps), (x0, 0))
        assert xf == x0 and total_delta == 0
        return (label, total_delta)

    cycle_deltas = tuple(
        map(
            cycle_m1_delta,
            (
                ("3x+1_triv", 1, 1, 2),
                ("F1_5", -1, 5, 3),
                ("F1_17", -1, 17, 11),
                ("F2b_131", 13, 131, 24),
            ),
        )
    )

    step_residuals = tuple(
        map(
            lambda y: (lambda cs: cs[1] - cs[2] - y.bit_count())(carry_stats(y)),
            range(3, 1001, 2),
        )
    )
    res_min, res_max = min(step_residuals), max(step_residuals)
    assert res_min < -20 and res_max > 20

    # DE-0030 SL_2(Z) carry-transducer holonomy check
    h1 = sl2_holonomy_calibrated(1)
    h5 = sl2_holonomy_calibrated(5)
    assert h1 == (1, 0, 0, 1) and h5 == (1, 0, 0, 1)

    return {
        "DE_0029": {
            "status": "REFUTED",
            "max_identity_err": max_err,
            "cycle_deltas": cycle_deltas,
            "step_residual_min": res_min,
            "step_residual_max": res_max,
        },
        "DE_0030": {
            "status": "REFUTED",
            "H_cal_1": h1,
            "H_cal_5": h5,
            "f1_collision": h1 == h5,
        },
    }


def check_zsigmondy_case(cfg: tuple[int, int, int]) -> dict[str, object]:
    """Count valley-admissible words with wordC(w) == 0 mod p."""
    s_len, m_len, p_prime = cfg
    d_abs = abs((1 << s_len) - (3**m_len))
    assert d_abs % p_prime == 0

    def eval_word(tail_ones: tuple[int, ...]) -> tuple[int, int]:
        ones = (0,) + tail_ones
        one_set = set(ones)

        def step_valley(st: tuple[bool, int], r: int) -> tuple[bool, int]:
            ok, a_cnt = st
            nxt_a = a_cnt + (1 if r in one_set else 0)
            return (ok and (3 ** (nxt_a + 1) > (1 << (r + 1))), nxt_a)

        valley_ok, _ = reduce(step_valley, range(s_len), (True, 0))
        if not valley_ok:
            return (0, 0)
        rem_vals = range(m_len - 1, -1, -1)
        c_mod_p = (
            sum(map(lambda pair: pow(3, pair[0], p_prime) * pow(2, pair[1], p_prime), zip(rem_vals, ones)))
            % p_prime
        )
        return (1, 1 if c_mod_p == 0 else 0)

    tallies = tuple(map(eval_word, combinations(range(1, s_len), m_len - 1)))
    valley_words = sum(map(lambda x: x[0], tallies))
    zero_hits = sum(map(lambda x: x[1], tallies))
    assert zero_hits > 0
    return {
        "S": s_len,
        "m": m_len,
        "p": p_prime,
        "valley_words": valley_words,
        "zero_mod_p_hits": zero_hits,
    }


def probe_9d_zsigmondy_valley_zero_hits() -> dict[str, object]:
    """Verify Probe 9D failure (DE-0031 Zsigmondy valley-admissible zero hits)."""
    cases = tuple(map(check_zsigmondy_case, ((16, 10, 499), (19, 12, 311))))
    return {"DE_0031": {"status": "REFUTED", "cases": cases}}


def main() -> int:
    """Execute AST check and all four Campaign 9 discovery probes."""
    this_file = Path(__file__).resolve()
    assert_loop_free_ast(this_file)

    summary = {
        "status": "CAMPAIGN9_TIER3A_NEW_MATH_DISCOVERY_VERIFIED",
        "probe_9a": probe_9a_coupled_unit_pinch(),
        "probe_9b": probe_9b_bohm_sontacchi_single_div(),
        "probe_9c": probe_9c_positional_and_nonabelian_carry_barriers(),
        "probe_9d": probe_9d_zsigmondy_valley_zero_hits(),
    }
    out_path = this_file.with_name("verify_campaign9_tier3a_new_math_discovery_summary.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))
    print("CAMPAIGN9_TIER3A_NEW_MATH_DISCOVERY_VERIFIED")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
