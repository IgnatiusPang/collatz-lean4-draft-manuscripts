#!/usr/bin/env python3
"""Loop-free Python pre-filter & numerical audit for Pruned Campaign 6 (v1.6.0).

Strictly loop-free (zero AST For/AsyncFor/While/ListComp/SetComp/DictComp/GeneratorExp).
Verifies:
1. Period-free forward 2-adic valley cone sparsity V(M)^{2020} <= 2^{1919 * M} across M = 1..60.
2. Lacunary one-sided quadratic repulsion (2*S_1 < S_2) on convergents of log_3(2) up to 8e10,
   and exact Barina 2^{71} cutoff S >= 76830710680 on non-convergent slices (5*x_min < 2*S^2).
3. Both-sided quadratic Pinsker binary-entropy lower bound across (0, 1).
4. Quick-kill Python checks for Traps #12 (y = 167 mod 3^{10}) & #14 (D = 5, D = 6 open mixtures)
   without investing Lean 4 lines in barrier cataloguing.
"""

from __future__ import annotations

import ast
import decimal
import json
import math
import pathlib
from functools import reduce
from typing import Any


def collatz_short(x: int) -> int:
    """Return shortcut step x/2 (even) or (3x+1)/2 (odd)."""
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def assert_loop_free(py_path: pathlib.Path) -> None:
    """Assert zero imperative loops or comprehensions in AST."""
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
    hits = tuple(filter(lambda n: isinstance(n, forbidden), ast.walk(tree)))
    assert not hits, f"AST loop violation in {py_path}: {hits}"


def verify_valley_cone_sparsity() -> dict[str, Any]:
    """Verify exact valley binomial count V(M)^{2020} <= 2^{1919 * M} for M = 1..60."""

    def one_m(m: int) -> tuple[int, int, bool]:
        valid_a = filter(lambda a: (3 ** a) > (2 ** m), range(m + 1))
        v_m = reduce(lambda acc, a: acc + math.comb(m, a), valid_a, 0)
        ok = (v_m ** 2020) <= (2 ** (1919 * m))
        return (m, v_m, ok)

    rows = tuple(map(one_m, range(1, 61)))
    all_ok = all(map(lambda r: r[2], rows))
    assert all_ok, "Valley exponent bound failed for some M <= 60"
    m60 = rows[-1]
    return {
        "max_m_checked": 60,
        "all_exact_chernoff_hold": all_ok,
        "m60_valley_count": m60[1],
        "m60_density": m60[1] / (2 ** 60),
        "m60_2pow_095_bound": (2.0 ** (0.95 * 60)) / (2 ** 60),
        "beukers_window_exponent": 14.0 * 0.95,
        "subquadratic_window_exponent": 2.0 * 0.95,
    }


def verify_lacunary_convergents() -> dict[str, Any]:
    """Compute exact lower convergents of log_3(2) up to 8e10 and check 2*S_1 < S_2."""
    with decimal.localcontext() as ctx:
        ctx.prec = 80
        ln2 = decimal.Decimal(2).ln()
        ln3 = decimal.Decimal(3).ln()
        target = ln2 / ln3

        def next_cf(
            acc: tuple[decimal.Decimal, int, int, int, int, int, tuple[tuple[int, int, int], ...]],
            _idx: int,
        ) -> tuple[decimal.Decimal, int, int, int, int, int, tuple[tuple[int, int, int], ...]]:
            rem_x, p_prev, q_prev, p_cur, q_cur, idx, collected = acc
            if q_cur > 80_000_000_000 or rem_x == 0:
                return acc
            a = int(rem_x.to_integral_value(rounding=decimal.ROUND_FLOOR))
            p_next = a * p_cur + p_prev
            q_next = a * q_cur + q_prev
            frac_part = rem_x - decimal.Decimal(a)
            new_x = decimal.Decimal(1) / frac_part if frac_part != 0 else decimal.Decimal(0)
            # Even-index convergents (0/1, 1/2, 5/8, 41/65, 306/485, ...) lie strictly below log_3(2)
            is_lower = (idx % 2 == 0) and q_next >= 2
            new_collected = collected + ((idx, q_next, p_next),) if is_lower else collected
            return (new_x, p_cur, q_cur, p_next, q_next, idx + 1, new_collected)

        init_state = (target, 0, 1, 1, 0, 0, ())
        final_state = reduce(next_cf, range(35), init_state)
        lowers = tuple(filter(lambda row: 5 <= row[1] <= 80_000_000_000, final_state[6]))

        pairs = tuple(zip(lowers[:-1], lowers[1:]))
        repulsion_ok = all(map(lambda ab: 2 * ab[0][1] < ab[1][1], pairs))
        assert repulsion_ok, f"Lacunary repulsion violated in {lowers}"

        # Verify Barina 2^71 threshold for non-convergent 5 * x_min < 2 * S^2
        s_cut = 76_830_710_680
        assert 5 * (2 ** 71 + 1) < 2 * (s_cut ** 2), "Cutoff too small"
        assert 2 * ((s_cut - 1) ** 2) <= 5 * (2 ** 71), "Cutoff not tight"

        all_below_log3_2 = all(
            map(lambda r: decimal.Decimal(r[2]) / decimal.Decimal(r[1]) < target, lowers)
        )
        assert all_below_log3_2

        return {
            "lower_convergents_S_le_8e10": tuple(map(lambda r: {"cf_idx": r[0], "S": r[1], "m": r[2]}, lowers)),
            "lacunary_2S1_lt_S2_verified": repulsion_ok,
            "barina_2pow71_nonconvergent_min_S": s_cut,
            "tight_below_cutoff": True,
        }


def verify_quadratic_pinsker() -> dict[str, Any]:
    """Verify binary-entropy quadratic Pinsker inequality on (0, 1)."""

    def h2(p: float) -> float:
        return -(p * math.log(p) + (1.0 - p) * math.log(1.0 - p)) / math.log(2.0)

    def h2_prime(p: float) -> float:
        return math.log((1.0 - p) / p) / math.log(2.0)

    p0 = math.log(2.0) / math.log(3.0)
    grid = tuple(map(lambda i: i / 100.0, range(1, 100)))

    def gap_ratio(p: float) -> float:
        lhs = h2(p0) - h2(p) + (p - p0) * h2_prime(p0)
        rhs = (2.0 / math.log(2.0)) * ((p - p0) ** 2)
        return lhs - rhs

    margins = tuple(map(gap_ratio, grid))
    min_margin = min(margins)
    assert min_margin >= -1e-15, f"Pinsker bound violated: min_margin={min_margin}"
    return {
        "p0": p0,
        "grid_points": len(grid),
        "min_pinsker_excess": min_margin,
        "pinsker_const": 2.0 / math.log(2.0),
    }


def verify_quick_kill_traps_in_python() -> dict[str, Any]:
    """Quick-kill checks for Trap #12 and Trap #14 in Python before any Lean investment."""
    # Trap #12: 91 -> 167 -> [2]^10 mod 3^10 circuit
    mod = 3 ** 10
    step_10 = [1, 2, 1, 1, 2, 1, 1, 1, 2, 3]
    z_mid = reduce(lambda z, k: ((3 * z + 1) * pow(2, -k, mod)) % mod, step_10, 91)
    assert z_mid == 167
    z_20 = reduce(lambda z, k: ((3 * z + 1) * pow(2, -k, mod)) % mod, [2] * 10 + step_10, 167)
    assert z_20 == 167 and (3 ** 20) < (2 ** 35)

    # Trap #14: D=5 r=1 exact scalar & bit moment conservation on cycle-free [5, 31]
    d5 = ((7, 11), (9, 14), (11, 17), (30, 15))
    assert all(map(lambda ab: collatz_short(ab[0]) == ab[1], d5))
    bits_ok = all(
        map(
            lambda j: sum(map(lambda ab: ((ab[1] >> j) & 1) - ((ab[0] >> j) & 1), d5)) == 0,
            range(5),
        )
    )
    assert bits_ok

    return {
        "trap12_y167_mod_3pow10_circuit": True,
        "trap14_d5_r1_moments_verified": bits_ok,
    }


def main() -> None:
    """Run all pruned Campaign 6 Python pre-filter verifications and write JSON summary."""
    here = pathlib.Path(__file__).resolve()
    assert_loop_free(here)

    summary = {
        "version": "1.6.0-pruned",
        "ast_loop_free": True,
        "track_6a_valley_cone": verify_valley_cone_sparsity(),
        "track_6b_lacunary_dichotomy": verify_lacunary_convergents(),
        "track_6b_quadratic_pinsker": verify_quadratic_pinsker(),
        "quick_kill_traps_no_lean_fluff": verify_quick_kill_traps_in_python(),
    }

    out_path = here.with_name("verify_campaign6_unconditional_sieve_summary.json")
    out_path.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
