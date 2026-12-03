#!/usr/bin/env python3
"""AST Loop-Free Verification of Birman–Williams Lorenz Braid & Torus-Knot Rigidity.

Across all primitive binary parity necklaces `w in {0, 1}^S` (`2 <= S <= 13`) in the
Collatz positive regime `2^S > 3^m`:
1. Verifies intra-branch monotonicity (`W_00 = 0`, `W_11 = 0`).
2. Verifies the exact crossing-defect partition `W + delta_under + delta_over = m (S - m)`.
3. Verifies exact equivalence `W == m (S - m) <=> w is Sturmian/Christoffel balanced`,
   whose unique positive integer Collatz realisation is the trivial `{1, 2}` orbit.
4. Verifies the dyadic-shell overshoot lower bound
   `delta_over >= floor(log2((x_max - 1) / (3 * x_min + D))) + 1` whenever `x_max > 3 * x_min + D`.
5. Verifies the Foil `F1` (`3n - 1`) integer 3-cycle `(5, 7, 10)` saturates the `F1`
   torus-braid identity `W_- = 2 = 1 * 2` (`delta_braid^- = 0`).

Strictly zero imperative loops or comprehensions (enforced by startup AST self-audit).
"""

from __future__ import annotations

import ast
import functools
import json
import math
import pathlib
from typing import Any

SIM_DIR = pathlib.Path(__file__).resolve().parent
OUT_JSON = SIM_DIR / "lorenz_braid_results.json"


def assert_self_loop_free() -> None:
    """Assert this module contains zero AST loops or comprehensions."""
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    tree = ast.parse(pathlib.Path(__file__).read_text(encoding="utf-8"), filename=__file__)
    bad = tuple(filter(lambda n: isinstance(n, forbidden), ast.walk(tree)))
    assert not bad, f"AST loop violation detected in {__file__}"


def cycle_orbit_nums(w: tuple[int, ...]) -> tuple[list[int], int]:
    """Compute exact unreduced numerators `(x_t * D)` along cyclic shifts of w."""
    s_len = len(w)
    m_ones = sum(w)
    d_den = (1 << s_len) - (3**m_ones)

    def acc_step(state: tuple[int, int], idx_bit: tuple[int, int]) -> tuple[int, int]:
        acc, rem = state
        idx, bit = idx_bit
        if bit == 0:
            return acc, rem
        return acc + (3 ** (rem - 1)) * (1 << idx), rem - 1

    x0, _ = functools.reduce(acc_step, enumerate(w), (0, m_ones))

    def build_orbit(xs: list[int], idx: int) -> list[int]:
        cur = xs[-1]
        nxt = (cur // 2) if w[idx] == 0 else ((3 * cur + d_den) // 2)
        return xs + [nxt]

    nums = functools.reduce(build_orbit, range(s_len - 1), [x0])
    return nums, d_den


def is_sturmian_balanced(w: tuple[int, ...]) -> bool:
    """Check circular balance across all subword lengths 1..S-1."""
    s_len = len(w)
    ww = w + w

    def balanced_at_len(sub_len: int) -> bool:
        counts = tuple(map(lambda i: sum(ww[i : i + sub_len]), range(s_len)))
        return max(counts) - min(counts) <= 1

    return all(map(balanced_at_len, range(1, s_len)))


def is_canonical_primitive_mask(mask: int, s_len: int) -> bool:
    """Return True iff mask is strictly lexicographically minimal among non-trivial rotations."""

    def cmp_rot(r: int) -> bool:
        rot = ((mask << r) | (mask >> (s_len - r))) & ((1 << s_len) - 1)
        return rot > mask

    return all(map(cmp_rot, range(1, s_len)))


def analyze_necklace(s_len: int, mask: int) -> dict[str, Any]:
    """Compute Lorenz braid crossings, intra-branch monotonicity, and overshoot bounds."""
    w = tuple(map(lambda i: (mask >> (s_len - 1 - i)) & 1, range(s_len)))
    m_ones = sum(w)
    nums, d_den = cycle_orbit_nums(w)

    def step_num(idx: int) -> int:
        return (nums[idx] // 2) if w[idx] == 0 else ((3 * nums[idx] + d_den) // 2)

    succ = tuple(map(step_num, range(s_len)))
    even_indices = tuple(filter(lambda i: w[i] == 0, range(s_len)))
    odd_indices = tuple(filter(lambda i: w[i] == 1, range(s_len)))

    w_00 = sum(
        map(
            lambda u: sum(map(lambda v: 1 if nums[v] < nums[u] and succ[u] <= succ[v] else 0, even_indices)),
            even_indices,
        )
    )
    w_11 = sum(
        map(
            lambda u: sum(map(lambda v: 1 if nums[v] < nums[u] and succ[u] <= succ[v] else 0, odd_indices)),
            odd_indices,
        )
    )
    writhe = sum(
        map(
            lambda u: sum(
                map(lambda v: 1 if nums[v] < nums[u] < 3 * nums[v] + d_den else 0, odd_indices)
            ),
            even_indices,
        )
    )
    d_under = sum(
        map(
            lambda u: sum(map(lambda v: 1 if nums[u] <= nums[v] else 0, odd_indices)),
            even_indices,
        )
    )
    d_over = sum(
        map(
            lambda u: sum(map(lambda v: 1 if nums[u] >= 3 * nums[v] + d_den else 0, odd_indices)),
            even_indices,
        )
    )
    bal = is_sturmian_balanced(w)
    xmin, xmax = min(nums), max(nums)
    overshoot_viol = 0
    if xmax > 3 * xmin + d_den:
        shell_bound = math.floor(math.log2((xmax - 1) / (3 * xmin + d_den))) + 1
        if d_over < shell_bound:
            overshoot_viol = 1

    violations = (
        (0 if w_00 == 0 else 1)
        + (0 if w_11 == 0 else 1)
        + (0 if writhe + d_under + d_over == m_ones * (s_len - m_ones) else 1)
        + (0 if (writhe == m_ones * (s_len - m_ones)) == bal else 1)
        + overshoot_viol
    )
    return {
        "S": s_len,
        "m": m_ones,
        "writhe": writhe,
        "d_under": d_under,
        "d_over": d_over,
        "wide_spread": xmax > 3 * xmin + d_den,
        "violations": violations,
    }


def check_length(s_len: int) -> list[dict[str, Any]]:
    """Verify all Collatz-positive primitive necklaces of length s_len."""

    def valid_mask(mask: int) -> bool:
        if not is_canonical_primitive_mask(mask, s_len):
            return False
        m_ones = mask.bit_count()
        return 0 < m_ones < s_len and (1 << s_len) > 3**m_ones

    masks = tuple(filter(valid_mask, range(1, (1 << s_len) - 1)))
    return list(map(lambda mask: analyze_necklace(s_len, mask), masks))


def verify_f1_torus_foil() -> dict[str, Any]:
    """Verify Foil F1 (3n-1) cycle (5, 7, 10) achieves 0 braid defect (W_- = 1*2 = 2)."""
    orb = (5, 7, 10)
    evens = tuple(filter(lambda x: x % 2 == 0, orb))
    odds = tuple(filter(lambda x: x % 2 == 1, orb))
    w_minus = sum(map(lambda x0: sum(map(lambda x1: 1 if x1 < x0 < 3 * x1 - 1 else 0, odds)), evens))
    expected = len(evens) * len(odds)
    assert w_minus == expected == 2
    return {"orbit": list(orb), "w_minus": w_minus, "expected_torus_writhe": expected}


def main() -> None:
    """Execute complete Lorenz braid & torus-knot rigidity verification."""
    assert_self_loop_free()
    rows = functools.reduce(lambda acc, s_len: acc + check_length(s_len), range(2, 14), [])
    total_violations = sum(map(lambda r: r["violations"], rows))
    wide_count = len(tuple(filter(lambda r: r["wide_spread"], rows)))
    f1_foil = verify_f1_torus_foil()
    summary: dict[str, Any] = {
        "suite": "lorenz_braid_knot_rigidity",
        "max_S": 13,
        "primitive_necklaces_checked": len(rows),
        "wide_spread_necklaces": wide_count,
        "total_violations": total_violations,
        "f1_torus_braid_foil": f1_foil,
        "status": "PASSED" if total_violations == 0 else "FAILED",
    }
    OUT_JSON.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    assert total_violations == 0, f"Lorenz braid verification failed: {summary}"
    print(
        f"LORENZ_BRAID_VERIFICATION_PASSED: {len(rows)} primitive necklaces (S<=13, "
        f"{wide_count} wide-spread), F1 foil W_-={f1_foil['w_minus']}, 0 violations."
    )


if __name__ == "__main__":
    main()
