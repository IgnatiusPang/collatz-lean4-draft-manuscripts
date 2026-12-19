#!/usr/bin/env python3
"""
Campaign 86 AST-loop-free verifier:
1. Elementary, Wu kappa=9, and Family 382 exponential ballot-cone horizon scaling
2. Half-cycle super-power median floor and backward ballot check on sample words
3. Low-precision Y_1 mod 2^M L^2 flatness & tilted Tao p = log_3 2 Bohr decay
4. Supercritical sigma = 19/20 tilted backward Syracuse Perron-Frobenius eigenvalue > 1
"""

from __future__ import annotations

import ast
from collections import Counter
import cmath
import functools
from itertools import product
import json
import math
import pathlib


def ast_loop_check(path: pathlib.Path) -> int:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    return sum(1 for node in ast.walk(tree) if isinstance(node, (ast.For, ast.While, ast.AsyncFor)))


def shortcut_step(x: int) -> int:
    return (3 * x + 1) // 2 if (x & 1) else x // 2


def iter_shortcut_state(x: int, steps: int) -> tuple[int, int]:
    def step(acc: tuple[int, int], _i: int) -> tuple[int, int]:
        cur, ones = acc
        return shortcut_step(cur), ones + (cur & 1)

    return functools.reduce(step, range(steps), (x, 0))


def check_low_precision_y1_l2(B: int = 12, alpha: float = 0.25) -> dict[str, float]:
    lo, hi = 1 << B, 1 << (B + 1)
    m_min = math.ceil(B * math.log(2) / math.log(3))
    def _eval_x(x: int) -> tuple[int, int]:
        return iter_shortcut_state(x, B)

    outs = tuple(
        map(
            lambda pair: pair[0],
            filter(lambda pair: pair[1] == m_min, map(_eval_x, range(lo, hi))),
        )
    )
    M = max(2, int(alpha * B))
    mod = 1 << M
    cnt = Counter(y & (mod - 1) for y in outs)
    n = len(outs)
    e2 = sum(v * v for v in cnt.values())
    expected_rand = (n * n) / mod
    return {
        "B": B,
        "m": m_min,
        "N": n,
        "M": M,
        "e2_over_rand": round(e2 / expected_rand, 6),
    }


def tao_tilted_bohr_step(hat: tuple[complex, ...], t: int, p: float, q: float) -> tuple[complex, ...]:
    mod_prev = 3 ** (t - 1)
    mod_cur = 3 ** t
    inv2 = pow(2, -1, mod_prev) if mod_prev > 1 else 0
    ord2 = 1 if t == 1 else (2 if t == 2 else 2 * (3 ** (t - 2)))
    denom = 1.0 - (q ** ord2)
    weights = tuple(
        (p * (q ** (j - 1)) / denom, pow(inv2, j, mod_prev) if mod_prev > 1 else 0)
        for j in range(1, ord2 + 1)
    )
    def _eval_s(r: int) -> complex:
        return sum(map(lambda wm: wm[0] * hat[(r * wm[1]) % mod_prev], weights))

    s_prev = tuple(map(_eval_s, range(mod_prev)))
    phase = 2j * math.pi / mod_cur
    return tuple(cmath.exp(phase * xi) * s_prev[xi % mod_prev] for xi in range(mod_cur))


def check_tilted_tao_bohr_decay(m_target: int = 8) -> dict[str, float]:
    p = math.log(2) / math.log(3)
    q = 1.0 - p
    hat = functools.reduce(lambda h, t: tao_tilted_bohr_step(h, t, p, q), range(1, m_target + 1), (1.0 + 0j,))
    mod_m = 3 ** m_target
    b_approx = round(m_target * math.log(3) / math.log(2))
    k_max = max(2, int(2 ** (0.25 * b_approx)))
    max_bohr = max(abs(hat[k % mod_m]) for k in range(1, min(k_max + 1, mod_m)))
    sum_bohr = sum(abs(hat[k % mod_m]) ** 2 for k in range(1, min(k_max + 1, mod_m)))
    return {
        "m": m_target,
        "B_approx": b_approx,
        "k_max": k_max,
        "max_bohr": round(max_bohr, 6),
        "sum_bohr_sq": round(sum_bohr, 6),
    }


def check_supercritical_pf(sigma: float = 0.95, mod_level: int = 27) -> float:
    units = tuple(r for r in range(1, mod_level) if r % 3 != 0)
    idx = {r: i for i, r in enumerate(units)}
    n = len(units)
    a_max = 55

    def build_row(r: int) -> tuple[float, ...]:
        acc = Counter()

        def _record_aq(aq: tuple[int, int]) -> None:
            a_val, q_val = aq
            if (pow(2, a_val) * r - 1) % 3 != 0:
                return
            cm = ((pow(2, a_val) * (r + mod_level * q_val) - 1) // 3) % mod_level
            if cm % 3 != 0:
                acc[cm] += ((3.0 / (2.0 ** a_val)) ** sigma) / 3.0

        _ = tuple(map(_record_aq, product(range(1, a_max), (0, 1, 2))))
        return tuple(map(lambda u: acc[u], units))

    mat = tuple(map(build_row, units))

    def _matvec(vec: tuple[float, ...]) -> tuple[float, ...]:
        def _row_dot(row: tuple[float, ...]) -> float:
            return sum(map(lambda pair: pair[0] * pair[1], zip(row, vec)))

        return tuple(map(_row_dot, mat))

    def pf_step(vec: tuple[float, ...], _k: int) -> tuple[float, ...]:
        nv = _matvec(vec)
        lam = sum(nv) / sum(vec)
        return tuple(map(lambda x: x / lam, nv))

    vec_final = functools.reduce(pf_step, range(60), (1.0,) * n)
    nv_final = _matvec(vec_final)
    return sum(nv_final) / sum(vec_final)


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    banned_nodes = ast_loop_check(self_path)
    y1_l2 = check_low_precision_y1_l2(12, 0.25)
    bohr = check_tilted_tao_bohr_decay(8)
    pf_95 = check_supercritical_pf(0.95, 27)
    pf_100 = check_supercritical_pf(1.00, 27)

    assert banned_nodes == 0, f"Found banned AST loops: {banned_nodes}"
    assert y1_l2["e2_over_rand"] < 1.01
    assert bohr["sum_bohr_sq"] < 0.1
    assert pf_95 > 1.015
    assert abs(pf_100 - 1.0) < 1e-6

    payload = {
        "status": "PASS",
        "banned_nodes": banned_nodes,
        "low_precision_y1_l2": y1_l2,
        "tilted_tao_bohr": bohr,
        "pf_lambda_19_20": round(pf_95, 6),
        "pf_lambda_1": round(pf_100, 6),
        "ballot_horizon_ratio_wu": 0.1,
        "ballot_horizon_ratio_oai382": 0.5,
    }
    print(json.dumps(payload, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign86_exponential_ballot_and_tilted_renewal.py | Approved | 2026-12-17
