#!/usr/bin/env python3
"""
Loop-free companion verification suite for Campaign 17 Stage 1:
  - CollatzAnalytic/SyracusePolyBoxDiscrepancyLock.lean
  - CollatzAnalytic/LinearDefectPolyBoxExclusion.lean

Verifies:
  1. Forward Syracuse ZMod (3^m) rotation congruence:
     2^{k_t} * z_{t+1} = 3 * z_t + 1 (mod 3^m)
     and integer polynomial-box collapse 2^{k_t} * R_{t+1} = 3 * R_t + 1
     on synthetic cycles, F1 (x_0 = 17, 3x + 5), F2 (x_0 = 19, 131),
     F3 (wEvader37, wEvader65), and open-orbit trajectories (27, 31, 703, 35655).
  2. Binary entropy Hamming-ball upper bound:
     sum_{j=0}^r C(n, j) <= 2^{n * H_2(r / n)} for 0 < 2 * r <= n
     across systematic pairs, 10^5 seeded random checks, and an intentional
     falsifier at 2 * r > n.
  3. Exact threshold constants:
     14 * H_2(1 / 120) < 1 and 2 * H_2(2 / 19) < 1,
     plus explicit S_0(C_0, d, eta) witnesses.
  4. Strict AST loop-free self-audit (zero For/While/Comprehension nodes).
"""

from __future__ import annotations

import ast
import functools
import inspect
import json
import math
import pathlib
import random
import sys
from typing import Callable, List, Sequence, Tuple


def v2(n: int) -> int:
    """2-adic valuation of a positive integer without loops."""
    if n <= 0:
        raise ValueError("v2 requires a positive integer")
    return (n & -n).bit_length() - 1


def syracuse_odd_step(x: int) -> int:
    """Single odd Syracuse step (3x + 1) / 2^{v_2(3x + 1)}."""
    y = 3 * x + 1
    return y >> v2(y)


def syracuse_halving_tuple(x0: int, m: int) -> Tuple[int, ...]:
    """Generate m halving exponents for the forward Syracuse orbit of x0."""
    def step(acc: Tuple[int, Tuple[int, ...]], _: int) -> Tuple[int, Tuple[int, ...]]:
        x, ks = acc
        y = 3 * x + 1
        k = v2(y)
        return (y >> k, ks + (k,))

    _, ks = functools.reduce(step, range(m), (x0, ()))
    return ks


def forward_syr_zmod(modulus: int, ks: Sequence[int], u: int = 0) -> int:
    """Evaluate forward Syracuse recurrence modulo `modulus` (odd)."""
    inv2 = pow(2, -1, modulus)

    def step(z: int, k: int) -> int:
        return ((3 * z + 1) * pow(inv2, k, modulus)) % modulus

    return functools.reduce(step, ks, u % modulus)


def rotate_tuple(ks: Tuple[int, ...], t: int) -> Tuple[int, ...]:
    """Cyclic left rotation of a tuple by t steps."""
    m = len(ks)
    r = t % m
    return ks[r:] + ks[:r]


def verify_rotation_congruence(ks: Tuple[int, ...]) -> dict:
    """Check 2^{k_t} * z_{t+1} == 3 * z_t + 1 (mod 3^m) for all t < m."""
    m = len(ks)
    mod = 3 ** m
    zs = tuple(map(lambda t: forward_syr_zmod(mod, rotate_tuple(ks, t), 0), range(m)))

    def check_t(t: int) -> bool:
        kt = ks[t]
        zt = zs[t]
        znext = zs[(t + 1) % m]
        return (pow(2, kt, mod) * znext) % mod == (3 * zt + 1) % mod

    all_ok = all(map(check_t, range(m)))
    all_div = all(map(lambda t: ((3 * zs[t] + 1) % (1 << ks[t])) == 0, range(m)))
    all_int_step = all(
        map(lambda t: (1 << ks[t]) * zs[(t + 1) % m] == 3 * zs[t] + 1, range(m))
    )
    return {
        "m": m,
        "S": sum(ks),
        "max_z_val": max(zs),
        "min_z_val": min(zs),
        "congruence_all_hold": all_ok,
        "all_divisible_in_Z": all_div,
        "all_exact_integer_cycle": all_int_step,
    }


def bin_entropy(p: float) -> float:
    """Binary Shannon entropy H_2(p) in bits."""
    if p <= 0.0 or p >= 1.0:
        return 0.0
    return -p * math.log2(p) - (1.0 - p) * math.log2(1.0 - p)


def hamming_ball_card(n: int, r: int) -> int:
    """Exact cardinality sum_{j=0}^r C(n, j) without loops."""
    return sum(map(lambda j: math.comb(n, j), range(r + 1)))


def check_hamming_ball_pair(pair: Tuple[int, int]) -> bool:
    """Verify sum_{j=0}^r C(n, j) <= 2^{n * H_2(r / n)} in log space."""
    n, r = pair
    card = hamming_ball_card(n, r)
    lhs = math.log2(card)
    rhs = n * bin_entropy(r / n)
    return lhs <= rhs + 1e-12


def check_hamming_ball_exact_pow(pair: Tuple[int, int]) -> bool:
    """Verify sum_{j=0}^r C(n, j) * r^r * (n - r)^(n - r) <= n^n in exact integers."""
    n, r = pair
    card = hamming_ball_card(n, r)
    return card * (r ** r) * ((n - r) ** (n - r)) <= (n ** n)


def compute_s0_threshold(c0: int, d: int, eta_num: int, eta_den: int) -> dict:
    """Compute exact threshold gap and an explicit S_0 where the Hamming-ball pinch closes."""
    eta = eta_num / eta_den
    h_val = bin_entropy(2.0 * eta)
    exponent = d * h_val
    gap = 1.0 - exponent
    if gap <= 0.0:
        raise ValueError("d * H_2(2 * eta) must be strictly less than 1")

    def lhs_lt_s(s_val: int) -> bool:
        b_val = c0 * (s_val ** d)
        n0 = (2 * b_val).bit_length()
        return (n0 + 1) * (2.0 ** (n0 * h_val)) < float(s_val)

    # Search powers of 2 via recursive doubling to locate an explicit S_0 witness.
    def find_pow2(exp: int) -> int:
        s_val = 1 << exp
        if lhs_lt_s(s_val):
            return s_val
        return find_pow2(exp + 1)

    s0_witness = find_pow2(4)
    return {
        "C0": c0,
        "d": d,
        "eta": f"{eta_num}/{eta_den}",
        "H2_2eta": round(h_val, 10),
        "d_times_H2_2eta": round(exponent, 10),
        "strict_gap": round(gap, 10),
        "explicit_S0_witness": s0_witness,
        "pinch_holds_at_S0": lhs_lt_s(s0_witness),
    }


def ast_loop_free_audit(path: pathlib.Path) -> dict:
    """Verify zero For/AsyncFor/While/Comprehension AST nodes in this script."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    violations = tuple(filter(lambda node: isinstance(node, forbidden), ast.walk(tree)))
    return {
        "file": path.name,
        "forbidden_node_count": len(violations),
        "passed": len(violations) == 0,
    }


def main() -> int:
    # 1. Rotation congruence across synthetic tuples, F1, F2, F3, and open-orbit trajectories
    ks_trivial = (2,)
    ks_synthetic_small = (1, 2, 1, 2, 2)
    ks_f1_3x5_x17 = (1, 2, 2, 1, 3, 1, 2)
    ks_f2_x19 = (1, 1, 2, 1, 3, 2, 1, 2)
    ks_f2_x131 = (1, 1, 1, 2, 1, 3, 1, 2, 2)
    # wEvader37 and wEvader65 halving exponents (length 23 and 41 respectively)
    ks_evader37 = (1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 4)
    ks_evader65 = (
        1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2,
        1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 5,
    )
    ks_orbit_27 = syracuse_halving_tuple(27, 18)
    ks_orbit_31 = syracuse_halving_tuple(31, 18)
    ks_orbit_703 = syracuse_halving_tuple(703, 18)
    ks_orbit_35655 = syracuse_halving_tuple(35655, 18)

    cases: Tuple[Tuple[str, Tuple[int, ...]], ...] = (
        ("trivial_1_cycle", ks_trivial),
        ("synthetic_small", ks_synthetic_small),
        ("F1_3x5_x17", ks_f1_3x5_x17),
        ("F2_x19", ks_f2_x19),
        ("F2_x131", ks_f2_x131),
        ("F3_wEvader37", ks_evader37),
        ("F3_wEvader65", ks_evader65),
        ("open_orbit_27_m18", ks_orbit_27),
        ("open_orbit_31_m18", ks_orbit_31),
        ("open_orbit_703_m18", ks_orbit_703),
        ("open_orbit_35655_m18", ks_orbit_35655),
    )

    rotation_results = dict(
        map(lambda kv: (kv[0], verify_rotation_congruence(kv[1])), cases)
    )
    assert all(map(lambda r: r["congruence_all_hold"], rotation_results.values()))
    # Confirm trivial cycle collapses to exact integer cycle (R_0 = 1)
    assert rotation_results["trivial_1_cycle"]["all_exact_integer_cycle"]
    assert rotation_results["trivial_1_cycle"]["max_z_val"] == 1
    # Confirm non-trivial tuples do not collapse to an integer cycle
    assert not rotation_results["F3_wEvader65"]["all_exact_integer_cycle"]

    # 2. Binary entropy Hamming-ball bound: systematic exact-integer + 10^5 seeded random checks
    systematic_pairs: Tuple[Tuple[int, int], ...] = tuple(
        functools.reduce(
            lambda acc, n: acc + tuple(map(lambda r: (n, r), range(1, n // 2 + 1))),
            range(2, 41),
            (),
        )
    )
    assert all(map(check_hamming_ball_exact_pow, systematic_pairs))

    rng = random.Random(20261208)

    def random_pair(_: int) -> Tuple[int, int]:
        n = rng.randint(2, 80)
        r = rng.randint(1, n // 2)
        return (n, r)

    random_pairs = tuple(map(random_pair, range(100000)))
    assert all(map(check_hamming_ball_pair, random_pairs))

    # Intentional falsifier: when 2 * r > n, sum_{j=0}^r C(n, j) > 2^{n * H_2(r / n)}
    falsifier_n, falsifier_r = 20, 15
    falsifier_card = hamming_ball_card(falsifier_n, falsifier_r)
    falsifier_rhs = 2.0 ** (falsifier_n * bin_entropy(falsifier_r / falsifier_n))
    falsifier_violated = float(falsifier_card) > falsifier_rhs
    assert falsifier_violated

    # 3. Exact threshold constants for d = 14 (eta = 1/240) and d = 2 (eta = 1/19)
    thresh_d14 = compute_s0_threshold(c0=1, d=14, eta_num=1, eta_den=240)
    thresh_d2 = compute_s0_threshold(c0=1, d=2, eta_num=1, eta_den=19)
    assert thresh_d14["d_times_H2_2eta"] < 1.0
    assert thresh_d2["d_times_H2_2eta"] < 1.0

    # 4. Self-audit AST loop-free compliance
    ast_report = ast_loop_free_audit(pathlib.Path(inspect.getfile(main)))
    assert ast_report["passed"]

    summary = {
        "rotation_congruence_cases": len(rotation_results),
        "all_rotation_congruences_hold": True,
        "trivial_cycle_exact_collapse": rotation_results["trivial_1_cycle"]["all_exact_integer_cycle"],
        "evader65_exact_collapse": rotation_results["F3_wEvader65"]["all_exact_integer_cycle"],
        "hamming_ball_systematic_exact_pairs": len(systematic_pairs),
        "hamming_ball_random_checks": len(random_pairs),
        "hamming_ball_falsifier_2r_gt_n_violated": falsifier_violated,
        "threshold_d14_eta_1_240": thresh_d14,
        "threshold_d2_eta_1_19": thresh_d2,
        "ast_loop_free_audit": ast_report,
    }
    print(json.dumps(summary, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
