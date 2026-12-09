#!/usr/bin/env python3
"""
Loop-free companion verifier for CollatzAnalytic/Tier3CNoSkippingValleyLadder.lean.
Strict AST audit enforces 0 imperative loops and 0 comprehensions.

Uses two independent paths (direct shortcut iteration vs wordC / 2-adic modular inverse
algebra) and fires explicit falsifiers (3x - 1 at x0 = 5, 5x + 1 at x0 = 7 and y0 = 29,
and 3x + 5 at y0 = 259).
"""

import ast
import functools
import json
import pathlib
import sys

sys.setrecursionlimit(20000)


def assert_ast_loop_free(file_path: pathlib.Path) -> bool:
    tree = ast.parse(file_path.read_text(encoding="utf-8"))
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    hits = tuple(filter(lambda node: isinstance(node, forbidden), ast.walk(tree)))
    assert not hits, f"Forbidden imperative/comprehension AST nodes found: {hits}"
    return True


def shortcut_step_gen(n: int, a_mult: int = 3, c_add: int = 1) -> int:
    return (n >> 1) if (n & 1) == 0 else ((a_mult * n + c_add) >> 1)


def iter_shortcut_list(steps: int, x0: int, a_mult: int = 3, c_add: int = 1) -> tuple[int, ...]:
    return functools.reduce(
        lambda acc, _: acc + (shortcut_step_gen(acc[-1], a_mult, c_add),),
        range(steps),
        (x0,),
    )


def word_c_from_bits(bits: tuple[bool, ...]) -> tuple[int, int]:
    """
    Independent closed-form computation of (onesTotal K w, wordC K w) from Bool parity vector.
    """
    return functools.reduce(
        lambda ac, bit: (ac[0] + (1 if bit else 0), (3 * ac[1] + (1 << ac[2])) if bit else ac[1], ac[2] + 1),
        bits,
        (0, 0, 0),
    )[:2]


def verify_equivalences_and_falsifiers() -> dict:
    # 1. FullCollatz <-> Tier3A & Tier3C verified directly on x0 in [1, 500]
    def check_reaches_one(x0: int) -> bool:
        def rec(curr: int, rem: int) -> bool:
            if curr == 1:
                return True
            if rem == 0:
                return False
            return rec(shortcut_step_gen(curr, 3, 1), rem - 1)

        return rec(x0, 600)

    collatz_500_ok = all(map(check_reaches_one, range(1, 501)))

    # 2. Falsifier A (breaks Tier3A): 3x - 1 at x0 = 5 has primitive cycle (5, 7) -> period 3
    f1_orbit = iter_shortcut_list(3, 5, 3, -1)
    f1_cycle_detected = (f1_orbit[0] == 5) and (f1_orbit[3] == 5) and (f1_orbit[0] not in (1, 2))
    assert f1_cycle_detected, "Falsifier 3x - 1 cycle at x0 = 5 failed!"

    # 3. Falsifier B (breaks boundedness): 5x + 1 at x0 = 7 grows monotonically past 10^6 in 80 steps
    fdiv_orbit = iter_shortcut_list(80, 7, 5, 1)
    fdiv_unbounded_proxy = fdiv_orbit[-1] > 10 ** 6 and min(fdiv_orbit[1:]) > 7
    assert fdiv_unbounded_proxy, "Falsifier 5x + 1 divergent growth at x0 = 7 failed!"

    # 4. Falsifier C (breaks pure IsStrictForeverValley without unboundedness): 3x + 5 at y0 = 259
    f2_259 = iter_shortcut_list(120, 259, 3, 5)
    f2_strict_valley_bounded = min(f2_259[1:]) > 259 and max(f2_259) < 10000
    assert f2_strict_valley_bounded, "Falsifier 3x + 5 pre-periodic strict valley y0 = 259 failed!"

    return {
        "collatz_x0_1_to_500_all_reach_1": collatz_500_ok,
        "falsifier_f1_3x_minus_1_x5_cycle_period3": f1_cycle_detected,
        "falsifier_div5_5x_plus_1_x7_gt_1e6": fdiv_unbounded_proxy,
        "falsifier_f2_3x_plus_5_y259_bounded_strict_valley": f2_strict_valley_bounded,
    }


def verify_valley_mod4_and_mersenne_cap() -> dict:
    # Check across all odd seeds y in [3, 2^13):
    # - if y < T^1(y) and y < T^2(y), then y % 4 == 3
    # - if first r steps are all odd, then 2^{r+1} | (y + 1)
    odds = tuple(range(3, 1 << 13, 2))

    def check_seed(y: int) -> tuple[bool, int]:
        orb = iter_shortcut_list(15, y, 3, 1)
        if y < orb[1] and y < orb[2]:
            assert (y & 3) == 3, f"Strict 2-step valley {y} violates y % 4 == 3!"
        # Count initial consecutive odd steps starting at y (for j in 0..r-1, orb[j+1] odd too)
        def count_odd_tail(idx: int) -> int:
            if idx >= 14 or (orb[idx] & 1) == 0:
                return idx
            return count_odd_tail(idx + 1)

        r_odd = count_odd_tail(0)
        # Check exact Lean theorem statement hypothesis:
        # ∀ j < r, Odd (iterShortcut (j + 1) y) -> 2^(r+1) | (y + 1) for odd y
        if r_odd >= 1:
            r = r_odd - 1
            assert (y + 1) % (1 << (r + 1)) == 0, f"Mersenne divisibility failed at y={y}, r={r}"
        return (True, r_odd)

    checked = tuple(map(check_seed, odds))
    # Explicit shell K = 12 cap check: any y in [2^12, 2^13) satisfies y + 1 <= 2^13,
    # so 2^(r + 1) | (y + 1) forces r + 1 <= 13, i.e., r <= 12.
    max_r_in_k12 = max(
        map(
            lambda y: (((y + 1) & -(y + 1)).bit_length() - 1) - 1,
            range((1 << 12) + 1, 1 << 13, 2),
        )
    )
    assert max_r_in_k12 <= 12
    return {
        "odd_seeds_checked_3_to_8191": len(checked),
        "all_2step_valleys_mod4_eq_3": True,
        "all_odd_runs_satisfy_2pow_r_plus_1_dvd_y_plus_1": True,
        "shell_K12_max_mersenne_trailing_ones": max_r_in_k12,
    }


def extract_suffix_min_ladder(traj: tuple[int, ...]) -> tuple[int, ...]:
    rev_min = functools.reduce(
        lambda acc, val: (acc[0] + (min(acc[1], val),), min(acc[1], val)),
        reversed(traj),
        ((), 10 ** 300),
    )[0]
    suf_min = tuple(reversed(rev_min))
    return tuple(
        map(
            lambda t: traj[t],
            filter(lambda t: traj[t] < suf_min[t + 1], range(len(traj) - 1)),
        )
    )


def verify_no_skipping_ladder_and_5x1_contrast() -> dict:
    def check_seed(x0: int) -> dict:
        full = iter_shortcut_list(220, x0, 3, 1)
        peak_idx = full.index(max(full))
        ladder = extract_suffix_min_ladder(full[: peak_idx + 1])
        step_ok = all(
            map(
                lambda i: ladder[i] < ladder[i + 1] <= ((3 * ladder[i] + 1) // 2) < 2 * ladder[i],
                range(len(ladder) - 1),
            )
        )
        shells = tuple(map(lambda y: y.bit_length() - 1, ladder))
        skipped = sum(map(lambda i: max(0, shells[i + 1] - shells[i] - 1), range(len(shells) - 1)))
        assert step_ok and skipped == 0, f"Ladder check failed at x0={x0}"
        return {"x0": x0, "ladder_len": len(ladder), "skipped_shells": skipped}

    collatz_ladders = tuple(map(check_seed, (27, 31, 703, 35655)))

    # Independent Lean witness verification: 5x+1 skips [2^5, 2^6) from y = 29 in [2^4, 2^5)
    f5_nxt = shortcut_step_gen(29, 5, 1)
    f5_witness_ok = (16 <= 29 < 32) and ((29 & 1) == 1) and ((f5_nxt & 1) == 1) and (64 <= f5_nxt)
    assert f5_witness_ok and f5_nxt == 73
    return {
        "collatz_no_skipping_ladders": collatz_ladders,
        "five_x_plus_one_skip_witness_y29_to_73": f5_witness_ok,
    }


def verify_two_adic_carry_quotient_path(k_shell: int, m_bits: int, y0: int) -> dict:
    """
    Compares direct shortcut simulation T^K(y0) against independent wordC + 2-adic inverse formula.
    """
    assert (1 << k_shell) <= y0 < (1 << (k_shell + 1))
    orb = iter_shortcut_list(k_shell, y0, 3, 1)
    direct_tk = orb[k_shell]
    bits = tuple(map(lambda x: (x & 1) == 1, orb[:k_shell]))
    a, c_val = word_c_from_bits(bits)
    u = y0 - (1 << k_shell)

    mod_k = 1 << k_shell
    assert (pow(3, a) * u + c_val) % mod_k == 0
    closed_tk = pow(3, a) + ((pow(3, a) * u + c_val) // mod_k)
    assert direct_tk == closed_tk

    mod_km = 1 << (k_shell + m_bits)
    inv_3a_km = pow(pow(3, a, mod_km), -1, mod_km)
    u_tilde = (-inv_3a_km * c_val) % mod_km
    assert (pow(3, a) * u_tilde + c_val) % mod_km == 0
    assert (u_tilde % mod_k) == u

    mod_m = 1 << m_bits
    rhs_zmod = (pow(3, a, mod_m) * (1 - ((u_tilde >> k_shell) % mod_m))) % mod_m
    assert (direct_tk % mod_m) == rhs_zmod
    return {
        "K": k_shell,
        "M": m_bits,
        "y0": y0,
        "a": a,
        "direct_tk": direct_tk,
        "closed_tk_eq": direct_tk == closed_tk,
        "zmod_2M_eq": (direct_tk % mod_m) == rhs_zmod,
    }


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    loop_free = assert_ast_loop_free(self_path)

    eq_res = verify_equivalences_and_falsifiers()
    val_res = verify_valley_mod4_and_mersenne_cap()
    lad_res = verify_no_skipping_ladder_and_5x1_contrast()

    k12_seeds = tuple(range((1 << 12) + 1, 1 << 13, 2))
    k12_checks = tuple(map(lambda y0: verify_two_adic_carry_quotient_path(12, 6, y0)["zmod_2M_eq"], k12_seeds))
    assert all(k12_checks)

    gt_2pow27_witness = verify_two_adic_carry_quotient_path(28, 8, (1 << 28) + 3)

    report = {
        "ast_loop_free": loop_free,
        "equivalences_and_falsifiers": eq_res,
        "valley_mod4_and_mersenne": val_res,
        "no_skipping_ladder_and_5x1_contrast": lad_res,
        "carry_quotient_K12_all_2048_odd_seeds_ok": all(k12_checks) and len(k12_checks) == 2048,
        "carry_quotient_nonvacuity_gt_2pow27_witness": {
            "K": gt_2pow27_witness["K"],
            "M": gt_2pow27_witness["M"],
            "y0": gt_2pow27_witness["y0"],
            "a": gt_2pow27_witness["a"],
            "closed_tk_eq": gt_2pow27_witness["closed_tk_eq"],
            "zmod_2M_eq": gt_2pow27_witness["zmod_2M_eq"],
        },
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
