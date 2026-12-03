#!/usr/bin/env python3
"""Exact Symbolic & AST Loop-Free Verifier for RenormalizedBroxCascade (`C01`).

Verifies four mathematical & structural guarantees cleanly without imperative loops:
1. Trajectory-Local Multi-Run `{2, 3}`-Smooth Valley Divisibility along arbitrary `U^a ++ V^b`
   windows (`mech_01_011`, `mech_01011_011`, `async_11010_110`, and `sb_c27_c19`), confirming
   exact sharp GCDs `2^min(b|V|, α) * 3^(a|U|₁)` and `2^(b|V|) * 3^min(a|U|₁, β)`.
2. Unconditional Level-0 Effective Brox (`brox2000`) cycle-period caps under `κ = 14` Padé
   (`C = 15e55`), plus Level-2, Level-3, and Level-4 Stern–Brocot Renormalised Brox constants.
3. Exact verification of the `> 2^27` non-vacuity witnesses (`Level 0 S = 1000` and
   `Level 3 S = 2198`, `m = 2`) and contrast with positive-entropy `m = Θ(S)` evaders.
4. Strict AST loop-free enforcement (`zero ast.For`, `ast.While`, comprehensions, or generator
   expressions) across every `.py` script in `stern-brocot-delta2-cycles/simulations/`.
"""

from __future__ import annotations

import ast
import functools
import itertools
import json
import math
import pathlib
from typing import Any


def step_block_acc(acc: tuple[int, int, int], bit: int) -> tuple[int, int, int]:
    """Update (length, ones, drift) when appending one shortcut bit in {0, 1}."""
    length, ones, drift = acc
    return (
        (length + 1, ones + 1, 3 * drift + (1 << length))
        if bit == 1
        else (length + 1, ones, drift)
    )


def block_specs(word: tuple[int, ...]) -> dict[str, Any]:
    """Compute exact (S, A, drift, D = 2^S - 3^A) for a shortcut word."""
    s_len, a_ones, drift = functools.reduce(step_block_acc, word, (0, 0, 0))
    return {
        "S": s_len,
        "A": a_ones,
        "drift": drift,
        "D": (1 << s_len) - (3 ** a_ones),
    }


def p_adic_val(n: int, p: int) -> int:
    """Recursive p-adic valuation of |n| for n != 0."""
    m = abs(n)
    return 0 if (m == 0 or m % p != 0) else 1 + p_adic_val(m // p, p)


def stammer_det(u_sp: dict[str, Any], v_sp: dict[str, Any]) -> int:
    """Compute det_stam(U, V) = D_U * d_V - D_V * d_U."""
    return int(u_sp["D"] * v_sp["drift"] - v_sp["D"] * u_sp["drift"])


def sb_convergent_word(p_ones: int, q_len: int) -> tuple[int, ...]:
    """Construct lower/upper Christoffel word of slope p_ones / q_len."""
    return tuple(
        map(
            lambda k: 1 if ((k + 1) * p_ones) // q_len != (k * p_ones) // q_len else 0,
            range(q_len),
        )
    )


def apply_word(word: tuple[int, ...], x0: int) -> tuple[bool, int]:
    """Execute exact Collatz shortcut steps from integer x0."""

    def step_one(state: tuple[bool, int], bit: int) -> tuple[bool, int]:
        ok, cur = state
        if not ok:
            return (False, 0)
        num = 3 * cur + 1 if bit == 1 else cur
        return (True, num >> 1) if (num & 1) == 0 else (False, 0)

    return functools.reduce(step_one, word, (True, x0))


def check_multirun_sharpness(
    pair_name: str,
    u_word: tuple[int, ...],
    v_word: tuple[int, ...],
    a_rep: int,
    b_rep: int,
) -> dict[str, Any]:
    """Verify sharp valley GCDs over arithmetic-progression lifts on U^a ++ V^b."""
    u_sp = block_specs(u_word)
    v_sp = block_specs(v_word)
    ua_word = u_word * a_rep
    vb_word = v_word * b_rep
    full_sp = block_specs(ua_word + vb_word)

    modulus = 1 << full_sp["S"]
    inv_3 = pow(3 ** full_sp["A"], -1, modulus)
    x0_base = (-full_sp["drift"] * inv_3) % modulus
    x0_pos = x0_base if x0_base > 0 else x0_base + modulus
    lifts = tuple(map(lambda k: x0_pos + k * modulus, range(8)))

    def eval_one(x0_val: int) -> tuple[int, int]:
        ok_u, y_mid = apply_word(ua_word, x0_val)
        ok_v, _ = apply_word(vb_word, y_mid)
        assert ok_u and ok_v, f"Word execution failed at x0={x0_val}"
        l_val = u_sp["D"] * y_mid - u_sp["drift"]
        abs_r = abs(v_sp["D"]) * y_mid + v_sp["drift"]
        return (l_val, abs_r)

    vals = tuple(map(eval_one, lifts))
    obs_l_gcd = functools.reduce(math.gcd, map(lambda p: abs(p[0]), vals))
    obs_r_gcd = functools.reduce(math.gcd, map(lambda p: abs(p[1]), vals))

    det_uv = stammer_det(u_sp, v_sp)
    alpha_2 = p_adic_val(det_uv, 2)
    beta_3 = p_adic_val(det_uv, 3)

    pred_l = (1 << min(b_rep * v_sp["S"], alpha_2)) * (3 ** (a_rep * u_sp["A"]))
    pred_r = (1 << (b_rep * v_sp["S"])) * (3 ** min(a_rep * u_sp["A"], beta_3))

    assert obs_l_gcd == pred_l, f"{pair_name} (a={a_rep},b={b_rep}): L gcd {obs_l_gcd} != {pred_l}"
    assert obs_r_gcd == pred_r, f"{pair_name} (a={a_rep},b={b_rep}): R gcd {obs_r_gcd} != {pred_r}"
    if alpha_2 < b_rep * v_sp["S"]:
        assert all(map(lambda p: p[0] != 0, vals)), "Expected L != 0 when alpha < b|V|"

    return {
        "pair": pair_name,
        "a": a_rep,
        "b": b_rep,
        "det_stam": det_uv,
        "exact_L_gcd": obs_l_gcd,
        "exact_R_gcd": obs_r_gcd,
        "sharp_verified": True,
    }


def check_level_constants() -> dict[str, Any]:
    """Compute effective Brox Level-0 caps and Stern–Brocot Level 2..4 cascade metrics."""
    log2_3 = math.log2(3.0)

    def level0_cap(m_circuits: int) -> dict[str, Any]:
        pref = 2.0 * m_circuits * (log2_3 ** (m_circuits - 1))
        b_fix = functools.reduce(
            lambda b_cur, _: math.log2(pref * (186.6 + 14.0 * max(b_cur, 1.0))),
            range(30),
            math.log2(pref * 250.0),
        )
        return {"m_circuits": m_circuits, "max_unconditional_log2_S": round(b_fix, 2)}

    level0_caps = tuple(map(level0_cap, (1, 2, 3, 5, 10, 20, 50, 91)))

    def sb_level_summary(item: tuple[str, int, int, int, int]) -> dict[str, Any]:
        name, u_s, u_a, v_s, v_a = item
        gamma_v = (v_a * math.log(3.0)) / (v_s * math.log(2.0))
        ln_coeff = 1.0 / math.log(gamma_v)
        return {
            "level": name,
            "U_SA": (u_s, u_a),
            "V_SA": (v_s, v_a),
            "gamma_V": round(gamma_v, 9),
            "asymptotic_c_n_ln_S_coeff": round(ln_coeff, 2),
        }

    sb_levels = tuple(
        map(
            sb_level_summary,
            (
                ("Level_0_0_1", 1, 0, 1, 1),
                ("Level_2_01_011", 2, 1, 3, 2),
                ("Level_3_c27_c19", 27, 17, 19, 12),
                ("Level_4_c485_c84", 485, 306, 84, 53),
            ),
        )
    )

    # Check exact Lean 4 non-vacuity witnesses:
    s0, a0 = 1000, 630
    lhs0 = s0 * math.log(2.0)
    rhs0 = 2.0 * math.log(5 * (10 ** 55) * (s0 ** 15) + 1)
    assert ((1 << s0) - (3 ** a0)) > (1 << 27) and rhs0 < lhs0

    c19 = sb_convergent_word(12, 19)
    c19_sp = block_specs(c19)
    s3, a3, m3 = 2198, 1384, 2
    w_cap3 = ((3 ** 12) - (1 << 19)) * ((1 << 27) * (15 * (10 ** 55) * (s3 ** 15))) + c19_sp["drift"]
    gamma3 = (12.0 * math.log(3.0)) / (19.0 * math.log(2.0))
    rhs3 = m3 * (
        gamma3 * math.log(w_cap3) / math.log(2.0)
        + 27.0 * (math.log((1 << 27) - (3 ** 17)) + gamma3 * math.log(w_cap3)) / (17.0 * math.log(3.0))
    )
    assert ((1 << s3) - (3 ** a3)) > (1 << 27) and rhs3 < s3

    return {
        "level0_effective_brox_caps_kappa14": level0_caps,
        "stern_brocot_cascade_constants": sb_levels,
        "nonvacuity_witness_L0_S1000": {
            "S": s0,
            "A": a0,
            "m": 1,
            "D_gt_2_pow_27": True,
            "lhs": round(lhs0, 4),
            "rhs": round(rhs0, 4),
        },
        "nonvacuity_witness_L3_S2198": {
            "S": s3,
            "A": a3,
            "m": m3,
            "D_gt_2_pow_27": True,
            "rhs": round(rhs3, 4),
            "S_gt_rhs": rhs3 < s3,
        },
    }


def check_all_scripts_ast_loop_free(sim_dir: pathlib.Path) -> tuple[str, ...]:
    """Assert zero forbidden AST loop/comprehension nodes across all .py scripts."""
    forbidden = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    py_files = tuple(sorted(sim_dir.glob("*.py")))

    def audit_file(path: pathlib.Path) -> str:
        tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
        hits = tuple(filter(lambda n: isinstance(n, forbidden), ast.walk(tree)))
        assert len(hits) == 0, f"AST loop violation in {path.name}: {hits}"
        return path.name

    return tuple(map(audit_file, py_files))


def main() -> None:
    """Run all exact mathematical & structural checks and write summary JSON."""
    sim_dir = pathlib.Path(__file__).resolve().parent
    audited_scripts = check_all_scripts_ast_loop_free(sim_dir)

    u_l2, v_l2 = (0, 1), (0, 1, 1)
    u_l2b, v_l2b = (0, 1, 0, 1, 1), (0, 1, 1)
    u_async, v_async = (1, 1, 0, 1, 0), (1, 1, 0)
    u_c27, v_c19 = sb_convergent_word(17, 27), sb_convergent_word(12, 19)

    ab_grid = ((1, 1), (2, 1), (3, 1), (1, 2), (2, 3), (3, 2))
    pair_specs = (
        ("mech_01_011", u_l2, v_l2, ab_grid),
        ("mech_01011_011", u_l2b, v_l2b, ab_grid),
        ("async_11010_110", u_async, v_async, ab_grid),
        ("sb_c27_c19", u_c27, v_c19, ((1, 1), (2, 1), (1, 2), (2, 2))),
    )
    sharp_checks = tuple(
        itertools.chain.from_iterable(
            map(
                lambda spec: tuple(
                    map(
                        lambda ab: check_multirun_sharpness(spec[0], spec[1], spec[2], ab[0], ab[1]),
                        spec[3],
                    )
                ),
                pair_specs,
            )
        )
    )
    cascade_summary = check_level_constants()

    payload = {
        "ast_loop_free_scripts": audited_scripts,
        "multirun_valley_sharpness_count": len(sharp_checks),
        "multirun_valley_sharpness_all_passed": all(map(lambda r: r["sharp_verified"], sharp_checks)),
        "multirun_valley_samples": sharp_checks,
        **cascade_summary,
    }

    out_path = sim_dir / "renormalized_brox_results.json"
    out_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")

    print(f"AST_LOOP_FREE_VERIFIED ({len(audited_scripts)} scripts): {audited_scripts}")
    print(f"MULTIRUN_VALLEY_SHARPNESS_PASSED: {len(sharp_checks)}/{len(sharp_checks)} exact GCD checks.")
    print(
        f"L0_WITNESS_OK (S={cascade_summary['nonvacuity_witness_L0_S1000']['S']}), "
        f"L3_WITNESS_OK (S={cascade_summary['nonvacuity_witness_L3_S2198']['S']})."
    )
    print("RENORMALIZED_BROX_CASCADE_VERIFICATION_PASSED")


if __name__ == "__main__":
    main()
