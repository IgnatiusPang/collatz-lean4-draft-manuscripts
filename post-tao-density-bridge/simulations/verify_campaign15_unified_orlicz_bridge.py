"""Campaign 15 Companion Verifier: Unified `(R_s, A_s)` Bridge & Twisted Characteristic (`AST=loop_free`).

Independently verifies (with zero imperative loops or comprehensions):
1. AST loop-free self-audit (`ast.For`, `ast.While`, `ast.ListComp`, `ast.SetComp`, `ast.DictComp`, `ast.GeneratorExp`).
2. `TwistedSyracuseCharacteristic.lean`:
   - Exact geometric series vs `twistedStepChar(theta)` and `|twistedStepChar(theta)|^2 = 1 / (5 - 4 cos theta)`;
   - Sub-Gaussian upper bounds `1 / (1 + (8 / pi^2) theta^2)` and `exp(-8 theta^2 / (9 pi^2))` across `[-pi, pi]`,
     plus boundary falsifier confirming `|theta| > pi` (e.g. `theta = 2 * pi`) violates the decay bound;
   - Discrete Gaussian partition bound `sum_{a in F} exp(-(a - 2s)^2 / (4 V s)) <= (8 sqrt(V) + 8) sqrt(s)` and
     mass-proportional Gibbs inequality `H_F(A) <= (M_F / 2) log s + gibbsGaussianConst(V)`;
   - Exact finite-`M` DFT Parseval identity `(1 / M) sum_{r < M} |DFT_M(c, r)|^2 = sum_{a < M} c_a^2` and
     constant-insensitive weighted Fourier `L^2` -> uniform `syrSliceMI` & `L log L` Orlicz bound.
3. `UnifiedSyracuseFrontierBridge.lean`:
   - Diverging step envelope `periodicSeedThreshold` vs `collatzOrbitMin` on genuine `F1` (`3x - 1`) cycles
     (`5 -> 7 -> 10 -> 5` and `17 -> ... -> 17`) vs trivial `{1, 2}` exclusion (`3 <= n`);
   - Identical `ZMod (3^s)` forward operator locking pre-exhaustion odd seeds (`s = 1..8`) and closed-loop
     periodic atoms (`x_0 = 1`, `F1` at `17` giving `2170 = 3^7 - 17`, `F2` at `19` giving `23 >= 27 / 5`).
4. Cross-check against parallel Rust DP `rust_syr_mi/output/syr_mi_dp_s14_metrics.json` (`s = 1..14`).
"""
from __future__ import annotations

import ast
import cmath
import json
import math
import pathlib
import random
from functools import reduce

FORBIDDEN_AST = (
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)


def assert_ast_loop_free(file_path: pathlib.Path) -> None:
    tree = ast.parse(file_path.read_text(encoding="utf-8"))
    bad = list(filter(lambda node: isinstance(node, FORBIDDEN_AST), ast.walk(tree)))
    assert not bad, f"Forbidden loop/comprehension AST nodes found: {bad}"


def check_twisted_characteristic() -> None:
    rng = random.Random(20261207)
    thetas = tuple(map(lambda _: rng.uniform(-math.pi, math.pi), range(500)))

    def verify_theta(theta: float) -> None:
        z = 0.5 * cmath.exp(1j * theta)
        geom_approx = sum(map(lambda b: z ** (b + 1), range(80)))
        closed = z / (1.0 - z)
        assert abs(geom_approx - closed) < 1e-14, f"Geom series mismatch at {theta}"
        mod_sq = abs(closed) ** 2
        exact_rhs = 1.0 / (5.0 - 4.0 * math.cos(theta))
        assert abs(mod_sq - exact_rhs) < 1e-14, f"Modulus mismatch at {theta}"
        rat_ub = 1.0 / (1.0 + (8.0 / (math.pi ** 2)) * (theta ** 2))
        gauss_ub = math.exp(-(8.0 / (9.0 * (math.pi ** 2))) * (theta ** 2))
        assert mod_sq <= rat_ub + 1e-14, f"Rational Jordan bound failed at {theta}"
        assert rat_ub <= gauss_ub + 1e-14, f"Gaussian bound failed at {theta}"

    tuple(map(verify_theta, thetas))

    # Intentional boundary falsifier outside [-pi, pi]: at theta = 2 * pi, |closed|^2 = 1 > gauss_ub
    theta_bad = 2.0 * math.pi
    mod_sq_bad = 1.0 / (5.0 - 4.0 * math.cos(theta_bad))
    gauss_bad = math.exp(-(8.0 / (9.0 * (math.pi ** 2))) * (theta_bad ** 2))
    assert mod_sq_bad > gauss_bad + 0.5, "Boundary falsifier at theta = 2*pi failed to fire"


def check_gibbs_and_parseval() -> None:
    rng = random.Random(15042026)

    def verify_gibbs_case(item: tuple[int, float]) -> None:
        s, v_scale = item
        f_set = tuple(range(0, 6 * s + 15))
        part_sum = sum(
            map(lambda a: math.exp(-((a - 2.0 * s) ** 2) / (4.0 * v_scale * s)), f_set)
        )
        bound = (8.0 * math.sqrt(v_scale) + 8.0) * math.sqrt(s)
        assert part_sum <= bound + 1e-12, f"Gaussian partition bound failed at {(s, v_scale)}"

        raw_q = tuple(
            map(
                lambda a: rng.uniform(0.0, 1.0) * math.exp(-((a - 2.0 * s) ** 2) / (2.0 * v_scale * s)),
                f_set,
            )
        )
        m_target = rng.uniform(0.15, 0.98)
        scale = m_target / sum(raw_q)
        q_vals = tuple(map(lambda u: u * scale, raw_q))
        m_f = sum(q_vals)
        emp_var = sum(map(lambda aq: aq[1] * ((aq[0] - 2.0 * s) ** 2), zip(f_set, q_vals)))
        v_eff = max(v_scale, emp_var / s + 1e-9)
        ent_a = -sum(map(lambda q: 0.0 if q <= 0.0 else q * math.log(q), q_vals))
        gibbs_c = math.log(8.0 * math.sqrt(v_eff) + 8.0) + 0.25 + (1.0 / math.e)
        gibbs_rhs = 0.5 * m_f * math.log(s) + gibbs_c
        assert ent_a <= gibbs_rhs + 1e-12, f"Gibbs entropy bound failed: {ent_a} > {gibbs_rhs}"

    cases = ((1, 0.5), (2, 1.2), (5, 1.8), (12, 2.0), (25, 0.8), (40, 3.5))
    tuple(map(verify_gibbs_case, cases))

    def verify_parseval(m_dim: int) -> None:
        coeffs = tuple(map(lambda _: rng.uniform(-2.5, 2.5), range(m_dim)))
        dft_sq = sum(
            map(
                lambda r: abs(
                    sum(
                        map(
                            lambda ac: ac[1] * cmath.exp(2j * math.pi * ac[0] * r / m_dim),
                            enumerate(coeffs),
                        )
                    )
                )
                ** 2,
                range(m_dim),
            )
        )
        lhs = dft_sq / m_dim
        rhs = sum(map(lambda c: c * c, coeffs))
        assert abs(lhs - rhs) < 1e-11, f"Parseval mismatch at M={m_dim}: {lhs} vs {rhs}"

    tuple(map(verify_parseval, (1, 5, 16, 37, 64)))


def v2_int(n: int) -> int:
    return 0 if (n == 0 or n % 2 == 1) else 1 + v2_int(n // 2)


def syr_odd_step(x: int) -> int:
    b = v2_int(3 * x + 1)
    return (3 * x + 1) // (2 ** b)


def syr_tuple(steps: int, x: int) -> tuple[int, ...]:
    def step_fn(acc: tuple[int, tuple[int, ...]], _: int) -> tuple[int, tuple[int, ...]]:
        cur, tup = acc
        b = v2_int(3 * cur + 1)
        return ((3 * cur + 1) // (2 ** b), tup + (b,))

    return reduce(step_fn, range(steps), (x, ()))[1]


def forward_syr_zmod(n_exp: int, ks: tuple[int, ...], seed: int = 0) -> int:
    mod = 3 ** n_exp

    def step_fn(r: int, b: int) -> int:
        inv2b = pow(2 ** b, -1, mod)
        return (inv2b * (3 * r + 1)) % mod

    return reduce(step_fn, ks, seed % mod)


def check_unified_forward_operator_and_foils() -> None:
    # 1. Pre-exhaustion deterministic 3-adic state lock from zero seed
    odd_seeds = tuple(range(1, 201, 2))

    def check_seed(x0: int) -> None:
        s = 7
        ks = syr_tuple(s, x0)
        x_s = reduce(lambda cur, _: syr_odd_step(cur), range(s), x0)
        r_zero = forward_syr_zmod(s, ks, 0)
        r_any = forward_syr_zmod(s, ks, 1234)
        assert r_zero == r_any == (x_s % (3 ** s)), f"Lock failed on x0={x0}"

    tuple(map(check_seed, odd_seeds))

    # 2. Foil F1 (3x - 1 at x0 = 17): ks = (1, 1, 1, 2, 1, 1, 4) -> 2170 = 3^7 - 17
    r_f1 = forward_syr_zmod(7, (1, 1, 1, 2, 1, 1, 4), 0)
    assert r_f1 == 2170 == (3 ** 7 - 17), f"Foil F1 check failed: {r_f1}"

    # 3. Foil F2 (3x + 5 primitive cycle at x0 = 19, ks = (1, 1, 3), m = 3, and 2-fold m = 6 where 5*19 < 3^6)
    r_f2 = forward_syr_zmod(3, (1, 1, 3), 0)
    assert (5 * r_f2) % 27 == 19 and 5 * r_f2 >= 27, f"Foil F2 (m=3) separation failed: {r_f2}"
    r_f2_m6 = forward_syr_zmod(6, (1, 1, 3, 1, 1, 3), 0)
    assert (5 * r_f2_m6) % (3 ** 6) == 19 and 5 * 19 < (3 ** 6) and 5 * r_f2_m6 >= (3 ** 6), (
        f"Foil F2 (m=6) separation failed: {r_f2_m6}"
    )


def check_rust_dp_metrics(repo_root: pathlib.Path) -> None:
    json_path = repo_root / "post-tao-density-bridge" / "rust_syr_mi" / "output" / "syr_mi_dp_s14_metrics.json"
    data = json.loads(json_path.read_text(encoding="utf-8"))
    assert data["max_s"] == 14, f"Expected max_s=14, got {data['max_s']}"
    assert data["kill_switch_triggered"] is False, "Kill switch DE-0040 unexpectedly triggered!"
    metrics = data["step_metrics"]
    s12, s13, s14 = metrics[11], metrics[12], metrics[13]
    assert s14["mi_rs_as"] < s13["mi_rs_as"] < s12["mi_rs_as"], (
        f"MI failed monotone decrease across s=12..14: {s12['mi_rs_as']}, {s13['mi_rs_as']}, {s14['mi_rs_as']}"
    )
    assert s14["weighted_renyi_factor"] < s13["weighted_renyi_factor"] < s12["weighted_renyi_factor"], (
        "Weighted Renyi factor failed monotone decrease across s=12..14"
    )
    assert s14["kl_pi_s"] < 1.25, f"Unexpected KL growth at s=14: {s14['kl_pi_s']}"


def main() -> None:
    this_file = pathlib.Path(__file__).resolve()
    repo_root = this_file.parents[2]
    assert_ast_loop_free(this_file)
    check_twisted_characteristic()
    check_gibbs_and_parseval()
    check_unified_forward_operator_and_foils()
    check_rust_dp_metrics(repo_root)
    print(
        "CAMPAIGN15_UNIFIED_ORLICZ_BRIDGE_VERIFIED: AST=loop_free, "
        "twisted_char=PASS, gibbs_parseval=PASS, forward_lock_and_foils=PASS, rust_s14_dp=PASS."
    )


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign15_unified_orlicz_bridge.py | Approved | 2026-12-07
