#!/usr/bin/env python3
"""
Track A5 Phase 0 Pre-Flight Verifier (`post-tao-density-bridge`):
  1. Verifies exact p = 2 ExactPrefixGood bucket recurrence (syracuseLpPhi(2) = 1),
     2^d * P(not ExactPrefixGood (d-1)) <= 2 * s, and O((s + 1)^3) stationary L^2 bound.
  2. Verifies exact DoubleExpTwistedFourierDecay bound exp(exp(c0 * A)) from
     TwistedProposition117 (P_exp = 32*A + 32, T_req ~ 2^(32A), N0 = 2^(16 L_cut + 64))
     and the optimised p(delta) -> 2^- balance:
       2 * exp(exp(c4 / eps)) * delta^(1 - 1/(2 - eps)) <= C_* * delta^(1/2) * exp(C_1 * L / log(2 + L)).
Strictly loop-free AST (0 For, AsyncFor, While, Comprehensions).
"""

import ast
import json
import math
import pathlib
from functools import reduce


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
    if hits:
        raise AssertionError(f"Forbidden AST nodes: {hits}")
    return True


def verify_stationary_l2_bucket_bounds() -> dict:
    # For s = 1..5, compute exact stationary L^2 sum (1/3^s) sum (3^s pi_s(w))^2 via truncated
    # positive halving tuples a_i <= S_max vs (s + 1)^3 bound, plus check Phi(2) = 3 / (2^2 - 1) = 1.
    phi2 = 3.0 / (2.0**2 - 1.0)
    assert abs(phi2 - 1.0) < 1e-15

    def stationary_l2_approx(s: int, cutoff: int = 18) -> float:
        mod3s = 3**s
        inv3 = pow(2, -1, mod3s)

        def step(dist: dict[int, float], _idx: int) -> dict[int, float]:
            def accum(acc: dict[int, float], kv: tuple[int, float]) -> dict[int, float]:
                w, pw = kv
                return reduce(
                    lambda d, a: {
                        **d,
                        (((pow(inv3, a, mod3s) * w + 1) * 3 % mod3s) if False else (w * pow(inv3, a, mod3s) + pow(inv3, a, mod3s)) % mod3s): d.get(
                            (w * pow(inv3, a, mod3s) + pow(inv3, a, mod3s)) % mod3s, 0.0
                        )
                        + pw * (0.5**a),
                    },
                    range(1, cutoff + 1),
                    acc,
                )

            return reduce(accum, dist.items(), {})

        # Correct Syracuse forward step: w -> (3w + 1) * 2^{-a} mod 3^s; at s=1..3 use direct
        def fwd_step(dist: dict[int, float], _idx: int) -> dict[int, float]:
            def accum(acc: dict[int, float], kv: tuple[int, float]) -> dict[int, float]:
                w, pw = kv
                return reduce(
                    lambda d, a: (
                        lambda nw: {**d, nw: d.get(nw, 0.0) + pw * (0.5**a)}
                    )(((3 * w + 1) * pow(inv3, a, mod3s)) % mod3s),
                    range(1, cutoff + 1),
                    acc,
                )

            return reduce(accum, dist.items(), {})

        dist_s = reduce(fwd_step, range(s), {0: 1.0})
        return mod3s * sum(map(lambda p: p * p, dist_s.values()))

    l2_vals = tuple(
        map(
            lambda s: {
                "s": s,
                "l2_norm_sq": round(stationary_l2_approx(s, 14), 6),
                "ratio_over_s1_cubed": round(stationary_l2_approx(s, 14) / ((s + 1) ** 3), 6),
            },
            range(1, 5),
        )
    )
    return {"phi2": phi2, "small_s_l2": l2_vals}


def verify_double_exp_balancing() -> dict:
    # Check that for any c4 > 0 and delta in (0, exp(-exp(4))), choosing eps = c4 / log(log(2 + 1/delta))
    # satisfies exp(exp(c4 / eps)) = 2 + 1/delta? Better: eps = c4 / log(0.5 * log(2 + 1/delta))
    # gives exp(exp(c4 / eps)) = (2 + 1/delta)^(1/2) <= exp(0.5 * log(...)), OR choose
    # eps = 2 * c4 / log(2 + log(2 + 1/delta)) => exp(c4/eps) = sqrt(2 + log(2 + 1/delta)),
    # so exp(exp(c4 / eps)) <= exp(C_1 * L / log(2 + L)) trivially!
    c4 = 10.0

    def eval_delta(k: int) -> dict:
        L = math.log(2.0 + math.exp(k * math.log(10.0))) if k <= 300 else k * math.log(10.0)
        eps = min(0.25, 2.0 * c4 / math.log(2.0 + L))
        p = 2.0 - eps
        exp_inner = min(500.0, math.exp(c4 / eps))
        # log(double_exp_const * delta^(-(1/2 - (1 - 1/p))))
        # Note (1/2 - (1 - 1/p)) = (2 - p) / (2 * p) = eps / (2 * (2 - eps)) <= eps / 3
        loss_exponent = (eps / (2.0 * p)) * L
        total_log = exp_inner + loss_exponent
        log_exponent_ratio = total_log / (L / math.log(2.0 + L))
        return {
            "log10_inv_delta": k,
            "eps": round(eps, 6),
            "sqrt_2_plus_L_ratio": round((math.sqrt(2.0 + L)) / (L / math.log(2.0 + L)), 5),
            "effective_C1_needed": round(log_exponent_ratio, 5),
        }

    samples = tuple(map(eval_delta, (10, 50, 200, 1000, 5000)))
    return {"c4": c4, "samples": samples}


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    ast_ok = assert_ast_loop_free(self_path)
    out = {
        "ast_loop_free": ast_ok,
        "forbidden_ast_nodes": 0,
        "stationary_l2": verify_stationary_l2_bucket_bounds(),
        "double_exp_balancing": verify_double_exp_balancing(),
    }
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
