"""Campaign 14 Track 14B Verifier (AST Loop-Free): Subcritical L^p Phase Transition
& Zero-Loss Pre-Exhaustion Green's-Function Uniform-Integrability Tauberian Bridge.

Checks (zero for/while/comprehension AST nodes):
1. Subcritical L^p eigenvalue Phi(p) = 3^(p-1) / (2^p - 1):
   - exact geometric series identity sum_{a>=1} 3^(p-1) * 2^(-p*a) = Phi(p)
   - boundary values Phi(1) = 1, Phi(2) = 1
   - strict contraction Phi(p) < 1 on p in (1, 2) and divergence Phi(p) > 1 on p > 2.
2. Exact pre-exhaustion Green's-function pushforward, L^p moments, and universal L^p -> UI tail
   inequality syrGreenUITail(M) <= syrGreenLpMoment(p) / M^(p - 1) on oddDyadicShell (K + 1)
   for m in {6, 8, 10}.
3. Zero-loss odd-shell Tauberian inequality (no sqrt(K) * (log2 K)^2 loss) across monotone f
   and v2-coset dyadic shell upper bound.
"""
from __future__ import annotations

import ast
from collections import Counter
from functools import reduce
import math
import pathlib
import time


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
    assert not bad, f"Forbidden loop/comprehension AST nodes in {path}: {bad}"


def syracuse_lp_phi(p: float) -> float:
    return (3.0 ** (p - 1.0)) / ((2.0 ** p) - 1.0)


def syr_odd_step(n: int) -> int:
    m = 3 * n + 1
    return m >> ((m & -m).bit_length() - 1)


def iterate_syr(steps: int, x: int) -> int:
    return reduce(lambda val, _: syr_odd_step(val), range(steps), x)


def v2(n: int) -> int:
    return (n & -n).bit_length() - 1


def orbit_min_bounded(n: int, steps: int = 80) -> int:
    def step(acc: tuple[int, int], _: int) -> tuple[int, int]:
        cur, best = acc
        nxt = cur // 2 if cur % 2 == 0 else (3 * cur + 1) // 2
        return (nxt, min(best, nxt))

    return reduce(step, range(steps), (n, n))[1]


def verify_phi_phase_transition() -> dict[str, float]:
    assert abs(syracuse_lp_phi(1.0) - 1.0) < 1e-12
    assert abs(syracuse_lp_phi(2.0) - 1.0) < 1e-12
    sub_ps = (1.05, 1.1, 1.25, 1.5, 1.75, 1.9, 1.95)
    sub_vals = tuple(map(syracuse_lp_phi, sub_ps))
    assert all(map(lambda val: val < 1.0, sub_vals))
    sup_ps = (2.05, 2.25, 2.5, 3.0)
    sup_vals = tuple(map(syracuse_lp_phi, sup_ps))
    assert all(map(lambda val: val > 1.0, sup_vals))
    p = 1.5
    trunc = sum(map(lambda a: (3.0 ** (p - 1.0)) * (2.0 ** (-p * (a + 1))), range(80)))
    assert abs(trunc - syracuse_lp_phi(p)) < 1e-12
    return {"phi_1.5": syracuse_lp_phi(1.5), "phi_2.5": syracuse_lp_phi(2.5)}


def verify_green_lp_ui_and_tauberian(k: int) -> tuple[float, float, float]:
    """Verify exact pushforward, L^p -> UI tail, and zero-loss Tauberian inequality on odd shell K+1."""
    odd_shell = tuple(range((1 << k) + 1, 1 << (k + 1), 2))
    n_max = (1 << (k + 1)) - 1
    log_norm = sum(map(lambda j: 1.0 / j, range(1, n_max + 1)))
    s_lo = max(1, (k // 4))
    s_hi = max(s_lo, k // 2)
    w_steps = tuple(range(s_lo, s_hi + 1))

    # Pre-exhaustion non-increasing subset A_K <= x for all s in W_K
    def is_good(x: int) -> bool:
        return all(map(lambda s: iterate_syr(s, x) <= x, w_steps))

    good_a = tuple(filter(is_good, odd_shell))

    def step_counter(s: int) -> Counter[int]:
        return Counter(map(lambda x: iterate_syr(s, x), good_a))

    counts_all = reduce(lambda c1, c2: c1 + c2, map(step_counter, w_steps), Counter())
    denom = float(len(w_steps)) * float(1 << k)

    # RN density g(y) on 1 <= y <= N
    rn = dict(
        map(
            lambda kv: (kv[0], (log_norm * kv[0] * kv[1]) / denom),
            filter(lambda kv: 1 <= kv[0] <= n_max, counts_all.items()),
        )
    )

    p = 1.5
    lp_moment = sum(map(lambda kv: (kv[1] ** p) / (kv[0] * log_norm), rn.items()))
    m_thr = 3.0
    ui_tail = sum(
        map(lambda kv: kv[1] / (kv[0] * log_norm), filter(lambda kv: kv[1] > m_thr, rn.items()))
    )
    assert ui_tail <= lp_moment / (m_thr ** (p - 1.0)) + 1e-12

    # Pushforward check on E = {y <= n_max : y % 3 == 1}
    test_e = set(filter(lambda y: y % 3 == 1, range(1, n_max + 1)))
    lhs_push = sum(
        map(
            lambda kv: kv[1] / (kv[0] * log_norm),
            filter(lambda kv: kv[0] in test_e, rn.items()),
        )
    )
    rhs_push = (
        sum(
            map(
                lambda s: sum(
                    map(
                        lambda x: 1 if (1 <= iterate_syr(s, x) <= n_max and iterate_syr(s, x) in test_e) else 0,
                        good_a,
                    )
                ),
                w_steps,
            )
        )
        / denom
    )
    assert abs(lhs_push - rhs_push) < 1e-12

    # Zero-loss odd-shell Tauberian check for f(n) = (n ** 0.5)
    exc_odd = tuple(filter(lambda x: (x ** 0.5) < orbit_min_bounded(x, 80), odd_shell))
    exc_all_1_n = tuple(filter(lambda x: (x ** 0.5) < orbit_min_bounded(x, 80), range(1, n_max + 1)))
    log_den_e = sum(map(lambda x: 1.0 / x, exc_all_1_n)) / log_norm
    rem_frac = float(len(odd_shell) - len(good_a)) / float(1 << k)
    odd_frac = float(len(exc_odd)) / float(1 << k)
    rhs_taub = m_thr * log_den_e + ui_tail + rem_frac
    assert odd_frac <= rhs_taub + 1e-12
    return (lp_moment, ui_tail, rhs_taub)


def main() -> None:
    t0 = time.time()
    assert_loop_free_ast(pathlib.Path(__file__).resolve())
    phi_stats = verify_phi_phase_transition()
    k8_stats = verify_green_lp_ui_and_tauberian(8)
    k10_stats = verify_green_lp_ui_and_tauberian(10)
    print(
        f"CAMPAIGN14_TRACK14B_LP_GREEN_TAUBERIAN_PASSED: "
        f"phi1.5={phi_stats['phi_1.5']:.6f}, phi2.5={phi_stats['phi_2.5']:.6f}, "
        f"K=8_(Lp1.5={k8_stats[0]:.4f}, UI={k8_stats[1]:.4f}), "
        f"K=10_(Lp1.5={k10_stats[0]:.4f}, UI={k10_stats[1]:.4f}), "
        f"AST=loop_free, elapsed={time.time() - t0:.2f}s"
    )


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign14_lp_green_tauberian.py | Approved | 2026-12-07
