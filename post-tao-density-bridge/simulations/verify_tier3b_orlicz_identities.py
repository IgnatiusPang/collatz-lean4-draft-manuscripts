"""Campaign 15 Tier 3B Verifier (AST Loop-Free): L log L Orlicz Regularity,
3-Point KL-to-L1 Telescope, Gibbs Entropy, Weighted Renyi-H2, & Twisted Characteristic Decay.

Checks (zero for/while/comprehension AST nodes):
1. Pointwise & 3-simplex KL-to-L1 inequality:
   p * ln(3*p) <= 3*p*(p - 1/3) for p >= 0, and
   sum_{j=0..2} p_j ln(3 p_j) <= 3 * sum_{j=0..2} (p_j - 1/3)^2 <= 3 * sum_{j=0..2} |p_j - 1/3|.
2. Orlicz Psi(u) = u * ln(1 + u) bounds:
   - u * ln(1 + u) <= u * ln(u) + 1 for u > 0
   - finite-slice sign guard t * ln(t) >= -1 / e for t > 0
   - exact de la Vallee-Poussin Orlicz tail bound on pre-exhaustion Green densities G_m:
     sum_{y in E} G_m(y) mu_m(y) <= M * mu_m(E) + (1 / ln(1 + M)) * sum_y Psi(G_m(y)) mu_m(y).
3. Gibbs discrete Gaussian entropy bound H(A_s) <= 0.5 * ln(s) + C_1 (zero Stirling)
   and weighted Renyi-H2 mutual-information bound
   I(R_s; A_s) <= H(A_s) + ln(sum_{w:pi_s>0} pi_s(w)^(-1) sum_A p_s(A, w)^2).
4. Twisted geometric characteristic modulus |phi(theta)| = (5 - 4 cos(2 pi theta))^(-1/2) <= exp(-c theta^2)
   on |theta| <= 1/2 with explicit c = pi^2 / 5.
"""
from __future__ import annotations

import ast
from collections import Counter
from functools import reduce
import itertools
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


def xlog3x(p: float) -> float:
    return 0.0 if p <= 0.0 else p * math.log(3.0 * p)


def xlogx(p: float) -> float:
    return 0.0 if p <= 0.0 else p * math.log(p)


def verify_three_point_kl_le_l1() -> float:
    grid = tuple(map(lambda k: k / 200.0, range(201)))
    pt_diffs = tuple(map(lambda p: 3.0 * p * (p - 1.0 / 3.0) - xlog3x(p), grid))
    assert min(pt_diffs) >= -1e-15

    # Simplex grid N = 100
    n_grid = 100
    pairs = tuple(
        filter(
            lambda ij: ij[0] + ij[1] <= n_grid,
            itertools.product(range(n_grid + 1), range(n_grid + 1)),
        )
    )

    def check_triple(ij: tuple[int, int]) -> float:
        p0 = ij[0] / float(n_grid)
        p1 = ij[1] / float(n_grid)
        p2 = max(0.0, 1.0 - p0 - p1)
        kl = xlog3x(p0) + xlog3x(p1) + xlog3x(p2)
        l2 = 3.0 * ((p0 - 1.0 / 3.0) ** 2 + (p1 - 1.0 / 3.0) ** 2 + (p2 - 1.0 / 3.0) ** 2)
        l1 = 3.0 * (abs(p0 - 1.0 / 3.0) + abs(p1 - 1.0 / 3.0) + abs(p2 - 1.0 / 3.0))
        assert kl <= l2 + 1e-14
        assert l2 <= l1 + 1e-14
        assert kl <= math.log(3.0) + 1e-14
        return l1 - kl

    return min(map(check_triple, pairs))


def verify_orlicz_and_gibbs_bounds() -> tuple[float, float]:
    us = (1e-6, 1e-3, 0.05, 0.25, 0.5, 1.0, 2.0, 5.0, 25.0, 200.0)
    assert all(map(lambda u: u * math.log(1.0 + u) <= u * math.log(u) + 1.0 + 1e-14, us))
    ts = tuple(map(lambda k: k / 500.0, range(1, 1500)))
    assert all(map(lambda t: t * math.log(t) >= -1.0 / math.e - 1e-15, ts))

    # Exact negative binomial q_s(A) = C(A-1, s-1) * 2^(-A) for s = 1..20
    def check_s(s: int) -> float:
        a_vals = tuple(range(s, 8 * s + 40))
        qs = tuple(map(lambda a: math.comb(a - 1, s - 1) * (0.5 ** a), a_vals))
        h_a = -sum(map(xlogx, qs))
        # Elementary Gibbs bound: Z_s <= 1 + 2 * sqrt(pi * s), E[(A-2s)^2]/(4s) = 2s/(4s) = 0.5
        gibbs_upper = math.log(1.0 + 2.0 * math.sqrt(math.pi * s)) + 0.5
        assert h_a <= gibbs_upper + 1e-9
        return gibbs_upper - h_a

    min_slack = min(map(check_s, range(1, 21)))

    # Pre-exhaustion shell m = 12 Orlicz tail check
    m = 12
    s_steps = tuple(range(1, 4))
    odd_x = tuple(range((1 << m) + 1, 1 << (m + 1), 2))
    y_lo = 1 << 7
    y_hi = 1 << m

    def syr(x: int) -> int:
        v = 3 * x + 1
        return v >> ((v & -v).bit_length() - 1)

    def iter_syr(steps: int, x: int) -> int:
        return reduce(lambda cur, _: syr(cur), range(steps), x)

    def step_hits(s: int) -> Counter[int]:
        return Counter(
            filter(lambda y: y_lo <= y < y_hi and (y & 1) == 1, map(lambda x: iter_syr(s, x), odd_x))
        )

    counts = reduce(lambda a, b: a + b, map(step_hits, s_steps), Counter())
    odd_y = tuple(range(y_lo + 1, y_hi, 2))
    z_m = sum(map(lambda y: 1.0 / y, odd_y))
    denom = float(len(s_steps)) * float(len(odd_x))

    def y_entry(y: int) -> tuple[int, float, float]:
        mu_y = (1.0 / y) / z_m
        g_y = (counts.get(y, 0) / denom) / mu_y
        return (y, mu_y, g_y)

    entries = tuple(map(y_entry, odd_y))
    orlicz_int = sum(map(lambda e: e[1] * e[2] * math.log(1.0 + e[2]), entries))
    m_cut = 4.0
    ev_set = tuple(filter(lambda e: e[0] % 5 == 1, entries))
    lhs = sum(map(lambda e: e[1] * e[2], ev_set))
    mu_e = sum(map(lambda e: e[1], ev_set))
    rhs = m_cut * mu_e + orlicz_int / math.log(1.0 + m_cut)
    assert lhs <= rhs + 1e-12
    return (min_slack, orlicz_int)


def verify_renyi_mi_and_twisted_char() -> tuple[float, float]:
    # Exact DP at s = 5 for weighted Renyi-H2 -> MI inequality
    s = 5
    mod_s = 3 ** s
    tuples_b = tuple(itertools.product(range(1, 13), repeat=s))

    def eval_tuple(bs: tuple[int, ...]) -> tuple[int, int, float]:
        def step(acc: tuple[int, int, float], b: int) -> tuple[int, int, float]:
            r, a_sum, prob = acc
            inv2b = pow(2, -b, mod_s)
            return (((3 * r + 1) * inv2b) % mod_s, a_sum + b, prob * (0.5 ** b))

        return reduce(step, bs, (0, 0, 1.0))

    evals = tuple(map(eval_tuple, tuples_b))

    def accum(d: dict[tuple[int, int], float], item: tuple[int, int, float]) -> dict[tuple[int, int], float]:
        key = (item[0], item[1])
        d[key] = d.get(key, 0.0) + item[2]
        return d

    joint = reduce(accum, evals, {})
    tot = sum(joint.values())
    pi_w: dict[int, float] = {}
    q_a: dict[int, float] = {}
    list(
        map(
            lambda kv: (
                pi_w.__setitem__(kv[0][0], pi_w.get(kv[0][0], 0.0) + kv[1] / tot),
                q_a.__setitem__(kv[0][1], q_a.get(kv[0][1], 0.0) + kv[1] / tot),
            ),
            joint.items(),
        )
    )
    mi = sum(
        map(
            lambda kv: (kv[1] / tot)
            * math.log((kv[1] / tot) / (pi_w[kv[0][0]] * q_a[kv[0][1]])),
            joint.items(),
        )
    )
    h_a = -sum(map(xlogx, q_a.values()))
    renyi_collision = sum(
        map(lambda kv: ((kv[1] / tot) ** 2) / pi_w[kv[0][0]], joint.items())
    )
    assert mi <= h_a + math.log(renyi_collision) + 1e-12

    # Twisted characteristic modulus |phi(theta)| = (5 - 4 cos(2 pi theta))^(-1/2) <= exp(-(pi^2/5) theta^2)
    c_exp = (math.pi ** 2) / 5.0
    thetas = tuple(map(lambda k: (k - 500) / 1000.0, range(1001)))

    def char_gap(th: float) -> float:
        mod_phi = 1.0 / math.sqrt(5.0 - 4.0 * math.cos(2.0 * math.pi * th))
        gauss = math.exp(-c_exp * (th ** 2))
        assert mod_phi <= gauss + 1e-12
        return gauss - mod_phi

    max_gap = max(map(char_gap, thetas))
    return (mi, max_gap)


def main() -> None:
    t0 = time.perf_counter()
    self_path = pathlib.Path(__file__).resolve()
    assert_loop_free_ast(self_path)
    kl_slack = verify_three_point_kl_le_l1()
    gibbs_slack, orlicz_m12 = verify_orlicz_and_gibbs_bounds()
    mi_s5, char_gap = verify_renyi_mi_and_twisted_char()
    dt = time.perf_counter() - t0
    print(
        f"TIER3B_ORLICZ_IDENTITIES_PASSED: kl_min_slack={kl_slack:.3e}, "
        f"gibbs_slack={gibbs_slack:.4f}, orlicz_m12={orlicz_m12:.5f}, "
        f"mi_s5={mi_s5:.6f}, char_gap={char_gap:.4f}, AST=loop_free, elapsed={dt:.2f}s"
    )


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_tier3b_orlicz_identities.py | Approved | 2026-12-07
