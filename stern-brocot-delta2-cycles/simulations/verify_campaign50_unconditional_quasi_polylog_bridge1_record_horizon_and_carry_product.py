#!/usr/bin/env python3
"""
Campaign 50 Numerical & AST-Loop-Free Companion Verification Script.

Verifies:
1. Self-AST check (0 banned loop or comprehension nodes).
2. Track 50A (Bridge 1):
   - Asymmetric [0, L1] x [0, L2] Bugeaud-Laurent p = 3 parameter inequalities
     (C2=48, C1=2400, CK=9600, CR=200, R_min=20_000_000) across h in (1, 2, 10, 1000, 10^6),
   - DE-0115 symmetric-grid cubic-vs-quadratic height failure at h = 100,
   - Exact 3-adic Lifting-The-Exponent v3(2^N +/- 1) <= 1 + v3(N) for N in [1, 120],
   - Adaptive geometric upward-v3 schedule r_{k+1} = r_k + W_k + 4 fitting inside L / 12.
3. Track 50B (Tier 3C):
   - Exact first-peak offset r_N == v2(u_N + 1) - 1 on Syracuse seed 27 (45 steps),
   - Exact finite-difference 2-adic lock v2(2^DeltaS * (u_{N+K}+1) - 3^K * (u_N+1)) == v2(u_N + 1),
   - Exact 3-logarithm valley-tail sandwich 0 < DeltaS*log(2) - K*log(3) + log((u_{N+K}+1)/(u_N+1)) <= V_N.
4. Track 50C (Tier 3A):
   - Exact Fraction cyclic valley carry-product identity on primitive cycles (c = 47, c = 5),
   - Disjoint dual-arc (v_min -> v_max -> v_min) return-arc slope inequality,
   - Minimal c = 5, m = 3, [19, 31, 49] witness and infinite scale-matched F2 1-valley
     Steiner circuit family across 8 dyadic-centred exponents h.
"""

import ast
import functools
import math
import pathlib
import sys
from fractions import Fraction


BANNED_AST_NODES = (
    ast.For,
    ast.While,
    ast.AsyncFor,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)


def check_ast_loop_free(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    banned = tuple(filter(lambda n: isinstance(n, BANNED_AST_NODES), ast.walk(tree)))
    assert len(banned) == 0, f"Banned AST loop/comprehension nodes found: {banned}"


def v_p(n: int, p: int) -> int:
    if n == 0:
        raise ValueError("v_p(0) undefined")
    n = abs(n)
    def step(val: int, acc: int) -> int:
        return step(val // p, acc + 1) if val % p == 0 else acc
    return step(n, 0)


def verify_track50a() -> None:
    c2, c1, ck, cr, r_min = 48, 2400, 9600, 200, 20_000_000

    def check_pair(h: int, r: int) -> tuple[float, float]:
        l1 = c1 * h * r
        l2 = c2 * r
        k = ck * h * r
        zb = (k - 1) + (r - 1) + math.isqrt(8 * (l1 + 1) * (l2 + 1) * (k - 1) * (r - 1))
        grid = (l1 + 1) * (l2 + 1)
        assert zb < grid, f"Zero bound violated at h={h}, R={r}: {zb} >= {grid}"
        return (zb / grid, 1.0)

    ratios = tuple(map(lambda h: check_pair(h, r_min), (1, 2, 10, 1000, 10**6)))
    lhs_coeff = (49 / 128) * (ck ** 2) * math.log(3)
    term3_coeff = ck * (c1 * math.log(4) + 2 * c2 * math.log(3))
    term2_coeff = (ck ** 2) * (1.0 / cr + math.log(c2 * r_min + 1) / r_min)
    assert term2_coeff + term3_coeff < 0.90 * lhs_coeff

    # DE-0115 symmetric-grid failure at h = 100
    h_de = 100
    sym_upper = ck * (2 * h_de * 200) * math.log(3) * (h_de ** 2)
    sym_lower = lhs_coeff * (h_de ** 2)
    assert sym_upper > sym_lower

    # 3-adic LTE check across N in [1, 120]
    def check_lte(n: int) -> bool:
        vn = v_p(n, 3)
        v_sub = v_p((1 << n) - 1, 3)
        v_add = v_p((1 << n) + 1, 3)
        assert v_sub <= 1 + vn and v_add <= 1 + vn
        return True

    assert all(map(check_lte, range(1, 121)))

    # Adaptive geometric schedule test
    def step_sched(k: int, r_cur: int, w_fn) -> list[int]:
        if k == 0:
            return [r_cur]
        return [r_cur] + step_sched(k - 1, r_cur + w_fn(r_cur) + 4, w_fn)

    l_test = 1 << 40
    log_l = l_test.bit_length() - 1
    sched = step_sched(6, 20, lambda r: 10 * r)
    assert sched[-1] < l_test // 12 and len(sched) == 7
    print(
        f"[50A] PASS: max(zb/grid)={max(map(lambda p: p[0], ratios)):.4f}, "
        f"det_ratio={(term2_coeff + term3_coeff)/lhs_coeff:.4f} < 0.90, "
        f"DE-0115 sym_ratio={sym_upper/sym_lower:.2f} > 1, 120/120 LTE checks passed, log2(L)={log_l}."
    )


def syr_orbit_rec(x: int, steps: int, u_acc: tuple[int, ...], a_acc: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    if steps == 0:
        return (u_acc + (x,), a_acc)
    y = 3 * x + 1
    e = (y & -y).bit_length() - 1
    return syr_orbit_rec(y >> e, steps - 1, u_acc + (x,), a_acc + (e,))


def verify_track50b() -> None:
    u, a = syr_orbit_rec(27, 45, (), ())

    def check_n(n: int) -> bool:
        v2_u1 = ((u[n] + 1) & -(u[n] + 1)).bit_length() - 1
        r_n = next(filter(lambda k: a[n + k] >= 2, range(len(a) - n)))
        assert r_n == v2_u1 - 1, f"First-peak offset mismatch at N={n}: {r_n} != {v2_u1 - 1}"

        # Remaining exact excess series up to horizon len(a)
        terms = tuple(
            map(
                lambda k: ((1 << sum(a[n : n + k])) / (3.0 ** (k + 1))) * ((1 << a[n + k]) - 2),
                range(0, len(a) - n),
            )
        )
        e_n_approx = sum(terms)
        v_n_approx = math.log(1.0 + e_n_approx / (u[n] + 1.0))

        def check_k(k: int) -> bool:
            ds = sum(a[n : n + k])
            delta = (1 << ds) * (u[n + k] + 1) - (3 ** k) * (u[n] + 1)
            assert delta > 0
            assert v_p(delta, 2) == v2_u1
            three_log = ds * math.log(2.0) - k * math.log(3.0) + math.log((u[n + k] + 1.0) / (u[n] + 1.0))
            assert 0.0 < three_log <= v_n_approx + 1e-12
            return True

        assert all(map(check_k, range(v2_u1, 36 - n)))
        return True

    assert all(map(check_n, range(25)))
    print("[50B] PASS: 25/25 start indices on seed 27 pass first-peak v2 lock, finite-diff v2 lock, and 3-log sandwich.")


def find_valleys(a: tuple[int, ...]) -> tuple[int, ...]:
    m = len(a)
    return tuple(filter(lambda i: a[(i - 1) % m] >= 2, range(m)))


def valley_step(a: tuple[int, ...], v: int) -> tuple[int, int, int]:
    m = len(a)
    def walk(h: int) -> tuple[int, int, int]:
        idx = (v + h) % m
        if a[idx] >= 2:
            return (h + 1, a[idx] - 1, (idx + 1) % m)
        return walk(h + 1)
    if a[v] >= 2:
        return (1, a[v] - 1, (v + 1) % m)
    return walk(1)


def verify_cycle_geometry(c: int, x: tuple[int, ...], a: tuple[int, ...]) -> tuple[int, int]:
    m = len(x)
    s = sum(a)
    # Verify cycle recurrence
    assert all(
        map(
            lambda t: (1 << a[t]) * x[(t + 1) % m] == 3 * x[t] + c,
            range(m),
        )
    )
    v_set = find_valleys(a)
    assert len(v_set) >= 1
    v_min = min(range(m), key=lambda i: x[i])
    assert v_min in v_set

    steps = tuple(map(lambda v: (v, valley_step(a, v)), v_set))
    next_map = dict(map(lambda p: (p[0], p[1][2]), steps))

    # Verify exact rational carry-product identity
    rhs_prod = functools.reduce(
        lambda acc, p: acc * (1 + Fraction(c * ((1 << p[1][1]) - 1), (1 << p[1][1]) * x[p[1][2]] + c)),
        steps,
        Fraction(1, 1),
    )
    assert rhs_prod == Fraction(1 << s, 3 ** m), f"Carry product mismatch: {rhs_prod} != {Fraction(1 << s, 3 ** m)}"

    # Check single-orbit transitivity and dual-arc return inequality when |V| >= 2
    def orbit_list(cur: int, rem: int, acc: tuple[int, ...]) -> tuple[int, ...]:
        return acc if rem == 0 else orbit_list(next_map[cur], rem - 1, acc + (cur,))

    orb = orbit_list(v_min, len(v_set), ())
    assert set(orb) == set(v_set)

    if len(v_set) >= 2:
        v_max = max(v_set, key=lambda v: x[v])
        idx_max = orb.index(v_max)
        p_down = orb[idx_max:]
        step_dict = dict(steps)
        s_down = sum(map(lambda v: step_dict[v][0] + step_dict[v][1], p_down))
        h_down = sum(map(lambda v: step_dict[v][0], p_down))
        lhs_ret = (3 ** h_down) * (x[v_max] + c)
        rhs_ret = (1 << s_down) * (x[v_min] + c)
        assert lhs_ret < rhs_ret, f"Dual-arc return carry failed: {lhs_ret} >= {rhs_ret}"

    return (len(v_set), x[v_min])


def dyadic_centre(h: int) -> tuple[int, int]:
    th = 3 ** h
    nh = th.bit_length()
    if (1 << nh) + (1 << h) < 2 * th:
        return (h, nh - h)
    return (h + 1, nh + 1 - (h + 1))


def verify_track50c() -> None:
    # Check c=47 (multi-valley) and c=5 (1-circuit)
    v47, min47 = verify_cycle_geometry(47, (89, 157, 259, 103), (1, 1, 3, 2))
    v5, min5 = verify_cycle_geometry(5, (19, 31, 49), (1, 1, 3))
    assert v47 == 2 and min47 == 89 and v5 == 1 and min5 == 19

    # Check infinite F2 1-valley Steiner circuit family across 8 exponents
    def check_family(h0: int) -> tuple[int, int, int]:
        k, d = dyadic_centre(h0)
        c_raw = (1 << (k + d)) - (3 ** k)
        x_raw = tuple(map(lambda t: (3 ** t) * (1 << (k - t)) * ((1 << d) - 1) - c_raw, range(k)))
        a_vec = tuple(map(lambda t: 1 if t + 1 < k else d + 1, range(k)))
        g = math.gcd(x_raw[0], c_raw)
        c = c_raw // g
        x = tuple(map(lambda val: val // g, x_raw))
        assert c >= 2 and min(x) > c and min(x) >= h0
        vcnt, xmin = verify_cycle_geometry(c, x, a_vec)
        assert vcnt == 1
        return (c, k, xmin)

    fam = tuple(map(check_family, (4, 5, 7, 10, 15, 20, 30, 45)))
    print(f"[50C] PASS: c=47 (|V|=2), c=5 (|V|=1), and 8/8 infinite F2 1-valley Steiner circuits verified (last={fam[-1]}).")


def main() -> int:
    this_file = pathlib.Path(__file__).resolve()
    check_ast_loop_free(this_file)
    verify_track50a()
    verify_track50b()
    verify_track50c()
    print("CAMPAIGN50_COMPANION_VERIFICATION_PASSED: 0 banned AST nodes; all Track 50A/50B/50C checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
