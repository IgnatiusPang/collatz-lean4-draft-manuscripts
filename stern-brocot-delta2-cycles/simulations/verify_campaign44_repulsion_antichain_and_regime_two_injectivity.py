"""AST-loop-free numerical verifier for Campaign 44 (Tracks 44A, 44B, 44C)."""

import ast
import functools
import itertools
import math
import pathlib
from fractions import Fraction


BANNED_AST_NODES = (
    ast.For,
    ast.AsyncFor,
    ast.While,
    ast.ListComp,
    ast.SetComp,
    ast.DictComp,
    ast.GeneratorExp,
)


def assert_ast_loop_free(script_path: pathlib.Path) -> tuple[bool, int]:
    tree = ast.parse(script_path.read_text(encoding="utf-8"))
    banned = tuple(filter(lambda n: isinstance(n, BANNED_AST_NODES), ast.walk(tree)))
    assert not banned, f"Banned loop/comprehension AST nodes detected: {len(banned)}"
    return True, len(banned)


def srem(modulus_exp: int, val_mod: int) -> int:
    mod = 1 << modulus_exp
    r = val_mod % mod
    return r - mod if 2 * r > mod else r


def dual_ladder_srem(L: int, M: int, K: int, xi: int) -> int:
    mod_L = 1 << L
    inv3_L = pow(3, -1, mod_L)
    proj = (xi * pow(inv3_L, K, mod_L)) % mod_L
    return srem(M, proj)


def proj3_residue(L: int, xi: int, r: int, a: int) -> int:
    M = L - 3 * r
    mod_L = 1 << L
    mod_M = 1 << M
    inv3_L = pow(3, -1, mod_L)
    return ((xi * pow(inv3_L, a + 1, mod_L)) % mod_L) % mod_M


def padic_val(p: int, n: int) -> int:
    if n == 0:
        return 0
    v = abs(n)

    def step(acc: tuple[int, int]) -> tuple[int, int]:
        cnt, rem = acc
        return (cnt + 1, rem // p) if rem % p == 0 else acc

    def recurse(cnt: int, rem: int) -> int:
        return recurse(cnt + 1, rem // p) if rem % p == 0 else cnt

    return recurse(0, v)


def verify_track_44a() -> dict[str, object]:
    L = 18
    M = 12
    xis = (1, 7, 13, 129, 4099)

    def check_xi(xi: int) -> tuple[bool, int, float]:
        keys = tuple(range(L + 1))

        def is_three_free_box(K: int) -> bool:
            u = dual_ladder_srem(L, M, K, xi)
            return u != 0 and (u % 3 != 0) and (4 * abs(u) <= (1 << M))

        chain = tuple(filter(is_three_free_box, keys))

        def check_pair(pair: tuple[int, int]) -> bool:
            k1, k2 = pair
            u1 = dual_ladder_srem(L, M, k1, xi)
            u2 = dual_ladder_srem(L, M, k2, xi)
            pow3 = 3 ** (k2 - k1)
            congr_ok = ((pow3 * u2 - u1) % (1 << M)) == 0
            repel_ok = 3 * (1 << M) <= 4 * pow3 * abs(u2)
            return congr_ok and repel_ok

        pairs = tuple(itertools.pairwise(chain))
        pairs_ok = all(map(check_pair, pairs))
        tel_sum = sum(
            map(
                lambda p: math.log((3.0 * (1 << M)) / (4.0 * abs(dual_ladder_srem(L, M, p[1], xi)))),
                pairs,
            )
        )
        tel_ok = tel_sum <= L * math.log(3.0) + 1e-12

        def check_D(D: int) -> bool:
            s_d = tuple(
                filter(
                    lambda K: (
                        (u := dual_ladder_srem(L, M, K, xi)) != 0
                        and u % 3 != 0
                        and 4 * (1 << D) * abs(u) <= (1 << M)
                    ),
                    keys,
                )
            )
            return len(s_d) <= (2 * L) // D + 2

        caps_ok = all(map(check_D, (1, 2, 3, 4)))
        return (pairs_ok and tel_ok and caps_ok), len(chain), tel_sum

    results = tuple(map(check_xi, xis))
    assert all(map(lambda r: r[0], results)), f"Track 44A ladder repulsion failed: {results}"

    # Verify exhausted anti-reentry lock for r = 1, da <= 4
    def check_anti_reentry(xi: int, a: int) -> bool:
        r = 1
        s1 = srem(L - 3 * r, proj3_residue(L, xi, r, a))
        if not (s1 % 3 != 0 and 160 * abs(s1) <= (1 << (L - 3 * r))):
            return True

        def check_step(dr: int, da_max: int) -> bool:
            def check_da(da: int) -> bool:
                s2 = srem(L - 3 * (r + dr), proj3_residue(L, xi, r + dr, a + da))
                if 160 * abs(s2) <= (1 << (L - 3 * (r + dr))):
                    return da == 0 and (s2 % 3 != 0) and (s2 == s1) and ((s2 % 81) != 0)
                return True

            return all(map(check_da, range(da_max + 1)))

        return check_step(1, 3) and check_step(2, 4)

    anti_grid = tuple(itertools.product((5, 19, 137, 257), range(6)))
    assert all(map(lambda pair: check_anti_reentry(pair[0], pair[1]), anti_grid)), "Anti-reentry failed"
    return {
        "L": L,
        "M": M,
        "tested_xis": len(xis),
        "max_chain_len": max(map(lambda r: r[1], results)),
        "max_tel_sum": round(max(map(lambda r: r[2], results)), 6),
    }


def sap_q_bound(a: int) -> int:
    # Exact certified table from SyracuseAntichainPowerDecayRefutationCore.sapQ
    table = (
        0,
        12754, 8414, 5551, 3662, 2416, 1594, 1051, 693, 457,
        302, 199, 131, 86, 57, 37, 24, 16, 10,
    )
    return table[a]


def verify_track_44b() -> dict[str, object]:
    sap_w9 = (1090, 1650, 820, 720, 470, 1250)
    D = 10000
    a_vals = tuple(range(1, 19))
    residues_mod27 = tuple(filter(lambda r: r % 3 != 0, range(1, 27)))
    idx_map = {1: 0, 2: 1, 4: 2, 5: 3, 7: 4, 8: 5}

    q_pow5_ok = all(map(lambda a: (sap_q_bound(a) ** 5) * (1 << (3 * a)) <= 27 * (D ** 5), a_vals))
    assert q_pow5_ok, "sapQ_pow5_cert failed"

    def exact_ratio(res: int) -> float:
        def term_num(a: int) -> int:
            num = (1 << a) * res - 1
            if num % 3 != 0:
                return 0
            c_mod9 = (num // 3) % 9
            if c_mod9 not in idx_map:
                return 0
            w_c = sap_w9[idx_map[c_mod9]]
            return w_c * sap_q_bound(a)

        total_num = sum(map(term_num, a_vals))
        denom = sap_w9[idx_map[res % 9]] * D
        return total_num / denom

    ratios = tuple(map(exact_ratio, residues_mod27))
    min_ratio = min(ratios)
    assert min_ratio > 1.01, f"DE-0110 ratio {min_ratio} failed 101/100 floor"

    # Verify exact rational valley-to-valley remainder recurrence on a Syracuse run from seed 27
    def syr_next(u: int) -> tuple[int, int]:
        val = 3 * u + 1
        a = padic_val(2, val)
        return val // (1 << a), a

    def gen_u(n: int, curr: int) -> tuple[tuple[int, int], ...]:
        if n == 0:
            return ()
        nxt, a = syr_next(curr)
        return ((curr, a),) + gen_u(n - 1, nxt)

    orbit = gen_u(15, 27)
    T = len(orbit)
    # Build finite backward remainder approximation E_t with E_T = 1/3 (exact rational recurrence check)
    def build_E_rev(idx: int, E_next: Fraction) -> tuple[Fraction, ...]:
        if idx < 0:
            return ()
        _, a_i = orbit[idx]
        E_curr = (Fraction(1 << a_i, 1) * E_next + Fraction((1 << a_i) - 2, 1)) / Fraction(3, 1)
        return (E_curr,) + build_E_rev(idx - 1, E_curr)

    E_seq = tuple(reversed(build_E_rev(T - 1, Fraction(1, 3)))) + (Fraction(1, 3),)
    # Pick N = 0 (u_0 = 27, h = v2(28) = 2, a_0 = 1, a_1 = 2)
    h = padic_val(2, orbit[0][0] + 1)
    d = orbit[h - 1][1]
    lhs = Fraction(1 << (h - 1 + d), 1) * E_seq[h]
    rhs = Fraction(3 ** h, 1) * E_seq[0] - Fraction((1 << (h - 1)) * ((1 << d) - 2), 1)
    assert lhs == rhs and h == 2 and d >= 2, f"Valley remainder recurrence mismatch: {lhs} vs {rhs}"

    return {
        "min_mod9_pow5_ratio": round(min_ratio, 6),
        "de0110_threshold": 1.01,
        "valley_remainder_recurrence_h": h,
        "valley_remainder_recurrence_d": d,
    }


def three_free_part_nat(n: int) -> int:
    return three_free_part_nat(n // 3) if n % 3 == 0 else n


def verify_track_44c() -> dict[str, object]:
    x = (131, 203, 311, 473, 179, 275, 419, 635, 959, 1445, 1087, 1637, 1231, 1853, 1393)
    a = (1, 1, 1, 3, 1, 1, 1, 1, 1, 2, 1, 2, 1, 2, 5)
    c = 13
    m = 15
    assert len(x) == m and len(a) == m
    steps_ok = all(map(lambda t: (1 << a[t]) * x[(t + 1) % m] == 3 * x[t] + c, range(m)))
    all_gt_c = all(map(lambda xt: xt > c, x))
    assert steps_ok and all_gt_c

    valleys = tuple(filter(lambda t: a[(t - 1) % m] >= 2, range(m)))
    assert valleys == (0, 4, 10, 12, 14)

    def valley_tuple(idx_pos: int) -> tuple[int, int, int, int, int]:
        v = valleys[idx_pos]
        v_next = valleys[(idx_pos + 1) % len(valleys)]
        h_v = padic_val(2, x[v] + c)
        u_v = (x[v] + c) // (1 << h_v)
        peak_idx = (v + h_v - 1) % m
        d_v = a[peak_idx] - 1
        assert 2 ** (d_v) * x[v_next] + c == (3 ** h_v) * u_v
        return v, h_v, d_v, u_v, three_free_part_nat(u_v)

    vt = tuple(map(valley_tuple, range(len(valleys))))
    P = sum(a)
    sum_d = sum(map(lambda item: item[2], vt))
    assert sum_d == P - m == 9
    div3_count = sum(map(lambda item: 1 if item[3] % 3 == 0 else 0, vt))
    assert len(vt) + div3_count <= P - m

    cores = tuple(map(lambda item: item[4], vt))
    D_W = len(set(cores))
    assert D_W == 4 and D_W < len(valleys)

    # Check LTE weighted sum <= P - m on this F2 cycle
    def lte_term(idx_pos: int) -> int:
        _, h_v, d_v, u_v, _ = vt[idx_pos]
        _, _, _, u_nv, _ = vt[(idx_pos + 1) % len(vt)]
        if u_nv % 3 == 0:
            e = min(padic_val(3, u_nv), h_v + padic_val(3, u_v))
            return 2 * (3 ** (e - 1))
        return 1

    lte_sum = sum(map(lte_term, range(len(vt))))
    assert lte_sum <= P - m

    return {
        "c": c,
        "m": m,
        "P": P,
        "V_card": len(vt),
        "P_minus_m": P - m,
        "D_W": D_W,
        "cores": cores,
        "lte_weighted_sum": lte_sum,
    }


def main() -> None:
    ast_ok, banned_count = assert_ast_loop_free(pathlib.Path(__file__).resolve())
    r44a = verify_track_44a()
    r44b = verify_track_44b()
    r44c = verify_track_44c()
    print(
        f"PASS: ast_loop_free={str(ast_ok).lower()} banned_nodes={banned_count} | "
        f"Track44A={r44a} | Track44B={r44b} | Track44C={r44c}"
    )


if __name__ == "__main__":
    main()
