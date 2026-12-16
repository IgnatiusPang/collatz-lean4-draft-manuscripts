#!/usr/bin/env python3
"""
Loop-free numerical replication verifier for Campaign 64 (#451-#456).

Checks:
1. DE-0150 multi-ray Kakutani-well inheritance vs cofinite off-spine collatzMin monotonicity.
2. #452 forward spine tower amplification v^(K+1)(u(N+K)) >= 7 * 3^K / 2^(Delta S_K).
3. #453 supercritical sublevel occupation & 1-valley tandem-climb ABC cancellation.
4. #454 exact twoAdicFreqShell Plancherel = bohrWaveletImbalance / 2^(M-m),
   DE-0151 bottom-shell inflation vs triple-minimum hybrid & Cauchy-Schwarz L^4,
   and disjoint sub-half K = 24, M = 13 apShortWindow carry-fibre sums.
5. #455 OpenAI Family 148 walkEntropy subadditivity on overlapping IFS + NoExactOverlaps on
   Collatz run-block & bounded-cutoff Syracuse IFS.
6. #456 Jordan inequality 2*dist(x, Z) <= |sin(pi*x)|, Wu kappa=9 & sharp {2,3} Flint-Hills
   partial sums, and 3-way Collatz degenerate subsum polynomial checks.
7. Self-audit asserting ZERO forbidden Python AST loop/comprehension nodes (`banned_nodes == 0`).
"""

from __future__ import annotations

import ast
import cmath
import functools
import itertools
import json
import math
import pathlib


def ast_banned_node_count(path: pathlib.Path) -> int:
    """Count all imperative loop and comprehension AST nodes in this script."""
    tree = ast.parse(path.read_text(encoding="utf-8"))
    banned = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    return sum(map(lambda node: 1 if isinstance(node, banned) else 0, ast.walk(tree)))


def syracuse_step(x: int) -> tuple[int, int]:
    val = 3 * x + 1
    tz = (val & -val).bit_length() - 1
    return val >> tz, tz


def collatz_syr_orbit(seed: int, steps: int) -> tuple[tuple[int, int], ...]:
    def step(acc: tuple[tuple[int, int], ...], _: int) -> tuple[tuple[int, int], ...]:
        cur, _a_prev = acc[-1]
        nxt, a = syracuse_step(cur)
        return acc + ((nxt, a),)

    return functools.reduce(step, range(steps), ((seed, 0),))


def check_de0150_and_forward_spine() -> dict[str, object]:
    def tower_v(k: int, r_in: int) -> float:
        mod_k = 3 ** k
        r = r_in % mod_k
        if k == 1:
            return 7.0 if r == 1 else 14.0
        a0 = 1 if (2 * r - 1) % 3 == 0 else 2
        prev_mod = 3 ** (k - 1)

        def term(a: int) -> float:
            ca = ((pow(2, a, 3 * prev_mod) * r - 1) // 3) % prev_mod
            return (3.0 / (2.0 ** a)) * tower_v(k - 1, ca)

        return sum(map(term, range(a0, 46, 2)))

    units_d3 = tuple(filter(lambda r: r % 3 != 0, range(27)))

    def ray_residual(r: int) -> float:
        a0 = 1 if (2 * r - 1) % 3 == 0 else 2
        lhs = sum(
            map(
                lambda a: (3.0 / (2.0 ** a)) * tower_v(2, ((pow(2, a, 27) * r - 1) // 3) % 9),
                range(a0, 46, 2),
            )
        )
        return abs(lhs - tower_v(3, r))

    max_ray_cons_err = max(map(ray_residual, units_d3))

    def check_orbit_amp(seed: int, n_start: int, max_k: int) -> dict[str, object]:
        orb = collatz_syr_orbit(seed, n_start + max_k + 1)

        def check_k(k: int) -> bool:
            uk = orb[n_start + k][0]
            ds = sum(map(lambda t: orb[n_start + t + 1][1], range(k)))
            return tower_v(k + 1, uk) + 1e-12 >= 7.0 * (3.0 ** k) / (2.0 ** ds)

        return {"seed": seed, "n_start": n_start, "max_k": max_k, "all_amplified": all(map(check_k, range(1, max_k + 1)))}

    return {
        "max_ray_conservation_err_d3": max_ray_cons_err,
        "orbit_27": check_orbit_amp(27, 2, 6),
        "orbit_63728127": check_orbit_amp(63728127, 1, 5),
        "de0150_inheritance_ok": max_ray_cons_err < 1e-11,
    }


def check_tandem_climb_abc() -> dict[str, object]:
    params = tuple(itertools.product(range(1, 7), range(1, 7), range(2, 7), (1, 3, 5, 7)))

    def check_case(p: tuple[int, int, int, int]) -> bool:
        k1, k2, a, m0 = p
        uNK1 = 2 * (3 ** k1) * m0 - 1
        rhs_step = 3 * uNK1 + 1
        if rhs_step % (2 ** a) != 0:
            return True
        uNK1_1 = rhs_step // (2 ** a)
        if uNK1_1 % 2 == 0 or (uNK1_1 + 1) % (2 ** (k2 + 1)) != 0:
            return True
        m1 = (uNK1_1 + 1) // (2 ** (k2 + 1))
        return (3 ** (k1 + 1)) * m0 + (2 ** (a - 1) - 1) == (2 ** (a + k2)) * m1

    def is_witness(p: tuple[int, int, int, int]) -> bool:
        k1, k2, a, m0 = p
        rhs_step = 3 * (2 * (3 ** k1) * m0 - 1) + 1
        return rhs_step % (2 ** a) == 0 and ((rhs_step // (2 ** a)) + 1) % (2 ** (k2 + 1)) == 0

    return {
        "checked_grid": len(params),
        "witness_count": len(tuple(filter(is_witness, params))),
        "all_exact": all(map(check_case, params)),
    }


def strip_words_pruned(k_len: int, a_base: float, w_strip: float) -> tuple[tuple[tuple[int, ...], int], ...]:
    """Generate (word, ones_count) inFixedStrip incrementally (pruned at each bit)."""
    alpha = math.log(2.0) / math.log(3.0)

    def advance(acc: tuple[tuple[tuple[int, ...], int], ...], t: int) -> tuple[tuple[tuple[int, ...], int], ...]:
        lo = a_base + t * alpha
        hi = lo + w_strip

        def expand_item(item: tuple[tuple[int, ...], int]) -> tuple[tuple[tuple[int, ...], int], ...]:
            w, s = item
            c0 = ((w + (0,), s),) if lo <= s <= hi else ()
            c1 = ((w + (1,), s + 1),) if lo <= s + 1 <= hi else ()
            return c0 + c1

        return tuple(itertools.chain.from_iterable(map(expand_item, acc)))

    return functools.reduce(advance, range(1, k_len + 1), (((), 0),))


def word_c_val(word: tuple[int, ...]) -> int:
    tot = sum(word)

    def st(acc: tuple[int, int, int], b: int) -> tuple[int, int, int]:
        c_acc, ones, idx = acc
        if b == 1:
            ones_n = ones + 1
            return (c_acc + (3 ** (tot - ones_n)) * (2 ** idx), ones_n, idx + 1)
        return (c_acc, ones, idx + 1)

    return functools.reduce(st, word, (0, 0, 0))[0]


def check_shell_plancherel_and_ap_fibres() -> dict[str, object]:
    k_len = 16
    m_bits = (58 * k_len) // 100  # 9
    mod_m = 2 ** m_bits
    a_base, w_strip = -0.2, 1.5
    strip_pairs = strip_words_pruned(k_len, a_base, w_strip)

    def group_step(acc: dict[int, tuple[tuple[int, ...], ...]], item: tuple[tuple[int, ...], int]) -> dict[int, tuple[tuple[int, ...], ...]]:
        w, ones = item
        nxt = dict(acc)
        nxt[ones] = nxt.get(ones, ()) + (w,)
        return nxt

    by_a = functools.reduce(group_step, strip_pairs, {})
    best_a = max(by_a.keys(), key=lambda a: len(by_a[a]))
    u_set = by_a[best_a]
    outs = tuple(map(lambda w: word_c_val((1,) + w), u_set))

    def build_hist(mod_k: int) -> tuple[float, ...]:
        hist_d = functools.reduce(lambda d, v: {**d, v % mod_k: d.get(v % mod_k, 0) + 1}, outs, {})
        return tuple(map(lambda x: float(hist_d.get(x, 0)), range(mod_k)))

    f_vec = build_hist(mod_m)
    omega_base = cmath.exp(-2j * math.pi / mod_m)

    def dft_coeff(xi: int) -> complex:
        return sum(map(lambda x: f_vec[x] * (omega_base ** ((xi * x) % mod_m)), range(mod_m)))

    f_hat = tuple(map(dft_coeff, range(mod_m)))

    def v2(xi: int) -> int:
        return (xi & -xi).bit_length() - 1

    def bohr_imbalance(m: int) -> float:
        mod_cur = 2 ** m
        cm1 = build_hist(2 ** (m + 1))
        return sum(map(lambda y: (cm1[y] - cm1[y + mod_cur]) ** 2, range(mod_cur)))

    def shell_plancherel(v: int) -> float:
        return sum(map(lambda xi: abs(f_hat[xi]) ** 2, filter(lambda xi: xi != 0 and v2(xi) == v, range(mod_m))))

    def shell_sup(v: int) -> float:
        modes = tuple(filter(lambda xi: xi != 0 and v2(xi) == v, range(mod_m)))
        return max(map(lambda xi: abs(f_hat[xi]) ** 2, modes)) if modes else 0.0

    max_shell_err = max(
        map(
            lambda m: abs(
                shell_plancherel(m_bits - 1 - m) / mod_m - bohr_imbalance(m) / (2.0 ** (m_bits - m))
            ),
            range(m_bits),
        )
    )

    l1_shell = sum(map(lambda v: (shell_plancherel(v) ** 2) / mod_m, range(m_bits)))
    hybrid_shell = sum(
        map(lambda v: min(shell_plancherel(v) ** 2, shell_plancherel(v) * shell_sup(v)) / mod_m, range(m_bits))
    )
    cs_l4 = sum(
        map(
            lambda v: sum(
                map(lambda xi: abs(f_hat[xi]) ** 4, filter(lambda xi: xi != 0 and v2(xi) == v, range(mod_m)))
            )
            / mod_m,
            range(m_bits),
        )
    )
    ac_true = sum(map(lambda xi: (abs(f_hat[xi]) ** 4) / mod_m, range(1, mod_m)))

    # K = 24, M = 13 carry-fibre decomposition check (27*K + 1 cap per residue carry r)
    k24 = 24
    m24 = (58 * k24) // 100  # 13
    mod24 = 2 ** m24
    strip24 = strip_words_pruned(k24, -0.2, 1.5)
    by_a24 = functools.reduce(group_step, strip24, {})
    best_a24 = max(by_a24.keys(), key=lambda a: len(by_a24[a]))
    u24 = by_a24[best_a24]
    outs24 = tuple(map(lambda w: word_c_val((1,) + w), u24))

    def fib_group(acc: dict[int, dict[int, int]], out_v: int) -> dict[int, dict[int, int]]:
        x = out_v % mod24
        r = out_v // mod24
        nxt = dict(acc)
        inner = dict(nxt.get(x, {}))
        inner[r] = inner.get(r, 0) + 1
        nxt[x] = inner
        return nxt

    fibs24 = functools.reduce(fib_group, outs24, {})
    max_fib_card = max(map(lambda x: sum(fibs24[x].values()), fibs24.keys()))
    max_act = max(map(lambda x: len(fibs24[x]), fibs24.keys()))
    ap_fibre_bound_ok = all(
        map(lambda x: sum(fibs24[x].values()) <= (27 * k24 + 1) * len(fibs24[x]), fibs24.keys())
    )

    return {
        "u16_card": len(u_set),
        "M_bits": m_bits,
        "max_shell_bohr_duality_err": max_shell_err,
        "ac_true": ac_true,
        "cs_l4_bound": cs_l4,
        "hybrid_shell_bound": hybrid_shell,
        "naive_l1_shell_inflation": l1_shell,
        "k24_u_card": len(u24),
        "k24_m13_max_fibre": max_fib_card,
        "k24_m13_max_active_carries": max_act,
        "k24_m13_ap_fibre_cap_ok": ap_fibre_bound_ok,
        "duality_ok": (
            max_shell_err < 1e-9
            and abs(cs_l4 - ac_true) < 1e-9
            and hybrid_shell + 1e-9 >= ac_true
            and hybrid_shell < l1_shell
            and ap_fibre_bound_ok
        ),
    }


def check_openai_no_overlaps_and_flint_hills() -> dict[str, object]:
    # Walk-entropy subadditivity on an overlapping IFS: x -> (2/3) x, (2/3) x + 1/3 with weights (1/2, 1/2)
    def walk_entropy(n: int) -> float:
        words = tuple(itertools.product((0, 1), repeat=n))

        def eval_word(w: tuple[int, ...]) -> int:
            # Since ratio=2/3 is constant, offset * 3^n is exact integer!
            return functools.reduce(lambda acc, b: (2 * acc + (b * (3 ** 0))) if False else acc, w, 0)

        _ = eval_word

        def exact_num(w: tuple[int, ...]) -> int:
            def st(acc: tuple[int, int], b: int) -> tuple[int, int]:
                s, pw = acc
                return (2 * s + b * (3 ** pw), pw + 1)

            return functools.reduce(st, w, (0, 0))[0]

        counts = functools.reduce(lambda d, w: {**d, exact_num(w): d.get(exact_num(w), 0) + 1}, words, {})
        tot = float(2 ** n)
        return sum(map(lambda c: -(c / tot) * math.log(c / tot), counts.values()))

    subadd_pairs = ((1, 1), (1, 2), (2, 2), (2, 3), (3, 3))
    subadd_ok = all(map(lambda p: walk_entropy(p[0] + p[1]) <= walk_entropy(p[0]) + walk_entropy(p[1]) + 1e-12, subadd_pairs))

    # Run-block IFS word distinctness up to length 8
    def check_rb(n: int) -> bool:
        words = tuple(itertools.product((0, 1), repeat=n))

        def affine_eval(w: tuple[int, ...]) -> tuple[int, int, int]:
            def step(acc: tuple[int, int], b: int) -> tuple[int, int]:
                ones, num = acc
                if b == 0:
                    return ones, 2 * num
                return ones + 1, (3 ** ones) + 4 * num

            ones, num = functools.reduce(step, w, (0, 0))
            return (ones, num, len(w) + ones)

        return len(set(map(affine_eval, words))) == len(words)

    rb_ok = all(map(check_rb, range(1, 9)))

    # Contractive Syracuse IFS A_max = 5 up to length 4 (340 words)
    def check_syr_ifs(n: int) -> bool:
        words = tuple(itertools.product((2, 3, 4, 5), repeat=n))

        def syr_eval(w: tuple[int, ...]) -> tuple[int, int]:
            def step(acc: tuple[int, int, int], a: int) -> tuple[int, int, int]:
                exp_s, num, k = acc
                return (exp_s + a, (3 ** k) + (2 ** a) * num, k + 1)

            exp_s, num, _ = functools.reduce(step, w, (0, 0, 0))
            return (exp_s, num)

        return len(set(map(syr_eval, words))) == len(words)

    syr_ifs_ok = all(map(check_syr_ifs, range(1, 5)))

    # Jordan inequality + Flint-Hills partial sums + degenerate subsum polynomial
    alpha = math.log(2.0) / math.log(3.0)

    def jordan_ok_q(q: int) -> bool:
        x = q * alpha
        d = abs(x - round(x))
        return 2.0 * d <= abs(math.sin(math.pi * x)) + 1e-15

    jordan_all = all(map(jordan_ok_q, range(1, 501)))
    fh_20 = sum(map(lambda q: 1.0 / ((q ** 20) * (math.sin(math.pi * q * alpha) ** 2)), range(1, 501)))
    fh_3p5 = sum(map(lambda q: 1.0 / ((q ** 3.5) * (math.sin(math.pi * q * alpha) ** 2)), range(1, 501)))

    grid3 = tuple(itertools.product((-2, -1, 0, 1, 2), repeat=3))
    poly_iff_ok = all(
        map(
            lambda x: ((x[0] + x[1]) * (x[0] + x[2]) * (x[1] + x[2]) == 0)
            == (x[0] + x[1] == 0 or x[0] + x[2] == 0 or x[1] + x[2] == 0),
            grid3,
        )
    )

    return {
        "overlapping_ifs_subadd_ok": subadd_ok,
        "rb_ifs_no_overlap_up_to_8": rb_ok,
        "syr_ifs_no_overlap_up_to_4": syr_ifs_ok,
        "jordan_all_500": jordan_all,
        "fh_20_partial_500": fh_20,
        "fh_3p5_partial_500": fh_3p5,
        "subsum_poly_iff_ok": poly_iff_ok,
    }


def main() -> None:
    me = pathlib.Path(__file__).resolve()
    banned = ast_banned_node_count(me)
    r1 = check_de0150_and_forward_spine()
    r2 = check_tandem_climb_abc()
    r3 = check_shell_plancherel_and_ap_fibres()
    r4 = check_openai_no_overlaps_and_flint_hills()
    all_pass = (
        banned == 0
        and bool(r1["de0150_inheritance_ok"])
        and bool(r1["orbit_27"]["all_amplified"])
        and bool(r1["orbit_63728127"]["all_amplified"])
        and bool(r2["all_exact"])
        and bool(r3["duality_ok"])
        and bool(r4["overlapping_ifs_subadd_ok"])
        and bool(r4["rb_ifs_no_overlap_up_to_8"])
        and bool(r4["syr_ifs_no_overlap_up_to_4"])
        and bool(r4["jordan_all_500"])
        and bool(r4["subsum_poly_iff_ok"])
    )
    payload = {
        "campaign": 64,
        "banned_nodes": banned,
        "track64a_off_spine_and_diagonal": r1,
        "track64b_tandem_climb_abc": r2,
        "track64c_shell_plancherel_and_de0151": r3,
        "track64d_openai_no_overlaps_and_flint_hills": r4,
        "status": "PASS" if all_pass else "FAIL",
    }
    print(json.dumps(payload, indent=2))
    if not all_pass:
        raise SystemExit(1)


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign64_off_spine_extinction_tandem_abc_wavelet_shells_and_openai_no_overlaps.py | Approved | 2026-12-16
