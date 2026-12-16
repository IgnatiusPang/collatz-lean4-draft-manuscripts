#!/usr/bin/env python3
"""
Loop-Free Numerical Verification Suite for Campaign 77 (#517-#520):
- Track 77A (#517): Single-scale physical 3-adic Bohr-ball energy E_Bohr, E_mod <= E_Bohr, & max_ball scaling
- Track 77B (#518): Prefix-peeling self-similar recursion E_Bohr(U) <= 6*A1*|U1|*E_Bohr(U2) (2*T < 3^A2) & DE-0165 saturation
- Track 77C (#519): Upper Bohr-tail average <= 24*A/|U| (L' >= 3^A/4), exact Diophantine lift |q| <= 3*2^K, & fixed-t slice <= 6*A*|U|
- Track 77D (#520): Branch-2 excursion-contiguity orbit injection |I_deep| <= |I_deep_orbit| & Branch-3 closed-fibre impossibility
"""

import ast
import bisect
import cmath
import json
import math
from collections import Counter
from functools import reduce
from itertools import product
from pathlib import Path


def _check_ast_loop_free(path: Path) -> int:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    banned_types = (
        ast.For,
        ast.AsyncFor,
        ast.While,
        ast.ListComp,
        ast.SetComp,
        ast.DictComp,
        ast.GeneratorExp,
    )
    return sum(map(lambda n: 1 if isinstance(n, banned_types) else 0, ast.walk(tree)))


def _extend_word_step(acc: tuple, bit: int, a_base: float, w_strip: float, p0: float, k_step: int) -> list:
    word_c, ones, bits = acc
    ones2 = ones + bit
    drift = ones2 - k_step * p0
    if a_base <= drift <= a_base + w_strip:
        c2 = (3 * word_c if bit else word_c) + ((1 << (k_step - 1)) if bit else 0)
        return [(c2, ones2, bits + (bit,))]
    return []


def generate_w113_strip_with_bits(
    k_len: int, w_strip: float = 1.735, a_base: float = 0.0
) -> tuple:
    p0 = math.log(2.0) / math.log(3.0)

    def step(states: list, j: int) -> list:
        return reduce(
            lambda a, b: a + b,
            map(
                lambda st: (
                    _extend_word_step(st, 0, a_base, w_strip, p0, j)
                    + _extend_word_step(st, 1, a_base, w_strip, p0, j)
                ),
                states,
            ),
            [],
        )

    final_states = reduce(step, range(1, k_len + 1), [(0, 0, ())])

    def group_step(acc: dict, st: tuple) -> dict:
        c_val, ones, bits = st
        acc.setdefault(ones, []).append((c_val, bits))
        return acc

    by_a = reduce(group_step, final_states, {})
    best_a = max(by_a.keys(), key=lambda a: len(by_a[a]))
    return best_a, by_a[best_a]


def word_c_from_bits(bits: tuple) -> int:
    def step(acc: tuple, idx_bit: tuple) -> tuple:
        c_val, pow2 = acc
        bit = idx_bit[1]
        c_next = (3 * c_val + pow2) if bit else c_val
        return (c_next, pow2 * 2)

    return reduce(step, enumerate(bits), (0, 1))[0]


def word_shortcut_out_mod(bits: tuple, m_bits: int) -> int:
    mod_val = 1 << m_bits

    def step(x: int, bit: int) -> int:
        if bit:
            return ((3 * x + 1) // 2) % mod_val
        return (x // 2) % mod_val

    # Map odd residue mod 2^{K + M} representative zero-padded: test zero-pad lift
    # wordShortcutOut computes iterated shortcut from 0; verify on c * (-3^A)^{-1} mod 2^M equivalent
    return reduce(step, bits, 0)


def zmod_lee_dist(mod_n: int, x: int) -> int:
    r = x % mod_n
    return min(r, mod_n - r)


def compute_bohr_ball_energy_and_max_ball(
    cs: list, k_len: int, m_bits: int, a_ones: int, t_rad: int
) -> tuple:
    mod_n = 3 ** a_ones
    s_inv = pow(pow(2, k_len + m_bits, mod_n), -1, mod_n)
    mapped = sorted(map(lambda c: (c * s_inv) % mod_n, cs))
    ext = mapped + list(map(lambda x: x + mod_n, mapped))

    def count_for_idx(i: int) -> int:
        # Elements within circular distance <= t_rad of mapped[i]
        lo_val = mapped[i] - t_rad
        hi_val = mapped[i] + t_rad
        left_hi = bisect.bisect_right(ext, hi_val) - bisect.bisect_left(ext, mapped[i])
        # Subtract 1 for i itself when adding negative side, or count window [mapped[i]+mod_n - t_rad, mapped[i]+mod_n + t_rad]
        base = mapped[i] + mod_n
        cnt = bisect.bisect_right(ext, base + t_rad) - bisect.bisect_left(ext, base - t_rad)
        return cnt if 2 * t_rad < mod_n else len(cs)

    counts = list(map(count_for_idx, range(len(mapped))))
    energy = sum(counts)
    max_ball = max(counts) if counts else 0
    return energy, max_ball


def verify_track_77a() -> dict:
    def run_k(k_len: int) -> dict:
        a_ones, items = generate_w113_strip_with_bits(k_len)
        m_bits = (58 * k_len) // 100
        mod_n = 3 ** a_ones
        t_rad = (2 * mod_n) // (1 << m_bits)
        cs = list(map(lambda it: it[0], items))
        energy, max_ball = compute_bohr_ball_energy_and_max_ball(cs, k_len, m_bits, a_ones, t_rad)
        u_card = len(cs)
        rhs = u_card * (1.0 + u_card / (1 << m_bits))
        ratio = energy / rhs
        # Verify E_mod(K, M, U) <= bohrBallEnergy via zero-pad lift q collisions
        inv_neg3a = pow(-mod_n, -1, 1 << (k_len + m_bits))
        q_vals = list(
            map(
                lambda c: (((c * inv_neg3a) % (1 << (k_len + m_bits))) // (1 << k_len)),
                cs,
            )
        )
        q_counts = Counter(q_vals)
        e_mod = sum(map(lambda cnt: cnt * cnt, q_counts.values()))
        assert e_mod <= energy, f"K={k_len}: E_mod={e_mod} > E_Bohr={energy}"
        return {
            "K": k_len,
            "A": a_ones,
            "M": m_bits,
            "U_card": u_card,
            "T": t_rad,
            "E_mod": e_mod,
            "E_Bohr": energy,
            "max_ball": max_ball,
            "ratio_vs_baseline": round(ratio, 4),
        }

    records = list(map(run_k, [14, 16, 18]))
    assert all(map(lambda r: r["E_mod"] <= r["E_Bohr"] and r["ratio_vs_baseline"] < 4.0, records))
    return {"cases": records}


def verify_track_77b() -> dict:
    def run_peel(k_len: int) -> dict:
        a_ones, items = generate_w113_strip_with_bits(k_len)
        m_bits = (58 * k_len) // 100
        mod_n = 3 ** a_ones
        t_rad = (2 * mod_n) // (1 << m_bits)
        k1 = k_len // 3
        k2 = k_len - k1

        def group_a1(acc: dict, it: tuple) -> dict:
            a1 = sum(it[1][:k1])
            acc.setdefault(a1, []).append(it)
            return acc

        by_a1 = reduce(group_a1, items, {})
        a1 = max(by_a1.keys(), key=lambda a: len(by_a1[a]))
        a2 = a_ones - a1
        sub = by_a1[a1]
        assert 2 * t_rad < 3 ** a2, f"Need 2T < 3^A2 at K={k_len}"
        u1_bits = sorted(set(map(lambda it: it[1][:k1], sub)))
        u2_bits = sorted(set(map(lambda it: it[1][k1:], sub)))
        cs_sub = list(map(lambda it: it[0], sub))
        cs_u2 = list(map(word_c_from_bits, u2_bits))
        e_sub, _ = compute_bohr_ball_energy_and_max_ball(cs_sub, k_len, m_bits, a_ones, t_rad)
        e_u2, _ = compute_bohr_ball_energy_and_max_ball(cs_u2, k2, m_bits, a2, t_rad)
        peel_cap = 3 * a1 * len(u1_bits) * e_u2
        assert e_sub <= peel_cap, f"K={k_len}: E_sub={e_sub} > {peel_cap}"
        return {
            "K": k_len,
            "K1": k1,
            "K2": k2,
            "A1": a1,
            "A2": a2,
            "2T": 2 * t_rad,
            "3^A2": 3 ** a2,
            "E_sub": e_sub,
            "3_A1_U1_E_U2": peel_cap,
            "ratio": round(e_sub / peel_cap, 5),
        }

    peels = list(map(run_peel, [14, 16, 18]))
    # DE-0165 saturation check at balanced cut 2^M <= 3^A1
    k_sat = 16
    a_sat, items_sat = generate_w113_strip_with_bits(k_sat)
    m_sat = (58 * k_sat) // 100
    t_sat = (2 * (3 ** a_sat)) // (1 << m_sat)
    a1_bal = 6  # 3^6 = 729 >= 512 = 2^9
    a2_bal = a_sat - a1_bal
    assert 2 ** m_sat <= 3 ** a1_bal and 3 ** a2_bal <= t_sat, "DE-0165 balanced-cut saturation failed"
    return {
        "prefix_peels": peels,
        "de0165_saturation": {
            "K": k_sat,
            "M": m_sat,
            "A1_bal": a1_bal,
            "A2_bal": a2_bal,
            "2^M": 1 << m_sat,
            "3^A1": 3 ** a1_bal,
            "T": t_sat,
            "3^A2": 3 ** a2_bal,
        },
    }


def verify_track_77c() -> dict:
    # Upper-tail Bohr progression average <= 24*A/|U| on K = 10, 12
    def run_upper_tail(k_len: int) -> dict:
        a_ones, items = generate_w113_strip_with_bits(k_len)
        cs = list(map(lambda it: it[0], items))
        mod_n = 3 ** a_ones
        u_card = len(cs)
        m_bits = (58 * k_len) // 100
        s_inv = pow(pow(2, k_len + m_bits, mod_n), -1, mod_n)

        def ft_sq(k: int) -> float:
            eta = (k * s_inv) % mod_n
            val = sum(
                map(
                    lambda c: cmath.exp(-2j * math.pi * ((c % mod_n) * eta % mod_n) / mod_n),
                    cs,
                )
            ) / u_card
            return abs(val) ** 2

        l_lo = mod_n // 4
        l_hi = (mod_n - 1) // 2
        test_ls = sorted({l_lo, (l_lo + l_hi) // 2, l_hi})
        cap = 24.0 * a_ones / u_card

        def check_l(l_prime: int) -> dict:
            avg = sum(map(ft_sq, range(1, l_prime + 1))) / l_prime
            assert avg <= cap + 1e-12, f"Upper tail breached at K={k_len}, L'={l_prime}"
            return {"L_prime": l_prime, "avg": round(avg, 6), "cap_24A_div_U": round(cap, 6)}

        return {"K": k_len, "A": a_ones, "U_card": u_card, "samples": list(map(check_l, test_ls))}

    tails = list(map(run_upper_tail, [10, 12]))

    # Exact integer Diophantine lift |q| <= 3*2^K and fixed-t slice <= 3*A*|U| at K=16
    k_lift = 16
    a_lift, items_lift = generate_w113_strip_with_bits(k_lift)
    m_lift = (58 * k_lift) // 100
    mod_lift = 3 ** a_lift
    t_lift = (2 * mod_lift) // (1 << m_lift)
    s_inv_lift = pow(pow(2, k_lift + m_lift, mod_lift), -1, mod_lift)
    cs_lift = list(map(lambda it: it[0], items_lift))
    mapped_lift = list(map(lambda c: (c * s_inv_lift) % mod_lift, cs_lift))

    def pair_check(acc: tuple, idx_pair: tuple) -> tuple:
        max_q, shift_cnt = acc
        i, j = idx_pair
        diff_mod = (mapped_lift[i] - mapped_lift[j]) % mod_lift
        t_val = diff_mod if diff_mod <= mod_lift // 2 else diff_mod - mod_lift
        shift_cnt[diff_mod] = shift_cnt.get(diff_mod, 0) + 1
        if abs(t_val) <= t_lift:
            num = cs_lift[i] - cs_lift[j] - t_val * (1 << (k_lift + m_lift))
            assert num % mod_lift == 0
            q_val = num // mod_lift
            return (max(max_q, abs(q_val)), shift_cnt)
        return (max_q, shift_cnt)

    max_q, shift_cnt = reduce(pair_check, product(range(len(cs_lift)), range(len(cs_lift))), (0, {}))
    q_bound = 3 * (1 << k_lift)
    max_slice = max(shift_cnt.values())
    slice_cap = 3 * a_lift * len(cs_lift)
    assert max_q <= q_bound, f"Diophantine q={max_q} > {q_bound}"
    assert max_slice <= slice_cap, f"Max slice={max_slice} > {slice_cap}"
    return {
        "upper_tail": tails,
        "diophantine_lift_K16": {
            "max_abs_q": max_q,
            "bound_3_2powK": q_bound,
            "max_fixed_t_slice": max_slice,
            "slice_cap_3AU": slice_cap,
        },
    }


def verify_track_77d() -> dict:
    # Branch-2 synthetic cyclic excursion schedule verifying |I_deep| <= |I_deep_orbit|
    # E = 12 excursions, mostly in band (h <= 4.129) except e = 11 escaping
    lengths = (2, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 3)  # sum S = 20
    s_per = sum(lengths)
    e_cnt = len(lengths)
    taus = reduce(lambda acc, ln: acc + (acc[-1] + ln,), lengths[:-1], (0,))
    s_band = set(range(e_cnt - 1))  # last excursion escapes
    run_len = 5  # symbolic k0 + 128 stand-in
    i_deep = list(
        filter(
            lambda e: all(map(lambda j: ((e + j) % e_cnt) in s_band, range(run_len))),
            s_band,
        )
    )
    # Build concrete orbit band indicator on 0..S-1
    in_orbit_band = set(
        reduce(
            lambda a, b: a + b,
            map(lambda e: list(map(lambda j: (taus[e] + j) % s_per, range(lengths[e]))), s_band),
            [],
        )
    )
    i_deep_orbit = list(
        filter(
            lambda t: all(map(lambda j: ((t + j) % s_per) in in_orbit_band, range(run_len))),
            range(s_per),
        )
    )
    tau_image = set(map(lambda e: taus[e], i_deep))
    assert tau_image.issubset(set(i_deep_orbit)) and len(i_deep) <= len(i_deep_orbit)

    # Branch-3 closed-fibre impossibility & forced exit length <= 1 + floor(log2 X0 / L_star)
    x0 = 4000
    l_star, k_star, c_const = 3, 2, 11  # from Campaign 76 concrete chain [4085, 4597, 5173, 5821, 6550]

    def next_x(x: int) -> int:
        num = (3 ** k_star) * x + c_const
        assert num % (2 ** l_star) == 0
        return num // (2 ** l_star)

    chain = reduce(lambda acc, _: acc + (next_x(acc[-1]),), range(4), (4085,))
    r_steps = len(chain) - 1
    max_r = 1 + (x0.bit_length() - 1) // l_star
    assert all(map(lambda x: x0 <= x < 2 * x0, chain))
    assert 2 ** ((r_steps - 1) * l_star) < x0 and r_steps <= max_r
    return {
        "branch2_orbit_bridge": {
            "E": e_cnt,
            "S": s_per,
            "I_deep_card": len(i_deep),
            "I_deep_orbit_card": len(i_deep_orbit),
        },
        "branch3_forced_exit": {
            "X0": x0,
            "L_star": l_star,
            "chain": list(chain),
            "r_steps": r_steps,
            "max_allowed_r": max_r,
        },
    }


def main() -> None:
    self_path = Path(__file__).resolve()
    banned_nodes = _check_ast_loop_free(self_path)
    assert banned_nodes == 0, f"Detected {banned_nodes} banned imperative loop/comprehension AST nodes!"
    result = {
        "status": "PASS",
        "banned_nodes": banned_nodes,
        "track_77a": verify_track_77a(),
        "track_77b": verify_track_77b(),
        "track_77c": verify_track_77c(),
        "track_77d": verify_track_77d(),
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

# APAF Bioinformatics | verify_campaign77_three_adic_bohr_ball_prefix_peeling_and_orbit_step_branch2_closure.py | Approved | 2026-12-17
