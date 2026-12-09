#!/usr/bin/env python3
"""
Loop-free companion verifier & Phase-0 discovery suite for Campaign 18C:
  1. Multi-pair affine Rademacher hypercube & post-exhaustion triangular 2-adic uniqueness
  2. Two-Bucket low-switch sub-entropy gap (Bucket A) & DE-0054 O(N^3) adaptive DP falsifier (Bucket B)
  3. All-prefix & multi-leg ballot lock (1 <= t <= 2K) & elementary 24/sqrt(K) plateau sparsity

Strict AST check enforces 0 imperative loops (For/AsyncFor/While) and 0 comprehensions.
"""

import ast
import functools
import json
import math
import pathlib
import sys

import numpy as np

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
    assert not hits, f"Forbidden AST nodes detected: {hits}"
    return True


def shortcut_step(n: int, a_mult: int = 3) -> int:
    return (n >> 1) if (n & 1) == 0 else ((a_mult * n + 1) >> 1)


def iter_shortcut_bits(k_steps: int, y0: int) -> tuple[tuple[int, ...], tuple[bool, ...]]:
    def step_fn(state: tuple, _: int) -> tuple:
        curr, traj, bits = state
        is_odd = (curr & 1) == 1
        nxt = shortcut_step(curr, 3)
        return (nxt, traj + (nxt,), bits + (is_odd,))

    _, full_traj, full_bits = functools.reduce(step_fn, range(k_steps), (y0, (y0,), ()))
    return (full_traj, full_bits)


def word_c_and_after(bits: tuple[bool, ...], n_len: int) -> tuple[int, int, tuple[int, ...]]:
    ones_after = tuple(
        map(
            lambda idx: sum(map(lambda b: 1 if b else 0, bits[idx + 1 : n_len])),
            range(n_len),
        )
    )
    ones_total = sum(map(lambda b: 1 if b else 0, bits[:n_len]))
    w_c = sum(
        map(
            lambda idx: (3 ** ones_after[idx]) * (1 << idx) if bits[idx] else 0,
            range(n_len),
        )
    )
    return (ones_total, w_c, ones_after)


def flip_adj_pair(p: int, bits: tuple[bool, ...]) -> tuple[bool, ...]:
    return bits[:p] + (False, True) + bits[p + 2 :]


def apply_pair_flips(ps: tuple[int, ...], sigma_set: frozenset[int], bits: tuple[bool, ...]) -> tuple[bool, ...]:
    if not ps:
        return bits
    tail_bits = apply_pair_flips(ps[1:], sigma_set, bits)
    p = ps[0]
    return flip_adj_pair(p, tail_bits) if p in sigma_set else tail_bits


def find_disjoint_pairs(bits: tuple[bool, ...], lo: int, hi_excl: int) -> tuple[int, ...]:
    def rec(p: int, acc: list[int]) -> tuple[int, ...]:
        if p + 1 >= hi_excl:
            return tuple(acc)
        if bits[p] and (not bits[p + 1]):
            return rec(p + 2, acc + [p])
        return rec(p + 1, acc)

    return rec(lo, [])


def lift_y(a: int, w_c: int, mod_km: int) -> int:
    inv3a = pow(pow(3, a, mod_km), -1, mod_km)
    return (-inv3a * w_c) % mod_km


def probe_hypercube_and_post_exhaustion() -> dict:
    # 1. Test multi-pair hypercube linearity across K=12, M=6 seeds and K=28, M=8 (> 2^27) witness
    k_len, m_bits = 12, 6
    n_len = k_len + m_bits
    mod_km = 1 << n_len

    def test_seed(y0: int) -> tuple[bool, int] | None:
        _, bits = iter_shortcut_bits(n_len, y0)
        ps = find_disjoint_pairs(bits, 0, n_len)
        if len(ps) < 2:
            return None
        ps_sub = ps[: min(4, len(ps))]
        a0, c0, oa0 = word_c_and_after(bits, n_len)
        masks = tuple(range(1 << len(ps_sub)))

        def check_mask(mask: int) -> bool:
            sig = frozenset(map(lambda idx: ps_sub[idx], filter(lambda idx: (mask >> idx) & 1, range(len(ps_sub)))))
            w_sig = apply_pair_flips(ps_sub, sig, bits)
            a_s, c_s, oa_s = word_c_and_after(w_sig, n_len)
            expected_c = c0 + sum(map(lambda p: (3 ** oa0[p + 1]) * (1 << p), sig))
            oa_ok = all(map(lambda p: oa_s[p + 1] == oa0[p + 1], ps_sub))
            return (a_s == a0) and oa_ok and (c_s == expected_c)

        all_ok = all(map(check_mask, masks))

        # Check post-exhaustion disjoint pairs p >= K guarantee <= 1 solution in [2^K, 2^(K+1))!
        ps_hi = find_disjoint_pairs(bits, k_len, n_len)

        def count_shell_hits(mask: int) -> int:
            sig = frozenset(map(lambda idx: ps_hi[idx], filter(lambda idx: (mask >> idx) & 1, range(len(ps_hi)))))
            w_sig = apply_pair_flips(ps_hi, sig, bits)
            a_s, c_s, _ = word_c_and_after(w_sig, n_len)
            y_s = lift_y(a_s, c_s, mod_km)
            return 1 if ((1 << k_len) <= y_s < (1 << (k_len + 1))) else 0

        hi_hits = sum(map(count_shell_hits, range(1 << len(ps_hi))))
        assert hi_hits <= 1, f"Post-exhaustion uniqueness violated at y0={y0}: hi_hits={hi_hits}"
        return (all_ok, hi_hits)

    res_list = tuple(filter(lambda r: r is not None, map(test_seed, range((1 << 12) + 1, (1 << 12) + 401, 2))))
    assert len(res_list) >= 150 and all(map(lambda r: r[0], res_list))

    # Explicit > 2^27 witness: K=28, M=8, y0 = 2^28 + 3
    k28, m28 = 28, 8
    n28 = k28 + m28
    _, bits28 = iter_shortcut_bits(n28, (1 << k28) + 3)
    ps28 = find_disjoint_pairs(bits28, k28, n28)
    assert len(ps28) >= 1
    a28, c28, oa28 = word_c_and_after(bits28, n28)

    def check_28_mask(mask: int) -> bool:
        sig = frozenset(map(lambda idx: ps28[idx], filter(lambda idx: (mask >> idx) & 1, range(len(ps28)))))
        w_sig = apply_pair_flips(ps28, sig, bits28)
        a_s, c_s, _ = word_c_and_after(w_sig, n28)
        expected_c = c28 + sum(map(lambda p: (3 ** oa28[p + 1]) * (1 << p), sig))
        return (a_s == a28) and (c_s == expected_c)

    hi28_hits = sum(
        map(
            lambda mask: 1
            if (
                (1 << k28)
                <= lift_y(
                    *word_c_and_after(
                        apply_pair_flips(
                            ps28,
                            frozenset(
                                map(lambda idx: ps28[idx], filter(lambda idx: (mask >> idx) & 1, range(len(ps28))))
                            ),
                            bits28,
                        ),
                        n28,
                    )[:2],
                    1 << n28,
                )
                < (1 << (k28 + 1))
            )
            else 0,
            range(1 << len(ps28)),
        )
    )
    w28_ok = all(map(check_28_mask, range(1 << len(ps28)))) and (hi28_hits == 1)
    assert w28_ok

    return {
        "k12_hypercube_seeds_checked": len(res_list),
        "all_hypercube_identities_exact": True,
        "post_exhaustion_uniqueness_max_hits": max(map(lambda r: r[1], res_list)),
        "gt_2pow27_K28_pairs_count": len(ps28),
        "gt_2pow27_K28_hypercube_and_uniqueness_ok": w28_ok,
    }


def probe_two_bucket_and_de0054() -> dict:
    # 1. Exact integer witnesses for Bucket-A sub-entropy separation:
    #    H_2(3/10) < 8/9  <=>  2^10 * 5^90 < 3^27 * 7^63  (so (1 + H_2(3/10))/2 < 17/18)
    #    18/19 < H_2(12/19) < H_2(log_3 2)  <=>  19^19 > 2^42 * 3^12 * 7^7 and 2^19 < 3^12
    int_h2_3_10 = (2 ** 10) * (5 ** 90) < (3 ** 27) * (7 ** 63)
    int_18_19 = (19 ** 19) > (2 ** 42) * (3 ** 12) * (7 ** 7)
    int_log_cmp = (2 ** 19) < (3 ** 12)
    assert int_h2_3_10 and int_18_19 and int_log_cmp

    def check_bucket_a_shell(k_shell: int) -> tuple[str, dict]:
        y0 = np.arange((1 << k_shell) + 1, 1 << (k_shell + 1), 2, dtype=np.int64)

        def step_fn(state: tuple, _: int) -> tuple:
            x, words, ok = state
            odd = (x & 1).astype(np.int64)
            nx = np.where(odd == 1, (3 * x + 1) >> 1, x >> 1)
            return (nx, words | (odd << _), ok & (nx > y0))

        _, w_int, ok = functools.reduce(
            step_fn,
            range(k_shell),
            (y0.copy(), np.zeros_like(y0), np.ones(y0.size, dtype=bool)),
        )
        # Count even switch pairs j in range(K // 2): bits (2j) != (2j+1)
        l_pairs = k_shell // 2
        sw_cnt = functools.reduce(
            lambda acc, j: acc + (((w_int >> (2 * j)) & 1) ^ ((w_int >> (2 * j + 1)) & 1)),
            range(l_pairs),
            np.zeros_like(w_int),
        )
        r_thresh = (3 * l_pairs) // 10
        bucket_a_cnt = int(np.sum(ok & (sw_cnt <= r_thresh)))
        cap_17_18 = 2.0 ** ((17.0 / 18.0) * k_shell)
        assert bucket_a_cnt <= cap_17_18
        return (
            f"K={k_shell}",
            {
                "L_pairs": l_pairs,
                "r_thresh": r_thresh,
                "bucketA_survivors": bucket_a_cnt,
                "unit_cap_2pow_17_18_K": round(cap_17_18, 2),
                "ratio": round(bucket_a_cnt / cap_17_18, 5),
            },
        )

    bucket_a_shells = dict(map(check_bucket_a_shell, (10, 12, 14, 16, 18)))

    # 2. Exact O(N^3) vectorised DP falsifier for DE-0054 (adaptive 00/11 steering at xi=1, 2j < K)
    p_star = math.log(2.0) / math.log(3.0)

    def run_de0054_dp(km_pair: tuple[int, int]) -> tuple[str, dict]:
        k_len, m_bits = km_pair
        n_len = k_len + m_bits
        l_len = n_len // 2
        l_lo = k_len // 2
        mod_n = 1 << n_len
        a_tot = int(math.floor(n_len * p_star)) + 1
        m_min_lo = int(math.ceil(0.22 * k_len))
        inv3a = pow(pow(3, a_tot, mod_n), -1, mod_n)

        def dp_step(dp: np.ndarray, j: int) -> np.ndarray:
            ndp = np.full_like(dp, -1.0)
            mask0 = dp >= 0.0
            ndp[mask0] = np.maximum(ndp[mask0], dp[mask0])
            mask2 = dp[:-2, :] >= 0.0
            np.maximum(ndp[2:, :], dp[:-2, :], out=ndp[2:, :], where=mask2)
            if j < l_lo:
                factors = np.array(
                    tuple(
                        map(
                            lambda oa: abs(
                                math.cos(math.pi * ((inv3a * pow(3, int(oa), mod_n) * (1 << (2 * j))) % mod_n) / mod_n)
                            ),
                            range(a_tot),
                        )
                    ),
                    dtype=np.float64,
                )[:, None]
                mask1 = dp[:-1, :-1] >= 0.0
                cand1 = dp[:-1, :-1] * factors
                np.maximum(ndp[1:, 1:], cand1, out=ndp[1:, 1:], where=mask1)
            return ndp

        dp0 = np.full((a_tot + 1, l_lo + 1), -1.0, dtype=np.float64)
        dp0[0, 0] = 1.0
        dp_end = functools.reduce(dp_step, range(l_len - 1, -1, -1), dp0)
        worst = float(np.max(dp_end[a_tot, m_min_lo:]))
        return (
            f"K={k_len},M={m_bits}",
            {
                "A": a_tot,
                "m_lo_min": m_min_lo,
                "worst_cos_prod_DE0054_falsifier": round(worst, 6),
                "per_step_factor": round(worst ** (1.0 / m_min_lo), 6),
            },
        )

    dp_res = dict(map(run_de0054_dp, ((20, 6), (30, 6), (40, 8), (50, 8))))
    assert dp_res["K=50,M=8"]["worst_cos_prod_DE0054_falsifier"] > 0.85

    return {
        "exact_integer_entropy_witnesses_ok": True,
        "bucketA_shells": bucket_a_shells,
        "de0054_adaptive_dp_xi1_falsifier": dp_res,
    }


def probe_ballot_lock_and_sqrt_plateau() -> dict:
    p_star = math.log(2.0) / math.log(3.0)
    h_star = -p_star * math.log2(p_star) - (1.0 - p_star) * math.log2(1.0 - p_star)

    # 1. All-prefix and multi-leg ballot lock 2^t < 3^(onesTotal t w) for 1 <= t <= 2*K
    def check_ballot_shell(k_shell: int) -> tuple[str, dict]:
        y0 = np.arange((1 << k_shell) + 1, 1 << (k_shell + 1), 2, dtype=np.int64)

        def step_fn(state: tuple, t_idx: int) -> tuple:
            x, ac, ok, viols = state
            odd = (x & 1).astype(np.int64)
            nx = np.where(odd == 1, (3 * x + 1) >> 1, x >> 1)
            nac = ac + odd
            nok = ok & (nx > y0)
            t = t_idx + 1
            thresh = int(math.floor(t * p_star)) + 1
            nviols = viols + int(np.sum(nok & (nac < thresh)))
            return (nx, nac, nok, nviols)

        _, _, ok_end, total_viols = functools.reduce(
            step_fn,
            range(2 * k_shell),
            (y0.copy(), np.zeros_like(y0), np.ones(y0.size, dtype=bool), 0),
        )
        assert total_viols == 0
        return (f"K={k_shell}", {"horizon_2K": 2 * k_shell, "two_leg_survivors": int(np.sum(ok_end)), "ballot_violations": total_viols})

    ballot_res = dict(map(check_ballot_shell, (8, 10, 12, 14, 16)))

    # 2. Tilted binomial plateau bound sum_{j <= r} C(K, j) <= (24 / sqrt(K)) * 2^(H2(log_3 2) * K)
    def check_plateau(k_val: int) -> tuple[str, dict]:
        r = int(math.floor((1.0 - p_star) * k_val))
        q = r / k_val
        m = math.isqrt(k_val) // 4
        assert (4 * r >= k_val) and (5 * r <= 2 * k_val) and (r + m <= k_val) and (4 * (m + 1) > math.sqrt(k_val))
        probs = tuple(map(lambda j: math.comb(k_val, j) * (q ** j) * ((1.0 - q) ** (k_val - j)), range(k_val + 1)))
        min_plateau_ratio = min(map(lambda d: probs[r + d] / probs[r], range(m + 1)))
        assert min_plateau_ratio >= 0.5
        ham_sum = sum(map(lambda j: math.comb(k_val, j), range(r + 1)))
        assert ham_sum <= 3 * math.comb(k_val, r)
        cap_sqrt = (24.0 / math.sqrt(k_val)) * (2.0 ** (h_star * k_val))
        assert ham_sum <= cap_sqrt
        return (
            f"K={k_val}",
            {
                "r": r,
                "m": m,
                "min_plateau_ratio": round(min_plateau_ratio, 4),
                "ham_sum_over_24_sqrtK_cap": round(ham_sum / cap_sqrt, 5),
            },
        )

    plateau_res = dict(map(check_plateau, (16, 20, 32, 64, 128, 200)))

    # 3. Verify explicit K_wit = 625 savings witness (> 2^27, 24 / sqrt(625) = 24 / 25 < 1)
    assert (24.0 / math.sqrt(625.0)) < 1.0 and 625 > 27

    # 4. Divergent 5x+1 foil at K = 12 stays large
    y0_5 = np.arange((1 << 12) + 1, 1 << 13, 2, dtype=object)
    _, ok_5 = functools.reduce(
        lambda st, _: (
            np.where((st[0] & 1) == 1, (5 * st[0] + 1) >> 1, st[0] >> 1),
            st[1] & (np.where((st[0] & 1) == 1, (5 * st[0] + 1) >> 1, st[0] >> 1) > y0_5),
        ),
        range(48),
        (y0_5.copy(), np.ones(y0_5.size, dtype=bool)),
    )
    f5_surv = int(np.sum(ok_5))
    assert f5_surv > 500 and f5_surv > (2.0 ** (0.75 * 12))

    return {
        "ballot_all_prefix_shells": ballot_res,
        "tilted_plateau_bounds": plateau_res,
        "witness_K625_prefactor": round(24.0 / math.sqrt(625.0), 4),
        "foil_5x_plus_1_K12_48steps_survivors": f5_surv,
    }


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    loop_free = assert_ast_loop_free(self_path)
    p1 = probe_hypercube_and_post_exhaustion()
    p2 = probe_two_bucket_and_de0054()
    p3 = probe_ballot_lock_and_sqrt_plateau()
    print(
        json.dumps(
            {
                "ast_loop_free": loop_free,
                "hypercube_and_post_exhaustion": p1,
                "two_bucket_and_de0054": p2,
                "ballot_lock_and_sqrt_plateau": p3,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
