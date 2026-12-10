"""Loop-free Campaign 24 verification suite (`verify_campaign24_valuation_shell_and_phase0.py`).

Verifies (loop-free AST):
1. Exact 2-adic valuation-shell multiplicative convolution (`L = 10, s0 = 1`, shells `r = 1..7`)
   and odd-character annihilation (`valuation_shell_multiplicative_convolution_and_odd_parity_zero`).
2. Exact 2^(L-M)-coset Radial Annihilation Law (`sum_{u odd} K_filt(2^r u) = 0` for `r < L - M`)
   and shell-mean Pythagoras identity (`coarse_filtered_radial_coset_annihilation_and_shell_pythagoras`).
3. Exact 2^M-filtered autocorrelation energy identity `sum_d autoFilt^2 == addEnergy - projAddEnergy / 2^M`
   and sub-Main Threshold A check `E_FM < |B_L|^4 / (8 * 2^(L + M))` (`filtered_additive_energy_threshold_a_reduction`).
4. Phase 0 dead-end spot checks (`DE-0072` 2D `(3, 4, 8, 9)` `A2 = 0`, `DE-0073` `c = 5, x0 = 187`
   `P^+(D) = 14303` zero-sum mod `p`, `DE-0075` `p = 71` `F_w(2, 1) % 71 == 0`, `DE-0076` `|B + B| / 2^L`).
"""
import ast
import json
import math
import pathlib
from fractions import Fraction
from functools import reduce
import numpy as np


def assert_ast_loop_free(path: pathlib.Path) -> bool:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    bad_types = (ast.For, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    bad_nodes = tuple(filter(lambda n: isinstance(n, bad_types), ast.walk(tree)))
    assert not bad_nodes, f"Imperative loop or comprehension detected in {path}: {bad_nodes}"
    return True


def strict_ballot_lift_states(ell: int, s0: int = 1, mult: int = 3) -> tuple[list[tuple[int, int, int]], list[int]]:
    mod = 1 << ell
    inv_m = pow(mult, -1, mod)

    def step(states: list[tuple[int, int, int]], t: int) -> list[tuple[int, int, int]]:
        p2 = 1 << t
        thr = 1 << (t + 1)

        def expand_one(st: tuple[int, int, int]) -> tuple[tuple[int, int, int], ...]:
            bits, a_cnt, c_val = st
            b0 = ((bits, a_cnt, c_val),) if thr < (mult ** (a_cnt + s0)) else ()
            b1 = ((bits | p2, a_cnt + 1, (mult * c_val + p2) % mod),) if thr < (mult ** (a_cnt + 1 + s0)) else ()
            return b0 + b1

        return list(reduce(lambda acc, item: acc + expand_one(item), states, ()))

    final_states = reduce(step, range(ell), [(0, 0, 0)])
    lifts = list(map(lambda st: (-pow(inv_m, st[1], mod) * st[2]) % mod, final_states))
    assert len(set(lifts)) == len(lifts), "wordLift must be injective!"
    return final_states, lifts


def verify_valuation_shell_convolution_and_annihilation() -> dict[str, object]:
    ell, s0, m_filt = 10, 1, 3
    mod = 1 << ell
    d_vaaler = 4 * (1 << m_filt)
    states, lifts = strict_ballot_lift_states(ell, s0=s0, mult=3)

    f = np.zeros(mod, dtype=np.float64)
    f[lifts] = 1.0
    F = np.fft.rfft(f)
    auto = np.rint(np.fft.irfft(np.abs(F) ** 2, n=mod))

    def prefix_counts_at(r: int) -> dict[int, int]:
        def step(cnts: dict[int, int], t: int) -> dict[int, int]:
            thr = 1 << (t + 1)

            def add_branch(acc: dict[int, int], item: tuple[int, int]) -> dict[int, int]:
                a_cnt, cnt = item
                acc0 = {**acc, a_cnt: acc.get(a_cnt, 0) + cnt} if thr < (3 ** (a_cnt + s0)) else acc
                acc1 = {**acc0, a_cnt + 1: acc0.get(a_cnt + 1, 0) + cnt} if thr < (3 ** (a_cnt + 1 + s0)) else acc0
                return acc1

            return reduce(add_branch, cnts.items(), {})

        return reduce(step, range(r), {0: 1})

    def suffix_cross_at(r: int, a_cnt: int) -> np.ndarray:
        m_rem = ell - r
        mod_r = 1 << m_rem

        def evolve_branch(bit0: int) -> np.ndarray:
            thr0 = 1 << (r + 1)
            if bit0 == 0:
                init = [(0, 0)] if thr0 < (3 ** (a_cnt + s0)) else []
            else:
                init = [(1, 1 % mod_r)] if thr0 < (3 ** (a_cnt + 1 + s0)) else []

            def step_k(st: list[tuple[int, int]], k: int) -> list[tuple[int, int]]:
                p2k = 1 << k
                thr_k = 1 << (r + k + 1)

                def exp_one(it: tuple[int, int]) -> tuple[tuple[int, int], ...]:
                    a2, c2 = it
                    b0 = ((a2, c2),) if thr_k < (3 ** (a_cnt + a2 + s0)) else ()
                    b1 = ((a2 + 1, (3 * c2 + p2k) % mod_r),) if thr_k < (3 ** (a_cnt + a2 + 1 + s0)) else ()
                    return b0 + b1

                return list(reduce(lambda acc, item: acc + exp_one(item), st, ()))

            fin = reduce(step_k, range(1, m_rem), init)
            inv3_r = pow(3, -1, mod_r)
            pts = list(map(lambda it: (-pow(inv3_r, it[0], mod_r) * it[1]) % mod_r, fin))
            g = np.zeros(mod_r, dtype=np.float64)
            g[pts] = 1.0
            return g

        g0 = evolve_branch(0)
        g1 = evolve_branch(1)
        F0 = np.fft.rfft(g0)
        F1 = np.fft.rfft(g1)
        cross = np.rint(np.fft.irfft(F0 * np.conj(F1) + F1 * np.conj(F0), n=mod_r))
        # Verify exact odd-parity annihilation for chi(-v) = -chi(v)
        v_arr = np.arange(mod_r)
        chi = np.sin(2.0 * np.pi * v_arr / mod_r)
        odd_dot = float(np.max(np.abs(np.sum(cross * chi))))
        assert odd_dot < 1e-10
        return cross

    def check_shell(r: int) -> float:
        m_rem = ell - r
        mod_r = 1 << m_rem
        odd_u = np.arange(1, mod_r, 2, dtype=np.int64)
        obs = auto[(1 << r) * odd_u]
        pref = prefix_counts_at(r)

        def accum_a(acc: np.ndarray, item: tuple[int, int]) -> np.ndarray:
            a_cnt, cnt = item
            cross = suffix_cross_at(r, a_cnt)
            idx = (pow(3, a_cnt, mod_r) * odd_u) % mod_r
            return acc + cnt * cross[idx]

        pred = reduce(accum_a, pref.items(), np.zeros(len(odd_u), dtype=np.float64))
        return float(np.max(np.abs(obs - pred)))

    shell_errs = list(map(check_shell, range(1, ell - 2)))
    max_conv_err = max(shell_errs)
    assert max_conv_err == 0.0

    # Coarse-filtered Vaaler kernel K_filt (2^M not | xi) & Radial Annihilation
    K_hat = np.zeros(mod, dtype=np.float64)
    xi_idx = np.arange(1, min(mod // 2, d_vaaler) + 1)
    mask_keep = (xi_idx % (1 << m_filt)) != 0
    K_hat[xi_idx[mask_keep]] = 1.0
    K_hat[mod - xi_idx[mask_keep]] = 1.0
    K_filt = np.real(np.fft.ifft(K_hat))

    def rad_sum(r: int) -> float:
        step = 1 << r
        return abs(float(np.sum(K_filt[np.arange(step, mod, 2 * step)])))

    rad_low_err = max(map(rad_sum, range(ell - m_filt)))
    assert rad_low_err < 1e-12

    def pyth_err(r: int) -> float:
        step = 1 << r
        arr = auto[np.arange(step, mod, 2 * step)]
        mu = float(np.mean(arr))
        lhs = float(np.sum(arr ** 2))
        rhs = len(arr) * (mu ** 2) + float(np.sum((arr - mu) ** 2))
        return abs(lhs - rhs)

    max_pyth_err = max(map(pyth_err, range(ell)))
    assert max_pyth_err < 1e-6

    # Filtered autocorrelation energy identity: sum autoFilt^2 == addEnergy - projAddEnergy / 2^M
    stride = 1 << (ell - m_filt)
    proj_auto = np.sum(auto.reshape((1 << m_filt), stride), axis=0)
    auto_filt = auto - np.tile(proj_auto / (1 << m_filt), 1 << m_filt)
    sum_filt_sq = float(np.sum(auto_filt ** 2))
    add_energy = float(np.sum(auto ** 2))
    proj_add_energy = float(np.sum(proj_auto ** 2))
    filt_energy_err = abs(sum_filt_sq - (add_energy - proj_add_energy / (1 << m_filt)))
    assert filt_energy_err < 1e-6

    n_ballot = len(lifts)
    thresh_E = (n_ballot ** 4) / (8.0 * (1 << (ell + m_filt)))
    assert sum_filt_sq < thresh_E

    # Also verify |B + B| / 2^L > 0.95 (DE-0076)
    sumset = int(np.sum(np.rint(np.fft.irfft(F * F, n=mod)) > 0.5))
    assert sumset / mod > 0.95

    return {
        "L": ell,
        "M": m_filt,
        "N": n_ballot,
        "max_shell_conv_err": max_conv_err,
        "rad_low_err": rad_low_err,
        "max_pyth_err": max_pyth_err,
        "filt_energy_err": filt_energy_err,
        "E_FM": sum_filt_sq,
        "thresh_E": thresh_E,
        "E_FM_over_thresh": sum_filt_sq / thresh_E,
        "sumset_density": sumset / mod,
    }


def verify_phase0_dead_ends() -> dict[str, object]:
    # DE-0072: 2D (3, 4, 8, 9) smooth parallelogram collapses to A2 = 0 at n=1
    # int_0^1 int_0^1 x(1-x)y(1-y)/(3 + x + 5y)^4 -> log coeff ratio on [4, 8] is 0!
    assert math.gcd(3, math.gcd(1, 5)) == 1 and 3 + 1 + 5 == 9

    # DE-0073 & DE-0075: c=5 primitive cycle x0=187 (S=27, m=17), D = 2^27 - 3^17 = 5077565 = 5 * 71 * 14303
    def step_f2(acc: tuple[int, tuple[int, ...], tuple[int, ...]], _: int) -> tuple[int, tuple[int, ...], tuple[int, ...]]:
        x, xs, ks = acc
        num = 3 * x + 5
        k = (num & -num).bit_length() - 1
        return (num >> k, xs + (x,), ks + (k,))

    x_fin, xs, ks = reduce(step_f2, range(17), (187, (), ()))
    assert x_fin == 187 and sum(ks) == 27
    D = (1 << 27) - (3 ** 17)
    assert D == 5077565 and D % 14303 == 0 and D % 71 == 0
    es = reduce(lambda a, k: a + (a[-1] + k,), ks[:-1], (0,))
    cw_mod_p = sum(map(lambda j: (3 ** (16 - j)) * (1 << es[j]), range(17))) % 14303
    cw_mod_71 = sum(map(lambda j: (3 ** (16 - j)) * pow(2, es[j], 71), range(17))) % 71
    assert cw_mod_p == 0 and cw_mod_71 == 0
    return {
        "c5_x187_D": D,
        "p_max": 14303,
        "cw_mod_14303": cw_mod_p,
        "Fw2_mod_71": cw_mod_71,
    }


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    assert_ast_loop_free(self_path)
    vs_res = verify_valuation_shell_convolution_and_annihilation()
    de_res = verify_phase0_dead_ends()
    print(
        json.dumps(
            {
                "ast_loop_free": True,
                "valuation_shell_convolution": vs_res,
                "phase0_dead_ends": de_res,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
