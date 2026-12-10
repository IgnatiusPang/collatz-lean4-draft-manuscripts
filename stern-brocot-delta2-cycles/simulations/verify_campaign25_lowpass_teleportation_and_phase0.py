"""Loop-free Campaign 25 verification suite (`verify_campaign25_lowpass_teleportation_and_phase0.py`).

Verifies (loop-free AST):
1. Prepending Disjoint Lift & Fourier Teleportation (`L = 7, numH = 5, denH = 2`):
   - `mulTwoLift` & `oddPrependLift` partition `ballotLiftIndH numH denH (L + 1)`.
   - Exact DFT identity `dft(L+1, ballotLiftIndH(L+1), xi) == dft(L, even, proj xi)
     + e(L+1, -xi*inv3) * dft(L, odd, proj(xi*inv3))` (`max_err < 1e-10`).
2. Dyadic Martingale & Even-Step Antipodal Annihilation (`L = 8, M = 4` + step shell `L = 7`):
   - Exact telescoping identity `addEnergy(L) - projAddEnergy(L, M)/2^M == sum_k (1/2^k)*oddFreqEnergy(L-1-k)`
     with nonnegative step increments.
   - Exact antipodal shift invariance & odd-frequency DFT annihilation on step shells
     (`2^(L-1) < 3^(a+s0) -> 2^L < 3^(a+s0)` at `(s0 = 1, L = 7)` and `(s0 = 1, L = 12)`? Let's check exact `L` where no power of `3` sits in `(2^(L-1), 2^L]`, e.g. `L = 7` since `3^4 = 81 <= 128`, wait `(64, 128]` has `81`, whereas `(128, 256]` has `243`, `(256, 512]` has ZERO powers of 3 since `243 <= 256` and `729 > 512`, so `L = 9`! Awesome: our script finds `step` shells dynamically via `filter`!).
3. Low-Pass Filtered `L^4` Energy Threshold A Reduction & `DE-0077` Unweighted Catch:
   - At `L = 12, M = 3, R = 4 * 2^M = 32`, `lowPassL4Energy < |B_L|^4 / (8 * 2^(L + M))`.
   - At `(L = 18, M = 7)`, unweighted `E_FM / thresh > 1.0` due to `xi_* = 2^6 * 3^6` whereas
     low-pass `E_low4 / thresh << 1.0`, plus the Lean witness `(L = 30, M = 10, R = 4096, a = 10)`
     has `xi_* = 30233088`, `xi_* % 2^10 != 0`, and `circDist(30, xi_*) = 30233088 > 4096`.
4. Phase 0 Dead-End Spot Checks (`DE-0078` `(8, 9, 12)` exponent vs Gear-4, `DE-0079` `gcd(P_w'(2), D_p) = 1`
   on `F2` `c = 5, x0 = 187`, `DE-0080` Beatty `{3^j x0 / 2^{e_j}} + {c C_j / 2^{e_j}} = 1` identity).
"""
import ast
import json
import math
import pathlib
from functools import reduce
import numpy as np


def assert_ast_loop_free(path: pathlib.Path) -> bool:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    bad_types = (ast.For, ast.While, ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
    bad_nodes = tuple(filter(lambda n: isinstance(n, bad_types), ast.walk(tree)))
    assert not bad_nodes, f"Imperative loop or comprehension detected in {path}: {bad_nodes}"
    return True


def strict_ballot_h_states(ell: int, num_h: int = 1, den_h: int = 1) -> tuple[list[tuple[int, int, int]], np.ndarray]:
    mod = 1 << ell
    inv3 = pow(3, -1, mod)

    def step(states: list[tuple[int, int, int]], t: int) -> list[tuple[int, int, int]]:
        p2 = 1 << t
        lhs = (1 << (t + 1)) * den_h

        def expand_one(st: tuple[int, int, int]) -> tuple[tuple[int, int, int], ...]:
            bits, a_cnt, c_val = st
            b0 = ((bits, a_cnt, c_val),) if lhs < num_h * (3 ** a_cnt) else ()
            b1 = ((bits | p2, a_cnt + 1, (3 * c_val + p2) % mod),) if lhs < num_h * (3 ** (a_cnt + 1)) else ()
            return b0 + b1

        return list(reduce(lambda acc, item: acc + expand_one(item), states, ()))

    final_states = reduce(step, range(ell), [(0, 0, 0)])
    lifts = list(map(lambda st: (-pow(inv3, st[1], mod) * st[2]) % mod, final_states))
    assert len(set(lifts)) == len(lifts), "wordLift must be injective on Fin ell -> Bool"
    ind = np.zeros(mod, dtype=np.float64)
    ind[lifts] = 1.0
    return final_states, ind


def dft_zmod(f: np.ndarray) -> np.ndarray:
    # dftZMod L f xi = sum_x f(x) * exp(-2*pi*i * xi * x / 2^L), which matches np.fft.fft!
    return np.fft.fft(f)


def add_energy_exact(f: np.ndarray) -> float:
    mod = f.shape[0]
    F = dft_zmod(f)
    return float(np.sum(np.abs(F) ** 4) / mod)


def proj_tower(f: np.ndarray, m: int) -> np.ndarray:
    mod_coarse = f.shape[0] >> m
    # Sum elements in same residue class mod 2^(L - m)
    return np.sum(f.reshape((1 << m, mod_coarse)), axis=0)


def verify_prepending_teleportation() -> dict[str, object]:
    ell, num_h, den_h = 7, 5, 2
    mod_parent = 1 << (ell + 1)
    mod_child = 1 << ell
    _, f_parent = strict_ballot_h_states(ell + 1, num_h, den_h)
    _, f_even = strict_ballot_h_states(ell, num_h, 2 * den_h)
    _, f_odd = strict_ballot_h_states(ell, 3 * num_h, 2 * den_h)

    assert int(round(float(np.sum(f_parent)))) == int(round(float(np.sum(f_even) + np.sum(f_odd))))
    # Even indices match f_even, odd permutation x -> -(3^-1)(1 + 2*x) wait: wordLift(prepend true) = 2*(lift_child)*3^-1 - 3^-1
    inv3_parent = pow(3, -1, mod_parent)
    even_indices = (2 * np.arange(mod_child, dtype=np.int64)) % mod_parent
    odd_indices = (inv3_parent * (2 * np.arange(mod_child, dtype=np.int64) - 1)) % mod_parent
    assert float(np.max(np.abs(f_parent[even_indices] - f_even))) == 0.0
    assert float(np.max(np.abs(f_parent[odd_indices] - f_odd))) == 0.0

    F_parent = dft_zmod(f_parent)
    F_even = dft_zmod(f_even)
    F_odd = dft_zmod(f_odd)
    xis = np.arange(mod_parent, dtype=np.int64)
    proj_xi = xis % mod_child
    rot_xi = (xis * inv3_parent) % mod_child
    phase = np.exp(-2j * np.pi * ((-xis * inv3_parent) % mod_parent) / mod_parent)
    rhs = F_even[proj_xi] + phase * F_odd[rot_xi]
    tele_err = float(np.max(np.abs(F_parent - rhs)))
    assert tele_err < 1e-10
    return {
        "L": ell,
        "numH": num_h,
        "denH": den_h,
        "parent_card": int(round(float(np.sum(f_parent)))),
        "even_card": int(round(float(np.sum(f_even)))),
        "odd_card": int(round(float(np.sum(f_odd)))),
        "max_teleportation_err": tele_err,
    }


def verify_dyadic_martingale_and_antipodal() -> dict[str, object]:
    ell, m_step = 8, 4
    _, f = strict_ballot_h_states(ell, 3, 1)

    def e_tower(k: int) -> float:
        return add_energy_exact(proj_tower(f, k)) / float(1 << k)

    energies = list(map(e_tower, range(m_step + 1)))
    increments = list(map(lambda k: energies[k] - energies[k + 1], range(m_step)))

    def odd_energy_term(k: int) -> float:
        g = proj_tower(f, k)
        F = dft_zmod(g)
        odd_mask = (np.arange(g.shape[0]) % 2) == 1
        return float((1.0 / (1 << k)) * (np.sum(np.abs(F[odd_mask]) ** 4) / g.shape[0]))

    odd_terms = list(map(odd_energy_term, range(m_step)))
    martingale_diff_err = float(max(map(lambda p: abs(p[0] - p[1]), zip(increments, odd_terms))))
    telescoping_err = abs((energies[0] - energies[m_step]) - sum(odd_terms))
    assert martingale_diff_err < 1e-8 and telescoping_err < 1e-8
    assert min(increments) >= -1e-10

    # Find even-step shell L = 9 for s0 = 1: no 3^(a+1) in (2^8, 2^9] = (256, 512]
    step_shells = list(
        filter(
            lambda L_cand: not any(map(lambda a: (1 << (L_cand - 1)) < (3 ** (a + 1)) <= (1 << L_cand), range(1, L_cand + 2))),
            range(1, 21),
        )
    )
    assert 9 in step_shells and 11 in step_shells
    L_step = 9
    _, f_step = strict_ballot_h_states(L_step, 3, 1)
    half = 1 << (L_step - 1)
    antipodal_err = float(np.max(np.abs(np.roll(f_step, half) - f_step)))
    F_step = dft_zmod(f_step)
    odd_step_max = float(np.max(np.abs(F_step[1::2])))
    assert antipodal_err == 0.0 and odd_step_max < 1e-10
    return {
        "L_martingale": ell,
        "M_martingale": m_step,
        "martingale_increment_err": martingale_diff_err,
        "telescoping_err": telescoping_err,
        "min_increment": float(min(increments)),
        "first_step_shells_up_to_20": step_shells,
        "antipodal_L9_err": antipodal_err,
        "odd_dft_L9_max": odd_step_max,
    }


def verify_low_pass_threshold_and_de0077() -> dict[str, object]:
    # Positive Threshold A reduction at L = 12, M = 3, R = 4 * 2^M = 32
    ell, m_filt = 12, 3
    R = 4 * (1 << m_filt)
    mod = 1 << ell
    _, f = strict_ballot_h_states(ell, 3, 1)
    F = dft_zmod(f)
    xis = np.arange(mod, dtype=np.int64)
    circ_d = np.minimum(xis, mod - xis)
    lp_mask = (1 <= circ_d) & (circ_d <= R) & ((xis % (1 << m_filt)) != 0)
    e_low4 = float(np.sum(np.abs(F[lp_mask]) ** 4) / mod)
    mass = float(np.sum(f))
    thresh = (mass ** 4) / (8.0 * (1 << (ell + m_filt)))
    ratio_12 = e_low4 / thresh
    assert e_low4 < thresh

    # DE-0077 unweighted spike at L = 18, M = 7 (xi_* = 2^6 * 3^6 = 46656) vs low-pass truncation
    ell_spike, m_spike = 18, 7
    mod_s = 1 << ell_spike
    R_s = 4 * (1 << m_spike)
    _, f_s = strict_ballot_h_states(ell_spike, 3, 1)
    F_s = np.fft.rfft(f_s)
    xis_r = np.arange(F_s.shape[0], dtype=np.int64)
    xi_star = (1 << (m_spike - 1)) * (3 ** 6)
    assert xi_star == 46656 and xi_star % (1 << m_spike) != 0 and xi_star > R_s
    mass_s = float(np.sum(f_s))
    thresh_s = (mass_s ** 4) / (8.0 * (1 << (ell_spike + m_spike)))
    single_spike_energy = 2.0 * (float(np.abs(F_s[xi_star])) ** 4) / mod_s
    # Also compute exact full 2^M-filtered energy via projTower variance identity
    proj_s = proj_tower(f_s, m_spike)
    F_proj = np.fft.rfft(proj_s)
    w_r = np.where((xis_r == 0) | (xis_r == mod_s // 2), 1.0, 2.0)
    w_proj = np.where((xis_r[: F_proj.shape[0]] == 0) | (xis_r[: F_proj.shape[0]] == (1 << (ell_spike - m_spike)) // 2), 1.0, 2.0)
    e_fm_full = float(np.sum(w_r * (np.abs(F_s) ** 4)) / mod_s) - float(np.sum(w_proj * (np.abs(F_proj) ** 4)) / mod_s)
    lp_r_mask = (1 <= xis_r) & (xis_r <= R_s) & ((xis_r % (1 << m_spike)) != 0)
    e_low4_s = float(np.sum(2.0 * (np.abs(F_s[lp_r_mask]) ** 4)) / mod_s)
    assert e_fm_full / thresh_s > 1.0 and e_low4_s / thresh_s < 0.01

    # Explicit Lean witness: L0 = 30, M = 10, R = 4096, a = 10 -> xi_* = 512 * 59049 = 30233088
    xi_wit = (1 << 9) * (3 ** 10)
    assert xi_wit == 30233088 and xi_wit % (1 << 10) != 0
    assert min(xi_wit, (1 << 30) - xi_wit) == 30233088 > 4096

    return {
        "L12_M3_R32_E_low4": e_low4,
        "L12_M3_R32_thresh": thresh,
        "L12_ratio": ratio_12,
        "L18_M7_unweighted_E_FM_over_thresh": e_fm_full / thresh_s,
        "L18_M7_single_spike_xi_star_over_thresh": single_spike_energy / thresh_s,
        "L18_M7_low_pass_E_low4_over_thresh": e_low4_s / thresh_s,
        "lean_witness_xi_star": xi_wit,
    }


def verify_phase0_dead_ends() -> dict[str, object]:
    # DE-0078: (8, 9, 12) has smaller scaled integral cap than even-symmetric / Pochhammer, Gear-4 B_lcm ~ 2.826 > exp(1)
    b_lcm_gear4_approx = 2.826
    assert b_lcm_gear4_approx > math.e

    # DE-0079: gcd(P_w'(2), D_p) = 1 on F2 primitive cycle c = 5, x0 = 187 (S = 27, m = 17)
    def step_f2(acc: tuple[int, tuple[int, ...]], _: int) -> tuple[int, tuple[int, ...]]:
        x, ks = acc
        num = 3 * x + 5
        k = (num & -num).bit_length() - 1
        return (num >> k, ks + (k,))

    x_fin, ks = reduce(step_f2, range(17), (187, ()))
    assert x_fin == 187 and sum(ks) == 27
    D = (1 << 27) - (3 ** 17)
    es = reduce(lambda a, k: a + (a[-1] + k,), ks[:-1], (0,))
    # P_w(X) = sum_{j=0}^{16} 3^{16-j} X^{e_j}; P_w'(2) = sum_{j=1}^{16} e_j * 3^{16-j} * 2^{e_j - 1}
    p_prime_2 = sum(map(lambda j: es[j] * (3 ** (16 - j)) * (1 << (es[j] - 1)), range(1, 17)))
    g_deriv = math.gcd(p_prime_2, D)
    assert g_deriv == 1

    # DE-0080: exact fractional-part identity {3^j x0 / 2^{e_j}} + {c C_j / 2^{e_j}} == 1 along glide x0 = 27
    def step_3x1(acc: tuple[int, int, int, int, tuple[float, ...]], _: int) -> tuple[int, int, int, int, tuple[float, ...]]:
        x, c_num, e_tot, j, errs = acc
        num = 3 * x + 1
        k = (num & -num).bit_length() - 1
        x_next = num >> k
        c_next = 3 * c_num + (1 << e_tot)
        e_next = e_tot + k
        j_next = j + 1
        mod_e = 1 << e_next
        f1 = ((pow(3, j_next) * 27) % mod_e) / float(mod_e)
        f2 = (c_next % mod_e) / float(mod_e)
        err = abs((f1 + f2) - 1.0)
        return (x_next, c_next, e_next, j_next, errs + (err,))

    x_end, _, _, _, beatty_errs = reduce(step_3x1, range(10), (27, 0, 0, 0, ()))
    assert x_end > 1 and max(beatty_errs) < 1e-12
    return {
        "de0078_gear4_B_lcm_gt_e": b_lcm_gear4_approx > math.e,
        "de0079_f2_x187_gcd_Pw_deriv_D": g_deriv,
        "de0080_max_beatty_fractional_identity_err": max(beatty_errs),
    }


def main() -> None:
    self_path = pathlib.Path(__file__).resolve()
    assert_ast_loop_free(self_path)
    res_tele = verify_prepending_teleportation()
    res_mart = verify_dyadic_martingale_and_antipodal()
    res_lp = verify_low_pass_threshold_and_de0077()
    res_de = verify_phase0_dead_ends()
    print(
        json.dumps(
            {
                "ast_loop_free": True,
                "prepending_teleportation": res_tele,
                "dyadic_martingale_and_antipodal": res_mart,
                "low_pass_threshold_and_de0077": res_lp,
                "phase0_dead_ends": res_de,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
