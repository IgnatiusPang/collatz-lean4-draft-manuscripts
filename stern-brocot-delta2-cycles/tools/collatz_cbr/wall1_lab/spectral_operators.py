"""Affine-group Markov operators, Ruelle-Sobolev transfer, Shmerkin L^q, & sum-product energies."""

from __future__ import annotations

from dataclasses import dataclass

import cmath
from functools import reduce
from itertools import accumulate, chain, repeat
import math
from typing import Dict, Sequence, Tuple

from .domain_base import BaseDomainAnalyzer
from .fourier_2adic import exact_mu_table_ac, radix2_fft
from .grid2d import CRAMER_TILT, shortcut_prefix_step


def power_iteration_sigma(
    mat: Tuple[Tuple[complex, ...], ...],
    n_iters: int = 32,
) -> float:
    """Return largest singular value `||mat||_{2->2}` via loop-free Gram power iteration."""
    d_dim = len(mat)
    if d_dim == 0:
        return 0.0
    if d_dim == 1:
        return abs(mat[0][0])

    def _gram_row(i_row: int) -> Tuple[complex, ...]:
        def _gram_entry(j_col: int) -> complex:
            return sum(mat[r_idx][i_row].conjugate() * mat[r_idx][j_col] for r_idx in range(d_dim))

        return tuple(map(_gram_entry, range(d_dim)))

    gram = tuple(map(_gram_row, range(d_dim)))

    def _col_norm_sq(c_idx: int) -> float:
        return sum(abs(mat[r_idx][c_idx]) ** 2 for r_idx in range(d_dim))

    col_norms_sq = tuple(map(_col_norm_sq, range(d_dim)))
    best_col = max(range(d_dim), key=lambda idx: col_norms_sq[idx])
    init_raw = tuple(
        complex(1.0 if idx == best_col else (1e-6 / float(idx + 1)), 0.0)
        for idx in range(d_dim)
    )
    init_nrm = math.sqrt(sum(abs(v) ** 2 for v in init_raw))
    v0 = tuple(v / init_nrm for v in init_raw)

    def _step(vec: Tuple[complex, ...], _it: int) -> Tuple[complex, ...]:
        def _mul_row(row: Tuple[complex, ...]) -> complex:
            return sum(row[j_idx] * vec[j_idx] for j_idx in range(d_dim))

        nxt = tuple(map(_mul_row, gram))
        nrm = math.sqrt(sum(abs(z_v) ** 2 for z_v in nxt))
        if nrm <= 0.0:
            return vec
        return tuple(z_v / nrm for z_v in nxt)

    v_eig = reduce(_step, range(n_iters), v0)

    def _rayleigh_row(row: Tuple[complex, ...]) -> complex:
        return sum(row[j_idx] * v_eig[j_idx] for j_idx in range(d_dim))

    gv = tuple(map(_rayleigh_row, gram))
    lam_max = max(0.0, sum((v_eig[idx].conjugate() * gv[idx]).real for idx in range(d_dim)))
    return math.sqrt(max(lam_max, max(col_norms_sq)))

def _build_affine_dense_matrix(
    s_len: int,
    k_len: int,
    p_val: float,
    a_val: int,
    c_val: int,
) -> Tuple[Tuple[float, ...], ...]:
    """Return dense `2^k x 2^k` matrix representation of `A_{S,k}` (with zero-mean projection)."""
    mod_s = 1 << s_len
    mod_k = 1 << k_len
    mask_k = mod_k - 1
    q0_val = 1.0 - p_val
    mat = [[0.0] * mod_k for _ in range(mod_k)]

    def _acc_u(buf: list, u_val: int) -> list:
        ones_u, y_pre = shortcut_prefix_step(u_val, s_len, a_val, c_val)
        wt = (p_val ** ones_u) * (q0_val ** (s_len - ones_u))
        a_mul = pow(a_val, ones_u, mod_k)

        def _add_j(inner_buf: list, j_idx: int) -> list:
            col = (j_idx * a_mul + y_pre) & mask_k
            inner_buf[j_idx][col] += wt
            return inner_buf

        return reduce(_add_j, range(mod_k), buf)

    filled = reduce(_acc_u, range(mod_s), mat)
    return tuple(tuple(row) for row in filled)

def mat_mul_square(
    left: Tuple[Tuple[float, ...], ...],
    right: Tuple[Tuple[float, ...], ...],
) -> Tuple[Tuple[float, ...], ...]:
    """Multiply two square float matrices loop-free."""
    n_dim = len(left)

    def _row(i_idx: int) -> Tuple[float, ...]:
        l_row = left[i_idx]

        def _entry(j_idx: int) -> float:
            return sum(l_row[k_idx] * right[k_idx][j_idx] for k_idx in range(n_dim))

        return tuple(map(_entry, range(n_dim)))

    return tuple(map(_row, range(n_dim)))

def affine_block_operator_spectrum(
    s_len: int,
    k_len: int,
    p_val: float = CRAMER_TILT.p,
    a_val: int = 3,
    c_val: int = 1,
) -> Dict[str, object]:
    """Evaluate affine-group Markov operator `A_{S,k}` on `Aff(Z/2^k Z)`, 2-adic shell blocks, & kernel `K_k`."""
    if s_len < 2 or k_len < 2 or (a_val & 1) == 0:
        raise ValueError("affine_block_operator_spectrum requires s_len >= 2, k_len >= 2, odd a_val")
    b_len = s_len + k_len
    mod_s = 1 << s_len
    mod_k = 1 << k_len
    mask_k = mod_k - 1
    q0_val = 1.0 - p_val

    def _phi_val(v_idx: int) -> float:
        ones_v, _ = shortcut_prefix_step(v_idx, k_len, a_val, c_val)
        return (p_val ** ones_v) * (q0_val ** (k_len - ones_v))

    phi_k = tuple(map(_phi_val, range(mod_k)))
    phi_hat = radix2_fft(tuple(complex(x, 0.0) for x in phi_k))

    def _acc_u(buf: list, u_val: int) -> list:
        ones_u, y_pre = shortcut_prefix_step(u_val, s_len, a_val, c_val)
        wt = (p_val ** ones_u) * (q0_val ** (s_len - ones_u))
        buf[ones_u][y_pre & mask_k] += wt
        return buf

    init_way = [list(repeat(0.0, mod_k)) for _ in range(s_len + 1)]
    w_ay = reduce(_acc_u, range(mod_s), init_way)
    pow_a_mod_k = tuple(pow(a_val, a_idx, mod_k) for a_idx in range(s_len + 1))

    def _nonzero_y_indices(a_idx: int) -> Tuple[int, ...]:
        row = w_ay[a_idx]
        return tuple(y_idx for y_idx in range(mod_k) if row[y_idx] != 0.0)

    nz_y_by_a = tuple(map(_nonzero_y_indices, range(s_len + 1)))

    def _block_mass_j(j_idx: int) -> float:
        def _contrib_a(a_idx: int) -> float:
            row = w_ay[a_idx]
            a_mul = (j_idx * pow_a_mod_k[a_idx]) & mask_k
            return sum(row[y_idx] * phi_k[(a_mul + y_idx) & mask_k] for y_idx in nz_y_by_a[a_idx])

        return sum(map(_contrib_a, range(s_len + 1)))

    m_vec = tuple(map(_block_mass_j, range(mod_k)))
    m_hat = radix2_fft(tuple(complex(x, 0.0) for x in m_vec))

    if b_len <= 14:
        def _acc_full_x(buf: list, x_val: int) -> list:
            ones_x, _ = shortcut_prefix_step(x_val, b_len, a_val, c_val)
            buf[x_val >> s_len] += (p_val ** ones_x) * (q0_val ** (b_len - ones_x))
            return buf

        m_direct = reduce(_acc_full_x, range(1 << b_len), [0.0] * mod_k)
        block_id_err = max(abs(m_vec[j_idx] - m_direct[j_idx]) for j_idx in range(mod_k))
    else:
        block_id_err = abs(sum(m_vec) - 1.0)

    # Psi_a[s] = sum_y w_ay[a][y] e(-s y / 2^k) = conj(radix2_fft(w_ay[a])[s]).
    def _build_psi_row(a_idx: int) -> Tuple[complex, ...]:
        fft_w = radix2_fft(tuple(complex(val, 0.0) for val in w_ay[a_idx]))
        return tuple(v.conjugate() for v in fft_w)

    psi_by_a = tuple(map(_build_psi_row, range(s_len + 1)))

    def _eval_shell_t(t_val: int) -> Tuple[float, float, float, float]:
        r_vals = tuple((r_odd << t_val) for r_odd in range(1, 1 << (k_len - t_val), 2))
        d_dim = len(r_vals)
        r_to_pos = {r_v: idx for idx, r_v in enumerate(r_vals)}

        def _build_block_mat() -> Tuple[Tuple[complex, ...], ...]:
            rows = [[0.0j] * d_dim for _ in range(d_dim)]

            def _add_col_a(buf: list, a_idx: int) -> list:
                a_mul = pow_a_mod_k[a_idx]
                psi_row = psi_by_a[a_idx]

                def _add_col(inner_buf: list, col_idx: int) -> list:
                    s_freq = r_vals[col_idx]
                    r_freq = (a_mul * s_freq) & mask_k
                    row_idx = r_to_pos[r_freq]
                    inner_buf[row_idx][col_idx] += psi_row[s_freq]
                    return inner_buf

                return reduce(_add_col, range(d_dim), buf)

            filled = reduce(_add_col_a, range(s_len + 1), rows)
            return tuple(tuple(row) for row in filled)

        f_mat = _build_block_mat()
        sigma_t = power_iteration_sigma(f_mat)

        def _row_l1(row: Tuple[complex, ...]) -> float:
            return sum(abs(v) for v in row)

        def _col_l1(col_idx: int) -> float:
            return sum(abs(f_mat[row_idx][col_idx]) for row_idx in range(d_dim))

        max_row_l1 = max(map(_row_l1, f_mat))
        max_col_l1 = max(map(_col_l1, range(d_dim)))
        schur_t = math.sqrt(max_row_l1 * max_col_l1)

        def _check_freq(row_idx: int) -> float:
            r_freq = r_vals[row_idx]
            f_row = f_mat[row_idx]
            pred = sum(f_row[col_idx] * phi_hat[r_vals[col_idx]] for col_idx in range(d_dim))
            return abs(m_hat[r_freq] - pred)

        shell_err = max(map(_check_freq, range(d_dim)))
        return (sigma_t, schur_t, max_row_l1, shell_err)

    shell_stats = tuple(map(_eval_shell_t, range(k_len)))
    shell_sigmas = tuple(st[0] for st in shell_stats)
    argmax_shell_t = max(range(k_len), key=lambda idx: shell_sigmas[idx])
    sigma_2 = shell_sigmas[argmax_shell_t]
    schur_ub = max(st[1] for st in shell_stats)
    max_row_l1 = max(st[2] for st in shell_stats)
    fourier_block_err = max(st[3] for st in shell_stats)

    mean_k = 1.0 / float(mod_k)
    num_var = sum((m_vec[j_idx] - mean_k) ** 2 for j_idx in range(mod_k))
    den_var = sum((phi_k[v_idx] - mean_k) ** 2 for v_idx in range(mod_k))
    actual_ratio = math.sqrt(num_var / den_var) if den_var > 0.0 else 0.0
    rayleigh_viol = 0 if actual_ratio <= sigma_2 + 1e-10 else 1

    # Physical-space affine correlation kernel K_k(A, delta) = sum_v Phi_k(v) Phi_k(A*v + delta).
    inv_a_step = pow(a_val, -1, mod_k)
    distinct_mults = tuple(
        sorted(
            set(
                map(
                    lambda d_exp: pow(a_val, d_exp, mod_k)
                    if d_exp >= 0
                    else pow(inv_a_step, -d_exp, mod_k),
                    range(-s_len, s_len + 1),
                )
            )
        )
    )

    def _kernel_for_mult(a_mult: int) -> Tuple[float, ...]:
        inv_a = pow(a_mult, -1, mod_k)
        p_a = tuple(phi_k[(inv_a * u_val) & mask_k] for u_val in range(mod_k))
        pa_hat = radix2_fft(tuple(complex(val, 0.0) for val in p_a))
        prod_conj = tuple((phi_hat[r_v] * pa_hat[r_v].conjugate()).conjugate() for r_v in range(mod_k))
        ifft_res = radix2_fft(prod_conj)
        return tuple(v.real / float(mod_k) for v in ifft_res)

    kernel_map = {a_mult: _kernel_for_mult(a_mult) for a_mult in distinct_mults}
    inv_a_mod_k = tuple(pow(a_mul, -1, mod_k) for a_mul in pow_a_mod_k)

    def _pair_a1(a1: int) -> float:
        inv_a1 = inv_a_mod_k[a1]
        row1 = w_ay[a1]
        y1_list = nz_y_by_a[a1]

        def _pair_a2(a2: int) -> float:
            a_rel = (pow_a_mod_k[a2] * inv_a1) & mask_k
            k_vec = kernel_map[a_rel]
            row2 = w_ay[a2]
            y2_list = nz_y_by_a[a2]

            def _sum_y1(y1: int) -> float:
                w1 = row1[y1]
                base = (a_rel * y1) & mask_k
                return w1 * sum(row2[y2] * k_vec[(y2 - base) & mask_k] for y2 in y2_list)

            return sum(map(_sum_y1, y1_list))

        return sum(map(_pair_a2, range(s_len + 1)))

    kernel_rhs = sum(map(_pair_a1, range(s_len + 1)))
    l2_sq = sum(x * x for x in m_vec)
    kernel_id_err = abs(l2_sq - kernel_rhs)
    if k_len <= 5:
        k_direct_1_0 = sum(x * x for x in phi_k)
        kernel_id_err = max(kernel_id_err, abs(kernel_map[1][0] - k_direct_1_0))

    off_diag_mults = tuple(a_m for a_m in distinct_mults if a_m != 1)

    def _max_dev_for_mult(a_m: int) -> float:
        return max(abs(val - mean_k) / mean_k for val in kernel_map[a_m])

    max_off_diag_kernel_ratio = (
        max(map(_max_dev_for_mult, off_diag_mults))
        if off_diag_mults
        else 0.0
    )

    thresh_1a = 2.0 ** (-0.04785 * float(k_len))
    if k_len <= 4 and s_len >= 4:
        s1 = s_len // 2
        s2 = s_len - s1
        m_full = _build_affine_dense_matrix(s_len, k_len, p_val, a_val, c_val)
        m_left = _build_affine_dense_matrix(s2, k_len, p_val, a_val, c_val)
        m_right = _build_affine_dense_matrix(s1, k_len, p_val, a_val, c_val)
        m_prod = mat_mul_square(m_left, m_right)

        def _diff_row(i_idx: int) -> Tuple[complex, ...]:
            f_row = m_full[i_idx]
            p_row = m_prod[i_idx]
            return tuple(complex(f_row[j_idx] - p_row[j_idx], 0.0) for j_idx in range(mod_k))

        diff_c = tuple(map(_diff_row, range(mod_k)))
        semigroup_gap = power_iteration_sigma(diff_c)
    else:
        semigroup_gap = -1.0

    return {
        "s_len": s_len,
        "k_len": k_len,
        "b_len": b_len,
        "a_val": a_val,
        "c_val": c_val,
        "block_id_err": block_id_err,
        "fourier_block_err": fourier_block_err,
        "kernel_id_err": kernel_id_err,
        "rayleigh_viol": rayleigh_viol,
        "sigma_2": sigma_2,
        "argmax_shell_t": argmax_shell_t,
        "shell_sigmas": shell_sigmas,
        "schur_ub": schur_ub,
        "max_row_l1": max_row_l1,
        "actual_ratio": actual_ratio,
        "thresh_1a": thresh_1a,
        "beats_1a_thresh": sigma_2 <= thresh_1a,
        "max_off_diag_kernel_ratio": max_off_diag_kernel_ratio,
        "semigroup_gap": semigroup_gap,
        "l2_var": num_var,
        "main_var": mean_k,
    }

def renyi_lq_entropies(probs: Sequence[float], k_win: int) -> Dict[str, object]:
    """Compute normalised Renyi `tau_q` (`q = 2, 3, 4, inf`) & monotonicity violation count."""
    nz = tuple(p_v for p_v in probs if p_v > 0.0)
    if not nz or k_win < 1:
        return {"tau_2": 0.0, "tau_3": 0.0, "tau_4": 0.0, "tau_inf": 0.0, "mono_viol": 1}
    inv_k = 1.0 / float(k_win)
    t2 = -math.log2(sum(p_v ** 2 for p_v in nz)) * inv_k
    t3 = -math.log2(sum(p_v ** 3 for p_v in nz)) * (0.5 * inv_k)
    t4 = -math.log2(sum(p_v ** 4 for p_v in nz)) * (inv_k / 3.0)
    tinf = -math.log2(max(nz)) * inv_k
    eps = 1e-11
    mono_ok = (tinf <= t4 + eps) and (t4 <= t3 + eps) and (t3 <= t2 + eps) and (t2 <= 1.0 + eps)
    return {
        "tau_2": t2,
        "tau_3": t3,
        "tau_4": t4,
        "tau_inf": tinf,
        "mono_viol": 0 if mono_ok else 1,
    }

def multiscale_lq_flattening_spectrum(
    l_len: int,
    k_win: int,
    mode: str = "cramer",
    a_val: int = 3,
    c_val: int = 1,
    p_val: float = CRAMER_TILT.p,
) -> Dict[str, object]:
    """Compute Shmerkin/Hochman multiscale `L^q` flattening spectrum on `2^k` blocks (`cramer` or `strict_ballot`)."""
    if l_len < 4 or not (1 <= k_win < l_len):
        raise ValueError("multiscale_lq_flattening_spectrum requires l_len >= 4 and 1 <= k_win < l_len")
    n_blocks = 1 << k_win
    shift = l_len - k_win
    q0_val = 1.0 - p_val

    if mode == "cramer":
        def _acc_cramer(buf: list, x_val: int) -> list:
            ones_x, _ = shortcut_prefix_step(x_val, l_len, a_val, c_val)
            buf[x_val >> shift] += (p_val ** ones_x) * (q0_val ** (l_len - ones_x))
            return buf

        m_probs = tuple(reduce(_acc_cramer, range(1 << l_len), [0.0] * n_blocks))
        m_hat = radix2_fft(tuple(complex(val, 0.0) for val in m_probs))
        parseval_lhs = sum(val * val for val in m_probs)
        parseval_rhs = sum(abs(v) ** 2 for v in m_hat) / float(n_blocks)
        parseval_err = abs(parseval_lhs - parseval_rhs)
        counts_tuple: Tuple[int, ...] = ()
        total_cnt = 1 << l_len
    elif mode == "strict_ballot":
        def _is_ballot_seed(x_val: int) -> bool:
            def _step(acc: Tuple[int, int, int, bool], _t: int) -> Tuple[int, int, int, bool]:
                cur_x, pow2, powa, ok = acc
                if not ok:
                    return acc
                if (cur_x & 1) == 0:
                    nxt_x = cur_x >> 1
                    nxt_a = powa
                else:
                    nxt_x = (a_val * cur_x + c_val) >> 1
                    nxt_a = powa * a_val
                nxt_2 = pow2 << 1
                return (nxt_x, nxt_2, nxt_a, nxt_2 < nxt_a)

            return reduce(_step, range(l_len), (x_val, 1, 1, True))[3]

        def _acc_ballot(buf: list, x_val: int) -> list:
            if _is_ballot_seed(x_val):
                buf[x_val >> shift] += 1
            return buf

        counts_list = reduce(_acc_ballot, range(1, 1 << l_len, 2), [0] * n_blocks)
        counts_tuple = tuple(counts_list)
        total_cnt = sum(counts_tuple)
        inv_tot = (1.0 / float(total_cnt)) if total_cnt > 0 else 0.0
        m_probs = tuple(float(cnt) * inv_tot for cnt in counts_tuple)
        parseval_err = 0.0
    else:
        raise ValueError(f"Unsupported mode {mode!r}; expected 'cramer' or 'strict_ballot'")

    all_renyi = renyi_lq_entropies(m_probs, k_win)
    argmax_j = max(range(n_blocks), key=lambda idx: m_probs[idx])
    peak_over_mean = m_probs[argmax_j] * float(n_blocks)
    boundary_mass = m_probs[0] + m_probs[n_blocks - 1]

    if n_blocks >= 4:
        int_raw = m_probs[1 : n_blocks - 1]
        int_sum = sum(int_raw)
        inv_int = (1.0 / int_sum) if int_sum > 0.0 else 0.0
        int_probs = tuple(val * inv_int for val in int_raw)
        int_renyi = renyi_lq_entropies(int_probs, k_win)
        int_argmax_rel = max(range(len(int_probs)), key=lambda idx: int_probs[idx])
        interior_argmax_j = int_argmax_rel + 1
        interior_peak_over_mean = int_probs[int_argmax_rel] * float(len(int_probs))
    else:
        int_renyi = all_renyi
        interior_argmax_j = argmax_j
        interior_peak_over_mean = peak_over_mean

    return {
        "l_len": l_len,
        "k_win": k_win,
        "mode": mode,
        "a_val": a_val,
        "c_val": c_val,
        "n_blocks": n_blocks,
        "total_cnt": total_cnt,
        "parseval_err": parseval_err,
        "mono_viol": int(all_renyi["mono_viol"]) + int(int_renyi["mono_viol"]),
        "tau_2": float(all_renyi["tau_2"]),
        "tau_3": float(all_renyi["tau_3"]),
        "tau_4": float(all_renyi["tau_4"]),
        "tau_inf": float(all_renyi["tau_inf"]),
        "peak_over_mean": peak_over_mean,
        "argmax_j": argmax_j,
        "boundary_mass": boundary_mass,
        "interior_tau_2": float(int_renyi["tau_2"]),
        "interior_tau_inf": float(int_renyi["tau_inf"]),
        "interior_peak_over_mean": interior_peak_over_mean,
        "interior_argmax_j": interior_argmax_j,
        "counts_tuple": counts_tuple,
        "m_probs": m_probs,
    }

def _strict_ballot_residues_mod_p(
    ballot_l: int,
    p_mod: int,
    a_val: int,
    c_val: int,
) -> Tuple[Tuple[int, ...], int]:
    """Enumerate exact strict-ballot residues `2^{-L} * c * C_L(w) mod p` loop-free."""
    pow_a_tbl = tuple(pow(a_val, j) for j in range(ballot_l + 2))

    def _expand(state: Tuple[int, int], pow2_t_mod_p: int, pow2_next: int) -> Tuple[Tuple[int, int], ...]:
        ones, wc_mod_p = state
        b0 = ((ones, wc_mod_p),) if pow_a_tbl[ones] > pow2_next else ()
        b1 = ((ones + 1, (a_val * wc_mod_p + pow2_t_mod_p) % p_mod),) if pow_a_tbl[ones + 1] > pow2_next else ()
        return b0 + b1

    def _step(cur: Tuple[Tuple[int, int], ...], t_idx: int) -> Tuple[Tuple[int, int], ...]:
        pow2_t_mod_p = pow(2, t_idx, p_mod)
        pow2_next = 1 << (t_idx + 1)
        return tuple(chain.from_iterable(map(lambda st: _expand(st, pow2_t_mod_p, pow2_next), cur)))

    end_states = reduce(_step, range(ballot_l), ((0, 0),))
    inv_2l = pow(pow(2, ballot_l, p_mod), -1, p_mod)
    c_mod_p = c_val % p_mod
    residues = tuple(((inv_2l * c_mod_p * st[1]) % p_mod) for st in end_states)
    return (residues, len(end_states))

def affine_mod_p_walk_and_divisor_profile(
    p_mod: int,
    a_val: int = 3,
    c_val: int = 1,
    p_val: float = CRAMER_TILT.p,
    ballot_l: int = 10,
) -> Dict[str, object]:
    """Analyse non-abelian `F_p x| <2, a>` walk, `[f_0, f_1]` commutator, `p | c` trap, & ballot `mod p`."""
    if p_mod < 5 or (p_mod % a_val) == 0 or a_val < 3 or (a_val & 1) == 0 or ballot_l < 6:
        raise ValueError("affine_mod_p_walk_and_divisor_profile requires p_mod>=5, p_mod%a!=0, odd a>=3, ballot_l>=6")
    inv2 = pow(2, -1, p_mod)
    inv4 = (inv2 * inv2) % p_mod
    expected_comm = (-c_val * inv4) % p_mod

    def _f0(y_v: int) -> int:
        return (y_v * inv2) % p_mod

    def _f1(y_v: int) -> int:
        return ((a_val * y_v + c_val) * inv2) % p_mod

    comm_viols = sum(
        1
        for y_v in range(p_mod)
        if ((_f0(_f1(y_v)) - _f1(_f0(y_v))) % p_mod) != expected_comm
    )

    q0_val = 1.0 - p_val

    def _build_mat(c_use: int) -> Tuple[Tuple[float, ...], ...]:
        def _row(y_v: int) -> Tuple[float, ...]:
            y0 = (y_v * inv2) % p_mod
            y1 = ((a_val * y_v + c_use) * inv2) % p_mod
            return tuple(
                (q0_val if j_v == y0 else 0.0) + (p_val if j_v == y1 else 0.0)
                for j_v in range(p_mod)
            )

        return tuple(map(_row, range(p_mod)))

    mat_pos = _build_mat(c_val)
    mat_neg = _build_mat(-c_val)
    row_err = max(abs(sum(row) - 1.0) for row in mat_pos)

    def _col_err(c_v: int) -> float:
        return abs(sum(mat_pos[r_v][c_v] for r_v in range(p_mod)) - 1.0)

    col_err = max(map(_col_err, range(p_mod)))
    stoch_err = max(row_err, col_err)

    inv_p = 1.0 / float(p_mod)

    def _perp_row(row: Tuple[float, ...]) -> Tuple[float, ...]:
        return tuple(row[j_v] - inv_p for j_v in range(p_mod))

    def _perp_real(mat: Tuple[Tuple[float, ...], ...]) -> Tuple[Tuple[float, ...], ...]:
        return tuple(map(_perp_row, mat))

    def _complex_row(row: Tuple[float, ...]) -> Tuple[complex, ...]:
        return tuple(complex(v, 0.0) for v in row)

    def _to_complex(mat: Tuple[Tuple[float, ...], ...]) -> Tuple[Tuple[complex, ...], ...]:
        return tuple(map(_complex_row, mat))

    perp_pos = _perp_real(mat_pos)
    perp_neg = _perp_real(mat_neg)
    perp_pos_2 = mat_mul_square(perp_pos, perp_pos)
    perp_neg_2 = mat_mul_square(perp_neg, perp_neg)
    sig2_1step = min(1.0, power_iteration_sigma(_to_complex(perp_pos), n_iters=48))
    sig2 = min(1.0, power_iteration_sigma(_to_complex(perp_pos_2), n_iters=64))
    sig2_neg = min(1.0, power_iteration_sigma(_to_complex(perp_neg_2), n_iters=64))
    f1a_sym_err = abs(sig2 - sig2_neg)
    p_divides_c = (c_val % p_mod) == 0
    trap_viol = 1 if (p_divides_c and (abs(sig2 - 1.0) > 1e-6 or expected_comm != 0)) else 0
    sig2_1step_trap_viol = 1 if abs(sig2_1step - 1.0) > 1e-6 else 0

    residues, word_cnt = _strict_ballot_residues_mod_p(ballot_l, p_mod, a_val, c_val)

    def _acc_res(buf: list, res_v: int) -> list:
        buf[res_v] += 1
        return buf

    counts = tuple(reduce(_acc_res, residues, [0] * p_mod))
    inv_cnt = (1.0 / float(word_cnt)) if word_cnt > 0 else 0.0
    probs = tuple(float(v) * inv_cnt for v in counts)
    ballot_tv = 0.5 * sum(abs(pv - inv_p) for pv in probs)
    two_pi_p = 2.0 * math.pi * inv_p

    def _fourier_r(r_v: int) -> float:
        return abs(sum(probs[y_v] * cmath.exp(1j * two_pi_p * float((r_v * y_v) % p_mod)) for y_v in range(p_mod)))

    ballot_max_fourier = max(map(_fourier_r, range(1, p_mod)))

    return {
        "p_mod": p_mod,
        "a_val": a_val,
        "c_val": c_val,
        "ballot_l": ballot_l,
        "expected_comm_mod_p": expected_comm,
        "p_divides_c": p_divides_c,
        "comm_viols": comm_viols,
        "trap_viol": trap_viol,
        "sig2_1step_trap_viol": sig2_1step_trap_viol,
        "stoch_err": stoch_err,
        "sig2_1step": sig2_1step,
        "sig2": sig2,
        "sig2_neg": sig2_neg,
        "f1a_sym_err": f1a_sym_err,
        "ballot_word_cnt": word_cnt,
        "ballot_tv_mod_p": ballot_tv,
        "ballot_max_fourier_mod_p": ballot_max_fourier,
    }

def ruelle_sobolev_transfer_profile(
    b_len: int,
    alphas: Sequence[float] = (0.25, 0.5, 0.75, 1.0),
    beta: float = 0.5,
    m_orbit: int = 4,
    p_val: float = CRAMER_TILT.p,
    a_val: int = 3,
    c_val: int = 1,
) -> Dict[str, object]:
    """Evaluate exact 1-step Ruelle-Sobolev Archimedean transfer & `{a^j}`-orbit potential."""
    if b_len < 6 or a_val < 3 or (a_val & 1) == 0 or c_val == 0 or (c_val & 1) == 0:
        raise ValueError("ruelle_sobolev_transfer_profile requires b_len>=6, odd a>=3, nonzero odd c")
    mod_b = 1 << b_len
    mod_b1 = 1 << (b_len + 1)
    mask_b = mod_b - 1
    mask_b1 = mod_b1 - 1
    inv_a = pow(a_val, -1, mod_b1)
    q0_val = 1.0 - p_val
    two_pi_over = -2j * math.pi / float(mod_b1)

    mu_b = exact_mu_table_ac(b_len, p_val=p_val, a_val=a_val, c_val=c_val)

    def _eval_b1(r_val: int) -> complex:
        r0 = r_val & mask_b
        ri = (r_val * inv_a) & mask_b1
        ang = (c_val * ri) & mask_b1
        return q0_val * mu_b[r0] + p_val * cmath.exp(two_pi_over * float(ang)) * mu_b[ri & mask_b]

    mu_b1 = tuple(map(_eval_b1, range(mod_b1)))
    sq_b = tuple(abs(mu_b[idx]) ** 2 for idx in range(mod_b))
    sq_b1 = tuple(abs(mu_b1[idx]) ** 2 for idx in range(mod_b1))
    odd_b = tuple(range(1, mod_b, 2))
    odd_b1 = tuple(range(1, mod_b1, 2))

    s2_odd = sum(sq_b[r] for r in odd_b)
    k_half = b_len // 2
    k_qtr = max(2, b_len // 4)
    w_ik_half = sum(sq_b[r] for r in range(1, 1 << k_half, 2))
    w_ik_qtr = sum(sq_b[r] for r in range(1, 1 << k_qtr, 2))
    main_ik_half = (float(1 << (k_half - 1)) / float(1 << (b_len - 1))) * s2_odd
    main_ik_qtr = (float(1 << (k_qtr - 1)) / float(1 << (b_len - 1))) * s2_odd

    def _eval_alpha(alpha_val: float) -> Dict[str, object]:
        exp_neg = -2.0 * float(alpha_val)

        def _w_dist(n_mod: int, r_val: int) -> float:
            d_v = min(r_val, n_mod - r_val)
            return float(d_v) ** exp_neg

        wb = {r: _w_dist(mod_b, r) for r in odd_b}
        wb1 = {r: _w_dist(mod_b1, r) for r in odd_b1}

        def _twin_step(
            acc: Tuple[float, float, Dict[int, float]],
            r_val: int,
        ) -> Tuple[float, float, Dict[int, float]]:
            max_err, cross_acc, phi = acc
            a_wt = wb1[r_val]
            b_wt = wb1[r_val + mod_b]
            ri = (r_val * inv_a) & mask_b1
            s_v = ri & mask_b
            ang = (c_val * ri) & mask_b1
            u_val = mu_b[r_val]
            v_val = cmath.exp(two_pi_over * float(ang)) * mu_b[s_v]
            lhs = a_wt * sq_b1[r_val] + b_wt * sq_b1[r_val + mod_b]
            cross = 2.0 * (a_wt - b_wt) * p_val * q0_val * (u_val * v_val.conjugate()).real
            rhs = (a_wt + b_wt) * ((q0_val ** 2) * sq_b[r_val] + (p_val ** 2) * sq_b[s_v]) + cross
            err = abs(lhs - rhs)
            hi_w = max(a_wt, b_wt)
            lo_w = min(a_wt, b_wt)
            phi[r_val] = phi[r_val] + q0_val * (hi_w + (1.0 - 2.0 * p_val) * lo_w)
            phi[s_v] = phi[s_v] + p_val * (hi_w + (2.0 * p_val - 1.0) * lo_w)
            return (max(max_err, err), cross_acc + cross, phi)

        init_phi = {r: 0.0 for r in odd_b}
        twin_id_err, cross_sum, phi_map = reduce(_twin_step, odd_b, (0.0, 0.0, init_phi))
        s_b = sum(wb[r] * sq_b[r] for r in odd_b)
        s_b1 = sum(wb1[r] * sq_b1[r] for r in odd_b1)
        diag_ub = sum(phi_map[r] * sq_b[r] for r in odd_b)
        worst_mult, argmax_s = max((phi_map[r] / wb[r], r) for r in odd_b)
        mid_r = (mod_b >> 1) + 1
        wrap_r = (mod_b // a_val) | 1
        mid_mult = phi_map[mid_r] / wb[mid_r]
        wrap_mult = phi_map[wrap_r] / wb[wrap_r]
        sob_ub_half = (float(1 << k_half) ** (2.0 * float(alpha_val))) * s_b
        sob_ub_qtr = (float(1 << k_qtr) ** (2.0 * float(alpha_val))) * s_b
        win_ub_viol = 1 if (w_ik_half > sob_ub_half + 1e-12 or w_ik_qtr > sob_ub_qtr + 1e-12) else 0
        return {
            "alpha": float(alpha_val),
            "twin_id_err": twin_id_err,
            "win_ub_viol": win_ub_viol,
            "s_b": s_b,
            "s_b1": s_b1,
            "step_ratio": s_b1 / s_b if s_b > 0.0 else 0.0,
            "diag_ub_ratio": diag_ub / s_b if s_b > 0.0 else 0.0,
            "cross_share": cross_sum / s_b1 if s_b1 > 0.0 else 0.0,
            "worst_pointwise_mult": worst_mult,
            "argmax_s": argmax_s,
            "mid_shell_mult": mid_mult,
            "wrap_mult": wrap_mult,
            "sob_ub_half_over_main": sob_ub_half / main_ik_half if main_ik_half > 0.0 else 0.0,
            "sob_ub_qtr_over_main": sob_ub_qtr / main_ik_qtr if main_ik_qtr > 0.0 else 0.0,
        }

    alpha_rows = tuple(map(_eval_alpha, alphas))

    # Multi-scale `{a^j}`-orbit potential (`alpha = 0.5`).
    pow_a_tuple = tuple((pow(a_val, j_v, mod_b1), beta ** j_v) for j_v in range(m_orbit + 1))

    def _orb_weight(n_mod: int, r_val: int) -> float:
        def _term(item: Tuple[int, float]) -> float:
            pa, wt = item
            x_v = (pa * r_val) % n_mod
            return wt / float(min(x_v, n_mod - x_v))

        return sum(map(_term, pow_a_tuple))

    w_orb_b = {r: _orb_weight(mod_b, r) for r in odd_b}
    w_orb_b1 = {r: _orb_weight(mod_b1, r) for r in odd_b1}
    mono_viols = sum(1 for r in odd_b1 if w_orb_b1[r] > w_orb_b[r & mask_b] + 1e-13)

    def _orb_step(
        acc: Dict[int, float],
        r_val: int,
    ) -> Dict[int, float]:
        a_wt = w_orb_b1[r_val]
        b_wt = w_orb_b1[r_val + mod_b]
        s_v = ((r_val * inv_a) & mask_b1) & mask_b
        hi_w = max(a_wt, b_wt)
        lo_w = min(a_wt, b_wt)
        acc[r_val] = acc[r_val] + q0_val * (hi_w + (1.0 - 2.0 * p_val) * lo_w)
        acc[s_v] = acc[s_v] + p_val * (hi_w + (2.0 * p_val - 1.0) * lo_w)
        return acc

    phi_orb = reduce(_orb_step, odd_b, {r: 0.0 for r in odd_b})
    orb_sb = sum(w_orb_b[r] * sq_b[r] for r in odd_b)
    orb_sb1 = sum(w_orb_b1[r] * sq_b1[r] for r in odd_b1)
    orb_diag_ub = sum(phi_orb[r] * sq_b[r] for r in odd_b)
    orb_worst_mult, orb_argmax = max((phi_orb[r] / w_orb_b[r], r) for r in odd_b)

    return {
        "b_len": b_len,
        "a_val": a_val,
        "c_val": c_val,
        "k_half": k_half,
        "k_qtr": k_qtr,
        "s2_odd": s2_odd,
        "w_ik_half": w_ik_half,
        "main_ik_half": main_ik_half,
        "alpha_rows": alpha_rows,
        "mono_viols": mono_viols,
        "orb_step_ratio": orb_sb1 / orb_sb if orb_sb > 0.0 else 0.0,
        "orb_diag_ub_ratio": orb_diag_ub / orb_sb if orb_sb > 0.0 else 0.0,
        "orb_worst_mult": orb_worst_mult,
        "orb_argmax": orb_argmax,
    }

def sum_product_energy_and_physical_lp_profile(
    b_len: int,
    k_win: int,
    p_val: float = CRAMER_TILT.p,
    a_val: int = 3,
    c_val: int = 1,
) -> Dict[str, object]:
    """Compute odd-shell spike `(E_+, E_x)` sum-product energies, BSG intersection, & physical-space `L^p` Hölder."""
    if b_len < 6 or k_win < 2 or k_win > b_len - 1 or a_val < 3 or (a_val & 1) == 0:
        raise ValueError("sum_product_energy_and_physical_lp_profile requires b_len>=6, 2<=k_win<=b_len-1, odd a>=3")
    mod_b = 1 << b_len
    n_ord = 1 << (b_len - 2)
    mask_b = mod_b - 1
    mu_b = exact_mu_table_ac(b_len, p_val=p_val, a_val=a_val, c_val=c_val)
    sq_b = tuple(abs(mu_b[idx]) ** 2 for idx in range(mod_b))
    odd_b = tuple(range(1, mod_b, 2))
    s2_odd = sum(sq_b[r] for r in odd_b)
    s4_odd = sum(sq_b[r] ** 2 for r in odd_b)

    ranked = tuple(sorted(odd_b, key=lambda r: sq_b[r] ** 2, reverse=True))
    pref_s4 = tuple(accumulate(sq_b[r] ** 2 for r in ranked))

    def _prefix_for(thresh: float) -> Tuple[int, ...]:
        hits = tuple(idx for idx, val in enumerate(pref_s4) if val >= thresh)
        cut = (hits[0] + 1) if hits else len(ranked)
        return ranked[:cut]

    s_50 = _prefix_for(0.50 * s4_odd)
    s_90 = _prefix_for(0.90 * s4_odd)

    def _build_dlog(
        acc: Tuple[Dict[int, Tuple[int, int]], int],
        t_idx: int,
    ) -> Tuple[Dict[int, Tuple[int, int]], int]:
        dmap, r_cur = acc
        dmap[r_cur] = (0, t_idx)
        dmap[(mod_b - r_cur) & mask_b] = (1, t_idx)
        return (dmap, (r_cur * 5) & mask_b)

    dlog_map, _ = reduce(_build_dlog, range(n_ord), ({}, 1))
    ik_set = frozenset(range(1, 1 << k_win, 2))
    mod_clone = 1 << max(4, (3 * b_len) // 4)
    mask_clone = mod_clone - 1

    def _spike_stats(spike_tup: Tuple[int, ...]) -> Dict[str, object]:
        s_set = frozenset(spike_tup)
        ind_add = tuple(1.0 + 0.0j if (r in s_set) else 0.0j for r in range(mod_b))
        g_hat = radix2_fft(ind_add)
        e_plus = sum(abs(z) ** 4 for z in g_hat) / float(mod_b)
        add_int_err = abs(e_plus - float(round(e_plus)))

        f_plus = [0.0j] * n_ord
        f_minus = [0.0j] * n_ord

        def _mark(acc: int, r_val: int) -> int:
            sg, t_idx = dlog_map[r_val]
            if sg == 0:
                f_plus[t_idx] = 1.0 + 0.0j
            else:
                f_minus[t_idx] = 1.0 + 0.0j
            return acc + 1

        _ = reduce(_mark, spike_tup, 0)
        fft_p = radix2_fft(f_plus)
        fft_m = radix2_fft(f_minus)
        e_mult = (
            sum((abs(fft_p[j] + fft_m[j]) ** 4) + (abs(fft_p[j] - fft_m[j]) ** 4) for j in range(n_ord))
            / float(2 * n_ord)
        )
        mult_int_err = abs(e_mult - float(round(e_mult)))
        sz = len(spike_tup)
        log_sz = math.log(float(sz)) if sz > 1 else 1.0
        kappa_plus = (math.log(max(1.0, e_plus)) / log_sz) if sz > 1 else 0.0
        kappa_mult = (math.log(max(1.0, e_mult)) / log_sz) if sz > 1 else 0.0
        inter_ik = sum(1 for r in spike_tup if r in ik_set)
        bsg_ub = (float(1 << k_win) * e_plus) ** 0.25
        bsg_viol = 1 if float(inter_ik) > bsg_ub + 1e-8 else 0

        def _cnt_clone(acc: Dict[int, int], r_val: int) -> Dict[int, int]:
            key = r_val & mask_clone
            acc[key] = acc.get(key, 0) + 1
            return acc

        clone_counts = reduce(_cnt_clone, spike_tup, {})
        clone_pairs = sum(cnt * (cnt - 1) for cnt in clone_counts.values())
        tot_pairs = max(1, sz * (sz - 1))
        return {
            "size": sz,
            "s4_share": sum(sq_b[r] ** 2 for r in spike_tup) / s4_odd if s4_odd > 0.0 else 0.0,
            "e_plus": e_plus,
            "e_mult": e_mult,
            "add_int_err": add_int_err,
            "mult_int_err": mult_int_err,
            "kappa_plus": kappa_plus,
            "kappa_mult": kappa_mult,
            "inter_ik": inter_ik,
            "bsg_ub": bsg_ub,
            "bsg_viol": bsg_viol,
            "bsg_over_ik": bsg_ub / float(len(ik_set)),
            "clone_pair_frac": float(clone_pairs) / float(tot_pairs),
        }

    sp50 = _spike_stats(s_50)
    sp90 = _spike_stats(s_90)

    # Physical-space odd-difference autocorrelation & `L^p x L^q` Hölder.
    f_odd = tuple(complex(sq_b[r], 0.0) if (r & 1) else 0.0j for r in range(mod_b))
    inv_n = 1.0 / float(mod_b)
    p_odd_raw = radix2_fft(f_odd)
    p_odd_re = tuple(z.real * inv_n for z in p_odd_raw)
    max_imag_err = max(abs(z.imag * inv_n) for z in p_odd_raw)

    h_vec = tuple(1.0 + 0.0j if (r in ik_set) else 0.0j for r in range(mod_b))
    h_hat_re = tuple(z.real for z in radix2_fft(h_vec))
    true_w_ik = sum(sq_b[r] for r in ik_set)
    phys_pair = sum(p_odd_re[idx] * h_hat_re[idx] for idx in range(mod_b))
    phys_parseval_err = abs(true_w_ik - phys_pair)
    main_ik = (float(len(ik_set)) / float(1 << (b_len - 1))) * s2_odd

    def _holder_row(p_exp: float) -> Dict[str, float]:
        q_exp = p_exp / (p_exp - 1.0)
        norm_p = sum(abs(v) ** p_exp for v in p_odd_re) ** (1.0 / p_exp)
        norm_q = sum(abs(v) ** q_exp for v in h_hat_re) ** (1.0 / q_exp)
        bound = norm_p * norm_q
        return {
            "p": p_exp,
            "q": q_exp,
            "bound": bound,
            "over_true": bound / true_w_ik if true_w_ik > 0.0 else 0.0,
            "over_main": bound / main_ik if main_ik > 0.0 else 0.0,
        }

    holder_rows = tuple(map(_holder_row, (1.25, 4.0 / 3.0, 1.5, 2.0)))
    l1_linf = sum(abs(v) for v in p_odd_re) * max(abs(v) for v in h_hat_re)
    return {
        "b_len": b_len,
        "k_win": k_win,
        "a_val": a_val,
        "c_val": c_val,
        "s2_odd": s2_odd,
        "s4_odd": s4_odd,
        "true_w_ik": true_w_ik,
        "main_ik": main_ik,
        "s50": sp50,
        "s90": sp90,
        "max_imag_err": max_imag_err,
        "phys_parseval_err": phys_parseval_err,
        "holder_rows": holder_rows,
        "phys_l1_linf_over_main": l1_linf / main_ik if main_ik > 0.0 else 0.0,
    }

@dataclass(frozen=True)
class SpectralOperatorAnalyzer(BaseDomainAnalyzer):
    """Immutable OOP facade over affine transfer, Rényi/Shmerkin L^q, Sobolev, & sum-product operators."""

    @property
    def domain_name(self) -> str:
        return "spectral_operators"

    power_iteration_sigma = staticmethod(power_iteration_sigma)
    mat_mul_square = staticmethod(mat_mul_square)
    affine_block_operator_spectrum = staticmethod(affine_block_operator_spectrum)
    renyi_lq_entropies = staticmethod(renyi_lq_entropies)
    multiscale_lq_flattening_spectrum = staticmethod(multiscale_lq_flattening_spectrum)
    affine_mod_p_walk_and_divisor_profile = staticmethod(affine_mod_p_walk_and_divisor_profile)
    ruelle_sobolev_transfer_profile = staticmethod(ruelle_sobolev_transfer_profile)
    sum_product_energy_and_physical_lp_profile = staticmethod(sum_product_energy_and_physical_lp_profile)

__all__ = [
    "SpectralOperatorAnalyzer",
    "affine_block_operator_spectrum",
    "affine_mod_p_walk_and_divisor_profile",
    "mat_mul_square",
    "multiscale_lq_flattening_spectrum",
    "power_iteration_sigma",
    "renyi_lq_entropies",
    "ruelle_sobolev_transfer_profile",
    "sum_product_energy_and_physical_lp_profile",
]

# APAF Bioinformatics | spectral_operators.py | Approved | 2026-12-19
