"""Odd-character sign-asymmetry, Syracuse Jacobi/smoothness, & Hensel-Newton carry poly ops."""

from __future__ import annotations

from dataclasses import dataclass

import cmath
from functools import reduce
from itertools import chain, starmap
import math
from typing import Dict, Optional, Sequence, Tuple

from .fourier_2adic import dlog_shell_reps, exact_mu_table_ac, radix2_fft
from .grid2d import (
    LOG2_DIV_LOG3,
    LOG2_DIV_LOG5,
    foil2_continuation_separation,
    strict_ballot_words_exact,
    v2,
)
from .probes import fast_prime_factors

from .math_primitives import (
    delta_from_mu as _delta_from_mu,
    strict_ballot_mu_table as _strict_ballot_mu_table,
)


_SYSTEM_SPECS: Tuple[Tuple[int, int, str], ...] = (
    (3, 1, "3x+1"),
    (3, -1, "3x-1"),
    (3, 5, "3x+5"),
    (3, 13, "3x+13"),
    (5, 1, "5x+1"),
)


def jacobi_symbol(a_num: int, n_mod: int) -> int:
    """Return exact Jacobi symbol `(a_num / n_mod)` for positive odd `n_mod` loop-free."""
    if n_mod <= 0 or (n_mod & 1) == 0:
        raise ValueError("jacobi_symbol requires positive odd modulus n_mod")
    if n_mod == 1:
        return 1
    max_steps = 2 * max(1, n_mod.bit_length()) + 8

    def _step(acc: Tuple[bool, int, int, int], _idx: int) -> Tuple[bool, int, int, int]:
        done, a_cur, n_cur, res = acc
        if done:
            return acc
        if n_cur == 1:
            return (True, 0, 1, res)
        a_mod = a_cur % n_cur
        if a_mod == 0:
            return (True, 0, n_cur, 0)
        shift = v2(a_mod)
        a_odd = a_mod >> shift
        res_flip = -res if ((shift & 1) == 1 and (n_cur & 7) in (3, 5)) else res
        if a_odd == 1:
            return (True, 0, 1, res_flip)
        res_rec = -res_flip if ((a_odd & 3) == 3 and (n_cur & 3) == 3) else res_flip
        return (False, n_cur % a_odd, a_odd, res_rec)

    _, _, _, out_val = reduce(_step, range(max_steps), (False, a_num, n_mod, 1))
    return out_val






def _skew_mellin_chi4(
    delta_b: Tuple[complex, ...],
    b_len: int,
) -> Tuple[Tuple[complex, ...], Tuple[complex, ...], Tuple[complex, ...], float, float]:
    """Compute odd/even character spectra and skew-Hermitian `M_B(u; chi_{-4})` via Mellin FFT."""
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    reps_5, _dlog = dlog_shell_reps(b_len, gen=5)
    n_ord = len(reps_5)
    f_plus = tuple(delta_b[r_rep] for r_rep in reps_5)
    f_minus = tuple(delta_b[(mod_b - r_rep) & mask_b] for r_rep in reps_5)
    seq_even = tuple(f_plus[idx] + f_minus[idx] for idx in range(n_ord))
    seq_odd = tuple(f_plus[idx] - f_minus[idx] for idx in range(n_ord))
    fft_even = radix2_fft(seq_even)
    fft_odd = radix2_fft(seq_odd)
    scale = 0.5 / float(n_ord)
    cross_eo = tuple(fft_even[k_idx] * fft_odd[k_idx].conjugate() for k_idx in range(n_ord))
    cross_oe = tuple(fft_odd[k_idx] * fft_even[k_idx].conjugate() for k_idx in range(n_ord))
    inv_eo = radix2_fft(cross_eo)
    inv_oe = radix2_fft(cross_oe)

    out_buf = [0.0j] * mod_b

    def _fill_d(buf: list, d_idx: int) -> list:
        r_pos = reps_5[d_idx]
        r_neg = (mod_b - r_pos) & mask_b
        neg_d = (-d_idx) % n_ord
        c_eo = inv_eo[neg_d]
        c_oe = inv_oe[neg_d]
        buf[r_pos] = scale * (c_eo + c_oe)
        buf[r_neg] = scale * (c_eo - c_oe)
        return buf

    filled = reduce(_fill_d, range(n_ord), out_buf)
    e_even_spec = sum(abs(val) ** 2 for val in fft_even) / float(2 * n_ord)
    e_odd_spec = sum(abs(val) ** 2 for val in fft_odd) / float(2 * n_ord)
    return (tuple(filled), fft_even, fft_odd, e_even_spec, e_odd_spec)


def _eval_odd_char_row(
    b_len: int,
    delta_pos: Tuple[complex, ...],
    delta_neg: Optional[Tuple[complex, ...]],
    k_bits: int,
) -> Dict[str, object]:
    """Audit even/odd character decomposition, skew `M_B(u; chi_{-4})`, and physical box split."""
    mod_b = 1 << b_len
    mask_b = mod_b - 1
    odd_b = tuple(range(1, mod_b, 2))
    m_chi4, fft_even, fft_odd, e_even_spec, e_odd_spec = _skew_mellin_chi4(delta_pos, b_len)

    e_even_phys = sum(delta_pos[r_val].real ** 2 for r_val in odd_b)
    e_odd_phys = sum(delta_pos[r_val].imag ** 2 for r_val in odd_b)
    e_total_phys = sum(abs(delta_pos[r_val]) ** 2 for r_val in odd_b)
    eo_parseval_viols = (
        1
        if (
            abs(e_even_phys - e_even_spec) > 1e-9
            or abs(e_odd_phys - e_odd_spec) > 1e-9
            or abs((e_even_phys + e_odd_phys) - e_total_phys) > 1e-9
        )
        else 0
    )

    re_zero_viols = 1 if max(abs(m_chi4[r_val].real) for r_val in odd_b) > 1e-9 else 0
    sample_u = (1, 3 & mask_b, 5 & mask_b, 7 & mask_b, (mod_b - 1) & mask_b, pow(3, b_len // 2, mod_b))

    def _chi4(r_val: int) -> int:
        return 1 if (r_val & 3) == 1 else -1

    def _direct_m(u_val: int) -> complex:
        return sum(_chi4(r_val) * delta_pos[(u_val * r_val) & mask_b] * delta_pos[r_val].conjugate() for r_val in odd_b)

    mellin_id_viols = sum(1 for u_val in sample_u if abs(_direct_m(u_val) - m_chi4[u_val]) > 1e-9)

    f1a_flip_viols = 0
    if delta_neg is not None:
        m_neg, _, _, _, _ = _skew_mellin_chi4(delta_neg, b_len)
        f1a_flip_viols = sum(1 for u_val in odd_b if abs(m_neg[u_val] + m_chi4[u_val]) > 1e-9)

    reps_5, _ = dlog_shell_reps(b_len, gen=5)
    n_ord = len(reps_5)
    k_lim = 1 << k_bits
    ind_ik = tuple(1.0 + 0.0j if (r_val & 1) == 1 and r_val < k_lim else 0.0j for r_val in range(mod_b))
    win_odd_seq = tuple(ind_ik[r_rep] - ind_ik[(mod_b - r_rep) & mask_b] for r_rep in reps_5)
    fft_win_odd = radix2_fft(win_odd_seq)
    inner_spec = sum(
        fft_odd[k_idx].conjugate() * fft_win_odd[k_idx] for k_idx in range(n_ord)
    ) / float(2 * n_ord)
    i_win = tuple(range(1, k_lim, 2))
    direct_odd_sum = 1j * sum(delta_pos[r_val].imag for r_val in i_win)
    win_odd_viols = 1 if abs(inner_spec + direct_odd_sum) > 1e-9 else 0

    j_lo = 1 << max(0, b_len - k_bits)
    j_hi = min(mod_b, j_lo << 1)
    inv_mod = 1.0 / float(mod_b)
    p_odd_pos = tuple((val.real * inv_mod) for val in radix2_fft(delta_pos))
    p_box_pos = sum(p_odd_pos[z_val] for z_val in range(j_lo | 1, j_hi, 2))
    p_box_neg_c = sum(p_odd_pos[(mod_b - z_val) & mask_b] for z_val in range(j_lo | 1, j_hi, 2))
    p_box_even = 0.5 * (p_box_pos + p_box_neg_c)
    p_box_odd = 0.5 * (p_box_pos - p_box_neg_c)

    if delta_neg is not None:
        p_odd_neg = tuple((val.real * inv_mod) for val in radix2_fft(delta_neg))
        p_box_minus = sum(p_odd_neg[z_val] for z_val in range(j_lo | 1, j_hi, 2))
        win_anti_buf = [0.0j] * mod_b

        def _add_anti(buf: list, z_val: int) -> list:
            buf[z_val] += 1.0 + 0.0j
            buf[(mod_b - z_val) & mask_b] -= 1.0 + 0.0j
            return buf

        win_anti = reduce(_add_anti, range(j_lo | 1, j_hi, 2), win_anti_buf)
        fft_win_anti = radix2_fft(win_anti)
        fourier_odd_sum = -sum(
            delta_pos[r_val].imag * (0.5 * fft_win_anti[r_val].imag)
            for r_val in range(mod_b)
        ) * inv_mod
        phys_split_viols = (
            1
            if (
                abs((p_box_even - p_box_odd) - p_box_minus) > 1e-9
                or abs(p_box_odd - fourier_odd_sum) > 1e-9
            )
            else 0
        )
    else:
        phys_split_viols = 0

    n_ik = len(i_win)
    cs_even = math.sqrt(0.5 * float(n_ik) * e_even_phys)
    cs_odd = math.sqrt(0.5 * float(n_ik) * e_odd_phys)
    top_cs = math.sqrt(0.5 * float(n_ik) * e_total_phys)
    max_im_m = max(abs(m_chi4[r_val].imag) for r_val in odd_b)
    norm_diag = e_total_phys if e_total_phys > 0.0 else 1.0
    main_box = float(max(1, (j_hi - j_lo) >> 1)) * inv_mod
    abs_win_odd = abs(direct_odd_sum)
    abs_win_all = abs(sum(delta_pos[r_val] for r_val in i_win))

    return {
        "b": b_len,
        "k": k_bits,
        "e_total": e_total_phys,
        "e_even": e_even_phys,
        "e_odd": e_odd_phys,
        "im_share": e_odd_phys / norm_diag,
        "max_im_m_ratio": max_im_m / norm_diag,
        "top_cs": top_cs,
        "cs_even": cs_even,
        "cs_odd": cs_odd,
        "abs_win_all": abs_win_all,
        "abs_win_odd": abs_win_odd,
        "p_box_pos": p_box_pos,
        "p_box_even": p_box_even,
        "p_box_odd": p_box_odd,
        "main_box": main_box,
        "p_odd_over_cs_odd": (abs(p_box_odd) * float(mod_b)) / cs_odd if cs_odd > 0.0 else 0.0,
        "win_odd_over_cs_odd": abs_win_odd / cs_odd if cs_odd > 0.0 else 0.0,
        "re_zero_viols": re_zero_viols,
        "mellin_id_viols": mellin_id_viols,
        "f1a_flip_viols": f1a_flip_viols,
        "eo_parseval_viols": eo_parseval_viols,
        "win_odd_viols": win_odd_viols,
        "phys_split_viols": phys_split_viols,
    }


def odd_char_sign_asymmetry_profile(
    max_bits: int = 14,
    max_ballot_bits: int = 12,
    foil2_bit: int = 10,
) -> Dict[str, object]:
    """Audit 1: Even/odd Dirichlet sign-asymmetry decomposition & skew `M_B(u; chi_{-4})`."""
    b_vals = tuple(range(8, max(8, max_bits) + 1, 2))
    bal_vals = tuple(range(8, max(8, min(12, max_ballot_bits)) + 1, 2))

    def _run_cramer(b_len: int) -> Tuple[Dict[str, object], Dict[str, object]]:
        dp = _delta_from_mu(exact_mu_table_ac(b_len, LOG2_DIV_LOG3, 3, 1))
        dm = _delta_from_mu(exact_mu_table_ac(b_len, LOG2_DIV_LOG3, 3, -1))
        return (
            _eval_odd_char_row(b_len, dp, dm, b_len - 2),
            _eval_odd_char_row(b_len, dp, dm, max(2, b_len // 2)),
        )

    def _run_ballot(b_len: int) -> Dict[str, object]:
        db = _delta_from_mu(_strict_ballot_mu_table(b_len))
        return _eval_odd_char_row(b_len, db, None, b_len - 2)

    cram_pairs = tuple(map(_run_cramer, b_vals))
    cram_b2 = tuple(p[0] for p in cram_pairs)
    cram_half = tuple(p[1] for p in cram_pairs)
    bal_b2 = tuple(map(_run_ballot, bal_vals))

    df5_p = _delta_from_mu(exact_mu_table_ac(foil2_bit, LOG2_DIV_LOG5, 5, 1))
    df5_m = _delta_from_mu(exact_mu_table_ac(foil2_bit, LOG2_DIV_LOG5, 5, -1))
    f5_row = _eval_odd_char_row(foil2_bit, df5_p, df5_m, foil2_bit - 2)
    _, foil2_sep = foil2_continuation_separation((6, 8, foil2_bit))

    all_rows = cram_b2 + cram_half + bal_b2 + (f5_row,)
    return {
        "re_zero_viols": sum(int(r["re_zero_viols"]) for r in all_rows),
        "mellin_id_viols": sum(int(r["mellin_id_viols"]) for r in all_rows),
        "f1a_flip_viols": sum(int(r["f1a_flip_viols"]) for r in all_rows),
        "eo_parseval_viols": sum(int(r["eo_parseval_viols"]) for r in all_rows),
        "win_odd_viols": sum(int(r["win_odd_viols"]) for r in all_rows),
        "phys_split_viols": sum(int(r["phys_split_viols"]) for r in all_rows),
        "foil2_separated": foil2_sep,
        "cramer_bsub2_rows": cram_b2,
        "cramer_half_rows": cram_half,
        "ballot_bsub2_rows": bal_b2,
        "f5_row": f5_row,
    }


def _collect_shell_ballot_orbits(
    b_len: int,
    l_len: int,
    a_val: int,
    c_val: int,
    seed_offset: int = 0,
) -> Tuple[Tuple[int, int, int, int], ...]:
    """Return exact `(x0, mask, ones, y_end)` for `[2^B, 2^(B+1))_odd` ballot survivors."""
    base_x = (1 << b_len) + seed_offset
    n_odd = 1 << (b_len - 1)

    def _eval_u(u_idx: int) -> Optional[Tuple[int, int, int, int]]:
        x_init = base_x + (u_idx << 1) + 1

        def _step(acc: Tuple[bool, int, int, int, int, int], t_idx: int) -> Tuple[bool, int, int, int, int, int]:
            alive, x_cur, mask_cur, ones_cur, p2_cur, pa_cur = acc
            if not alive:
                return acc
            w_t = x_cur & 1
            x_nxt = ((a_val * x_cur + c_val) >> 1) if w_t else (x_cur >> 1)
            mask_nxt = mask_cur | (w_t << t_idx)
            ones_nxt = ones_cur + w_t
            p2_nxt = p2_cur << 1
            pa_nxt = (pa_cur * a_val) if w_t else pa_cur
            if p2_nxt >= pa_nxt:
                return (False, x_nxt, mask_nxt, ones_nxt, p2_nxt, pa_nxt)
            return (True, x_nxt, mask_nxt, ones_nxt, p2_nxt, pa_nxt)

        alive_end, x_end, mask_end, ones_end, _p2, _pa = reduce(_step, range(l_len), (True, x_init, 0, 0, 1, 1))
        if not alive_end:
            return None
        return (x_init, mask_end, ones_end, x_end)

    return tuple(item for item in map(_eval_u, range(n_odd)) if item is not None)


def _syracuse_chain_from_x0(
    x0: int,
    a_val: int,
    c_val: int,
    l_len: int,
) -> Tuple[Tuple[Tuple[int, int, int], ...], Tuple[int, ...], int, int]:
    """Return `(steps=(x_t, v_t, x_{t+1}), odd_states, s_tot, c_syr)` across horizon `l_len`."""
    def _step(acc: Tuple[int, list], t_idx: int) -> Tuple[int, list]:
        x_cur, ones_pos = acc
        if (x_cur & 1) == 1:
            ones_pos.append(t_idx)
            return ((a_val * x_cur + c_val) >> 1, ones_pos)
        return (x_cur >> 1, ones_pos)

    _x_end, ones_list = reduce(_step, range(l_len), (x0, []))
    ones_pos = tuple(ones_list)
    m_odd = len(ones_pos)

    def _syr_step(acc: Tuple[int, list, int, int], j_idx: int) -> Tuple[int, list, int, int]:
        x_cur, steps_out, s_cur, c_syr = acc
        if x_cur <= 0:
            return acc
        raw_val = a_val * x_cur + c_val
        if raw_val <= 0:
            return acc
        v_t = v2(raw_val)
        x_nxt = raw_val >> v_t
        c_nxt = a_val * c_syr + (1 << s_cur)
        steps_out.append((x_cur, v_t, x_nxt))
        return (x_nxt, steps_out, s_cur + v_t, c_nxt)

    x_last, step_list, s_tot, c_syr = reduce(_syr_step, range(m_odd), (x0, [], 0, 0))
    odd_states = (x0,) + tuple(st[2] for st in step_list)
    return (tuple(step_list), odd_states, s_tot, c_syr)


def _arith_smooth_stats(odd_states: Tuple[int, ...]) -> Dict[str, float]:
    """Compute Liouville, Chowla step corr, squarefree, and Dickman smoothness for odd states."""
    if not odd_states:
        return {"liou": 0.0, "chowla": 0.0, "sqf": 0.0, "smooth": 0.0, "n": 0}

    def _state_info(val: int) -> Tuple[int, int, float]:
        if val <= 1:
            return (1, 1, 0.0)
        facs = fast_prime_factors(val)
        omega = sum(e_val for _p, e_val in facs)
        liou = -1 if (omega & 1) == 1 else 1
        sqf = 1 if all(e_val == 1 for _p, e_val in facs) else 0
        p_max = facs[-1][0]
        smooth = math.log(float(p_max)) / math.log(float(val))
        return (liou, sqf, smooth)

    infos = tuple(map(_state_info, odd_states))
    n_s = len(infos)
    liou_mean = sum(it[0] for it in infos) / float(n_s)
    sqf_mean = sum(it[1] for it in infos) / float(n_s)
    smooth_mean = sum(it[2] for it in infos) / float(n_s)
    if n_s >= 2:
        chowla = sum(infos[i][0] * infos[i + 1][0] for i in range(n_s - 1)) / float(n_s - 1)
    else:
        chowla = 0.0
    return {"liou": liou_mean, "chowla": chowla, "sqf": sqf_mean, "smooth": smooth_mean, "n": n_s}


def _eval_jacobi_group(
    b_len: int,
    l_len: int,
    a_val: int,
    c_val: int,
    seed_offset: int = 0,
    label: str = "3x+1",
) -> Dict[str, object]:
    """Evaluate Syracuse Jacobi laws & multiplicative smoothness over `[2^B, 2^(B+1))` survivors."""
    surv = _collect_shell_ballot_orbits(b_len, l_len, a_val, c_val, seed_offset=seed_offset)
    if not surv:
        return {
            "b": b_len,
            "l": l_len,
            "system": label,
            "surv": 0,
            "j3p1_viols": 0,
            "j3m1_viols": 0,
            "jgen_viols": 0,
            "jglo_viols": 0,
            "law3p1_match": 0.0,
            "mean_liou": 0.0,
            "mean_chowla": 0.0,
            "mean_sqf": 0.0,
            "mean_smooth": 0.0,
        }

    def _eval_orb(item: Tuple[int, int, int, int]) -> Tuple[int, int, int, int, int, int, float, float, float, float]:
        x0, _mask, _ones, _yend = item
        steps, odd_states, _s_tot, c_syr = _syracuse_chain_from_x0(x0, a_val, c_val, l_len)
        m_odd = len(steps)

        def _chk_step(st: Tuple[int, int, int]) -> Tuple[int, int, int, int]:
            x_t, v_t, x_n = st
            j_xy = jacobi_symbol(x_t, x_n)
            j_yx = jacobi_symbol(x_n, x_t)
            law_xy = -1 if (v_t & 1) == 1 else 1
            law_yx = -1 if ((v_t & 1) == 1 and ((x_t * x_t - 1) >> 3) % 2 == 1) else 1
            match_3p1 = 1 if (j_xy == law_xy and j_yx == law_yx) else 0
            v_3p1 = 0 if (not (a_val == 3 and c_val == 1) or match_3p1 == 1) else 1
            law_3m1 = -1 if ((((x_n - 1) >> 1) + v_t + 1) & 1) == 1 else 1
            v_3m1 = 0 if (not (a_val == 3 and c_val == -1) or j_xy == law_3m1) else 1
            v_gen = 0 if j_xy == jacobi_symbol(-a_val * c_val, x_n) else 1
            return (match_3p1, v_3p1, v_3m1, v_gen)

        step_res = tuple(map(_chk_step, steps))
        m_matches = sum(r[0] for r in step_res)
        v3p1 = sum(r[1] for r in step_res)
        v3m1 = sum(r[2] for r in step_res)
        vgen = sum(r[3] for r in step_res)

        x_m = odd_states[-1]
        v_glo = 0
        if x_m > 1 and (x_m & 1) == 1 and m_odd > 0:
            lhs = jacobi_symbol(pow(a_val, m_odd, x_m) * (x0 % x_m), x_m)
            rhs = jacobi_symbol(-c_val * c_syr, x_m)
            if lhs != rhs:
                v_glo = 1

        sm = _arith_smooth_stats(odd_states)
        return (m_odd, m_matches, v3p1, v3m1, vgen, v_glo, sm["liou"], sm["chowla"], sm["sqf"], sm["smooth"])

    rows = tuple(map(_eval_orb, surv))
    n_s = len(rows)
    tot_steps = max(1, sum(r[0] for r in rows))
    return {
        "b": b_len,
        "l": l_len,
        "system": label,
        "surv": n_s,
        "j3p1_viols": sum(r[2] for r in rows),
        "j3m1_viols": sum(r[3] for r in rows),
        "jgen_viols": sum(r[4] for r in rows),
        "jglo_viols": sum(r[5] for r in rows),
        "law3p1_match": sum(r[1] for r in rows) / float(tot_steps),
        "mean_liou": sum(r[6] for r in rows) / float(n_s),
        "mean_chowla": sum(r[7] for r in rows) / float(n_s),
        "mean_sqf": sum(r[8] for r in rows) / float(n_s),
        "mean_smooth": sum(r[9] for r in rows) / float(n_s),
    }


def jacobi_smoothness_orbit_profile(
    max_bits: int = 14,
    foil_bit: int = 10,
) -> Dict[str, object]:
    """Audit 2: Syracuse quadratic reciprocity laws & multiplicative smoothness."""
    b_vals = tuple(range(6, max(6, max_bits) + 1, 2))
    b_rows = tuple(_eval_jacobi_group(b_len, 2 * b_len, 3, 1, 0, "3x+1") for b_len in b_vals)
    cmp_l = 2 * foil_bit
    sys_specs = _SYSTEM_SPECS + ((3, 1, "Foil3_shift"),)
    system_rows = {
        label: _eval_jacobi_group(
            foil_bit,
            cmp_l,
            a_val,
            c_val,
            (1 << cmp_l) if label == "Foil3_shift" else 0,
            label,
        )
        for a_val, c_val, label in sys_specs
    }
    all_rows = b_rows + tuple(system_rows.values())
    row_3p1 = system_rows["3x+1"]
    row_5p1 = system_rows["5x+1"]
    _, foil2_cont_sep = foil2_continuation_separation((6, 8, foil_bit))
    foil2_sep = foil2_cont_sep and (float(row_3p1["law3p1_match"]) > float(row_5p1["law3p1_match"]) + 0.1)

    return {
        "jacobi_3p1_viols": sum(int(r["j3p1_viols"]) for r in all_rows),
        "jacobi_3m1_viols": sum(int(r["j3m1_viols"]) for r in all_rows),
        "jacobi_gen_viols": sum(int(r["jgen_viols"]) for r in all_rows),
        "jacobi_global_viols": sum(int(r["jglo_viols"]) for r in all_rows),
        "foil2_separated": foil2_sep,
        "cmp_bits": foil_bit,
        "b_rows": b_rows,
        "system_rows": system_rows,
    }


def _ones_positions_from_mask(l_len: int, mask: int) -> Tuple[int, ...]:
    """Return ordered tuple of `1`-bit positions `s_0 < ... < s_{m-1}` in `mask`."""
    return tuple(idx for idx in range(l_len) if (mask >> idx) & 1)


def _newton_polygon_2adic(ones_pos: Tuple[int, ...]) -> Dict[str, float]:
    """Compute exact 2-adic Newton polygon lower convex hull of `G_w(X)` loop-free."""
    m_deg = len(ones_pos)
    if m_deg <= 1:
        return {"verts": float(m_deg), "area": 0.0, "max_slope": 0.0, "avg_slope": 0.0}
    pts = tuple((k_idx, ones_pos[m_deg - 1 - k_idx]) for k_idx in range(m_deg))

    def _cross(p_a: Tuple[int, int], p_b: Tuple[int, int], p_c: Tuple[int, int]) -> int:
        return (p_b[0] - p_a[0]) * (p_c[1] - p_a[1]) - (p_b[1] - p_a[1]) * (p_c[0] - p_a[0])

    def _chain_step(hull: Tuple[Tuple[int, int], ...], pt: Tuple[int, int]) -> Tuple[Tuple[int, int], ...]:
        def _pop_while(cur: Tuple[Tuple[int, int], ...], _k: int) -> Tuple[Tuple[int, int], ...]:
            if len(cur) >= 2 and _cross(cur[-2], cur[-1], pt) <= 0:
                return cur[:-1]
            return cur

        trimmed = reduce(_pop_while, range(len(hull)), hull)
        return trimmed + (pt,)

    hull = reduce(_chain_step, pts, ())

    def _hull_y(k_x: int) -> float:
        def _seg_y(acc: Optional[float], idx: int) -> Optional[float]:
            if acc is not None:
                return acc
            x1, y1 = hull[idx]
            x2, y2 = hull[idx + 1]
            if x1 <= k_x <= x2:
                return float(y1) + float(y2 - y1) * float(k_x - x1) / float(max(1, x2 - x1))
            return None

        val = reduce(_seg_y, range(len(hull) - 1), None)
        return float(pts[-1][1]) if val is None else val

    defect_area = sum(float(pts[k_idx][1]) - _hull_y(k_idx) for k_idx in range(m_deg))
    slopes = tuple(
        float(hull[idx + 1][1] - hull[idx][1]) / float(hull[idx + 1][0] - hull[idx][0])
        for idx in range(len(hull) - 1)
    )
    avg_slope = float(hull[-1][1] - hull[0][1]) / float(max(1, hull[-1][0] - hull[0][0]))
    max_slope = max(slopes, default=0.0)
    return {
        "verts": float(len(hull)),
        "area": defect_area,
        "max_slope": max_slope,
        "avg_slope": avg_slope,
    }


def _hensel_root_lift_check(
    x0: int,
    a_val: int,
    c_val: int,
    l_len: int,
    y_end: int,
    ones_pos: Tuple[int, ...],
) -> Tuple[int, int, int]:
    """Certify odd derivative `v2(P'(a))=0` and quadratic Newton-Hensel root lift mod `2^K`."""
    m_deg = len(ones_pos)
    if m_deg == 0:
        return (0, 1, 0)
    vy = v2(y_end) if y_end != 0 else 0
    k_target = l_len + vy
    k_prec = k_target + 4
    mod_k = 1 << k_prec
    mask_k = mod_k - 1

    # Derivative P'(a) exact integer value to check v2(P'(a)) == 0
    p_prime_a = m_deg * x0 * (a_val ** (m_deg - 1)) + c_val * sum(
        (m_deg - 1 - j) * (1 << ones_pos[j]) * (a_val ** (m_deg - 2 - j))
        for j in range(max(0, m_deg - 1))
    )
    odd_bad = 0 if (p_prime_a & 1) == 1 else 1

    # Evaluate P(x) and P'(x) mod 2^k_prec via Horner (high-degree x0 first down to 2^{s_{m-1}})
    coeffs = (x0,) + tuple((1 << ones_pos[j_idx]) * c_val for j_idx in range(m_deg))

    def _eval_and_deriv(x_mod: int) -> Tuple[int, int]:
        def _horner(acc: Tuple[int, int], k_idx: int) -> Tuple[int, int]:
            val_p, val_dp = acc
            val_dp_nxt = (val_dp * x_mod + val_p) & mask_k
            val_p_nxt = (val_p * x_mod + coeffs[k_idx]) & mask_k
            return (val_p_nxt, val_dp_nxt)

        return reduce(_horner, range(m_deg + 1), (0, 0))

    n_hensel = max(3, int(math.ceil(math.log2(max(4, k_prec)))) + 1)

    def _lift_step(alpha_cur: int, _step: int) -> int:
        p_val, dp_val = _eval_and_deriv(alpha_cur)
        if p_val == 0 or (dp_val & 1) == 0:
            return alpha_cur
        inv_dp = pow(dp_val, -1, mod_k)
        return (alpha_cur - p_val * inv_dp) & mask_k

    alpha_root = reduce(_lift_step, range(n_hensel), a_val & mask_k)
    p_res, _ = _eval_and_deriv(alpha_root)
    diff_a = (alpha_root - a_val) & mask_k
    v_diff = v2(diff_a) if diff_a != 0 else k_prec
    lift_bad = 0 if ((p_res % (1 << k_target)) == 0 and v_diff == k_target) else 1
    return (odd_bad, lift_bad, v_diff)


def _descartes_and_mahler(
    x0: int,
    a_val: int,
    c_val: int,
    ones_pos: Tuple[int, ...],
    fft_size: int,
) -> Tuple[int, float, int, float]:
    """Check Descartes positive real root separation & exact circle-`a` Mahler measure via FFT."""
    m_deg = len(ones_pos)
    a_fl = float(a_val)

    def _norm_eval_real(t_scaled: float) -> float:
        # Evaluate P(t * a) / a^m = x0 * t^m + c * sum 2^{s_j} a^{-1-j} t^{m-1-j}
        coeffs_rev = tuple(
            float(c_val * (1 << ones_pos[j])) / (a_fl ** (j + 1)) for j in range(m_deg)
        )

        def _h(acc: float, idx: int) -> float:
            return acc * t_scaled + coeffs_rev[idx]

        return reduce(_h, range(m_deg), float(x0))

    descartes_bad = 0
    r_plus_ratio = 0.0
    if c_val > 0:
        # All coefficients positive -> zero sign changes -> P(t*a) > 0 everywhere on t >= 0
        if _norm_eval_real(0.5) <= 0.0 or _norm_eval_real(1.0) <= 0.0:
            descartes_bad = 1
    elif c_val < 0:
        # Exactly 1 sign change: P(0) < 0 and P(a) > 0 -> unique positive root in (0, a)
        v0 = _norm_eval_real(0.0)
        v1 = _norm_eval_real(1.0)
        if v0 >= 0.0 or v1 <= 0.0:
            descartes_bad = 1
        else:
            def _bisect(bounds: Tuple[float, float], _step: int) -> Tuple[float, float]:
                lo_t, hi_t = bounds
                mid_t = 0.5 * (lo_t + hi_t)
                return (lo_t, mid_t) if _norm_eval_real(mid_t) >= 0.0 else (mid_t, hi_t)

            lo_f, hi_f = reduce(_bisect, range(52), (0.0, 1.0))
            r_plus_ratio = 0.5 * (lo_f + hi_f)
            if abs(_norm_eval_real(r_plus_ratio)) > 1e-10 * float(x0):
                descartes_bad = 1

    # Circle-|X|=a Mahler measure via radix2_fft
    # Evaluate Q(z) = P(a*z) / (x0 * a^m) = z^m + sum (c * 2^{s_j} / (x0 * a^{j+1})) z^{m-1-j}
    q_padded = [0.0j] * fft_size
    q_padded[m_deg] = 1.0 + 0.0j

    def _fill_q(buf: list, j_idx: int) -> list:
        deg = m_deg - 1 - j_idx
        buf[deg] = complex(float(c_val * (1 << ones_pos[j_idx])) / (float(x0) * (a_fl ** (j_idx + 1))))
        return buf

    q_vec = reduce(_fill_q, range(m_deg), q_padded)
    q_fft = radix2_fft(q_vec)
    log_vals = tuple(math.log(max(1e-300, abs(val))) for val in q_fft)
    log_m_excess = sum(log_vals) / float(fft_size)
    jensen_bad = 1 if log_m_excess < -1e-9 else 0
    return (descartes_bad, r_plus_ratio, jensen_bad, log_m_excess / float(max(1, m_deg)))


def _eval_carry_poly_group(
    b_len: int,
    l_len: int,
    a_val: int,
    c_val: int,
    seed_offset: int,
    label: str,
    fft_size: int,
    words_override: Optional[Tuple[Tuple[int, int, int], ...]] = None,
) -> Dict[str, object]:
    """Evaluate Carry Polynomial `P_{w,x0}^{(c)}`, Hensel lift, Descartes, `NP_2`, & Mahler."""
    if words_override is not None:
        base_x = 1 << b_len
        surv_items = tuple(
            (base_x + 1, item[1], item[0], 0)
            for item in words_override
            if item[0] > 0
        )
    else:
        surv_items = _collect_shell_ballot_orbits(b_len, l_len, a_val, c_val, seed_offset=seed_offset)

    if not surv_items:
        return {
            "b": b_len,
            "l": l_len,
            "system": label,
            "count": 0,
            "eval_viols": 0,
            "hensel_odd_viols": 0,
            "hensel_lift_viols": 0,
            "descartes_viols": 0,
            "jensen_viols": 0,
            "np2_slope_viols": 0,
            "mean_verts": 0.0,
            "mean_area": 0.0,
            "mean_max_slope": 0.0,
            "mean_mahler_ex": 0.0,
            "mean_r_plus_ratio": 0.0,
        }

    log2_a = math.log2(float(a_val))

    def _eval_item(item: Tuple[int, int, int, int]) -> Tuple[int, int, int, int, int, int, float, float, float, float, float]:
        x0, mask_val, ones_cnt, y_end = item
        ones_pos = _ones_positions_from_mask(l_len, mask_val)
        m_deg = len(ones_pos)
        g_a = sum((1 << ones_pos[j]) * (a_val ** (m_deg - 1 - j)) for j in range(m_deg))
        p_a = x0 * (a_val ** m_deg) + c_val * g_a
        if words_override is None:
            eval_bad = 0 if (ones_cnt == m_deg and p_a == ((1 << l_len) * y_end)) else 1
            odd_bad, lift_bad, _vd = _hensel_root_lift_check(x0, a_val, c_val, l_len, y_end, ones_pos)
            desc_bad, r_ratio, jen_bad, mahler_ex = _descartes_and_mahler(x0, a_val, c_val, ones_pos, fft_size)
        else:
            eval_bad = 0
            odd_bad = 0
            lift_bad = 0
            desc_bad = 0
            r_ratio = 0.0
            jen_bad = 0
            mahler_ex = 0.0
        np2 = _newton_polygon_2adic(ones_pos)
        slope_bad = 1 if np2["avg_slope"] >= log2_a else 0
        return (
            eval_bad,
            odd_bad,
            lift_bad,
            desc_bad,
            jen_bad,
            slope_bad,
            np2["verts"],
            np2["area"],
            np2["max_slope"],
            mahler_ex,
            r_ratio,
        )

    rows = tuple(map(_eval_item, surv_items))
    n_c = len(rows)
    return {
        "b": b_len,
        "l": l_len,
        "system": label,
        "count": n_c,
        "eval_viols": sum(r[0] for r in rows),
        "hensel_odd_viols": sum(r[1] for r in rows),
        "hensel_lift_viols": sum(r[2] for r in rows),
        "descartes_viols": sum(r[3] for r in rows),
        "jensen_viols": sum(r[4] for r in rows),
        "np2_slope_viols": sum(r[5] for r in rows),
        "mean_verts": sum(r[6] for r in rows) / float(n_c),
        "mean_area": sum(r[7] for r in rows) / float(n_c),
        "mean_max_slope": sum(r[8] for r in rows) / float(n_c),
        "mean_mahler_ex": sum(r[9] for r in rows) / float(n_c),
        "mean_r_plus_ratio": sum(r[10] for r in rows) / float(n_c),
    }


def _uniform_ballot_np2_row(l_len: int = 12) -> Dict[str, object]:
    """Compute exact 2-adic Newton Polygon statistics on uniform `strict_ballot_words_exact(l_len)`."""
    pow3_tbl = tuple(pow(3, j) for j in range(l_len + 2))

    def _expand(state: Tuple[int, int], t_idx: int) -> Tuple[Tuple[int, int], ...]:
        ones, mask = state
        pow2_next = 1 << (t_idx + 1)
        b0 = ((ones, mask),) if pow3_tbl[ones] > pow2_next else ()
        b1 = ((ones + 1, mask | (1 << t_idx)),) if pow3_tbl[ones + 1] > pow2_next else ()
        return b0 + b1

    def _step(cur: Tuple[Tuple[int, int], ...], t_idx: int) -> Tuple[Tuple[int, int], ...]:
        return tuple(chain.from_iterable(map(lambda st: _expand(st, t_idx), cur)))

    states = reduce(_step, range(l_len), ((0, 0),))
    log2_3 = math.log2(3.0)

    def _eval_st(st: Tuple[int, int]) -> Tuple[int, float, float, float]:
        ones, mask = st
        if ones == 0:
            return (0, 0.0, 0.0, 0.0)
        np2 = _newton_polygon_2adic(_ones_positions_from_mask(l_len, mask))
        bad = 1 if np2["avg_slope"] >= log2_3 else 0
        return (bad, np2["verts"], np2["area"], np2["max_slope"])

    rows = tuple(map(_eval_st, states))
    n_c = max(1, len(rows))
    return {
        "l": l_len,
        "count": len(rows),
        "np2_slope_viols": sum(r[0] for r in rows),
        "mean_verts": sum(r[1] for r in rows) / float(n_c),
        "mean_area": sum(r[2] for r in rows) / float(n_c),
        "mean_max_slope": sum(r[3] for r in rows) / float(n_c),
    }


def carry_polynomial_newton_profile(
    max_bits: int = 14,
    foil_bit: int = 10,
    fft_size: int = 128,
) -> Dict[str, object]:
    """Audit 3: Target-shell carry polynomials, Hensel lifting, Descartes, `NP_2`, & Mahler."""
    b_vals = tuple(range(6, max(6, max_bits) + 1, 2))
    min_fft = 1 << (max(2 * max_bits, 2 * foil_bit) + 1).bit_length()
    eff_fft = max(1 << max(6, (fft_size - 1).bit_length()), min_fft)
    b_rows = tuple(
        _eval_carry_poly_group(b_len, 2 * b_len, 3, 1, 0, "3x+1", eff_fft)
        for b_len in b_vals
    )
    cmp_l = 2 * foil_bit
    sys_specs = _SYSTEM_SPECS + ((3, 1, "Foil3_shift"),)
    system_rows = {
        label: _eval_carry_poly_group(
            foil_bit,
            cmp_l,
            a_val,
            c_val,
            (1 << cmp_l) if label == "Foil3_shift" else 0,
            label,
            eff_fft,
        )
        for a_val, c_val, label in sys_specs
    }
    unif_c12_row = _uniform_ballot_np2_row(12)
    all_rows = b_rows + tuple(system_rows.values())
    _, foil2_sep = foil2_continuation_separation((6, 8, foil_bit))

    return {
        "eval_viols": sum(int(r["eval_viols"]) for r in all_rows),
        "hensel_odd_viols": sum(int(r["hensel_odd_viols"]) for r in all_rows),
        "hensel_lift_viols": sum(int(r["hensel_lift_viols"]) for r in all_rows),
        "descartes_viols": sum(int(r["descartes_viols"]) for r in all_rows),
        "jensen_viols": sum(int(r["jensen_viols"]) for r in all_rows),
        "np2_slope_viols": sum(int(r["np2_slope_viols"]) for r in all_rows) + int(unif_c12_row["np2_slope_viols"]),
        "foil2_separated": foil2_sep,
        "cmp_bits": foil_bit,
        "fft_size": eff_fft,
        "b_rows": b_rows,
        "unif_c12_row": unif_c12_row,
        "system_rows": system_rows,
    }


@dataclass(frozen=True)
class OddJacobiNewtonAnalyzer:
    """Immutable OOP facade over odd-character, Jacobi smoothness, & Hensel-Newton profiles."""

    jacobi_symbol = staticmethod(jacobi_symbol)
    odd_char_sign_asymmetry_profile = staticmethod(odd_char_sign_asymmetry_profile)
    jacobi_smoothness_orbit_profile = staticmethod(jacobi_smoothness_orbit_profile)
    carry_polynomial_newton_profile = staticmethod(carry_polynomial_newton_profile)


__all__ = [
    "OddJacobiNewtonAnalyzer",
    "carry_polynomial_newton_profile",
    "jacobi_smoothness_orbit_profile",
    "jacobi_symbol",
    "odd_char_sign_asymmetry_profile",
]

# APAF Bioinformatics | odd_jacobi_newton_ops.py | Approved | 2026-12-19
