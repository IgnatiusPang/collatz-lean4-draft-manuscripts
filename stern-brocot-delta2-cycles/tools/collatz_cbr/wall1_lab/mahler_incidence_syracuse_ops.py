"""2-Adic Mahler interpolation, Boolean KKL influence, 2D bipartite incidence, & Syracuse renewal ops."""

from __future__ import annotations

from dataclasses import dataclass

from functools import reduce
from itertools import chain, starmap
import math
from typing import Dict, Sequence, Tuple

from .bilin_walsh_ops import fwht_radix2
from .grid2d import (
    foil2_continuation_separation,
    shortcut_prefix_step,
    v2,
    word_c_from_mask,
)
from .models import Orbit, ShortcutMap
from .spectral_operators import mat_mul_square, power_iteration_sigma

from .math_primitives import pop2 as _popcount


_SYSTEM_SPECS: Tuple[Tuple[int, int, str], ...] = (
    (3, 1, "3x+1"),
    (3, -1, "3x-1"),
    (3, 5, "3x+5"),
    (3, 13, "3x+13"),
    (5, 1, "5x+1"),
)




def _shell_ballot_mask(b_len: int, l_len: int, a_val: int, c_val: int) -> Tuple[int, ...]:
    """Return `0/1` strict-ballot survival tuple over `[2^B, 2^(B+1))_odd` (`2^(B-1)` seeds)."""
    base_x = 1 << b_len
    n_odd = 1 << (b_len - 1)

    def _survives(u_idx: int) -> int:
        x_init = base_x + (u_idx << 1) + 1

        def _step(acc: Tuple[bool, int, int, int], _idx: int) -> Tuple[bool, int, int, int]:
            alive, x_cur, p2, pa = acc
            if not alive:
                return acc
            w_t = x_cur & 1
            x_nxt = ((a_val * x_cur + c_val) >> 1) if w_t else (x_cur >> 1)
            p2_nxt = p2 << 1
            pa_nxt = (pa * a_val) if w_t else pa
            if p2_nxt >= pa_nxt:
                return (False, x_nxt, p2_nxt, pa_nxt)
            return (True, x_nxt, p2_nxt, pa_nxt)

        alive_end, _x, _p2, _pa = reduce(_step, range(l_len), (True, x_init, 1, 1))
        return 1 if alive_end else 0

    return tuple(map(_survives, range(n_odd)))


def _bernstein_phi_inverse(mask: int, l_len: int, a_val: int, c_val: int) -> Tuple[int, int]:
    """Evaluate exact 2-adic Bernstein series `Phi_{a,c}^{-1}(mask) mod 2^L` & `v2`-tail helper."""
    mod_l = 1 << l_len
    mask_l = mod_l - 1
    inv_a = pow(a_val, -1, mod_l)

    def _term(acc: Tuple[int, int], bit_i: int) -> Tuple[int, int]:
        total, m_cur = acc
        if ((mask >> bit_i) & 1) == 0:
            return acc
        t_val = (-c_val * (1 << bit_i) * pow(inv_a, 1 + m_cur, mod_l)) & mask_l
        return ((total + t_val) & mask_l, m_cur + 1)

    return reduce(_term, range(l_len), (0, 0))


def _bernstein_tail_above(mask: int, j_bit: int, l_len: int, a_val: int, c_val: int) -> int:
    """Return partial Bernstein sum `S_{>j}(w) mod 2^L` strictly above bit index `j_bit`."""
    mod_l = 1 << l_len
    mask_l = mod_l - 1
    inv_a = pow(a_val, -1, mod_l)
    low_mask = (1 << (j_bit + 1)) - 1
    m_start = _popcount(mask & low_mask)

    def _term(acc: Tuple[int, int], bit_i: int) -> Tuple[int, int]:
        total, m_cur = acc
        if ((mask >> bit_i) & 1) == 0:
            return acc
        t_val = (-c_val * (1 << bit_i) * pow(inv_a, 1 + m_cur, mod_l)) & mask_l
        return ((total + t_val) & mask_l, m_cur + 1)

    s_gt, _ = reduce(_term, range(j_bit + 1, l_len), (0, m_start))
    return s_gt


def _mahler_coeffs_mod_2p32(k_pow: int, a_val: int, c_val: int) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """Return `(vals, mahler_a)` mod `2^32` for `n < 2^k_pow` loop-free."""
    n_terms = 1 << k_pow
    mod_32 = 1 << 32
    mask_32 = mod_32 - 1
    vals = tuple(_bernstein_phi_inverse(u, 32, a_val, c_val)[0] for u in range(n_terms))

    def _diff_step(acc: Tuple[Tuple[int, ...], Tuple[int, ...]], _step: int) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
        row, coeffs = acc
        nxt_row = tuple((row[idx + 1] - row[idx]) & mask_32 for idx in range(len(row) - 1))
        return (nxt_row, coeffs + (nxt_row[0],))

    _end_row, mahler = reduce(_diff_step, range(n_terms - 1), (vals, (vals[0],)))
    return vals, mahler


def _eval_kkl_for_shell(b_len: int, a_val: int, c_val: int, label: str) -> Dict[str, object]:
    """Compute Boolean KKL, Walsh-Fourier influence, & noise stability for `g_{B,2B}^{(a,c)}`."""
    l_len = 2 * b_len
    n_vars = b_len - 1
    n_pts = 1 << n_vars
    g_bits = _shell_ballot_mask(b_len, l_len, a_val, c_val)
    surv_cnt = sum(g_bits)
    g_float = tuple(float(v) for v in g_bits)
    mu_val = float(surv_cnt) / float(n_pts)
    var_g = mu_val * (1.0 - mu_val)

    w_spec = fwht_radix2(g_float)
    inv_n = 1.0 / float(n_pts)
    g_hat = tuple(val * inv_n for val in w_spec)
    g_hat_sq = tuple(h * h for h in g_hat)
    parseval_viol = 1 if abs(sum(g_hat_sq) - mu_val) > 1e-10 else 0

    pcs = tuple(map(_popcount, range(n_pts)))

    def _inf_direct_j(j_bit: int) -> float:
        step = 1 << j_bit
        flips = sum(
            1
            for u in range(n_pts)
            if ((u & step) == 0) and (g_bits[u] != g_bits[u | step])
        )
        return (2.0 * float(flips)) * inv_n

    def _inf_fourier_j(j_bit: int) -> float:
        step = 1 << j_bit
        return 4.0 * sum(g_hat_sq[s] for s in range(n_pts) if (s & step) != 0)

    inf_dir = tuple(map(_inf_direct_j, range(n_vars)))
    inf_four = tuple(map(_inf_fourier_j, range(n_vars)))
    tot_inf_dir = sum(inf_dir)
    tot_inf_spec = 4.0 * sum(pcs[s] * g_hat_sq[s] for s in range(n_pts))
    max_inf_err = max(abs(inf_dir[j] - inf_four[j]) for j in range(n_vars))
    inf_id_viol = 1 if (abs(tot_inf_dir - tot_inf_spec) > 1e-8 or max_inf_err > 1e-8) else 0
    poincare_viol = 1 if (tot_inf_dir + 1e-12 < 4.0 * var_g) else 0

    def _var_stab(rho_val: float) -> float:
        if var_g <= 0.0:
            return 0.0
        raw = sum((rho_val ** pcs[s]) * g_hat_sq[s] for s in range(1, n_pts))
        return raw / var_g

    low_deg_w2 = (sum(g_hat_sq[s] for s in range(1, n_pts) if pcs[s] <= 2) / var_g) if var_g > 0.0 else 0.0
    lsb_inf = inf_dir[0]
    msb_inf = inf_dir[n_vars - 1]
    mean_inf = tot_inf_dir / float(n_vars)
    max_inf = max(inf_dir)
    norm_lsb = lsb_inf / max(var_g, 1e-15)
    norm_msb = msb_inf / max(var_g, 1e-15)
    norm_tot = tot_inf_dir / max(var_g, 1e-15)

    return {
        "system": label,
        "a_val": a_val,
        "c_val": c_val,
        "b_len": b_len,
        "l_len": l_len,
        "n_vars": n_vars,
        "n_pts": n_pts,
        "surv_cnt": surv_cnt,
        "mu": mu_val,
        "var_g": var_g,
        "parseval_viol": parseval_viol,
        "inf_id_viol": inf_id_viol,
        "poincare_viol": poincare_viol,
        "total_inf": tot_inf_dir,
        "norm_total_inf": norm_tot,
        "poincare_ratio": tot_inf_dir / max(4.0 * var_g, 1e-15),
        "mean_inf": mean_inf,
        "max_inf": max_inf,
        "lsb_inf": lsb_inf,
        "msb_inf": msb_inf,
        "norm_lsb_inf": norm_lsb,
        "norm_msb_inf": norm_msb,
        "msb_over_lsb": msb_inf / max(lsb_inf, 1e-15),
        "stab_05": _var_stab(0.5),
        "stab_09": _var_stab(0.9),
        "low_deg_w2": low_deg_w2,
        "inf_vector": list(inf_dir),
    }


def mahler_kkl_influence_profile(
    max_bits: int = 14,
    max_mahler_k: int = 8,
) -> Dict[str, object]:
    """Audit 1: Exact 2-adic Mahler expansion of `Phi_{a,c}^{-1}` & Boolean KKL influence spectrum."""
    if max_bits < 6 or max_mahler_k < 4:
        raise ValueError("mahler_kkl_influence_profile requires max_bits >= 6 and max_mahler_k >= 4")

    l_series = 8
    mod_l = 1 << l_series
    mask_l = mod_l - 1

    def _check_bernstein(spec: Tuple[int, int, str]) -> Tuple[int, int, int, int]:
        a_val, c_val, _lbl = spec
        inv_a = pow(a_val, -1, mod_l)

        def _check_w(w_mask: int) -> Tuple[int, int, int, int]:
            m_ones = _popcount(w_mask)
            wc = reduce(
                lambda acc, bit_i: (a_val * acc + (1 << bit_i)) if ((w_mask >> bit_i) & 1) else acc,
                range(l_series),
                0,
            )
            if a_val == 3:
                m_ref, wc_ref = word_c_from_mask(l_series, w_mask)
                if m_ref != m_ones or wc_ref != wc:
                    return (1, 0, 0, 0)
            phi_ref = (-c_val * wc * pow(inv_a, m_ones, mod_l)) & mask_l
            phi_ser, _ = _bernstein_phi_inverse(w_mask, l_series, a_val, c_val)
            phi_u, _ = _bernstein_phi_inverse(w_mask, l_series, a_val, 1)
            ser_v = 1 if phi_ser != phi_ref else 0
            scl_v = 1 if phi_ref != ((c_val * phi_u) & mask_l) else 0

            def _check_j(j_bit: int) -> Tuple[int, int]:
                if ((w_mask >> j_bit) & 1) != 0:
                    return (0, 0)
                w_flip = w_mask | (1 << j_bit)
                phi_flip, _ = _bernstein_phi_inverse(w_flip, l_series, a_val, c_val)
                delta = (phi_flip - phi_ser) & mask_l
                m_j = _popcount(w_mask & ((1 << j_bit) - 1))
                s_gt = _bernstein_tail_above(w_mask, j_bit, l_series, a_val, c_val)
                rhs = (inv_a * (-c_val * (1 << j_bit) * pow(inv_a, m_j, mod_l) - (a_val - 1) * s_gt)) & mask_l
                fv = 1 if delta != rhs else 0
                f2 = 1 if (delta == 0 or v2(delta) != j_bit) else 0
                return fv, f2

            j_res = tuple(map(_check_j, range(l_series)))
            return (
                ser_v,
                scl_v,
                sum(r[0] for r in j_res),
                sum(r[1] for r in j_res),
            )

        res_all = tuple(map(_check_w, range(mod_l)))
        return (
            sum(r[0] for r in res_all),
            sum(r[1] for r in res_all),
            sum(r[2] for r in res_all),
            sum(r[3] for r in res_all),
        )

    b_checks = tuple(map(_check_bernstein, _SYSTEM_SPECS))
    series_viols = sum(r[0] for r in b_checks)
    scale_viols = sum(r[1] for r in b_checks)
    flip_viols = sum(r[2] for r in b_checks)
    flip_v2_viols = sum(r[3] for r in b_checks)

    k_mah = max(4, min(max_mahler_k, 8))
    n_mah = 1 << k_mah
    mask_32 = (1 << 32) - 1
    mah_systems = ((3, 1, "3x+1"), (3, -1, "3x-1"), (3, 13, "3x+13"), (5, 1, "5x+1"))

    def _mahler_for_map(spec: Tuple[int, int, str]) -> Dict[str, object]:
        a_val, c_val, label = spec
        vals, coeffs = _mahler_coeffs_mod_2p32(k_mah, a_val, c_val)
        test_ms = tuple(sorted({0, 1, 2, 3, 7, 15, n_mah // 4, n_mah // 2, n_mah - 1}))

        def _recon_bad(m_idx: int) -> int:
            rec = sum((math.comb(m_idx, n_idx) * coeffs[n_idx]) & mask_32 for n_idx in range(m_idx + 1)) & mask_32
            return 1 if rec != vals[m_idx] else 0

        recon_viols = sum(map(_recon_bad, test_ms))

        def _v2_cap(val: int) -> int:
            return 32 if val == 0 else v2(val)

        v2s = tuple(_v2_cap(a_n) for a_n in coeffs)
        hi_start = n_mah // 4
        lo_vals = v2s[1:16]
        hi_vals = v2s[hi_start:]
        min_amice = min(float(v2s[n_idx]) / float(n_idx) for n_idx in range(max(8, hi_start), n_mah))
        return {
            "system": label,
            "k_pow": k_mah,
            "n_terms": n_mah,
            "recon_viols": recon_viols,
            "v2_a1": v2s[1],
            "mean_v2_lo": sum(lo_vals) / float(len(lo_vals)),
            "mean_v2_hi": sum(hi_vals) / float(len(hi_vals)),
            "min_v2_hi": min(hi_vals),
            "min_amice_ratio": min_amice,
        }

    mahler_rows = tuple(map(_mahler_for_map, mah_systems))
    mahler_recon_viols = sum(int(r["recon_viols"]) for r in mahler_rows)

    b_list = tuple(b for b in (6, 8, 10, 12, 14) if b <= max_bits)
    kkl_rows = tuple(_eval_kkl_for_shell(b, 3, 1, "3x+1") for b in b_list)
    cmp_b = min(10, max_bits)
    kkl_sys_rows = dict(
        (lbl, _eval_kkl_for_shell(cmp_b, a_v, c_v, lbl))
        for a_v, c_v, lbl in _SYSTEM_SPECS
    )

    orbit_match_viol = 0
    cmp_g = _shell_ballot_mask(6, 12, 3, 1)
    for_ref_viols = sum(
        1
        for u in range(1 << 5)
        if cmp_g[u] != (1 if Orbit(ShortcutMap(3, 1), (1 << 6) + (u << 1) + 1, 12).in_strict_ballot else 0)
    )
    orbit_match_viol += for_ref_viols

    parseval_viols = sum(int(r["parseval_viol"]) for r in kkl_rows) + sum(
        int(r["parseval_viol"]) for r in kkl_sys_rows.values()
    )
    inf_id_viols = sum(int(r["inf_id_viol"]) for r in kkl_rows) + sum(
        int(r["inf_id_viol"]) for r in kkl_sys_rows.values()
    )
    poincare_viols = sum(int(r["poincare_viol"]) for r in kkl_rows) + sum(
        int(r["poincare_viol"]) for r in kkl_sys_rows.values()
    ) + orbit_match_viol

    _, foil2_sep = foil2_continuation_separation((6, 8))
    last_r = kkl_rows[-1]
    last_mah = mahler_rows[0]

    return {
        "series_viols": series_viols,
        "scale_viols": scale_viols,
        "flip_viols": flip_viols,
        "flip_v2_viols": flip_v2_viols,
        "mahler_recon_viols": mahler_recon_viols,
        "parseval_viols": parseval_viols,
        "inf_id_viols": inf_id_viols,
        "poincare_viols": poincare_viols,
        "foil2_separated": foil2_sep,
        "mahler_rows": mahler_rows,
        "rows": kkl_rows,
        "cmp_b": cmp_b,
        "sys_rows": kkl_sys_rows,
        "last_b": int(last_r["b_len"]),
        "last_surv": int(last_r["surv_cnt"]),
        "last_total_inf": float(last_r["total_inf"]),
        "last_norm_total_inf": float(last_r["norm_total_inf"]),
        "last_lsb_inf": float(last_r["lsb_inf"]),
        "last_msb_inf": float(last_r["msb_inf"]),
        "last_msb_over_lsb": float(last_r["msb_over_lsb"]),
        "last_stab_05": float(last_r["stab_05"]),
        "last_stab_09": float(last_r["stab_09"]),
        "last_low_deg_w2": float(last_r["low_deg_w2"]),
        "mahler_min_amice": float(last_mah["min_amice_ratio"]),
        "mahler_mean_v2_hi": float(last_mah["mean_v2_hi"]),
    }


def _mat_vec_real(
    mat: Tuple[Tuple[float, ...], ...],
    vec: Tuple[float, ...],
) -> Tuple[float, ...]:
    """Multiply square float matrix by vector loop-free."""
    d_dim = len(vec)

    def _dot(row: Tuple[float, ...]) -> float:
        return sum(row[j] * vec[j] for j in range(d_dim))

    return tuple(map(_dot, mat))


def _to_float_row(row: Tuple[int, ...]) -> Tuple[float, ...]:
    return tuple(float(v) for v in row)


def _to_complex_row(row: Tuple[float, ...]) -> Tuple[complex, ...]:
    return tuple(complex(v, 0.0) for v in row)


def _top_two_gram_eigenvalues(gram_int: Tuple[Tuple[int, ...], ...], n_iters: int = 48) -> Tuple[float, float, float]:
    """Compute `(lam_1, lam_2, ref_err)` for a symmetric PSD integer Gram matrix loop-free."""
    d_dim = len(gram_int)
    if d_dim == 0:
        return (0.0, 0.0, 0.0)
    if d_dim == 1:
        val = float(gram_int[0][0])
        return (val, 0.0, 0.0)

    def _run_power(
        mat: Tuple[Tuple[float, ...], ...],
        orth_vec: Tuple[float, ...],
        use_orth: bool,
    ) -> Tuple[float, Tuple[float, ...]]:
        diag_vals = tuple(abs(mat[idx][idx]) for idx in range(d_dim))
        best_i = max(range(d_dim), key=lambda idx: diag_vals[idx])
        raw_v = tuple(1.0 if idx == best_i else (1e-4 / float(idx + 2)) for idx in range(d_dim))
        if use_orth:
            dot0 = sum(raw_v[idx] * orth_vec[idx] for idx in range(d_dim))
            raw_v = tuple(raw_v[idx] - dot0 * orth_vec[idx] for idx in range(d_dim))
        nrm0 = math.sqrt(sum(v * v for v in raw_v))
        v0 = tuple(v / nrm0 for v in raw_v) if nrm0 > 0.0 else raw_v

        def _step(vec: Tuple[float, ...], _it: int) -> Tuple[float, ...]:
            nxt = _mat_vec_real(mat, vec)
            if use_orth:
                dot_v = sum(nxt[idx] * orth_vec[idx] for idx in range(d_dim))
                nxt = tuple(nxt[idx] - dot_v * orth_vec[idx] for idx in range(d_dim))
            nrm = math.sqrt(sum(v * v for v in nxt))
            return tuple(v / nrm for v in nxt) if nrm > 0.0 else vec

        v_eig = reduce(_step, range(n_iters), v0)
        mv = _mat_vec_real(mat, v_eig)
        lam = max(0.0, sum(v_eig[i] * mv[i] for i in range(d_dim)))
        return lam, v_eig

    mat_f = tuple(map(_to_float_row, gram_int))
    lam_1, v_1 = _run_power(mat_f, (), False)
    mat_c = tuple(map(_to_complex_row, mat_f))
    lam_1_ref = power_iteration_sigma(mat_c, n_iters=n_iters)
    ref_err = abs(lam_1 - lam_1_ref)

    def _def_row(i_idx: int) -> Tuple[float, ...]:
        vi = v_1[i_idx]
        return tuple(mat_f[i_idx][j_idx] - lam_1 * vi * v_1[j_idx] for j_idx in range(d_dim))

    mat_def = tuple(map(_def_row, range(d_dim)))
    lam_2, _v2_vec = _run_power(mat_def, v_1, True)
    return lam_1, min(lam_1, max(0.0, lam_2)), ref_err


def _bipartite_matrix_metrics(
    b_len: int,
    k_split: int,
    a_val: int,
    c_val: int,
    label: str,
) -> Dict[str, object]:
    """Build `N_H x N_L` bipartite incidence `M_{B,k,2B}` (`x0 = 2^k h + ell`) & extract spectral/4-cycle stats."""
    l_len = 2 * b_len
    n_h = 1 << (b_len - k_split)
    n_l = 1 << (k_split - 1)
    g_bits = _shell_ballot_mask(b_len, l_len, a_val, c_val)
    e_tot = sum(g_bits)

    def _col_info(col: int) -> Tuple[int, int, int, int]:
        ell = (col << 1) + 1
        pref_ok = 1 if Orbit(ShortcutMap(a_val, c_val), ell, k_split).in_strict_ballot else 0
        m_k, y_k = shortcut_prefix_step(ell, k_split, a_val, c_val)
        pow_a_mk = a_val ** m_k

        def _h_check(acc: Tuple[int, int], h_idx: int) -> Tuple[int, int]:
            mask_acc, bad_aff = acc
            u_idx = (h_idx << (k_split - 1)) | col
            bit_val = g_bits[u_idx]
            full_h = n_h + h_idx
            x0 = (full_h << k_split) + ell
            _m_full, y_full = shortcut_prefix_step(x0, k_split, a_val, c_val)
            b_aff = 1 if y_full != (y_k + pow_a_mk * full_h) else 0
            return (mask_acc | (bit_val << h_idx), bad_aff + b_aff)

        c_mask, aff_bad = reduce(_h_check, range(n_h), (0, 0))
        return pref_ok, c_mask, _popcount(c_mask), aff_bad

    col_data = tuple(map(_col_info, range(n_l)))
    prefix_zero_viols = sum(1 for ok, _cm, csum, _ab in col_data if (ok == 0 and csum > 0))
    affine_step_viols = sum(r[3] for r in col_data)
    col_masks = tuple(r[1] for r in col_data)
    col_sums = tuple(r[2] for r in col_data)

    def _row_mask(h_idx: int) -> Tuple[int, int]:
        rmask = reduce(
            lambda acc, col: acc | ((((col_masks[col] >> h_idx) & 1) << col)),
            range(n_l),
            0,
        )
        return rmask, _popcount(rmask)

    row_data = tuple(map(_row_mask, range(n_h)))
    row_masks = tuple(r[0] for r in row_data)
    row_sums = tuple(r[1] for r in row_data)

    act_cols = tuple(col for col in range(n_l) if col_sums[col] > 0)
    n_act = len(act_cols)
    act_col_masks = tuple(col_masks[col] for col in act_cols)

    def _rect_for_c1(pos1: int) -> int:
        m1 = act_col_masks[pos1]
        return sum(
            (lambda ov: (ov * (ov - 1)) // 2)(_popcount(m1 & act_col_masks[pos2]))
            for pos2 in range(pos1 + 1, n_act)
        )

    rect_count = sum(map(_rect_for_c1, range(n_act)))

    use_row_gram = n_h <= n_act
    gram_masks = row_masks if use_row_gram else act_col_masks
    d_dim = len(gram_masks)
    def _gram_mask_row(i_idx: int) -> Tuple[int, ...]:
        mi = gram_masks[i_idx]
        return tuple(_popcount(mi & gram_masks[j_idx]) for j_idx in range(d_dim))

    gram_int = tuple(map(_gram_mask_row, range(d_dim)))
    tr_g = sum(gram_int[idx][idx] for idx in range(d_dim))
    trace_viols = 1 if tr_g != e_tot else 0

    gram_f = tuple(map(_to_float_row, gram_int))
    g2_f = mat_mul_square(gram_f, gram_f) if d_dim > 0 else ()
    tr_g2_flt = int(round(sum(g2_f[idx][idx] for idx in range(d_dim))))
    expected_tr_g2 = sum(r * r for r in row_sums) + sum(c * c for c in col_sums) - e_tot + 4 * rect_count
    rect_id_viols = 1 if tr_g2_flt != expected_tr_g2 else 0

    lam_1, lam_2, gram_ref_err = _top_two_gram_eigenvalues(gram_int)
    sigma_1 = math.sqrt(max(0.0, lam_1))
    sigma_2 = math.sqrt(max(0.0, lam_2))
    gap_ratio = (sigma_2 / sigma_1) if sigma_1 > 0.0 else 0.0
    stable_rank = (float(e_tot) / lam_1) if lam_1 > 0.0 else 0.0
    max_row_sum = max(row_sums) if row_sums else 0
    max_col_sum = max(col_sums) if col_sums else 0

    dens_all = float(e_tot) / float(n_h * n_l)
    rect_rand_all = dens_all ** 4 * (n_h * (n_h - 1) / 2.0) * (n_l * (n_l - 1) / 2.0)
    rect_excess_all = float(rect_count) / max(rect_rand_all, 1e-12)
    exp_mix_rhs = (float(e_tot) / float(n_l)) + sigma_2 * math.sqrt(float(n_l) / float(n_h))

    def _m_pref_stat(col: int) -> Tuple[int, int]:
        ell = (col << 1) + 1
        m_k, _ = shortcut_prefix_step(ell, k_split, a_val, c_val)
        return m_k, col_sums[col]

    m_pairs = tuple(map(_m_pref_stat, act_cols))
    m_vals = tuple(sorted(set(p[0] for p in m_pairs)))

    def _slice_sum(m_v: int) -> Tuple[int, int]:
        cols_m = tuple(p[1] for p in m_pairs if p[0] == m_v)
        return sum(cols_m), len(cols_m)

    slice_stats = tuple(map(_slice_sum, m_vals)) if m_vals else ((0, 0),)
    max_m_slice_share = max(s[0] for s in slice_stats) / float(max(1, e_tot))

    return {
        "system": label,
        "b_len": b_len,
        "l_len": l_len,
        "k_split": k_split,
        "n_h": n_h,
        "n_l": n_l,
        "n_act_cols": n_act,
        "surv_cnt": e_tot,
        "prefix_zero_viols": prefix_zero_viols,
        "affine_step_viols": affine_step_viols,
        "trace_viols": trace_viols,
        "rect_id_viols": rect_id_viols,
        "gram_ref_err": gram_ref_err,
        "rect_count": rect_count,
        "rect_excess_all": rect_excess_all,
        "sigma_1": sigma_1,
        "sigma_2": sigma_2,
        "gap_ratio": gap_ratio,
        "stable_rank": stable_rank,
        "max_row_sum": max_row_sum,
        "max_col_sum": max_col_sum,
        "exp_mix_rhs_over_row": exp_mix_rhs / max(float(max_row_sum), 1.0),
        "max_m_slice_share": max_m_slice_share,
    }


def _signed_diff_top_sigma(b_len: int, k_split: int) -> Tuple[float, float, float]:
    """Return `(sigma1_pos, sigma1_diff, diff_ratio)` for `M^{(+1)} - M^{(-1)}`."""
    l_len = 2 * b_len
    n_h = 1 << (b_len - k_split)
    n_l = 1 << (k_split - 1)
    g_pos = _shell_ballot_mask(b_len, l_len, 3, 1)
    g_neg = _shell_ballot_mask(b_len, l_len, 3, -1)

    def _entry(h_idx: int, col: int) -> int:
        u_idx = (h_idx << (k_split - 1)) | col
        return g_pos[u_idx] - g_neg[u_idx]

    def _diff_row(h_idx: int) -> Tuple[int, ...]:
        return tuple(_entry(h_idx, col) for col in range(n_l))

    diff_mat = tuple(map(_diff_row, range(n_h)))
    if n_h <= n_l:
        def _row_gram_entry(h1: int) -> Tuple[int, ...]:
            r1 = diff_mat[h1]

            def _dot_h(h2: int) -> int:
                r2 = diff_mat[h2]
                return sum(r1[c] * r2[c] for c in range(n_l))

            return tuple(map(_dot_h, range(n_h)))

        gram_diff = tuple(map(_row_gram_entry, range(n_h)))
    else:
        def _col_gram_entry(c1: int) -> Tuple[int, ...]:
            def _dot_c(c2: int) -> int:
                return sum(diff_mat[h][c1] * diff_mat[h][c2] for h in range(n_h))

            return tuple(map(_dot_c, range(n_l)))

        gram_diff = tuple(map(_col_gram_entry, range(n_l)))
    lam_d, _l2, _err = _top_two_gram_eigenvalues(gram_diff)
    sig_diff = math.sqrt(max(0.0, lam_d))
    pos_info = _bipartite_matrix_metrics(b_len, k_split, 3, 1, "3x+1")
    sig_pos = float(pos_info["sigma_1"])
    return sig_pos, sig_diff, sig_diff / max(sig_pos, 1e-12)


def bipartite_incidence_schatten_profile(max_bits: int = 14) -> Dict[str, object]:
    """Audit 2: 2D high/low-bit bipartite incidence `M_{B,k,L}`, Schatten-4 4-cycles, & Expander Mixing."""
    if max_bits < 6:
        raise ValueError("bipartite_incidence_schatten_profile requires max_bits >= 6")

    b_list = tuple(b for b in (6, 8, 10, 12, 14) if b <= max_bits)

    def _bal_and_top(b_len: int) -> Tuple[Dict[str, object], Dict[str, object]]:
        bal = _bipartite_matrix_metrics(b_len, b_len // 2, 3, 1, "3x+1")
        top = _bipartite_matrix_metrics(b_len, max(3, b_len - 2), 3, 1, "3x+1")
        return bal, top

    pairs = tuple(map(_bal_and_top, b_list))
    bal_rows = tuple(p[0] for p in pairs)
    top_rows = tuple(p[1] for p in pairs)

    cmp_b = min(10, max_bits)
    cmp_k = cmp_b // 2
    sys_rows = dict(
        (lbl, _bipartite_matrix_metrics(cmp_b, cmp_k, a_v, c_v, lbl))
        for a_v, c_v, lbl in _SYSTEM_SPECS
    )

    f1a_b_list = tuple(b for b in (6, 8, 10, 12) if b <= max_bits)
    f1a_diff_rows = tuple(
        (lambda res: {"b_len": b, "k_split": b // 2, "sigma1_pos": res[0], "sigma1_diff": res[1], "diff_ratio": res[2]})(
            _signed_diff_top_sigma(b, b // 2)
        )
        for b in f1a_b_list
    )

    all_rows = bal_rows + top_rows + tuple(sys_rows.values())
    prefix_zero_viols = sum(int(r["prefix_zero_viols"]) for r in all_rows)
    affine_step_viols = sum(int(r["affine_step_viols"]) for r in all_rows)
    trace_viols = sum(int(r["trace_viols"]) for r in all_rows)
    rect_id_viols = sum(int(r["rect_id_viols"]) for r in all_rows)
    gram_ref_viols = sum(1 for r in all_rows if float(r["gram_ref_err"]) > 1e-4)

    _, foil2_sep = foil2_continuation_separation((6, 8))
    last_bal = bal_rows[-1]
    last_top = top_rows[-1]
    last_diff = f1a_diff_rows[-1]

    return {
        "prefix_zero_viols": prefix_zero_viols,
        "affine_step_viols": affine_step_viols,
        "trace_viols": trace_viols,
        "rect_id_viols": rect_id_viols,
        "gram_ref_viols": gram_ref_viols,
        "foil2_separated": foil2_sep,
        "bal_rows": bal_rows,
        "top_rows": top_rows,
        "cmp_b": cmp_b,
        "sys_rows": sys_rows,
        "f1a_diff_rows": f1a_diff_rows,
        "last_b": int(last_bal["b_len"]),
        "last_surv": int(last_bal["surv_cnt"]),
        "last_bal_sigma1": float(last_bal["sigma_1"]),
        "last_bal_sigma2": float(last_bal["sigma_2"]),
        "last_bal_gap_ratio": float(last_bal["gap_ratio"]),
        "last_bal_stable_rank": float(last_bal["stable_rank"]),
        "last_bal_rect_count": int(last_bal["rect_count"]),
        "last_bal_rect_excess": float(last_bal["rect_excess_all"]),
        "last_top_gap_ratio": float(last_top["gap_ratio"]),
        "last_top_stable_rank": float(last_top["stable_rank"]),
        "last_diff_ratio": float(last_diff["diff_ratio"]),
    }


def _trace_syracuse_ballot_seed(
    n0: int,
    b_len: int,
    l_len: int,
    a_val: int,
    c_val: int,
) -> Dict[str, object]:
    """Trace exact Syracuse trajectory `n_{j+1} = (a n_j + c)/2^{a_j}` up to `R = B` & `L = 2B`."""
    ln_a = math.log(float(a_val))
    ln_2 = math.log(2.0)

    def _step(
        acc: Tuple[bool, int, int, int, int, Tuple[int, ...], int, int, int, int, int, float, float, int, int, int],
        _idx: int,
    ) -> Tuple[bool, int, int, int, int, Tuple[int, ...], int, int, int, int, int, float, float, int, int, int]:
        (
            active,
            m_step,
            s_tot,
            n_cur,
            c_syr,
            a_seq,
            syr_bad,
            head_bad,
            over_bad,
            m3_bad,
            m3_div,
            min_margin,
            max_rel_def,
            hit_r,
            overshoot,
            n_tau_r,
        ) = acc
        if not active:
            return acc
        raw_val = a_val * n_cur + c_val
        a_j = v2(raw_val)
        n_nxt = raw_val >> a_j
        s_nxt = s_tot + a_j
        m_nxt = m_step + 1
        c_nxt = a_val * c_syr + (1 << s_tot)

        pow_a_nxt = a_val ** m_nxt
        eq_bad = 1 if ((n_nxt << s_nxt) != (pow_a_nxt * n0 + c_val * c_nxt)) else 0
        in_full = s_nxt <= l_len
        hb = 1 if (in_full and (1 << s_nxt) >= pow_a_nxt) else 0
        mod3_b = 1 if (a_val == 3 and (c_val % 3) != 0 and (n_nxt % 3) == 0) else 0
        mod3_d = 1 if (n_nxt % 3) == 0 else 0

        new_hit = hit_r
        new_over = overshoot
        new_ntau = n_tau_r
        ov_bad = 0
        if hit_r == 0 and s_nxt >= b_len:
            new_hit = m_nxt
            new_over = s_nxt - b_len
            new_ntau = n_nxt
            ov_bad = 1 if new_over < 0 else 0

        if in_full:
            margin = float(m_nxt) * ln_a - float(s_nxt) * ln_2
            den = pow_a_nxt * n0
            hi_bit = max(abs(c_val * c_nxt), abs(den), 1).bit_length()
            sh = max(0, hi_bit - 900)
            rel_def = float(abs(c_val * c_nxt) >> sh) / float(den >> sh)
            next_min_m = min(min_margin, margin)
            next_max_d = max(max_rel_def, rel_def)
            next_a_seq = a_seq + (a_j,)
        else:
            next_min_m = min_margin
            next_max_d = max_rel_def
            next_a_seq = a_seq

        keep_going = s_nxt < l_len and new_hit == 0
        still_active = in_full or keep_going or (new_hit == 0)
        return (
            still_active,
            m_nxt,
            s_nxt,
            n_nxt,
            c_nxt,
            next_a_seq,
            syr_bad + eq_bad,
            head_bad + hb,
            over_bad + ov_bad,
            m3_bad + mod3_b,
            m3_div + mod3_d,
            next_min_m,
            next_max_d,
            new_hit,
            new_over,
            new_ntau,
        )

    init = (True, 0, 0, n0, 0, (), 0, 0, 0, 0, 0, 1e9, 0.0, 0, 0, n0)
    res = reduce(_step, range(l_len + 1), init)
    hit_flag = 1 if res[13] > 0 else 0
    return {
        "a_seq": res[5],
        "syr_eq_bad": res[6],
        "headroom_bad": res[7],
        "overshoot_bad": res[8] + (1 - hit_flag),
        "mod3_lock_bad": res[9],
        "mod3_div_steps": res[10],
        "n_steps": res[1],
        "min_margin": res[11] if len(res[5]) > 0 else 0.0,
        "max_rel_def": res[12],
        "tau_r": res[13],
        "overshoot": res[14],
        "n_tau_r": res[15],
    }


def _eval_syracuse_shell(b_len: int, a_val: int, c_val: int, label: str) -> Dict[str, object]:
    """Compute Syracuse renewal `tau_R`, ballot-headroom valuation stats, & `(Z/3^K Z)^x` mixing."""
    l_len = 2 * b_len
    g_bits = _shell_ballot_mask(b_len, l_len, a_val, c_val)
    base_x = 1 << b_len
    seeds = tuple(base_x + (u << 1) + 1 for u in range(1 << (b_len - 1)) if g_bits[u] == 1)
    n_surv = len(seeds)
    traces = tuple(_trace_syracuse_ballot_seed(s, b_len, l_len, a_val, c_val) for s in seeds)

    syr_eq_viols = sum(int(t["syr_eq_bad"]) for t in traces)
    headroom_viols = sum(int(t["headroom_bad"]) for t in traces)
    overshoot_viols = sum(int(t["overshoot_bad"]) for t in traces)
    mod3_lock_viols = sum(int(t["mod3_lock_bad"]) for t in traces)

    all_a = tuple(chain.from_iterable(map(lambda tr: tr["a_seq"], traces)))
    n_a = len(all_a)
    mean_a = sum(all_a) / float(max(1, n_a))
    max_a = max(all_a) if all_a else 0

    def _lag1_pairs(tr: Dict[str, object]) -> Tuple[Tuple[int, int], ...]:
        seq = tr["a_seq"]
        return tuple((seq[i], seq[i + 1]) for i in range(len(seq) - 1))

    pairs_lag1 = tuple(chain.from_iterable(map(_lag1_pairs, traces)))
    if len(pairs_lag1) > 1:
        xs = tuple(p[0] for p in pairs_lag1)
        ys = tuple(p[1] for p in pairs_lag1)
        mx = sum(xs) / float(len(xs))
        my = sum(ys) / float(len(ys))
        num = sum((x - mx) * (y - my) for x, y in pairs_lag1)
        dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
        dy = math.sqrt(sum((y - my) ** 2 for y in ys))
        lag1_corr = (num / (dx * dy)) if (dx > 0.0 and dy > 0.0) else 0.0
    else:
        lag1_corr = 0.0

    overshoots = tuple(int(t["overshoot"]) for t in traces)
    tau_rs = tuple(int(t["tau_r"]) for t in traces)
    mean_over = sum(overshoots) / float(max(1, n_surv))
    max_over = max(overshoots) if overshoots else 0
    mean_tau = sum(tau_rs) / float(max(1, n_surv))
    min_log_margin = min(float(t["min_margin"]) for t in traces) if traces else 0.0
    max_rel_def = max(float(t["max_rel_def"]) for t in traces) if traces else 0.0
    mod3_div_frac = sum(int(t["mod3_div_steps"]) for t in traces) / float(
        max(1, sum(int(t["n_steps"]) for t in traces))
    )

    def _unit_mod3_stats(k_exp: int) -> Tuple[float, float]:
        mod_3k = 3 ** k_exp
        units = tuple(r for r in range(mod_3k) if (r % 3) != 0)
        n_u = len(units)
        counts = dict((u, 0) for u in units)

        def _acc(acc: Dict[int, int], tr: Dict[str, object]) -> Dict[int, int]:
            res = int(tr["n_tau_r"]) % mod_3k
            if res in acc:
                acc[res] = acc[res] + 1
            return acc

        filled = reduce(_acc, traces, counts)
        if n_surv == 0:
            return 0.0, 0.0
        exp_u = float(n_surv) / float(n_u)
        tv_val = 0.5 * sum(abs((float(filled[u]) / float(n_surv)) - (1.0 / float(n_u))) for u in units)
        chi2_df = sum(((float(filled[u]) - exp_u) ** 2) / exp_u for u in units) / float(max(1, n_u - 1))
        return tv_val, chi2_df

    tv_9, chi2_9 = _unit_mod3_stats(2)
    tv_27, chi2_27 = _unit_mod3_stats(3)

    return {
        "system": label,
        "a_val": a_val,
        "c_val": c_val,
        "b_len": b_len,
        "l_len": l_len,
        "surv_cnt": n_surv,
        "syr_eq_viols": syr_eq_viols,
        "headroom_viols": headroom_viols,
        "overshoot_viols": overshoot_viols,
        "mod3_lock_viols": mod3_lock_viols,
        "mod3_div_frac": mod3_div_frac,
        "mean_val": mean_a,
        "max_val": max_a,
        "lag1_corr": lag1_corr,
        "mean_tau_r": mean_tau,
        "mean_overshoot": mean_over,
        "max_overshoot": max_over,
        "min_log_margin": min_log_margin,
        "max_rel_def": max_rel_def,
        "tv_mod9": tv_9,
        "chi2_df_mod9": chi2_9,
        "tv_mod27": tv_27,
        "chi2_df_mod27": chi2_27,
    }


def syracuse_renewal_headroom_profile(max_bits: int = 14) -> Dict[str, object]:
    """Audit 3: Tao renewal stopping time `tau_R`, ballot-headroom valuation bounds, & `Z/3^K Z` mixing."""
    if max_bits < 6:
        raise ValueError("syracuse_renewal_headroom_profile requires max_bits >= 6")

    b_list = tuple(b for b in (6, 8, 10, 12, 14) if b <= max_bits)
    rows = tuple(_eval_syracuse_shell(b, 3, 1, "3x+1") for b in b_list)
    cmp_b = min(10, max_bits)
    sys_rows = dict((lbl, _eval_syracuse_shell(cmp_b, a_v, c_v, lbl)) for a_v, c_v, lbl in _SYSTEM_SPECS)

    all_rows = rows + tuple(sys_rows.values())
    syr_eq_viols = sum(int(r["syr_eq_viols"]) for r in all_rows)
    headroom_viols = sum(int(r["headroom_viols"]) for r in all_rows)
    overshoot_viols = sum(int(r["overshoot_viols"]) for r in all_rows)
    mod3_lock_viols = sum(int(r["mod3_lock_viols"]) for r in all_rows)
    f5_row = sys_rows["5x+1"]
    foil2_v3_sep = float(f5_row["mod3_div_frac"]) > 0.1
    _, foil2_cnt_sep = foil2_continuation_separation((6, 8))

    last_r = rows[-1]
    return {
        "syr_eq_viols": syr_eq_viols,
        "headroom_viols": headroom_viols,
        "overshoot_viols": overshoot_viols,
        "mod3_lock_viols": mod3_lock_viols,
        "foil2_v3_sep": foil2_v3_sep,
        "foil2_separated": foil2_v3_sep and foil2_cnt_sep,
        "rows": rows,
        "cmp_b": cmp_b,
        "sys_rows": sys_rows,
        "last_b": int(last_r["b_len"]),
        "last_surv": int(last_r["surv_cnt"]),
        "last_mean_val": float(last_r["mean_val"]),
        "last_max_val": int(last_r["max_val"]),
        "last_lag1_corr": float(last_r["lag1_corr"]),
        "last_mean_overshoot": float(last_r["mean_overshoot"]),
        "last_max_overshoot": int(last_r["max_overshoot"]),
        "last_min_log_margin": float(last_r["min_log_margin"]),
        "last_max_rel_def": float(last_r["max_rel_def"]),
        "last_tv_mod9": float(last_r["tv_mod9"]),
        "last_chi2_mod27": float(last_r["chi2_df_mod27"]),
        "f5_mod3_div_frac": float(f5_row["mod3_div_frac"]),
    }


@dataclass(frozen=True)
class MahlerIncidenceAnalyzer:
    """Immutable OOP facade over Mahler KKL, bipartite Schatten, & Syracuse renewal profiles."""

    kkl = staticmethod(mahler_kkl_influence_profile)
    incidence = staticmethod(bipartite_incidence_schatten_profile)
    syracuse = staticmethod(syracuse_renewal_headroom_profile)

__all__ = [
    "MahlerIncidenceAnalyzer",
    "bipartite_incidence_schatten_profile",
    "mahler_kkl_influence_profile",
    "syracuse_renewal_headroom_profile",
]

# APAF Bioinformatics | mahler_incidence_syracuse_ops.py | Approved | 2026-12-19