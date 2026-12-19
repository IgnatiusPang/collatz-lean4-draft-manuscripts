"""Haar/Zak phase-space, word-only Diophantine solution lattice, & LZ76/MI ops."""

from __future__ import annotations

from dataclasses import dataclass

from collections import Counter
from functools import reduce
from itertools import accumulate, chain
import math
import operator
from typing import Dict, Sequence, Tuple

from .fourier_2adic import exact_mu_table_ac, radix2_fft
from .grid2d import (
    LOG2_DIV_LOG3,
    LOG2_DIV_LOG5,
    foil2_continuation_separation,
    strict_ballot_words_exact,
)

from .math_primitives import (
    Lattice2DReducer,
    default_foil_map_specs as _foil_map_specs,
    shannon_entropy_counts as _shannon_entropy_counts,
)

def weighted_gauss_lagrange_2d(v1, v2, weight_sq):
    """Exact integer Gauss-Lagrange reduction in `<(x1,c1),(x2,c2)>_W = x1*x2 + W*c1*c2`."""
    return Lattice2DReducer(weight_sq=weight_sq).reduce(v1, v2)


_FOIL3_GHOST_CASES_B12: Tuple[Tuple[str, int, int, int], ...] = (
    ("foil3_p5_49", 49, 65, 12),
    ("foil3_p8_29", 29, 35, 12),
    ("foil3_ktop_m5", 1, 5, 12),
)






def lz76_phrase_parse(bits: str) -> Tuple[str, ...]:
    """Return exact Lempel-Ziv 1976 exhaustive phrase decomposition loop-free."""
    n_len = len(bits)
    if n_len == 0:
        return ()

    def _step(
        acc: Tuple[int, Tuple[str, ...], bool],
        _idx: int,
    ) -> Tuple[int, Tuple[str, ...], bool]:
        pos, phrases, done = acc
        if done or pos >= n_len:
            return (pos, phrases, True)
        rem = n_len - pos
        d_sel = next(
            filter(
                lambda d_val: bits[pos : pos + d_val] not in bits[: pos + d_val - 1],
                range(1, rem + 1),
            ),
            rem,
        )
        pos_nxt = pos + d_sel
        return (pos_nxt, phrases + (bits[pos:pos_nxt],), pos_nxt >= n_len)

    _, phrases_out, _ = next(
        filter(
            lambda st: st[2],
            accumulate(range(n_len + 1), _step, initial=(0, (), False)),
        ),
        (n_len, (bits,), True),
    )
    return phrases_out


def _zak_op_norm_sq(z_rows: Tuple[Tuple[complex, ...], ...], n_cols: int) -> float:
    """Return largest singular value squared `||Z||_op^2` via `O(M*N)` rectangular power iteration."""
    m_rows = len(z_rows)
    if m_rows == 0 or n_cols == 0:
        return 0.0
    def _col_vec(v_idx: int) -> Tuple[complex, ...]:
        return tuple(z_rows[u_idx][v_idx].conjugate() for u_idx in range(m_rows))

    z_cols = tuple(map(_col_vec, range(n_cols)))
    v_init = tuple(complex(1.0 / math.sqrt(float(n_cols)), 0.0) for _ in range(n_cols))

    def _power_step(
        acc: Tuple[Tuple[complex, ...], float],
        _it: int,
    ) -> Tuple[Tuple[complex, ...], float]:
        vec, _ = acc
        w_vec = tuple(sum(map(operator.mul, row, vec)) for row in z_rows)
        u_vec = tuple(sum(map(operator.mul, col, w_vec)) for col in z_cols)
        u_norm = math.sqrt(sum((z.real * z.real + z.imag * z.imag) for z in u_vec))
        if u_norm <= 1e-30:
            return (vec, 0.0)
        inv_u = 1.0 / u_norm
        v_nxt = tuple(z * inv_u for z in u_vec)
        return (v_nxt, u_norm)

    _, sig_sq = reduce(_power_step, range(24), (v_init, 0.0))
    return sig_sq


def _haar_tree_levels(
    nu_vec: Tuple[float, ...],
    b_len: int,
) -> Tuple[Tuple[Tuple[float, ...], ...], Tuple[Tuple[float, ...], ...]]:
    """Build exact bottom-up Haar box probabilities `P_0..P_B` and differences `d_0..d_{B-1}`."""
    def _step(
        acc: Tuple[Tuple[Tuple[float, ...], ...], Tuple[Tuple[float, ...], ...]],
        _j: int,
    ) -> Tuple[Tuple[Tuple[float, ...], ...], Tuple[Tuple[float, ...], ...]]:
        p_rev, d_rev = acc
        cur = p_rev[-1]
        half = len(cur) >> 1
        p_up = tuple(cur[2 * idx] + cur[2 * idx + 1] for idx in range(half))
        d_up = tuple(cur[2 * idx] - cur[2 * idx + 1] for idx in range(half))
        return (p_rev + (p_up,), d_rev + (d_up,))

    p_rev_out, d_rev_out = reduce(_step, range(b_len), ((nu_vec,), ()))
    return (p_rev_out[::-1], d_rev_out[::-1])


def _eval_haar_zak_measure(
    nu_pos: Tuple[float, ...],
    b_len: int,
    k_val: int,
    label: str,
) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Audit Haar martingale Besov telescoping and balanced Zak phase-space on `nu_pos/nu_neg`."""
    mod_n = 1 << b_len
    mask_n = mod_n - 1
    nu_neg = tuple(nu_pos[(-x_v) & mask_n] for x_v in range(mod_n))

    p_pos, d_pos = _haar_tree_levels(nu_pos, b_len)
    p_neg, d_neg = _haar_tree_levels(nu_neg, b_len)

    scale_energies = tuple(
        float(1 << j_val) * sum(map(lambda dv: dv * dv, d_pos[j_val]))
        for j_val in range(b_len)
    )
    tot_haar_e = sum(scale_energies)
    l2_excess = float(mod_n) * sum(pv * pv for pv in nu_pos) - 1.0
    haar_parseval_viols = 1 if abs(tot_haar_e - l2_excess) > 1e-8 * max(1.0, abs(l2_excess)) else 0
    haar_top_share = scale_energies[-1] / max(1e-18, tot_haar_e)

    def _dd_level(j_val: int) -> Tuple[float, ...]:
        return tuple(dp - dn for dp, dn in zip(d_pos[j_val], d_neg[j_val]))

    dd_levels = tuple(map(_dd_level, range(b_len)))

    def _box_telescope_bad(b_idx: int) -> int:
        def _term_pos(j_val: int) -> float:
            bit_j = (b_idx >> (k_val - 1 - j_val)) & 1
            sig_j = 1.0 if bit_j == 0 else -1.0
            return sig_j * float(1 << j_val) * d_pos[j_val][b_idx >> (k_val - j_val)]

        def _term_sgn(j_val: int) -> float:
            bit_j = (b_idx >> (k_val - 1 - j_val)) & 1
            sig_j = 1.0 if bit_j == 0 else -1.0
            return sig_j * float(1 << j_val) * dd_levels[j_val][b_idx >> (k_val - j_val)]

        lhs_pos = float(1 << k_val) * p_pos[k_val][b_idx] - 1.0
        rhs_pos = sum(map(_term_pos, range(k_val)))
        lhs_sgn = float(1 << k_val) * (p_pos[k_val][b_idx] - p_neg[k_val][b_idx])
        rhs_sgn = sum(map(_term_sgn, range(k_val)))
        if abs(lhs_pos - rhs_pos) > 1e-9 or abs(lhs_sgn - rhs_sgn) > 1e-9:
            return 1
        return 0

    haar_telescope_viols = sum(map(_box_telescope_bad, range(1 << k_val)))
    besov_maj = sum(
        float(1 << j_val) * max(map(abs, d_pos[j_val]))
        for j_val in range(k_val)
    )
    raw_box_max = max(abs(float(1 << k_val) * pv - 1.0) for pv in p_pos[k_val])
    sgn_besov_maj = sum(
        float(1 << j_val) * max(map(abs, dd_levels[j_val]))
        for j_val in range(k_val)
    )
    sgn_box_max = max(
        abs(float(1 << k_val) * (pp - pn))
        for pp, pn in zip(p_pos[k_val], p_neg[k_val])
    )
    haar_besov_maj_viols = 1 if (
        raw_box_max > besov_maj + 1e-9 or sgn_box_max > sgn_besov_maj + 1e-9
    ) else 0

    # Discrete Zak transform at balanced scale j = B // 2.
    j_zak = b_len >> 1
    m_rows = 1 << j_zak
    n_cols = 1 << (b_len - j_zak)

    def _zak_row(f_vec: Tuple[float, ...], u_idx: int) -> Tuple[complex, ...]:
        return radix2_fft(tuple(complex(f_vec[u_idx + m_idx * m_rows], 0.0) for m_idx in range(n_cols)))

    z_pos = tuple(map(lambda u_idx: _zak_row(nu_pos, u_idx), range(m_rows)))
    z_neg = tuple(map(lambda u_idx: _zak_row(nu_neg, u_idx), range(m_rows)))

    sum_z2 = sum((val.real * val.real + val.imag * val.imag) for val in chain.from_iterable(z_pos))
    f2_sum = sum(pv * pv for pv in nu_pos)
    zak_plancherel_viols = 1 if abs(sum_z2 - float(n_cols) * f2_sum) > 1e-9 else 0

    # Exact Foil 1a Zak reflection law:
    # Z_neg[0][v] == conj(Z_pos[0][v]), and
    # Z_neg[u][v] == exp(-2*pi*i * v / N) * conj(Z_pos[M - u][v]) for 1 <= u < M.
    neg_unit_phases = tuple(
        complex(math.cos(2.0 * math.pi * float(v_idx) / float(n_cols)),
                -math.sin(2.0 * math.pi * float(v_idx) / float(n_cols)))
        for v_idx in range(n_cols)
    )

    def _refl_row_err(u_idx: int) -> int:
        if u_idx == 0:
            errs = sum(
                1
                for v_idx in range(n_cols)
                if abs(z_neg[0][v_idx] - z_pos[0][v_idx].conjugate()) > 1e-9
            )
            return errs
        u_mir = m_rows - u_idx
        return sum(
            1
            for v_idx in range(n_cols)
            if abs(z_neg[u_idx][v_idx] - neg_unit_phases[v_idx] * z_pos[u_mir][v_idx].conjugate()) > 1e-9
        )

    zak_f1a_refl_viols = sum(map(_refl_row_err, range(m_rows)))

    # Exact Zak-Fourier Poisson summation: sum_{k=0}^{M-1} f_hat[v + k*N] == M * Z_pos[0][v].
    f_hat = radix2_fft(tuple(complex(pv, 0.0) for pv in nu_pos))

    def _poisson_bad(v_idx: int) -> int:
        lhs = sum(f_hat[v_idx + k_idx * n_cols] for k_idx in range(m_rows))
        rhs = float(m_rows) * z_pos[0][v_idx]
        return 1 if abs(lhs - rhs) > 1e-9 else 0

    zak_poisson_viols = sum(map(_poisson_bad, range(n_cols)))

    # Normalized Zak coherence & stable rank.
    rms_z = math.sqrt(max(1e-30, sum_z2 / float(mod_n)))
    max_z = max(map(abs, chain.from_iterable(z_pos)))
    zak_coh = max_z / rms_z
    op_sq_pos = _zak_op_norm_sq(z_pos, n_cols)
    zak_srank = sum_z2 / max(1e-30, op_sq_pos)

    def _row_diff(pair: Tuple[Tuple[complex, ...], Tuple[complex, ...]]) -> Tuple[complex, ...]:
        rp, rn = pair
        return tuple(zp - zn for zp, zn in zip(rp, rn))

    z_sgn = tuple(map(_row_diff, zip(z_pos, z_neg)))
    sum_zsgn2 = sum((val.real * val.real + val.imag * val.imag) for val in chain.from_iterable(z_sgn))
    op_sq_sgn = _zak_op_norm_sq(z_sgn, n_cols)
    sgn_zak_srank = (sum_zsgn2 / max(1e-30, op_sq_sgn)) if op_sq_sgn > 1e-24 else 0.0

    row: Dict[str, object] = {
        "regime": label,
        "b": b_len,
        "k": k_val,
        "j_zak": j_zak,
        "haar_top_share": round(haar_top_share, 5),
        "besov_maj": round(besov_maj, 5),
        "raw_box_max": round(raw_box_max, 5),
        "sgn_besov_maj": round(sgn_besov_maj, 5),
        "sgn_box_max": round(sgn_box_max, 5),
        "zak_coh": round(zak_coh, 4),
        "zak_srank": round(zak_srank, 4),
        "sgn_zak_srank": round(sgn_zak_srank, 4),
    }
    viols = {
        "haar_parseval_viols": haar_parseval_viols,
        "haar_telescope_viols": haar_telescope_viols,
        "haar_besov_maj_viols": haar_besov_maj_viols,
        "zak_plancherel_viols": zak_plancherel_viols,
        "zak_f1a_refl_viols": zak_f1a_refl_viols,
        "zak_poisson_viols": zak_poisson_viols,
    }
    return (row, viols)


def _eval_cramer_haar_zak(
    b_len: int,
    k_val: int,
    p_val: float,
    a_val: int,
    label: str,
) -> Tuple[Dict[str, object], Dict[str, int]]:
    mu_pos = exact_mu_table_ac(b_len, p_val, a_val, 1)
    inv_n = 1.0 / float(1 << b_len)
    nu_pos = tuple(max(0.0, z.real * inv_n) for z in radix2_fft(mu_pos))
    return _eval_haar_zak_measure(nu_pos, b_len, k_val, label)


def _eval_ballot_haar_zak(b_len: int, k_val: int) -> Tuple[Dict[str, object], Dict[str, int]]:
    words = strict_ballot_words_exact(b_len)
    mod_n = 1 << b_len
    inv_n = 1.0 / float(max(1, len(words)))

    def _accum(buf: list, item: Tuple[int, int, int]) -> list:
        buf[item[2]] += inv_n
        return buf

    nu_pos = tuple(reduce(_accum, words, [0.0] * mod_n))
    return _eval_haar_zak_measure(nu_pos, b_len, k_val, "ballot_3x+1")


def haar_zak_phasespace_profile(
    max_bits: int = 14,
    max_ballot_bits: int = 12,
    foil_bit: int = 12,
) -> Dict[str, object]:
    """Audit Haar martingale Besov telescoping and balanced Zak phase-space across regimes."""
    b_vals = tuple(range(6, max(6, max_bits) + 1, 2))
    bal_vals = tuple(range(6, max(6, max_ballot_bits) + 1, 2))
    f5_bits = tuple(sorted(set((min(10, foil_bit), foil_bit))))

    cram_b2 = tuple(_eval_cramer_haar_zak(b_v, b_v - 2, LOG2_DIV_LOG3, 3, "cramer_b2") for b_v in b_vals)
    cram_half = tuple(_eval_cramer_haar_zak(b_v, max(1, b_v // 2), LOG2_DIV_LOG3, 3, "cramer_half") for b_v in b_vals)
    bal_b2 = tuple(_eval_ballot_haar_zak(b_v, b_v - 2) for b_v in bal_vals)
    f5_pairs = tuple(_eval_cramer_haar_zak(b_v, b_v - 2, LOG2_DIV_LOG5, 5, "cramer_5x+1") for b_v in f5_bits)

    all_viols = (
        tuple(p[1] for p in cram_b2)
        + tuple(p[1] for p in cram_half)
        + tuple(p[1] for p in bal_b2)
        + tuple(p[1] for p in f5_pairs)
    )
    _sep_rows, foil2_sep = foil2_continuation_separation()

    cram_b2_rows = tuple(p[0] for p in cram_b2)
    cram_half_rows = tuple(p[0] for p in cram_half)
    bal_b2_rows = tuple(p[0] for p in bal_b2)
    f5_rows = tuple(p[0] for p in f5_pairs)
    last_cram = cram_b2_rows[-1]
    last_half = cram_half_rows[-1]
    last_bal = bal_b2_rows[-1]

    return {
        "haar_parseval_viols": sum(v["haar_parseval_viols"] for v in all_viols),
        "haar_telescope_viols": sum(v["haar_telescope_viols"] for v in all_viols),
        "haar_besov_maj_viols": sum(v["haar_besov_maj_viols"] for v in all_viols),
        "zak_plancherel_viols": sum(v["zak_plancherel_viols"] for v in all_viols),
        "zak_f1a_refl_viols": sum(v["zak_f1a_refl_viols"] for v in all_viols),
        "zak_poisson_viols": sum(v["zak_poisson_viols"] for v in all_viols),
        "foil2_separated": foil2_sep,
        "last_b": last_cram["b"],
        "last_k": last_cram["k"],
        "last_haar_top_share": last_cram["haar_top_share"],
        "last_besov_maj": last_cram["besov_maj"],
        "last_raw_box_max": last_cram["raw_box_max"],
        "last_sgn_besov_maj": last_cram["sgn_besov_maj"],
        "last_sgn_box_max": last_cram["sgn_box_max"],
        "last_zak_coh": last_cram["zak_coh"],
        "last_zak_srank": last_cram["zak_srank"],
        "last_sgn_zak_srank": last_cram["sgn_zak_srank"],
        "half_besov_maj": last_half["besov_maj"],
        "half_raw_box_max": last_half["raw_box_max"],
        "bal_besov_maj": last_bal["besov_maj"],
        "bal_raw_box_max": last_bal["raw_box_max"],
        "bal_sgn_besov_maj": last_bal["sgn_besov_maj"],
        "bal_zak_srank": last_bal["zak_srank"],
        "cram_b2_rows": cram_b2_rows,
        "cram_half_rows": cram_half_rows,
        "bal_b2_rows": bal_b2_rows,
        "f5_rows": f5_rows,
    }


def _trace_strict_ballot_mc(
    x0: int,
    a_val: int,
    c_val: int,
    horizon_l: int,
    t_max: int,
    lo_floor: int,
) -> Optional[Tuple[Tuple[int, ...], Tuple[int, ...], int]]:
    """Trace strict-ballot survivor `x0` through `t_max` with short-circuit early exit."""
    def _step(
        acc: Tuple[bool, int, Tuple[int, ...], Tuple[int, ...], int, int, int, int],
        t_idx: int,
    ) -> Tuple[bool, int, Tuple[int, ...], Tuple[int, ...], int, int, int, int]:
        ok, x_cur, ms, cs, m_cur, c_cur, mask_cur, step_cnt = acc
        if not ok:
            return acc
        if (x_cur & 1) == 1:
            m_nxt = m_cur + 1
            c_nxt = a_val * c_cur + (1 << t_idx)
            x_nxt = (a_val * x_cur + c_val) >> 1
            mask_nxt = mask_cur | (1 << t_idx)
        else:
            m_nxt = m_cur
            c_nxt = c_cur
            x_nxt = x_cur >> 1
            mask_nxt = mask_cur
        t_nxt = t_idx + 1
        pow2_nxt = 1 << t_nxt
        if t_nxt <= horizon_l and ((a_val ** m_nxt) <= pow2_nxt or x_nxt < lo_floor):
            return (False, x_nxt, ms, cs, m_nxt, c_nxt, mask_nxt, t_nxt)
        return (True, x_nxt, ms + (m_nxt,), cs + (c_nxt,), m_nxt, c_nxt, mask_nxt, t_nxt)

    ok_out, _x, ms_out, cs_out, _, _, mask_out, _ = next(
        filter(
            lambda st: (not st[0]) or (st[7] >= t_max),
            accumulate(range(t_max), _step, initial=(True, x0, (0,), (0,), 0, 0, 0, 0)),
        ),
        (False, x0, (0,), (0,), 0, 0, 0, 0),
    )
    if not ok_out:
        return None
    return (ms_out, cs_out, mask_out)


def _eval_word_lattice_system(
    b_len: int,
    a_val: int,
    c_val: int,
    label: str,
    lo_seed: int,
    hi_seed: int,
    lo_floor: int,
) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Audit parameter-free word-only weighted `(x0, c)` solution lattice on survivors."""
    horizon_l = 2 * b_len
    t_early = b_len + 4
    t_ext = max(horizon_l, 2 * b_len + 4)
    weight_sq = 1 << (2 * b_len)
    first_odd = lo_seed if (lo_seed & 1) == 1 else (lo_seed + 1)
    is_target_unit = (c_val == 1) and (lo_seed == (1 << b_len))
    t_check_list = (
        tuple(range(t_early, horizon_l + 1)) + (t_ext,)
        if is_target_unit
        else (t_early, horizon_l, t_ext)
    )
    lo_b = 1 << b_len
    hi_b = 1 << (b_len + 1)

    def _eval_seed(
        acc: Tuple[int, int, int, int, int, int, int, int, int, float, float],
        x0: int,
    ) -> Tuple[int, int, int, int, int, int, int, int, int, float, float]:
        (
            dv, cv, mv, ev, iv,
            surv_cnt, lock_early_cnt, q1_lock_cnt, c_rec_cnt, sum_lam1_sq, sum_gap_2b,
        ) = acc
        traced = _trace_strict_ballot_mc(x0, a_val, c_val, horizon_l, t_ext, lo_floor)
        if traced is None:
            return acc
        ms, cs, _mask = traced

        def _reduce_at(t_val: int) -> Tuple[Tuple[int, int], Tuple[int, int], int, int, int]:
            mod_t = 1 << t_val
            mask_t = mod_t - 1
            m_t = ms[t_val]
            c_t = cs[t_val]
            pow_am = pow(a_val, m_t, mod_t)
            inv_am = pow(pow_am, -1, mod_t)
            r_unit = (-c_t * inv_am) & mask_t
            b1, b2 = weighted_gauss_lagrange_2d((mod_t, 0), (r_unit, 1), weight_sq)
            det_raw = abs(b1[0] * b2[1] - b1[1] * b2[0])
            d_bad = 0 if det_raw == mod_t else 1
            c1_ok = ((pow_am * b1[0] + c_t * b1[1]) & mask_t) == 0
            c2_ok = ((pow_am * b2[0] + c_t * b2[1]) & mask_t) == 0
            cx_ok = ((pow_am * x0 + c_val * c_t) & mask_t) == 0
            c_bad = 0 if (c1_ok and c2_ok and cx_ok) else 1
            n1_sq = b1[0] * b1[0] + weight_sq * b1[1] * b1[1]
            n2_sq = b2[0] * b2[0] + weight_sq * b2[1] * b2[1]
            lam1_sq = float(n1_sq) / float(weight_sq)
            lam2_sq = float(n2_sq) / float(weight_sq)
            det_w = float(1 << (t_val - b_len))
            mink_bad = 0 if (
                lam1_sq <= (2.0 / math.sqrt(3.0)) * det_w + 1e-7
                and (lam1_sq * lam2_sq) >= (det_w * det_w) * (1.0 - 1e-9)
            ) else 1
            return (b1, b2, d_bad, c_bad, mink_bad)

        res_map = dict((t_v, _reduce_at(t_v)) for t_v in t_check_list)
        d_add = sum(v[2] for v in res_map.values())
        c_add = sum(v[3] for v in res_map.values())
        m_add = sum(v[4] for v in res_map.values())

        b1_early = res_map[t_early][0]
        is_q1_unit_early = (
            abs(b1_early[1]) == 1
            and (b1_early[0] * b1_early[1]) > 0
            and lo_b <= abs(b1_early[0]) < hi_b
            and (b1_early[0] * b1_early[0] + weight_sq * b1_early[1] * b1_early[1]) < 5 * weight_sq
        )
        e_add = 0
        i_add = 0
        if is_target_unit:
            if not (is_q1_unit_early and (b1_early[0] * b1_early[1]) == x0):
                e_add = 1
            i_add = sum(
                1
                for t_v in range(t_early, horizon_l + 1)
                if not (abs(res_map[t_v][0][1]) == 1 and (res_map[t_v][0][0] * res_map[t_v][0][1]) == x0)
            )

        b1_2b, b2_2b, _, _, _ = res_map[horizon_l]
        n1_2b = b1_2b[0] * b1_2b[0] + weight_sq * b1_2b[1] * b1_2b[1]
        n2_2b = b2_2b[0] * b2_2b[0] + weight_sq * b2_2b[1] * b2_2b[1]
        lam1_sq_2b = float(n1_2b) / float(weight_sq)
        gap_2b = 0.5 * math.log2(float(max(1, n2_2b)) / float(max(1, n1_2b)))

        b1_ext = res_map[t_ext][0]
        is_q1_unit_ext = (
            abs(b1_ext[1]) == 1
            and (b1_ext[0] * b1_ext[1]) > 0
            and lo_b <= abs(b1_ext[0]) < hi_b
            and (b1_ext[0] * b1_ext[0] + weight_sq * b1_ext[1] * b1_ext[1]) < 5 * weight_sq
        )
        is_c_rec = abs(b1_ext[1]) == abs(c_val) and (b1_ext[0] * b1_ext[1] * c_val) > 0

        return (
            dv + d_add, cv + c_add, mv + m_add, ev + e_add, iv + i_add,
            surv_cnt + 1,
            lock_early_cnt + (1 if is_q1_unit_early else 0),
            q1_lock_cnt + (1 if is_q1_unit_ext else 0),
            c_rec_cnt + (1 if is_c_rec else 0),
            sum_lam1_sq + lam1_sq_2b,
            sum_gap_2b + gap_2b,
        )

    (
        det_v, cong_v, mink_v, early_v, idx2_v,
        surv_cnt, lock_early_cnt, q1_lock_cnt, c_rec_cnt, sum_lam1_sq, sum_gap_2b,
    ) = reduce(_eval_seed, range(first_odd, hi_seed, 2), (0, 0, 0, 0, 0, 0, 0, 0, 0, 0.0, 0.0))

    denom = float(max(1, surv_cnt))
    row: Dict[str, object] = {
        "system": label,
        "b": b_len,
        "surv": surv_cnt,
        "mean_lam1_sq_2b": round(sum_lam1_sq / denom, 4),
        "mean_hermite_gap_2b": round(sum_gap_2b / denom, 4),
        "early_lock_b4_frac": round(float(lock_early_cnt) / denom, 4),
        "q1_unit_lock_frac": round(float(q1_lock_cnt) / denom, 4),
        "c_recover_frac": round(float(c_rec_cnt) / denom, 4),
    }
    viols = {
        "det_viols": det_v,
        "cong_viols": cong_v,
        "mink_viols": mink_v,
        "early_lock_viols": early_v,
        "index2_step_viols": idx2_v,
    }
    return (row, viols)


def _uniform_ballot_lattice_density(b_len: int) -> Tuple[int, float, float]:
    """Measure uniform strict-ballot `C_{2B}` word Q1/Q4 unit target-shell density."""
    words = strict_ballot_words_exact(2 * b_len)
    if not words:
        return (b_len, 0.0, 0.0)
    mod_2b = 1 << (2 * b_len)
    w_sq = 1 << (2 * b_len)
    lo_b = 1 << b_len
    hi_b = 1 << (b_len + 1)

    def _classify(item: Tuple[int, int, int]) -> Tuple[int, int]:
        _m, _c_w, r_unit = item
        b1, _ = weighted_gauss_lagrange_2d((mod_2b, 0), (r_unit, 1), w_sq)
        if abs(b1[1]) != 1 or not (lo_b <= abs(b1[0]) < hi_b):
            return (0, 0)
        if (b1[0] * b1[1]) > 0:
            return (1, 0)
        return (0, 1)

    pairs = tuple(map(_classify, words))
    tot = float(len(words))
    return (
        b_len,
        round(float(sum(p[0] for p in pairs)) / tot, 5),
        round(float(sum(p[1] for p in pairs)) / tot, 5),
    )


def word_solution_lattice_profile(
    max_bits: int = 14,
    foil_bit: int = 12,
    scan_uniform_b: Tuple[int, ...] = (4, 6),
) -> Dict[str, object]:
    """Audit parameter-free word-only weighted `(x0, c)` Diophantine solution lattices."""
    b_vals = tuple(range(4, max(4, max_bits) + 1, 2))
    b_pairs = tuple(
        _eval_word_lattice_system(b_v, 3, 1, "3x+1", 1 << b_v, 1 << (b_v + 1), 1 << b_v)
        for b_v in b_vals
    )
    map_specs = _foil_map_specs(foil_bit, 1 << foil_bit)
    map_pairs = tuple(
        _eval_word_lattice_system(foil_bit, a_v, c_v, lbl, lo_s, hi_s, sh_thr)
        for a_v, c_v, lbl, lo_s, hi_s, sh_thr in map_specs
    )

    def _eval_ghost(spec: Tuple[str, int, int, int]) -> Tuple[str, int, int, bool]:
        g_name, d_den, c_num, g_b = spec
        t_chk = 2 * g_b + 4
        mod_chk = 1 << t_chk
        w_sq = 1 << (2 * g_b)
        r_unit = (-c_num * pow(d_den, -1, mod_chk)) & (mod_chk - 1)
        b1, _ = weighted_gauss_lagrange_2d((mod_chk, 0), (r_unit, 1), w_sq)
        in_q1_target = (
            abs(b1[1]) == 1
            and (b1[0] * b1[1]) > 0
            and (1 << g_b) <= abs(b1[0]) < (1 << (g_b + 1))
        )
        return (g_name, b1[0], b1[1], not in_q1_target)

    ghost_rows = tuple(map(_eval_ghost, _FOIL3_GHOST_CASES_B12))
    ghost_sep_frac = float(sum(1 for g in ghost_rows if g[3])) / float(len(ghost_rows))
    unif_rows = tuple(map(_uniform_ballot_lattice_density, scan_uniform_b))

    all_viols = tuple(p[1] for p in b_pairs) + tuple(p[1] for p in map_pairs)
    b_rows = tuple(p[0] for p in b_pairs)
    map_rows = tuple(p[0] for p in map_pairs)
    last_b = b_rows[-1]
    return {
        "det_viols": sum(v["det_viols"] for v in all_viols),
        "cong_viols": sum(v["cong_viols"] for v in all_viols),
        "mink_viols": sum(v["mink_viols"] for v in all_viols),
        "early_lock_viols": sum(v["early_lock_viols"] for v in all_viols),
        "index2_step_viols": sum(v["index2_step_viols"] for v in all_viols),
        "foil_bit": foil_bit,
        "last_b": last_b["b"],
        "last_surv": last_b["surv"],
        "last_mean_lam1_sq_2b": last_b["mean_lam1_sq_2b"],
        "last_mean_hermite_gap_2b": last_b["mean_hermite_gap_2b"],
        "last_early_lock_b4_frac": last_b["early_lock_b4_frac"],
        "last_q1_unit_lock_frac": last_b["q1_unit_lock_frac"],
        "foil3_ghost_sep_frac": ghost_sep_frac,
        "uniform_lattice_dens": unif_rows,
        "ghost_rows": ghost_rows,
        "b_rows": b_rows,
        "map_rows": map_rows,
    }




def _pair_mi(pairs: Sequence[Tuple[object, object]]) -> Tuple[float, float, float, float, float]:
    """Return `(H_X, H_Y, H_XY, I_XY, H_X_given_Y)` in bits for sample pairs."""
    cx = Counter(p[0] for p in pairs)
    cy = Counter(p[1] for p in pairs)
    cxy = Counter(pairs)
    hx = _shannon_entropy_counts(cx)
    hy = _shannon_entropy_counts(cy)
    hxy = _shannon_entropy_counts(cxy)
    ixy = hx + hy - hxy
    hx_given_y = hxy - hy
    return (hx, hy, hxy, ixy, hx_given_y)


def _block_entropy_rate(words: Sequence[str], k_blk: int) -> float:
    """Compute normalised `k`-block Shannon entropy `H_k / k` over all sliding windows."""
    if not words:
        return 0.0

    def _win_k(w_str: str) -> Tuple[str, ...]:
        return tuple(w_str[i : i + k_blk] for i in range(len(w_str) - k_blk + 1))

    counts = Counter(chain.from_iterable(map(_win_k, words)))
    return _shannon_entropy_counts(counts) / float(k_blk)


def _eval_word_mi_lz_system(
    b_len: int,
    a_val: int,
    c_val: int,
    label: str,
    lo_seed: int,
    hi_seed: int,
    lo_floor: int,
) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Audit prefix/suffix MI, LZ76 complexity, and MSB headroom channel on survivors."""
    horizon_l = 2 * b_len
    first_odd = lo_seed if (lo_seed & 1) == 1 else (lo_seed + 1)
    scale_base = lo_seed
    span_seed = max(1, hi_seed - lo_seed)

    def _collect(
        acc: Tuple[Tuple[Tuple[str, str, str, int, int, str, int], ...], int, int],
        x0: int,
    ) -> Tuple[Tuple[Tuple[str, str, str, int, int, str, int], ...], int, int]:
        rows, lz_bad_acc, floor_bad_acc = acc
        traced = _trace_strict_ballot_mc(x0, a_val, c_val, horizon_l, horizon_l, lo_floor)
        if traced is None:
            return acc
        ms, _cs, mask = traced
        w_str = "".join("1" if ((mask >> idx) & 1) else "0" for idx in range(horizon_l))
        phrases = lz76_phrase_parse(w_str)
        recon_bad = 0 if ("".join(phrases) == w_str and len(phrases) >= 1) else 1

        def _non_term_bad(p_idx: int) -> int:
            prefix_end = sum(len(p) for p in phrases[: p_idx + 1])
            cur_p = phrases[p_idx]
            return 0 if (cur_p not in w_str[: prefix_end - 1]) else 1

        novel_bad = sum(map(_non_term_bad, range(max(0, len(phrases) - 1))))
        q_msb = min(3, max(0, ((x0 - scale_base) * 4) // span_seed))
        lsb2 = (x0 >> 1) & 3
        item = (
            w_str,
            w_str[:b_len],
            w_str[b_len:],
            ms[horizon_l],
            q_msb,
            w_str[b_len : b_len + 4],
            lsb2,
        )
        # Recompute minimum state in one fast check? already ensured x_nxt >= lo_floor at every t.
        floor_bad = 1 if x0 < lo_floor else 0
        return (rows + (item,), lz_bad_acc + recon_bad + novel_bad, floor_bad_acc + floor_bad)

    items, lz_bad, floor_bad = reduce(_collect, range(first_odd, hi_seed, 2), ((), 0, 0))
    surv_cnt = len(items)
    if surv_cnt == 0:
        row_empty: Dict[str, object] = {
            "system": label, "b": b_len, "surv": 0,
            "h_w1": 0.0, "h_w2": 0.0, "i_w1_w2": 0.0, "h_w1_given_w2": 0.0,
            "w2_uniq_frac": 0.0, "mean_lz_norm": 0.0, "min_lz_phrases": 0, "max_lz_phrases": 0,
            "h1": 0.0, "h4": 0.0, "hi_lo_msb_ratio": 0.0,
            "mi_msb2_mL": 0.0, "mi_msb2_wB4": 0.0, "mi_lsb2_wB4": 0.0,
        }
        return (row_empty, {"prefix_bijection_viols": 0, "info_id_viols": 0, "lz76_recon_viols": 0, "msb_bin_sum_viols": 0})

    distinct_w1 = len(set(it[1] for it in items))
    distinct_w2 = len(set(it[2] for it in items))
    h_w1, h_w2, h_w12, i_w1_w2, h_w1_given_w2 = _pair_mi(tuple((it[1], it[2]) for it in items))
    h_w2_given_w1 = h_w12 - h_w1
    bij_bad = 0 if (distinct_w1 == surv_cnt and abs(h_w2_given_w1) < 1e-10) else 1

    _, _, h_ml_j, mi_msb2_ml, _ = _pair_mi(tuple((it[4], it[3]) for it in items))
    _, _, h_wb4_j, mi_msb2_wb4, _ = _pair_mi(tuple((it[4], it[5]) for it in items))
    _, _, h_lsb_j, mi_lsb2_wb4, _ = _pair_mi(tuple((it[6], it[5]) for it in items))

    info_bad = 0
    if (
        i_w1_w2 < -1e-9
        or h_w1_given_w2 < -1e-9
        or abs((h_w12 - h_w2) - h_w1_given_w2) > 1e-9
        or abs(i_w1_w2 - h_w2) > 1e-9
        or mi_msb2_ml < -1e-9
        or mi_msb2_wb4 < -1e-9
        or mi_lsb2_wb4 < -1e-9
        or h_ml_j < -1e-9
        or h_wb4_j < -1e-9
        or h_lsb_j < -1e-9
    ):
        info_bad = 1

    lz_counts = tuple(len(lz76_phrase_parse(it[0])) for it in items)
    lz_scale = math.log2(float(max(2, horizon_l))) / float(horizon_l)
    mean_lz_norm = (float(sum(lz_counts)) / float(surv_cnt)) * lz_scale

    words_all = tuple(it[0] for it in items)
    h1_rate = _block_entropy_rate(words_all, 1)
    h4_rate = _block_entropy_rate(words_all, 4)

    msb_bins = Counter(it[4] for it in items)
    msb_sum_bad = 0 if sum(msb_bins.values()) == surv_cnt else 1
    lo_half = msb_bins.get(0, 0) + msb_bins.get(1, 0)
    hi_half = msb_bins.get(2, 0) + msb_bins.get(3, 0)
    hi_lo_ratio = float(hi_half) / float(max(1, lo_half))

    row: Dict[str, object] = {
        "system": label,
        "b": b_len,
        "surv": surv_cnt,
        "h_w1": round(h_w1, 4),
        "h_w2": round(h_w2, 4),
        "i_w1_w2": round(i_w1_w2, 4),
        "h_w1_given_w2": round(h_w1_given_w2, 4),
        "w2_uniq_frac": round(float(distinct_w2) / float(surv_cnt), 4),
        "mean_lz_norm": round(mean_lz_norm, 4),
        "min_lz_phrases": min(lz_counts),
        "max_lz_phrases": max(lz_counts),
        "h1": round(h1_rate, 4),
        "h4": round(h4_rate, 4),
        "hi_lo_msb_ratio": round(hi_lo_ratio, 4),
        "mi_msb2_mL": round(mi_msb2_ml, 4),
        "mi_msb2_wB4": round(mi_msb2_wb4, 4),
        "mi_lsb2_wB4": round(mi_lsb2_wb4, 4),
    }
    viols = {
        "prefix_bijection_viols": bij_bad,
        "info_id_viols": info_bad,
        "lz76_recon_viols": lz_bad,
        "msb_bin_sum_viols": msb_sum_bad + floor_bad,
    }
    return (row, viols)


def word_mutual_info_lz_profile(
    max_bits: int = 14,
    foil_bit: int = 12,
    compare_uniform_b: int = 6,
) -> Dict[str, object]:
    """Audit prefix/suffix mutual information, LZ76 phrase complexity, & MSB headroom channel."""
    b_vals = tuple(range(6, max(6, max_bits) + 1, 2))
    b_pairs = tuple(
        _eval_word_mi_lz_system(b_v, 3, 1, "3x+1", 1 << b_v, 1 << (b_v + 1), 1 << b_v)
        for b_v in b_vals
    )
    map_specs = _foil_map_specs(foil_bit, 1 << foil_bit)
    map_pairs = tuple(
        _eval_word_mi_lz_system(foil_bit, a_v, c_v, lbl, lo_s, hi_s, sh_thr)
        for a_v, c_v, lbl, lo_s, hi_s, sh_thr in map_specs
    )

    unif_words = strict_ballot_words_exact(2 * compare_uniform_b)
    unif_len = 2 * compare_uniform_b
    mod_u = 1 << unif_len

    def _word_bits_from_zb(z_b: int) -> str:
        def _st(acc: Tuple[int, str], _i: int) -> Tuple[int, str]:
            x_c, s_c = acc
            if (x_c & 1) == 1:
                return ((3 * x_c + 1) >> 1, s_c + "1")
            return (x_c >> 1, s_c + "0")

        return reduce(_st, range(unif_len), (z_b + mod_u, ""))[1]

    unif_str_list = tuple(_word_bits_from_zb(it[2]) for it in unif_words)
    unif_lz_scale = math.log2(float(max(2, unif_len))) / float(unif_len)
    unif_lz_norm = (
        float(sum(len(lz76_phrase_parse(ws)) for ws in unif_str_list)) / float(max(1, len(unif_str_list)))
    ) * unif_lz_scale
    unif_h1 = _block_entropy_rate(unif_str_list, 1)
    unif_h4 = _block_entropy_rate(unif_str_list, 4)

    all_viols = tuple(p[1] for p in b_pairs) + tuple(p[1] for p in map_pairs)
    b_rows = tuple(p[0] for p in b_pairs)
    map_rows = tuple(p[0] for p in map_pairs)
    last_b = b_rows[-1]
    return {
        "prefix_bijection_viols": sum(v["prefix_bijection_viols"] for v in all_viols),
        "info_id_viols": sum(v["info_id_viols"] for v in all_viols),
        "lz76_recon_viols": sum(v["lz76_recon_viols"] for v in all_viols),
        "msb_bin_sum_viols": sum(v["msb_bin_sum_viols"] for v in all_viols),
        "foil_bit": foil_bit,
        "last_b": last_b["b"],
        "last_surv": last_b["surv"],
        "last_h_w1": last_b["h_w1"],
        "last_h_w2": last_b["h_w2"],
        "last_i_w1_w2": last_b["i_w1_w2"],
        "last_h_w1_given_w2": last_b["h_w1_given_w2"],
        "last_w2_uniq_frac": last_b["w2_uniq_frac"],
        "last_mean_lz_norm": last_b["mean_lz_norm"],
        "last_h1": last_b["h1"],
        "last_h4": last_b["h4"],
        "last_hi_lo_msb_ratio": last_b["hi_lo_msb_ratio"],
        "last_mi_msb2_mL": last_b["mi_msb2_mL"],
        "last_mi_msb2_wB4": last_b["mi_msb2_wB4"],
        "last_mi_lsb2_wB4": last_b["mi_lsb2_wB4"],
        "unif_b": compare_uniform_b,
        "unif_lz_norm": round(unif_lz_norm, 4),
        "unif_h1": round(unif_h1, 4),
        "unif_h4": round(unif_h4, 4),
        "b_rows": b_rows,
        "map_rows": map_rows,
    }


@dataclass(frozen=True)
class HaarLatticeEntropyAnalyzer:
    """Immutable OOP facade over Haar/Zak phase-space, word lattice, & LZ76 mutual info profiles."""

    weighted_gauss_lagrange_2d = staticmethod(weighted_gauss_lagrange_2d)
    lz76_phrase_parse = staticmethod(lz76_phrase_parse)
    haar_zak_phasespace_profile = staticmethod(haar_zak_phasespace_profile)
    word_solution_lattice_profile = staticmethod(word_solution_lattice_profile)
    word_mutual_info_lz_profile = staticmethod(word_mutual_info_lz_profile)


__all__ = [
    "HaarLatticeEntropyAnalyzer",
    "haar_zak_phasespace_profile",
    "lz76_phrase_parse",
    "weighted_gauss_lagrange_2d",
    "word_mutual_info_lz_profile",
    "word_solution_lattice_profile",
]

# APAF Bioinformatics | haar_lattice_entropy_ops.py | Approved | 2026-12-19
