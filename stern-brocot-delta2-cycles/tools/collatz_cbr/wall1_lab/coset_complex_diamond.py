"""Wall 1 Core (#591): 2^m-coset cyclotomic Z_half collapse, L-bit complex diamond supermartingale, & |cos| barrier."""

from __future__ import annotations

import cmath
from dataclasses import dataclass
from functools import reduce
from itertools import chain, product
import math
from typing import Dict, Sequence, Tuple

from .grid2d import CRAMER_TILT, SwapGrid2D, strict_continuation_density, v2
from .models import Verdict
from .probes import Probe, ProbeResult

_P_TILT = CRAMER_TILT.p
_Q0_TILT = CRAMER_TILT.q0
_Q1_TILT = CRAMER_TILT.q1
_Q2_TILT = CRAMER_TILT.q2

_SPECTRA_2: Dict[int, Tuple[int, ...]] = {
    0: (0,),
    1: (1, 2),
    2: (5,),
}

_SPECTRA_4: Dict[int, Tuple[int, ...]] = {
    0: (0,),
    1: (1, 2, 4, 8),
    2: (5, 7, 10, 11, 14, 20),
    3: (19, 23, 29, 38),
    4: (65,),
}


def _word_c_from_mask(length: int, mask: int) -> Tuple[int, int]:
    """Return (popcount, wordC) for length-L word encoded by integer bitmask."""
    def _step(acc: Tuple[int, int], bit_idx: int) -> Tuple[int, int]:
        ones, wc = acc
        if (mask >> bit_idx) & 1:
            return (ones + 1, 3 * wc + (1 << bit_idx))
        return (ones, wc)

    return reduce(_step, range(length), (0, 0))


def _coset_tilted_g_bound(grid: SwapGrid2D, m_coset: int) -> float:
    """Evaluate k-independent 2^m-coset geometric-mean tilted supermartingale at (0, 0)."""
    p_pairs = grid.p_pairs
    m_ones = grid.m_ones
    a_loc = grid.a_loc
    init_dp = [1.0] * (m_ones + 4)

    def _step_s(dp_cur: list, s_idx: int) -> list:
        j_hi = min(m_ones - 1, 2 * s_idx)

        def _step_j(ndp: list, j_val: int) -> list:
            a_val = int(a_loc[(s_idx, j_val)])
            val2 = v2(a_val) if a_val > 0 else m_coset
            if val2 < m_coset:
                c_eff = 2.0 ** (-(1.0 - (2.0 ** (val2 - m_coset))))
            else:
                c_eff = 1.0
            ndp[j_val] = _Q0_TILT * dp_cur[j_val] + _Q1_TILT * c_eff * dp_cur[j_val + 1] + _Q2_TILT * dp_cur[j_val + 2]
            return ndp

        return reduce(_step_j, range(j_hi + 1), [1.0] * (m_ones + 4))

    final_dp = reduce(_step_s, range(p_pairs - 1, -1, -1), init_dp)
    return float(final_dp[0])


def dyadic_valuation_zero_carry_tower_and_coset_audit(
    b_list: Sequence[int] = (36, 48, 60, 72, 96),
    m_max: int = 4,
) -> Dict[str, object]:
    """Verify v_2(a)<->q_H trichotomy, Z_4 subset Z_V collapse, 4^t backward tower, & 2^m-coset product."""
    # 1. Cyclotomic 2^m-coset product checks across m=1..m_max, v < m, k in [m+2..m+5]
    def _cases_for_m_v(mv_pair: Tuple[int, int]) -> Tuple[Tuple[int, int, int, int, int], ...]:
        m_val, v_val = mv_pair

        def _for_k(k_val: int) -> Tuple[Tuple[int, int, int, int, int], ...]:
            r_lim = min(1 << (k_val - m_val), 32)
            return tuple(
                (m_val, v_val, k_val, u_val, r_val)
                for u_val, r_val in product((1, 3, 5, 7, 11), range(r_lim))
            )

        return tuple(chain.from_iterable(map(_for_k, (m_val + 2, m_val + 4))))

    mv_pairs = tuple(
        chain.from_iterable(
            map(lambda m_val: tuple((m_val, v_val) for v_val in range(m_val)), range(1, m_max + 1))
        )
    )
    coset_cases = tuple(chain.from_iterable(map(_cases_for_m_v, mv_pairs)))

    def _chk_coset(acc: Tuple[int, int, int], case: Tuple[int, int, int, int, int]) -> Tuple[int, int, int]:
        cnt, id_v, bd_v = acc
        m_val, v_val, k_val, u_val, r_val = case
        a_val = (1 << v_val) * u_val
        mod_2k = 1 << k_val
        step_r = 1 << (k_val - m_val)

        def _mul_t(prod: float, t_idx: int) -> float:
            ang = math.pi * float(((r_val + t_idx * step_r) * a_val) % mod_2k) / float(mod_2k)
            return prod * abs(math.cos(ang))

        lhs = reduce(_mul_t, range(1 << m_val), 1.0)
        d_rem = 1 << (m_val - v_val)
        rhs_ang = math.pi * float((d_rem * r_val * a_val) % mod_2k) / float(mod_2k)
        rhs = (abs(math.sin(rhs_ang)) / float(1 << (d_rem - 1))) ** (1 << v_val)
        ub = 2.0 ** (-float((1 << m_val) - (1 << v_val)))
        return (
            cnt + 1,
            id_v + (0 if abs(lhs - rhs) <= 1e-12 else 1),
            bd_v + (0 if lhs <= ub + 1e-12 else 1),
        )

    coset_checks_total, coset_id_viols, coset_bound_viols = reduce(_chk_coset, coset_cases, (0, 0, 0))

    # 2. Grid checks for each B in b_list
    def _eval_b(b_len: int) -> Dict[str, object]:
        grid = SwapGrid2D.build(b_len, max(6, b_len // 6), need_win=False)
        p_pairs = grid.p_pairs
        m_ones = grid.m_ones
        a_loc = grid.a_loc
        tv_map = grid.tv
        qh_map = grid.qh

        # Trichotomy: v_2(a(s+1, j)) <-> q_H(s, j)
        def _chk_tri_s(acc: Tuple[int, int], s_idx: int) -> Tuple[int, int]:
            def _chk_j(sub: Tuple[int, int], j_val: int) -> Tuple[int, int]:
                cnt, v_cnt = sub
                a0 = int(a_loc[(s_idx, j_val)])
                a1 = int(a_loc[(s_idx + 1, j_val)])
                qh = int(qh_map[(s_idx, j_val)])
                ok_odd = (a1 % 2 == 1) == (qh in (1, 3))
                ok_two = (a1 % 4 == 2) == (qh == 2)
                ok_four = (a1 % 4 == 0) == (qh == 0)
                ok_mul4 = (qh != 0) or (a1 == 4 * a0)
                return (cnt + 1, v_cnt + (0 if (ok_odd and ok_two and ok_four and ok_mul4) else 1))

            return reduce(_chk_j, range(m_ones), acc)

        tri_checked, tri_viols = reduce(_chk_tri_s, range(max(0, p_pairs - 1)), (0, 0))

        # Z_4 subset Z_V collapse
        def _chk_z4_s(acc: Tuple[int, int], s_idx: int) -> Tuple[int, int]:
            def _chk_j(sub: Tuple[int, int], j_val: int) -> Tuple[int, int]:
                hits, v_cnt = sub
                is_4triple = (
                    (int(a_loc[(s_idx + 1, j_val)]) % 4 == 0)
                    and (int(a_loc[(s_idx + 1, j_val + 1)]) % 4 == 0)
                    and (int(a_loc[(s_idx + 1, j_val + 2)]) % 4 == 0)
                )
                is_canon = (
                    (int(qh_map[(s_idx, j_val)]) == 0)
                    and (int(tv_map[(s_idx, j_val)]) == 0)
                    and (int(tv_map[(s_idx, j_val + 1)]) == 0)
                )
                zv_pair = (
                    (int(tv_map[(s_idx + 1, j_val)]) == 0)
                    and (int(tv_map[(s_idx + 1, j_val + 1)]) == 0)
                )
                bad = 0 if ((is_4triple == is_canon) and ((not is_4triple) or zv_pair)) else 1
                return (hits + (1 if is_4triple else 0), v_cnt + bad)

            return reduce(_chk_j, range(max(0, m_ones - 2)), acc)

        z4_hits, z4_viols = reduce(_chk_z4_s, range(max(0, p_pairs - 1)), (0, 0))

        # Backward 4^t zero-carry tower for t in (1, 2, 3)
        def _chk_tower_t(acc: Tuple[Dict[int, int], int], t_pow: int) -> Tuple[Dict[int, int], int]:
            hits_map, v_tot = acc
            pow4t = 1 << (2 * t_pow)

            def _chk_ts(sub_s: Tuple[int, int], s_idx: int) -> Tuple[int, int]:
                def _chk_tj(sub_j: Tuple[int, int], j_val: int) -> Tuple[int, int]:
                    hc, vc = sub_j
                    a_cur = int(a_loc[(s_idx, j_val)])
                    a_anc = int(a_loc[(s_idx - t_pow, j_val)])
                    div_ok = (a_cur % pow4t) == 0
                    all_q0 = all(int(qh_map[(s_idx - ell, j_val)]) == 0 for ell in range(1, t_pow + 1))
                    eq_ok = (not all_q0) or (a_cur == pow4t * a_anc)
                    bad = 0 if ((div_ok == all_q0) and eq_ok) else 1
                    return (hc + (1 if div_ok else 0), vc + bad)

                return reduce(_chk_tj, range(m_ones), sub_s)

            t_hits, t_viols = reduce(_chk_ts, range(t_pow, p_pairs), (0, 0))
            hits_map[t_pow] = t_hits
            return (hits_map, v_tot + t_viols)

        tower_hits_map, tower_viols = reduce(_chk_tower_t, (1, 2, 3), ({}, 0))
        coset_gs = tuple(round(_coset_tilted_g_bound(grid, m_val), 8) for m_val in range(1, m_max + 1))
        return {
            "B": b_len,
            "P": p_pairs,
            "M": m_ones,
            "tri_checked": tri_checked,
            "tri_viols": tri_viols,
            "z4_hits": z4_hits,
            "z4_viols": z4_viols,
            "tower_t1_hits": tower_hits_map[1],
            "tower_t2_hits": tower_hits_map[2],
            "tower_t3_hits": tower_hits_map[3],
            "tower_viols": tower_viols,
            "coset_G": {str(m_val): coset_gs[m_val - 1] for m_val in range(1, m_max + 1)},
        }

    rows = tuple(map(_eval_b, b_list))
    last_gs = tuple(float(rows[-1]["coset_G"][str(m_val)]) for m_val in range(1, m_max + 1))
    rate_mono_m = all(last_gs[idx + 1] < last_gs[idx] for idx in range(len(last_gs) - 1))
    m4_vals = tuple(float(r["coset_G"][str(m_max)]) for r in rows)
    m4_decay = all(m4_vals[idx + 1] < m4_vals[idx] for idx in range(len(m4_vals) - 1))
    return {
        "coset_checks_total": coset_checks_total,
        "coset_id_viols": coset_id_viols,
        "coset_bound_viols": coset_bound_viols,
        "trichotomy_checked_total": sum(int(r["tri_checked"]) for r in rows),
        "trichotomy_viols": sum(int(r["tri_viols"]) for r in rows),
        "z4_hits_total": sum(int(r["z4_hits"]) for r in rows),
        "z4_collapse_viols": sum(int(r["z4_viols"]) for r in rows),
        "tower_t1_hits_total": sum(int(r["tower_t1_hits"]) for r in rows),
        "tower_t2_hits_total": sum(int(r["tower_t2_hits"]) for r in rows),
        "tower_t3_hits_total": sum(int(r["tower_t3_hits"]) for r in rows),
        "tower_viols": sum(int(r["tower_viols"]) for r in rows),
        "coset_rate_monotone_in_m": rate_mono_m,
        "coset_m4_monotone_decay": m4_decay,
        "rows": list(rows),
    }


def block_wordc_injectivity_and_parseval_hierarchy_audit(
    l_max: int = 8,
) -> Dict[str, object]:
    """Verify fixed-popcount wordC mod 2^L injectivity (L=1..l_max), 4-bit spectra, & rho_L hierarchy."""
    def _eval_l(length: int) -> Dict[str, object]:
        mod_2l = 1 << length

        def _accum_mask(acc: Tuple[Dict[int, set], Dict[int, list]], mask: int) -> Tuple[Dict[int, set], Dict[int, list]]:
            by_d_mod, by_d_wc = acc
            ones, wc = _word_c_from_mask(length, mask)
            s_mod = by_d_mod.setdefault(ones, set())
            s_mod.add(wc % mod_2l)
            l_wc = by_d_wc.setdefault(ones, [])
            l_wc.append(wc)
            return acc

        by_d_mod, by_d_wc = reduce(_accum_mask, range(1 << length), ({}, {}))
        inj_bad = sum(
            0 if len(by_d_mod[d_val]) == len(by_d_wc[d_val]) else 1
            for d_val in range(length + 1)
        )

        # Exact closed-form rho_L vs full DFT Parseval average
        rho_closed = ((_P_TILT ** (length + 1)) - ((1.0 - _P_TILT) ** (length + 1))) / (2.0 * _P_TILT - 1.0)
        rho_sum = sum((_P_TILT ** d_val) * ((1.0 - _P_TILT) ** (length - d_val)) for d_val in range(length + 1))

        def _r_energy(r_val: int) -> float:
            def _slice_term(d_val: int) -> float:
                wc_list = by_d_wc[d_val]
                card = float(len(wc_list))
                ph_sum = sum(
                    cmath.exp(2j * math.pi * float((r_val * wc) % mod_2l) / float(mod_2l))
                    for wc in wc_list
                )
                return ((_P_TILT ** d_val) * ((1.0 - _P_TILT) ** (length - d_val)) / card) * (abs(ph_sum) ** 2)

            return sum(map(_slice_term, range(length + 1)))

        dft_diag = sum(map(_r_energy, range(mod_2l))) / float(mod_2l)
        parseval_bad = 1 if (abs(rho_closed - rho_sum) > 1e-12 or abs(dft_diag - rho_closed) > 1e-10) else 0
        ceil_ratio = -math.log2(rho_closed) / float(length)
        spectra = (
            {str(d_val): tuple(sorted(by_d_wc[d_val])) for d_val in range(length + 1)}
            if length == 4
            else None
        )
        return {
            "L": length,
            "words": 1 << length,
            "injectivity_viols": inj_bad,
            "parseval_diag_viols": parseval_bad,
            "rho_L": round(rho_closed, 8),
            "dft_diag": round(dft_diag, 8),
            "ceil_ratio": round(ceil_ratio, 6),
            "spectra4": spectra,
        }

    rows = tuple(map(_eval_l, range(1, l_max + 1)))
    spectra4_row = tuple(r for r in rows if int(r["L"]) == 4)
    spectra4_exact = (
        len(spectra4_row) == 1
        and all(
            spectra4_row[0]["spectra4"][str(d_val)] == _SPECTRA_4[d_val]
            for d_val in range(5)
        )
    )
    even_ceils = tuple(float(r["ceil_ratio"]) for r in rows if int(r["L"]) % 2 == 0)
    ceil_mono = all(even_ceils[idx + 1] > even_ceils[idx] for idx in range(len(even_ceils) - 1))
    return {
        "l_max": l_max,
        "words_checked": sum(int(r["words"]) for r in rows),
        "injectivity_viols": sum(int(r["injectivity_viols"]) for r in rows),
        "parseval_diag_viols": sum(int(r["parseval_diag_viols"]) for r in rows),
        "spectra4_exact": spectra4_exact,
        "ceilings_monotone": ceil_mono,
        "k2_ratio": float(rows[1]["ceil_ratio"]) if len(rows) >= 2 else 0.0,
        "k4_ratio": float(rows[3]["ceil_ratio"]) if len(rows) >= 4 else 0.0,
        "k8_ratio": float(rows[7]["ceil_ratio"]) if len(rows) >= 8 else 0.0,
        "limit_ratio": round(-math.log2(_P_TILT), 6),
        "rows": list(rows),
    }


def _eval_complex_diamond_for_r(b_len: int, mod_2b: int, inv3: int, r_val: int) -> Tuple[complex, complex, float, float]:
    """Return (F_1step, F_2step_diamond, G_2step_diamond, g_1step_abscos) at (0, 0)."""
    p_pairs = b_len // 2

    def _step1_s(dp_cur: list, s_idx: int) -> list:
        j_hi = 2 * s_idx

        def _step_j(acc: Tuple[list, int], j_val: int) -> Tuple[list, int]:
            ndp, p_inv3 = acc
            b_base = (-(1 << (2 * s_idx)) * p_inv3) % mod_2b

            def _sum_d(tot: complex, d_val: int) -> complex:
                b_jd = (b_base * pow(inv3, d_val, mod_2b)) % mod_2b
                w_d = (_P_TILT ** d_val) * ((1.0 - _P_TILT) ** (2 - d_val))
                ph_sum = sum(
                    cmath.exp(2j * math.pi * float((r_val * b_jd * c_val) % mod_2b) / float(mod_2b))
                    for c_val in _SPECTRA_2[d_val]
                )
                return tot + w_d * ph_sum * dp_cur[j_val + d_val]

            ndp[j_val] = reduce(_sum_d, (0, 1, 2), 0.0j)
            return (ndp, (p_inv3 * inv3) % mod_2b)

        ndp_out, _ = reduce(_step_j, range(j_hi + 1), ([0.0j] * (b_len + 5), 1))
        return ndp_out

    f1 = reduce(_step1_s, range(p_pairs - 1, -1, -1), [1.0 + 0.0j] * (b_len + 5))[0]

    def _step2_s(dp_pair: Tuple[list, list], s_idx: int) -> Tuple[list, list]:
        dp_c, dp_u = dp_pair
        j_hi = 2 * s_idx

        def _step_j(acc: Tuple[list, list, int], j_val: int) -> Tuple[list, list, int]:
            ndp_c, ndp_u, p_inv3 = acc
            b_base = (-(1 << (2 * s_idx)) * p_inv3) % mod_2b

            def _sum_d(pair_cu: Tuple[complex, float], d_val: int) -> Tuple[complex, float]:
                vc, vu = pair_cu
                b_jd = (b_base * pow(inv3, d_val, mod_2b)) % mod_2b
                w_d = (_P_TILT ** d_val) * ((1.0 - _P_TILT) ** (4 - d_val))
                phi = w_d * sum(
                    cmath.exp(2j * math.pi * float((r_val * b_jd * c_val) % mod_2b) / float(mod_2b))
                    for c_val in _SPECTRA_4[d_val]
                )
                return (vc + phi * dp_c[j_val + d_val], vu + abs(phi) * dp_u[j_val + d_val])

            vc_fin, vu_fin = reduce(_sum_d, (0, 1, 2, 3, 4), (0.0j, 0.0))
            ndp_c[j_val] = vc_fin
            ndp_u[j_val] = vu_fin
            return (ndp_c, ndp_u, (p_inv3 * inv3) % mod_2b)

        nc_out, nu_out, _ = reduce(_step_j, range(j_hi + 1), ([0.0j] * (b_len + 6), [0.0] * (b_len + 6), 1))
        return (nc_out, nu_out)

    dp2_c, dp2_u = reduce(
        _step2_s,
        range(p_pairs - 2, -1, -2),
        ([1.0 + 0.0j] * (b_len + 6), [1.0] * (b_len + 6)),
    )

    def _step_g_s(dp_g: list, s_idx: int) -> list:
        j_hi = 2 * s_idx

        def _step_j(acc: Tuple[list, int], j_val: int) -> Tuple[list, int]:
            ndp, p_inv3 = acc
            b_j1 = (-(1 << (2 * s_idx)) * p_inv3 * inv3) % mod_2b
            c_val = abs(math.cos(math.pi * float((r_val * b_j1) % mod_2b) / float(mod_2b)))
            ndp[j_val] = _Q0_TILT * dp_g[j_val] + _Q1_TILT * c_val * dp_g[j_val + 1] + _Q2_TILT * dp_g[j_val + 2]
            return (ndp, (p_inv3 * inv3) % mod_2b)

        ndp_out, _ = reduce(_step_j, range(j_hi + 1), ([0.0] * (b_len + 6), 1))
        return ndp_out

    g1 = reduce(_step_g_s, range(p_pairs - 1, -1, -1), [1.0] * (b_len + 6))[0]
    return (f1, dp2_c[0], float(dp2_u[0]), float(g1))


def two_step_complex_diamond_supermartingale_audit(
    max_diamond_bits: int = 32,
) -> Dict[str, object]:
    """Verify exact 2-step (4-bit) complex diamond factorisation, Cramér weight law, & B/4, B/3, B/2 decay."""
    cramer_viols = 0 if abs(_Q0_TILT * _Q2_TILT - 0.25 * (_Q1_TILT ** 2)) <= 1e-15 else 1
    b_q = tuple(b for b in (16, 24, 32) if b <= max(24, max_diamond_bits))
    b_t = tuple(b for b in (16, 24, 32) if b <= max(24, max_diamond_bits))
    b_h = tuple(b for b in (12, 16, 20) if b <= max(16, min(20, max_diamond_bits)))

    cases = (
        tuple(("B/4", b, b // 4) for b in b_q)
        + tuple(("B/3", b, b // 3) for b in b_t)
        + tuple(("B/2", b, b // 2) for b in b_h)
    )

    def _eval_case(item: Tuple[str, int, int]) -> Dict[str, object]:
        regime, b_len, k_win = item
        mod_2b = 1 << b_len
        inv3 = pow(3, -1, mod_2b)

        def _acc_r(acc: Tuple[float, int, int, float, float, float], r_val: int) -> Tuple[float, int, int, float, float, float]:
            mdiff, fv, sv, mu2, du2, g2 = acc
            f1, f2, u2, g1 = _eval_complex_diamond_for_r(b_len, mod_2b, inv3, r_val)
            df = abs(f1 - f2)
            return (
                max(mdiff, df),
                fv + (0 if df <= 1e-13 else 1),
                sv + (0 if abs(f2) <= u2 + 1e-12 else 1),
                mu2 + (abs(f2) ** 2),
                du2 + (u2 ** 2),
                g2 + (g1 ** 2),
            )

        max_diff, fact_v, sup_v, sum_mu2, sum_du2, sum_g2 = reduce(
            _acc_r,
            range(1, 1 << k_win),
            (0.0, 0, 0, 0.0, 0.0, 0.0),
        )
        return {
            "regime": regime,
            "B": b_len,
            "k": k_win,
            "max_diff": float(f"{max_diff:.3e}"),
            "diamond_fact_viols": fact_v,
            "diamond_sup_viols": sup_v,
            "sum_mu2": float(f"{sum_mu2:.6e}"),
            "sum_diam2_u2": float(f"{sum_du2:.6e}"),
            "sum_g2": float(f"{sum_g2:.6e}"),
        }

    rows = tuple(map(_eval_case, cases))

    def _vals_for(reg: str, key: str) -> Tuple[float, ...]:
        return tuple(float(r[key]) for r in rows if r["regime"] == reg)

    q_du2 = _vals_for("B/4", "sum_diam2_u2")
    t_du2 = _vals_for("B/3", "sum_diam2_u2")
    h_mu2 = _vals_for("B/2", "sum_mu2")
    t_g2 = _vals_for("B/3", "sum_g2")
    h_g2 = _vals_for("B/2", "sum_g2")
    return {
        "cramer_weight_viols": cramer_viols,
        "diamond_fact_viols": sum(int(r["diamond_fact_viols"]) for r in rows),
        "diamond_sup_viols": sum(int(r["diamond_sup_viols"]) for r in rows),
        "max_diff_global": max(float(r["max_diff"]) for r in rows),
        "diam2_quarter_monotone_decay": all(q_du2[i + 1] < q_du2[i] for i in range(len(q_du2) - 1)),
        "diam2_third_monotone_decay": all(t_du2[i + 1] < t_du2[i] for i in range(len(t_du2) - 1)),
        "complex_half_monotone_decay": all(h_mu2[i + 1] < h_mu2[i] for i in range(len(h_mu2) - 1)),
        "g2_third_or_half_blowup": (len(t_g2) >= 2 and t_g2[-1] > t_g2[0] and len(h_g2) >= 2 and h_g2[-1] > h_g2[0]),
        "rows": list(rows),
    }


def abs_cos_cauchy_schwarz_barrier_audit(
    b_list: Sequence[int] = (12, 16, 20),
    k_sep: Sequence[int] = (6, 8),
) -> Dict[str, object]:
    """Verify P(x)<=|cos x| minorant c_0<=1/2, exact sum_g2 >= 2^k*(1-q1/2)^(2P) floor, & Foil 2 separation."""
    minorant_tests = (
        (0.5, {1: 0.5}),
        (0.375, {1: 0.5, 2: 0.125}),
        (0.3125, {1: 15.0 / 32.0, 2: 3.0 / 16.0, 3: 1.0 / 32.0}),
    )

    def _poly_val(c0: float, coeffs: Dict[int, float], x_val: float) -> float:
        return c0 + sum(val * math.cos(2.0 * n_idx * x_val) for n_idx, val in coeffs.items())

    def _chk_min(v_acc: int, poly: Tuple[float, Dict[int, float]]) -> int:
        c0, coeffs = poly
        p0 = c0 + sum(coeffs.values())
        ppi2 = c0 + sum(val * ((-1.0) ** n_idx) for n_idx, val in coeffs.items())
        pts_ok = (c0 <= 0.5 * (p0 + ppi2) + 1e-12) and (c0 <= 0.5 + 1e-12)
        grid_ok = all(
            map(
                lambda j: _poly_val(c0, coeffs, math.pi * j / 400.0) <= abs(math.cos(math.pi * j / 400.0)) + 1e-9,
                range(201),
            )
        )
        return v_acc + (0 if (pts_ok and grid_ok) else 1)

    minorant_viols = reduce(_chk_min, minorant_tests, 0)

    def _eval_b(b_len: int) -> Dict[str, object]:
        p_pairs = b_len // 2
        k_win = b_len // 2
        mod_2b = 1 << b_len
        inv3 = pow(3, -1, mod_2b)

        def _sum_r(acc: float, r_val: int) -> float:
            _, _, _, g1 = _eval_complex_diamond_for_r(b_len, mod_2b, inv3, r_val)
            return acc + (g1 * g1)

        # r = 0 contributes 1.0^2 = 1.0
        sum_g2_full = reduce(_sum_r, range(1, 1 << k_win), 1.0)
        cs_lb = float(1 << k_win) * ((1.0 - 0.5 * _Q1_TILT) ** (2 * p_pairs))
        lb_bad = 0 if sum_g2_full + 1e-9 >= cs_lb else 1
        return {
            "B": b_len,
            "P": p_pairs,
            "k": k_win,
            "sum_g2_full": float(f"{sum_g2_full:.6e}"),
            "cs_lb": float(f"{cs_lb:.6e}"),
            "cs_lb_viols": lb_bad,
        }

    rows = tuple(map(_eval_b, b_list))
    k_cs_ratio = math.log2(1.0 / (1.0 - 0.5 * _Q1_TILT))
    k_mean_ratio = -math.log2(_Q0_TILT + _Q2_TILT + (2.0 / math.pi) * _Q1_TILT)

    def _eval_sep(k_val: int) -> Dict[str, object]:
        d3 = strict_continuation_density(k_val, 3)
        d5 = strict_continuation_density(k_val, 5)
        return {"k": k_val, "dens_3x_plus_1": round(d3, 6), "dens_5x_plus_1": round(d5, 6), "foil2_separated": d3 < d5}

    sep_rows = tuple(map(_eval_sep, k_sep))
    return {
        "minorant_c0_viols": minorant_viols,
        "abscos_cs_lb_viols": sum(int(r["cs_lb_viols"]) for r in rows),
        "abscos_blowup_barrier_hit": float(rows[-1]["cs_lb"]) > 2.0,
        "k_abscos_cs_ratio": float(f"{k_cs_ratio:.6f}"),
        "k_abscos_mean_ratio": float(f"{k_mean_ratio:.6f}"),
        "foil2_separated": all(bool(r["foil2_separated"]) for r in sep_rows),
        "rows": list(rows),
        "sep_rows": list(sep_rows),
    }


@dataclass(frozen=True)
class CosetComplexDiamondConfig:
    """Configuration for Wall 1 Core #591 coset product, L-bit injectivity, complex diamond, & DE-0216 probe."""

    max_bits: int = 96
    max_diamond_bits: int = 32
    seed: int = 42


class CosetComplexDiamondProbe(Probe):
    """Wall 1 Core #591 probe verifying 2^m-coset collapse, L-bit complex diamond, & DE-0216 |cos| barrier."""

    name = "coset_cyclotomic_complex_diamond_and_abs_cos_barrier"

    def run(self, config: object = None) -> ProbeResult:
        cfg = config if isinstance(config, CosetComplexDiamondConfig) else CosetComplexDiamondConfig()
        b_coset = tuple(b for b in (36, 48, 60, 72, 96) if b <= max(60, cfg.max_bits))
        cos_res = dyadic_valuation_zero_carry_tower_and_coset_audit(b_list=b_coset, m_max=4)
        blk_res = block_wordc_injectivity_and_parseval_hierarchy_audit(l_max=8)
        dia_res = two_step_complex_diamond_supermartingale_audit(max_diamond_bits=cfg.max_diamond_bits)
        abs_res = abs_cos_cauchy_schwarz_barrier_audit()

        zero_viols = (
            int(cos_res["coset_id_viols"]) == 0
            and int(cos_res["coset_bound_viols"]) == 0
            and int(cos_res["trichotomy_viols"]) == 0
            and int(cos_res["z4_collapse_viols"]) == 0
            and int(cos_res["tower_viols"]) == 0
            and bool(cos_res["coset_rate_monotone_in_m"])
            and bool(cos_res["coset_m4_monotone_decay"])
            and int(blk_res["injectivity_viols"]) == 0
            and int(blk_res["parseval_diag_viols"]) == 0
            and bool(blk_res["spectra4_exact"])
            and bool(blk_res["ceilings_monotone"])
            and int(dia_res["cramer_weight_viols"]) == 0
            and int(dia_res["diamond_fact_viols"]) == 0
            and int(dia_res["diamond_sup_viols"]) == 0
            and bool(dia_res["diam2_quarter_monotone_decay"])
            and bool(dia_res["diam2_third_monotone_decay"])
            and bool(dia_res["complex_half_monotone_decay"])
            and int(abs_res["minorant_c0_viols"]) == 0
            and int(abs_res["abscos_cs_lb_viols"]) == 0
            and bool(abs_res["foil2_separated"])
        )
        barrier_hit = bool(abs_res["abscos_blowup_barrier_hit"]) and bool(dia_res["g2_third_or_half_blowup"])
        verdict = Verdict.PASSED if zero_viols else Verdict.KILLED
        mode = (
            "coset_complex_diamond_cleared_abs_cos_cs_barrier"
            if (zero_viols and barrier_hit)
            else ("coset_complex_diamond_verified" if zero_viols else "coset_complex_diamond_violation")
        )
        metrics = {
            "coset_id_viols": cos_res["coset_id_viols"],
            "coset_bound_viols": cos_res["coset_bound_viols"],
            "trichotomy_viols": cos_res["trichotomy_viols"],
            "z4_collapse_viols": cos_res["z4_collapse_viols"],
            "tower_viols": cos_res["tower_viols"],
            "injectivity_viols": blk_res["injectivity_viols"],
            "parseval_diag_viols": blk_res["parseval_diag_viols"],
            "cramer_weight_viols": dia_res["cramer_weight_viols"],
            "diamond_fact_viols": dia_res["diamond_fact_viols"],
            "diamond_sup_viols": dia_res["diamond_sup_viols"],
            "minorant_c0_viols": abs_res["minorant_c0_viols"],
            "abscos_cs_lb_viols": abs_res["abscos_cs_lb_viols"],
            "coset_checks_total": cos_res["coset_checks_total"],
            "words_checked": blk_res["words_checked"],
            "k2_ratio": blk_res["k2_ratio"],
            "k4_ratio": blk_res["k4_ratio"],
            "k8_ratio": blk_res["k8_ratio"],
            "limit_ratio": blk_res["limit_ratio"],
            "k_abscos_cs_ratio": abs_res["k_abscos_cs_ratio"],
            "k_abscos_mean_ratio": abs_res["k_abscos_mean_ratio"],
            "foil2_separated": abs_res["foil2_separated"],
            "abscos_blowup_barrier_hit": barrier_hit,
            "coset": cos_res,
            "block_parseval": blk_res,
            "diamond": dia_res,
            "abscos_barrier": abs_res,
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=mode,
            seed=cfg.seed,
            metrics=metrics,
        )


# APAF Bioinformatics | coset_complex_diamond.py | Approved | 2026-12-19
