"""Wall 1 Core (#589): 100%-frequency 3-regime partition, exact K(s,j) invariant, & 2x2 lattice collinearity."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
import math
from typing import Dict, Sequence, Tuple

from .grid2d import (
    CRAMER_TILT,
    LOG2_DIV_LOG3,
    SwapGrid2D,
    foil2_continuation_separation,
    signed_mod,
)
from .models import Verdict
from .probes import Probe, ProbeResult


def exact_four_pow_zv_and_near_half_audit(
    b_list: Sequence[int] = (36, 48, 60, 72),
    c_shell: int = 24,
) -> Dict[str, object]:
    """Verify 4*X_s = X_{s+1} on Z_V, 100% 3-regime partition, & Regime II near-1/2 closure."""
    c_quiet = 4 * c_shell

    def _eval_b(b_len: int) -> Dict[str, object]:
        k_win = max(6, b_len // 6)
        grid = SwapGrid2D.build(b_len, k_win, need_win=True)
        p_pairs = grid.p_pairs
        m_ones = grid.m_ones
        p3_m = grid.p3_m
        mod_2k = grid.mod_2k
        alpha = grid.alpha
        a_loc = grid.a_loc
        tv_map = grid.tv
        qh_map = grid.qh
        w_win = grid.w_win
        trans = grid.transducer

        # 1. Exact 4 * X_s == X_{s+1} in N along all Z_V steps
        def _chk_zv4_s(acc: Tuple[int, int], s_idx: int) -> Tuple[int, int]:
            def _chk_j(sub: Tuple[int, int], j_val: int) -> Tuple[int, int]:
                chk, viol = sub
                if not (tv_map[(s_idx + 1, j_val)] == 0 and tv_map[(s_idx + 1, j_val + 1)] == 0):
                    return sub

                def _chk_d(sub_d: Tuple[int, int], d_val: int) -> Tuple[int, int]:
                    c_d, v_d = sub_d
                    jn = j_val + d_val
                    if jn + 1 >= m_ones - 1:
                        return sub_d
                    if not (tv_map[(s_idx + 2, jn)] == 0 and tv_map[(s_idx + 2, jn + 1)] == 0):
                        return sub_d
                    mod_t = 3 ** (jn + 3)
                    xs = a_loc[(s_idx + 1, m_ones - 1)] % mod_t
                    xsn = a_loc[(s_idx + 2, m_ones - 1)] % mod_t
                    return (c_d + 1, v_d + (0 if 4 * xs == xsn else 1))

                return reduce(_chk_d, (0, 1, 2), sub)

            return reduce(_chk_j, range(max(0, m_ones - 4)), acc)

        zv4_checked, zv4_viols = reduce(_chk_zv4_s, range(max(0, p_pairs - 2)), (0, 0))

        # 2. Exact parity lock q_H(s,j) even <=> 2 | a(s+1,j) <=> 2 | W(s+1,j)
        def _chk_par_s(v_acc: int, s_idx: int) -> int:
            def _chk_par_j(v_j: int, j_val: int) -> int:
                qh_even = (qh_map[(s_idx, j_val)] % 2) == 0
                a_even = (a_loc[(s_idx + 1, j_val)] % 2) == 0
                w_even = (w_win[(s_idx + 1, j_val)] % 2) == 0
                bad = 1 if (qh_even != a_even or a_even != w_even) else 0
                return v_j + bad

            return reduce(_chk_par_j, range(m_ones), v_acc)

        r2_par_viols = reduce(_chk_par_s, range(max(0, p_pairs - 1)), 0)

        # 3. Longest bad path in Z_half inside ballot grid
        def _dp_zh_step(
            acc: Tuple[Dict[Tuple[int, int], int], int],
            s_idx: int,
        ) -> Tuple[Dict[Tuple[int, int], int], int]:
            dp_map, best_len = acc
            j_min = 0 if s_idx == 0 else int(2 * s_idx * LOG2_DIV_LOG3) + 1

            def _dp_j(sub: Tuple[Dict[Tuple[int, int], int], int], j_val: int) -> Tuple[Dict[Tuple[int, int], int], int]:
                dm, bl = sub
                if not trans.in_z_half(s_idx, j_val):
                    return sub
                nxt = max((dm.get((s_idx + 1, j_val + d_val), 0) for d_val in (0, 1, 2)), default=0)
                dm[(s_idx, j_val)] = 1 + nxt
                return (dm, max(bl, 1 + nxt))

            return reduce(_dp_j, range(j_min, min(max(0, m_ones - 2), 2 * s_idx + 1)), acc)

        _, max_z_half_vh = reduce(_dp_zh_step, range(max(0, p_pairs - 2), -1, -1), ({}, 0))

        # 4. Exact order-2 annihilation at r = 2^(k - 1)
        r_half = 1 << (k_win - 1)

        def _chk_half_s(v_acc: int, s_idx: int) -> int:
            def _chk_half_j(v_j: int, j_val: int) -> int:
                if trans.in_z_half(s_idx, j_val):
                    return v_j
                pts = ((s_idx, j_val), (s_idx + 1, j_val), (s_idx + 1, j_val + 1), (s_idx + 1, j_val + 2))
                mth = max(abs(signed_mod(r_half * alpha[pt], mod_2k)) / float(mod_2k) for pt in pts)
                return v_j + (1 if mth < 0.49 else 0)

            return reduce(_chk_half_j, range(max(0, m_ones - 2)), v_acc)

        half_exact_viols = reduce(_chk_half_s, range(max(0, p_pairs - 1)), 0)

        # 5. Partition & Regime II dichotomy / tilde-K checks across r
        stride = 1 if k_win <= 10 else 3
        r_sample = range(1, mod_2k, stride)

        def _eval_r(acc: Tuple[int, int, int, int, int, int], r_val: int) -> Tuple[int, int, int, int, int, int]:
            c1, c2, c3, cv, dv, tkv = acc
            reg, xi_r, txi_r = grid.classify_frequency(r_val, c_shell).as_tuple()
            if reg == 1:
                return (c1 + 1, c2, c3, cv, dv, tkv)
            if reg == 3:
                return (c1, c2, c3 + 1, cv, dv, tkv)
            # Regime 2 check
            g2_check = signed_mod(2 * xi_r, mod_2k)
            bad_cov = 1 if (abs(xi_r) * c_shell < mod_2k or abs(g2_check) * c_shell >= mod_2k) else 0

            def _chk_r2_s(sub_s: Tuple[int, int], s_idx: int) -> Tuple[int, int]:
                def _chk_r2_j(sub_j: Tuple[int, int], j_val: int) -> Tuple[int, int]:
                    d_acc, k_acc = sub_j
                    if not trans.in_z_half(s_idx, j_val):
                        pts = ((s_idx, j_val), (s_idx + 1, j_val), (s_idx + 1, j_val + 1), (s_idx + 1, j_val + 2))
                        mth = max(abs(signed_mod(r_val * alpha[pt], mod_2k)) / float(mod_2k) for pt in pts)
                        return (d_acc + (1 if (mth + 1e-12) * float(c_quiet) < 1.0 else 0), k_acc)
                    e0 = signed_mod(r_val * alpha[(s_idx, j_val)], mod_2k)
                    if (a_loc[(s_idx, j_val)] % 2 != 0) or (abs(e0) * c_shell >= mod_2k):
                        return sub_j
                    n0 = (3 ** (j_val + 1)) * e0 + txi_r * a_loc[(s_idx, j_val)]
                    if n0 % mod_2k != 0:
                        return (d_acc, k_acc + 1)
                    k0 = n0 // mod_2k

                    def _chk_d_tk(tk_d: int, d_val: int) -> int:
                        e1 = signed_mod(r_val * alpha[(s_idx + 1, j_val + d_val)], mod_2k)
                        if abs(e1) * c_shell >= mod_2k:
                            return tk_d
                        n1 = (3 ** (j_val + d_val + 1)) * e1 + txi_r * a_loc[(s_idx + 1, j_val + d_val)]
                        if (n1 % mod_2k != 0) or ((n1 // mod_2k) != 4 * k0):
                            return tk_d + 1
                        return tk_d

                    return (d_acc, reduce(_chk_d_tk, (0, 1, 2), k_acc))

                return reduce(_chk_r2_j, range(max(0, m_ones - 2)), sub_s)

            dv_r, tkv_r = reduce(_chk_r2_s, range(max(0, p_pairs - 1)), (0, 0))
            return (c1, c2 + 1, c3, cv + bad_cov, dv + dv_r, tkv + tkv_r)

        c1, c2, c3, cov_v, r2_dv, r2_tkv = reduce(_eval_r, r_sample, (0, 0, 0, 0, 0, 0))
        return {
            "B": b_len,
            "k": k_win,
            "sampled_total": c1 + c2 + c3,
            "cov": [c1, c2, c3],
            "zv4_checked": zv4_checked,
            "zv4_viols": zv4_viols,
            "r2_par_viols": r2_par_viols,
            "cov_viols": cov_v,
            "r2_dich_viols": r2_dv,
            "half_exact_viols": half_exact_viols,
            "r2_tilde_k_viols": r2_tkv,
            "max_Z_half_vh": max_z_half_vh,
        }

    rows = tuple(map(_eval_b, b_list))
    return {
        "c_shell": c_shell,
        "c_quiet": c_quiet,
        "zv4_viols": sum(int(r["zv4_viols"]) for r in rows),
        "r2_par_viols": sum(int(r["r2_par_viols"]) for r in rows),
        "cov_viols": sum(int(r["cov_viols"]) for r in rows),
        "r2_dich_viols": sum(int(r["r2_dich_viols"]) for r in rows),
        "half_exact_viols": sum(int(r["half_exact_viols"]) for r in rows),
        "r2_tilde_k_viols": sum(int(r["r2_tilde_k_viols"]) for r in rows),
        "cantor_two_thirds_barrier_hit": all(2 <= int(r["max_Z_half_vh"]) <= 12 for r in rows),
        "rows": list(rows),
    }


def small_gamma_k_invariant_and_trap_escape_audit(
    bk_list: Sequence[Tuple[int, int]] = ((36, 6), (48, 8), (60, 10)),
    c_shell: int = 24,
) -> Dict[str, object]:
    """Verify Regime III K(s,j) integrality, |K| bound, 4-scaling, and horizontal 4x trap escape."""
    def _eval_bk(pair: Tuple[int, int]) -> Dict[str, object]:
        b_len, k_win = pair
        grid = SwapGrid2D.build(b_len, k_win, need_win=False)
        p_pairs = grid.p_pairs
        m_ones = grid.m_ones
        p3_m = grid.p3_m
        mod_2k = grid.mod_2k
        alpha = grid.alpha
        a_loc = grid.a_loc
        tv_map = grid.tv

        r3_freqs = tuple(
            r_val
            for r_val in range(1, mod_2k)
            if 1 <= abs(signed_mod(-r_val * p3_m, mod_2k)) * c_shell < mod_2k
        )

        def _eval_r(acc: Tuple[int, int, int, int, int, int], r_val: int) -> Tuple[int, int, int, int, int, int]:
            iv, sv, stv, chk, tev, x1v = acc
            xi_r = signed_mod(-r_val * p3_m, mod_2k)

            # Precompute eps, quiet, K for (s, j)
            def _build_k_s(
                maps: Tuple[Dict[Tuple[int, int], int], Dict[Tuple[int, int], int], int, int],
                s_idx: int,
            ) -> Tuple[Dict[Tuple[int, int], int], Dict[Tuple[int, int], int], int, int]:
                def _build_k_j(
                    sub: Tuple[Dict[Tuple[int, int], int], Dict[Tuple[int, int], int], int, int],
                    j_val: int,
                ) -> Tuple[Dict[Tuple[int, int], int], Dict[Tuple[int, int], int], int, int]:
                    ep_m, k_m, iv_l, sv_l = sub
                    eps = signed_mod(r_val * alpha[(s_idx, j_val)], mod_2k)
                    num = (3 ** (j_val + 1)) * eps + xi_r * a_loc[(s_idx, j_val)]
                    ep_m[(s_idx, j_val)] = eps
                    if num % mod_2k != 0:
                        return (ep_m, k_m, iv_l + 1, sv_l)
                    k_val = num // mod_2k
                    k_m[(s_idx, j_val)] = k_val
                    q_ok = abs(eps) * c_shell < mod_2k
                    s_bad = 1 if (q_ok and abs(k_val) * c_shell >= 2 * (3 ** (j_val + 1))) else 0
                    return (ep_m, k_m, iv_l, sv_l + s_bad)

                return reduce(_build_k_j, range(m_ones), maps)

            eps_m, k_m, iv_r, sv_r = reduce(_build_k_s, range(p_pairs), ({}, {}, 0, 0))

            def _chk_edges_s(e_acc: Tuple[int, int, int, int], s_idx: int) -> Tuple[int, int, int, int]:
                def _chk_edges_j(sub: Tuple[int, int, int, int], j_val: int) -> Tuple[int, int, int, int]:
                    st_l, ch_l, te_l, x1_l = sub
                    e0 = eps_m[(s_idx, j_val)]
                    if abs(e0) * c_shell >= mod_2k or (s_idx, j_val) not in k_m:
                        return sub
                    k0 = k_m[(s_idx, j_val)]
                    # Horizontal 4x escape outside [-xi_r, 0] (for xi_r > 0) and [0, -xi_r] (for xi_r < 0)
                    e_h = eps_m[(s_idx + 1, j_val)]
                    te_add = 0
                    if abs(e_h) * c_shell < mod_2k:
                        if xi_r > 0:
                            if e0 > 0 and e_h < 4 * e0:
                                te_add = 1
                            elif e0 < -xi_r and (-(e_h + xi_r)) < 4 * (-(e0 + xi_r)):
                                te_add = 1
                        else:
                            if e0 < 0 and (-e_h) < 4 * (-e0):
                                te_add = 1
                            elif e0 > -xi_r and (e_h + xi_r) < 4 * (e0 + xi_r):
                                te_add = 1

                    # Check xi = 1 vertical trap break at t_V == 1
                    x1_add = 0
                    if xi_r == 1 and (-1 <= e0 <= 0) and (j_val + 1 < m_ones) and tv_map[(s_idx, j_val)] == 1:
                        e_v = eps_m[(s_idx, j_val + 1)]
                        if abs(e_v) * c_shell < mod_2k and (-1 <= e_v <= 0):
                            x1_add = 1

                    def _chk_d4(d_acc: Tuple[int, int], d_val: int) -> Tuple[int, int]:
                        sd_l, cd_l = d_acc
                        e1 = eps_m[(s_idx + 1, j_val + d_val)]
                        if abs(e1) * c_shell >= mod_2k or (s_idx + 1, j_val + d_val) not in k_m:
                            return d_acc
                        bad4 = 1 if k_m[(s_idx + 1, j_val + d_val)] != 4 * k0 else 0
                        return (sd_l + bad4, cd_l + 1)

                    st_new, ch_new = reduce(_chk_d4, (0, 1, 2), (st_l, ch_l))
                    return (st_new, ch_new, te_l + te_add, x1_l + x1_add)

                return reduce(_chk_edges_j, range(max(0, m_ones - 2)), e_acc)

            stv_r, chk_r, tev_r, x1v_r = reduce(_chk_edges_s, range(max(0, p_pairs - 1)), (0, 0, 0, 0))
            return (iv + iv_r, sv + sv_r, stv + stv_r, chk + chk_r, tev + tev_r, x1v + x1v_r)

        iv_t, sv_t, stv_t, chk_t, tev_t, x1v_t = reduce(_eval_r, r3_freqs, (0, 0, 0, 0, 0, 0))
        return {
            "B": b_len,
            "k": k_win,
            "r3_cnt": len(r3_freqs),
            "step4_checked": chk_t,
            "int_viols": iv_t,
            "size_viols": sv_t,
            "step4_viols": stv_t,
            "trap_escape_viols": tev_t,
            "xi1_tv1_viols": x1v_t,
        }

    rows = tuple(map(_eval_bk, bk_list))
    return {
        "c_shell": c_shell,
        "int_viols": sum(int(r["int_viols"]) for r in rows),
        "size_viols": sum(int(r["size_viols"]) for r in rows),
        "step4_viols": sum(int(r["step4_viols"]) for r in rows),
        "trap_escape_viols": sum(int(r["trap_escape_viols"]) for r in rows),
        "xi1_tv1_viols": sum(int(r["xi1_tv1_viols"]) for r in rows),
        "total_edges_checked": sum(int(r["step4_checked"]) for r in rows),
        "rows": list(rows),
    }


def regime3_lattice_collinearity_audit(
    bk_list: Sequence[Tuple[int, int]] = ((36, 6), (48, 8), (60, 10), (72, 12)),
    c_shell: int = 24,
) -> Dict[str, object]:
    """Verify exact 2x2 collinearity K1*xi2 == K2*xi1 on quiet ballot paths with c_shell^2 * 3^dj > 4 * 2^k."""
    c_sq = c_shell * c_shell

    def _eval_bk(pair: Tuple[int, int]) -> Dict[str, object]:
        b_len, k_win = pair
        grid = SwapGrid2D.build(b_len, k_win, need_win=False)
        p_pairs = grid.p_pairs
        m_ones = grid.m_ones
        p3_m = grid.p3_m
        mod_2k = grid.mod_2k
        alpha = grid.alpha
        a_loc = grid.a_loc

        r3_freqs = tuple(
            r_val
            for r_val in range(1, mod_2k)
            if 1 <= abs(signed_mod(-r_val * p3_m, mod_2k)) * c_shell < mod_2k
        )

        def _scan_r(
            acc: Tuple[Dict[Tuple[int, int, int, int], list], Dict[int, int], Dict[int, Dict[Tuple[int, int], int]]],
            r_val: int,
        ) -> Tuple[Dict[Tuple[int, int, int, int], list], Dict[int, int], Dict[int, Dict[Tuple[int, int], int]]]:
            reach_map, xi_map, k_all = acc
            xi_r = signed_mod(-r_val * p3_m, mod_2k)
            xi_map[r_val] = xi_r

            def _qs_s(
                sub: Tuple[set, Dict[Tuple[int, int], int]],
                s_idx: int,
            ) -> Tuple[set, Dict[Tuple[int, int], int]]:
                def _qs_j(sub_j: Tuple[set, Dict[Tuple[int, int], int]], j_val: int) -> Tuple[set, Dict[Tuple[int, int], int]]:
                    qset, km = sub_j
                    eps = signed_mod(r_val * alpha[(s_idx, j_val)], mod_2k)
                    if abs(eps) * c_shell < mod_2k:
                        qset.add((s_idx, j_val))
                        km[(s_idx, j_val)] = ((3 ** (j_val + 1)) * eps + xi_r * a_loc[(s_idx, j_val)]) // mod_2k
                    return sub_j

                return reduce(_qs_j, range(m_ones), sub)

            qset, km = reduce(_qs_s, range(p_pairs), (set(), {}))
            k_all[r_val] = km

            def _walk_start(rmap: Dict[Tuple[int, int, int, int], list], pt: Tuple[int, int]) -> Dict[Tuple[int, int, int, int], list]:
                sa, ja = pt
                if sa > 0 and not ((3 ** ja) > (4 ** sa)):
                    return rmap

                def _walk_sb(st: Tuple[Dict[Tuple[int, int, int, int], list], set, bool], sb: int) -> Tuple[Dict[Tuple[int, int, int, int], list], set, bool]:
                    rm, cur_js, alive = st
                    if not alive:
                        return st
                    nxt0 = set(jx for jx in cur_js if (sb, jx) in qset)
                    nxt1 = set(jx + 1 for jx in cur_js if (sb, jx + 1) in qset)
                    nxt2 = set(jx + 2 for jx in cur_js if (sb, jx + 2) in qset)
                    nxt_js = nxt0 | nxt1 | nxt2
                    if not nxt_js:
                        return (rm, nxt_js, False)

                    def _rec_jb(rm_in: Dict[Tuple[int, int, int, int], list], jb: int) -> Dict[Tuple[int, int, int, int], list]:
                        if c_sq * (3 ** (jb - ja)) > 4 * mod_2k:
                            key = (sa, ja, sb, jb)
                            lst = rm_in.get(key)
                            if lst is None:
                                rm_in[key] = [r_val]
                            else:
                                lst.append(r_val)
                        return rm_in

                    rm2 = reduce(_rec_jb, nxt_js, rm)
                    return (rm2, nxt_js, True)

                rmap2, _, _ = reduce(_walk_sb, range(sa + 1, p_pairs), (rmap, {ja}, True))
                return rmap2

            reach_map2 = reduce(_walk_start, qset, reach_map)
            return (reach_map2, xi_map, k_all)

        reach_map, xi_map, k_all = reduce(_scan_r, r3_freqs, ({}, {}, {}))

        def _chk_pair(acc: Tuple[int, int], item: Tuple[Tuple[int, int, int, int], list]) -> Tuple[int, int]:
            col_v, max_f = acc
            key, rs = item
            sa, ja, _, _ = key
            max_f = max(max_f, len(rs))
            if len(rs) < 2:
                return (col_v, max_f)
            r0 = rs[0]
            k0, x0 = k_all[r0][(sa, ja)], xi_map[r0]
            bad = sum(1 for r1 in rs[1:] if (k0 * xi_map[r1]) != (k_all[r1][(sa, ja)] * x0))
            return (col_v + bad, max_f)

        collin_viols, max_r3_on_long = reduce(_chk_pair, reach_map.items(), (0, 0))
        return {
            "B": b_len,
            "k": k_win,
            "r3_cnt": len(r3_freqs),
            "long_pairs": len(reach_map),
            "max_r3_on_long": max_r3_on_long,
            "collin_viols": collin_viols,
        }

    rows = tuple(map(_eval_bk, bk_list))
    return {
        "c_shell": c_shell,
        "collin_viols": sum(int(r["collin_viols"]) for r in rows),
        "total_long_pairs": sum(int(r["long_pairs"]) for r in rows),
        "max_r3_on_long_global": max(int(r["max_r3_on_long"]) for r in rows),
        "ridout_short_generator_barrier_hit": all(int(r["max_r3_on_long"]) >= 4 for r in rows),
        "rows": list(rows),
    }


def three_regime_l2_energy_and_supermartingale_audit(
    bk_list: Sequence[Tuple[int, int]] = ((36, 6), (48, 8), (60, 10)),
    c_shell: int = 24,
    k_sep: Sequence[int] = (6, 8),
) -> Dict[str, object]:
    """Audit full-spectrum sum_g2 decay and unified self-or-child 2-step supermartingale in Regimes I & II."""
    c_quiet = 4 * c_shell
    eta_q = math.sin(math.pi / float(c_quiet)) ** 2
    gamma2_q = 1.0 - CRAMER_TILT.q_min * CRAMER_TILT.q1 * eta_q

    def _eval_bk(pair: Tuple[int, int]) -> Dict[str, object]:
        b_len, k_win = pair
        grid = SwapGrid2D.build(b_len, k_win, need_win=False)
        p_pairs = grid.p_pairs
        m_ones = grid.m_ones
        p3_m = grid.p3_m
        mod_2k = grid.mod_2k
        alpha = grid.alpha
        tv_map = grid.tv
        qh_map = grid.qh

        def _eval_r(
            acc: Tuple[Dict[int, list], int, int],
            r_val: int,
        ) -> Tuple[Dict[int, list], int, int]:
            reg_map, sr1, sr2 = acc
            reg, xi_r, _ = grid.classify_frequency(r_val, c_shell).as_tuple()

            init_g = [dict() for _ in range(p_pairs + 1)]
            init_r1 = [dict() for _ in range(p_pairs + 1)]
            init_r2 = [dict() for _ in range(p_pairs + 1)]

            def _init_p(st: Tuple[list, list, list], j_val: int) -> Tuple[list, list, list]:
                st[0][p_pairs][j_val] = 1.0
                st[1][p_pairs][j_val] = 0
                st[2][p_pairs][j_val] = 0
                return st

            init_g, init_r1, init_r2 = reduce(_init_p, range(2 * p_pairs + 1), (init_g, init_r1, init_r2))

            def _dp_s(st: Tuple[list, list, list], s_idx: int) -> Tuple[list, list, list]:
                dp_g, dp_1, dp_2 = st

                def _dp_j(
                    maps: Tuple[Dict[int, float], Dict[int, int], Dict[int, int]],
                    j_val: int,
                ) -> Tuple[Dict[int, float], Dict[int, int], Dict[int, int]]:
                    gr, r1r, r2r = maps
                    c_sj = 1.0
                    if j_val < m_ones:
                        th = float(signed_mod(r_val * alpha[(s_idx, j_val)], mod_2k)) / float(mod_2k)
                        c_sj = math.cos(math.pi * th) ** 2
                    gr[j_val] = (
                        CRAMER_TILT.q0 * dp_g[s_idx + 1][j_val]
                        + CRAMER_TILT.q1 * c_sj * dp_g[s_idx + 1][j_val + 1]
                        + CRAMER_TILT.q2 * dp_g[s_idx + 1][j_val + 2]
                    )
                    if s_idx % 2 == 0 and s_idx + 2 <= p_pairs and (j_val + 2 < m_ones):
                        good_v = (tv_map[(s_idx + 1, j_val)] != 0) or (tv_map[(s_idx + 1, j_val + 1)] != 0)
                        good_h = (
                            (tv_map[(s_idx + 1, j_val)] == 1)
                            or (tv_map[(s_idx + 1, j_val + 1)] == 1)
                            or (qh_map[(s_idx, j_val)] in (1, 3))
                        )
                        r1r[j_val] = min(dp_1[s_idx + 2][j_val + d2] for d2 in range(5)) + (1 if good_v else 0)
                        r2r[j_val] = min(dp_2[s_idx + 2][j_val + d2] for d2 in range(5)) + (1 if good_h else 0)
                    else:
                        r1r[j_val] = 0
                        r2r[j_val] = 0
                    return (gr, r1r, r2r)

                gr, r1r, r2r = reduce(_dp_j, range(2 * s_idx + 1), ({}, {}, {}))
                dp_g[s_idx] = gr
                dp_1[s_idx] = r1r
                dp_2[s_idx] = r2r
                return (dp_g, dp_1, dp_2)

            dp_g, dp_1, dp_2 = reduce(_dp_s, range(p_pairs - 1, -1, -1), (init_g, init_r1, init_r2))
            g0 = float(dp_g[0][0])
            reg_map[reg].append((g0, xi_r))
            if reg == 1 and g0 > (gamma2_q ** int(dp_1[0][0])) + 1e-12:
                sr1 += 1
            if reg == 2 and g0 > (gamma2_q ** int(dp_2[0][0])) + 1e-12:
                sr2 += 1
            return (reg_map, sr1, sr2)

        reg_map, sr1, sr2 = reduce(_eval_r, range(1, mod_2k), ({1: [], 2: [], 3: []}, 0, 0))
        all_vals = tuple(reg_map[1]) + tuple(reg_map[2]) + tuple(reg_map[3])
        sum_g = sum(x[0] for x in all_vals)
        sum_g2 = sum(x[0] ** 2 for x in all_vals)

        def _reg_stats(reg_id: int) -> Dict[str, object]:
            vals = reg_map[reg_id]
            return {
                "n": len(vals),
                "max_g": float(f"{max((x[0] for x in vals), default=0.0):.4e}"),
                "sum_g2": float(f"{sum(x[0] ** 2 for x in vals):.4e}"),
            }

        reg_summary = {
            "R1": _reg_stats(1),
            "R2": _reg_stats(2),
            "R3": _reg_stats(3),
        }
        return {
            "B": b_len,
            "k": k_win,
            "sup_r1_viols": sr1,
            "sup_r2_viols": sr2,
            "sum_g": float(f"{sum_g:.4e}"),
            "sum_g2": float(f"{sum_g2:.6e}"),
            "regimes": reg_summary,
        }

    rows = tuple(map(_eval_bk, bk_list))
    sum_g2_vals = tuple(float(r["sum_g2"]) for r in rows)
    l2_monotone_decay = all(sum_g2_vals[i + 1] < sum_g2_vals[i] for i in range(len(sum_g2_vals) - 1))
    sep_rows, foil2_ok = foil2_continuation_separation(k_sep)
    return {
        "c_shell": c_shell,
        "c_quiet": c_quiet,
        "gamma2_q": round(gamma2_q, 6),
        "sup_r1_viols": sum(int(r["sup_r1_viols"]) for r in rows),
        "sup_r2_viols": sum(int(r["sup_r2_viols"]) for r in rows),
        "l2_monotone_decay": l2_monotone_decay,
        "foil2_separated": foil2_ok,
        "rows": list(rows),
        "sep_rows": list(sep_rows),
    }


@dataclass(frozen=True)
class ThreeRegimeKInvariantConfig:
    """Configuration for Wall 1 Core #589 all-frequency 3-regime & lattice collinearity probe."""

    max_bits: int = 72
    c_shell: int = 24
    seed: int = 42


class ThreeRegimeKInvariantProbe(Probe):
    """Wall 1 Core #589 probe verifying 100% 3-regime coverage, K(s,j) invariance, & 2x2 collinearity."""

    name = "all_frequency_three_regime_k_invariant_and_lattice_collinearity"

    def run(self, config: object = None) -> ProbeResult:
        cfg = config if isinstance(config, ThreeRegimeKInvariantConfig) else ThreeRegimeKInvariantConfig()
        b_nh = tuple(b for b in (36, 48, 60, 72) if b <= max(36, cfg.max_bits))
        bk_k = tuple(item for item in ((36, 6), (48, 8), (60, 10)) if item[0] <= max(36, cfg.max_bits))
        bk_lat = tuple(item for item in ((36, 6), (48, 8), (60, 10), (72, 12)) if item[0] <= max(36, cfg.max_bits))

        nh_res = exact_four_pow_zv_and_near_half_audit(b_list=b_nh, c_shell=cfg.c_shell)
        ki_res = small_gamma_k_invariant_and_trap_escape_audit(bk_list=bk_k, c_shell=cfg.c_shell)
        lat_res = regime3_lattice_collinearity_audit(bk_list=bk_lat, c_shell=cfg.c_shell)
        l2_res = three_regime_l2_energy_and_supermartingale_audit(bk_list=bk_k, c_shell=cfg.c_shell)

        zero_viols = (
            int(nh_res["zv4_viols"]) == 0
            and int(nh_res["r2_par_viols"]) == 0
            and int(nh_res["cov_viols"]) == 0
            and int(nh_res["r2_dich_viols"]) == 0
            and int(nh_res["half_exact_viols"]) == 0
            and int(nh_res["r2_tilde_k_viols"]) == 0
            and int(ki_res["int_viols"]) == 0
            and int(ki_res["size_viols"]) == 0
            and int(ki_res["step4_viols"]) == 0
            and int(ki_res["trap_escape_viols"]) == 0
            and int(ki_res["xi1_tv1_viols"]) == 0
            and int(lat_res["collin_viols"]) == 0
            and int(l2_res["sup_r1_viols"]) == 0
            and int(l2_res["sup_r2_viols"]) == 0
            and bool(l2_res["l2_monotone_decay"])
            and bool(l2_res["foil2_separated"])
        )
        barriers = bool(nh_res["cantor_two_thirds_barrier_hit"]) and bool(
            lat_res["ridout_short_generator_barrier_hit"]
        )
        verdict = Verdict.PASSED if zero_viols else Verdict.KILLED
        mode = (
            "three_regime_100pct_cleared_cantor_and_ridout_barrier"
            if (zero_viols and barriers)
            else ("three_regime_verified" if zero_viols else "three_regime_violation")
        )
        metrics = {
            "zv4_viols": nh_res["zv4_viols"],
            "r2_par_viols": nh_res["r2_par_viols"],
            "cov_viols": nh_res["cov_viols"],
            "r2_dich_viols": nh_res["r2_dich_viols"],
            "half_exact_viols": nh_res["half_exact_viols"],
            "r2_tilde_k_viols": nh_res["r2_tilde_k_viols"],
            "int_viols": ki_res["int_viols"],
            "size_viols": ki_res["size_viols"],
            "step4_viols": ki_res["step4_viols"],
            "trap_escape_viols": ki_res["trap_escape_viols"],
            "xi1_tv1_viols": ki_res["xi1_tv1_viols"],
            "collin_viols": lat_res["collin_viols"],
            "sup_r1_viols": l2_res["sup_r1_viols"],
            "sup_r2_viols": l2_res["sup_r2_viols"],
            "l2_monotone_decay": l2_res["l2_monotone_decay"],
            "foil2_separated": l2_res["foil2_separated"],
            "total_edges_checked": ki_res["total_edges_checked"],
            "total_long_pairs": lat_res["total_long_pairs"],
            "max_r3_on_long_global": lat_res["max_r3_on_long_global"],
            "cantor_two_thirds_barrier_hit": nh_res["cantor_two_thirds_barrier_hit"],
            "ridout_short_generator_barrier_hit": lat_res["ridout_short_generator_barrier_hit"],
            "near_half": nh_res,
            "k_invariant": ki_res,
            "lattice": lat_res,
            "l2_energy": l2_res,
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=mode,
            seed=cfg.seed,
            metrics=metrics,
        )


# APAF Bioinformatics | three_regime_k_invariant.py | Approved | 2026-12-18
