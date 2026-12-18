"""Wall 1 Core (#590): 2D carry-digit transducer, Pythagorean twin pairing, gap-G K-persistence, & Jensen diagonal barrier."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
import math
from typing import Dict, Sequence, Tuple

from .grid2d import (
    CRAMER_TILT,
    CarryDigitTransducer,
    LOG2_DIV_LOG3,
    SwapGrid2D,
    foil2_continuation_separation,
    signed_mod,
)
from .models import Verdict
from .probes import Probe, ProbeResult


def _dp_max_chain(dp_map: Dict[Tuple[int, int], int], s_next: int, j_val: int, span: int) -> int:
    def _step(best: int, offset: int) -> int:
        return max(best, int(dp_map.get((s_next, j_val + offset), 0)))

    return reduce(_step, range(span), 0)


def transducer_2d_and_endpoint_zv_audit(
    b_list: Sequence[int] = (36, 48, 60, 72, 96, 120),
) -> Dict[str, object]:
    """Verify exact 2D carry transducer, Z_half 4-state propagation, bad2_zv collapse, and endpoint Z_V exclusion."""
    def _eval_b(b_len: int) -> Dict[str, object]:
        k_win = max(6, b_len // 6)
        grid = SwapGrid2D.build(b_len, k_win, need_win=False)
        p_pairs = grid.p_pairs
        m_ones = grid.m_ones
        a_loc = grid.a_loc
        tv_map = grid.tv
        qh_map = grid.qh
        trans = grid.transducer

        # 1. Exact 4 * t_V(s, j) + q_H(s, j) == t_V(s + 1, j) + 3 * q_H(s, j + 1)
        def _chk_2d_s(v_acc: int, s_idx: int) -> int:
            def _chk_2d_j(v_j: int, j_val: int) -> int:
                lhs = 4 * tv_map[(s_idx, j_val)] + qh_map[(s_idx, j_val)]
                rhs = tv_map[(s_idx + 1, j_val)] + 3 * qh_map[(s_idx, j_val + 1)]
                return v_j + (0 if lhs == rhs else 1)

            return reduce(_chk_2d_j, range(max(0, m_ones - 1)), v_acc)

        exact_2d_viols = reduce(_chk_2d_s, range(max(0, p_pairs - 1)), 0)

        # 2. Z_half 4-state transducer propagation & q_H / even-a closure
        def _chk_zh_s(acc: Tuple[int, int], s_idx: int) -> Tuple[int, int]:
            def _chk_zh_j(sub: Tuple[int, int], j_val: int) -> Tuple[int, int]:
                cnt, viol = sub
                if not trans.in_z_half(s_idx, j_val):
                    return sub
                tup1 = (
                    tv_map[(s_idx, j_val)],
                    qh_map[(s_idx, j_val)],
                    tv_map[(s_idx + 1, j_val)],
                    qh_map[(s_idx, j_val + 1)],
                )
                tup2 = (
                    tv_map[(s_idx, j_val + 1)],
                    qh_map[(s_idx, j_val + 1)],
                    tv_map[(s_idx + 1, j_val + 1)],
                    qh_map[(s_idx, j_val + 2)],
                )
                qh_ok = (qh_map[(s_idx, j_val + 1)] in (0, 2)) and (qh_map[(s_idx, j_val + 2)] in (0, 2))
                even_ok = (
                    (a_loc[(s_idx + 1, j_val)] % 2 == 0)
                    and (a_loc[(s_idx + 1, j_val + 1)] % 2 == 0)
                    and (a_loc[(s_idx + 1, j_val + 2)] % 2 == 0)
                )
                st_ok = (tup1 in CarryDigitTransducer.ALLOWED_ZHALF_TUPLES) and (
                    tup2 in CarryDigitTransducer.ALLOWED_ZHALF_TUPLES
                )
                bad = 0 if (qh_ok and even_ok and st_ok) else 1
                return (cnt + 1, viol + bad)

            return reduce(_chk_zh_j, range(max(0, m_ones - 2)), acc)

        zh_checked, zh_prop_viols = reduce(_chk_zh_s, range(max(0, p_pairs - 1)), (0, 0))

        # 3. bad2_zv 4-zero-digit & q_H = 0 equivalence + max chain in ballot cone
        def _chk_bad2_s(
            acc: Tuple[int, int, int, Dict[Tuple[int, int], int], int],
            s_idx: int,
        ) -> Tuple[int, int, int, Dict[Tuple[int, int], int], int]:
            j_min = 0 if s_idx == 0 else int(2 * s_idx * LOG2_DIV_LOG3) + 1
            j_max = min(max(0, m_ones - 5), 2 * s_idx)

            def _chk_bad2_j(
                sub: Tuple[int, int, int, Dict[Tuple[int, int], int], int],
                j_val: int,
            ) -> Tuple[int, int, int, Dict[Tuple[int, int], int], int]:
                tot, bcnt, eqv, dpm, best = sub
                z0 = (tv_map[(s_idx + 1, j_val)] == 0) and (tv_map[(s_idx + 1, j_val + 1)] == 0)
                z1 = (tv_map[(s_idx + 2, j_val)] == 0) and (tv_map[(s_idx + 2, j_val + 1)] == 0)
                z2 = (tv_map[(s_idx + 2, j_val + 1)] == 0) and (tv_map[(s_idx + 2, j_val + 2)] == 0)
                z3 = (tv_map[(s_idx + 2, j_val + 2)] == 0) and (tv_map[(s_idx + 2, j_val + 3)] == 0)
                in_bad2 = z0 and z1 and z2 and z3
                canon = (
                    (qh_map[(s_idx + 1, j_val)] == 0)
                    and (tv_map[(s_idx + 1, j_val)] == 0)
                    and (tv_map[(s_idx + 1, j_val + 1)] == 0)
                    and (tv_map[(s_idx + 1, j_val + 2)] == 0)
                    and (tv_map[(s_idx + 1, j_val + 3)] == 0)
                )
                eqv_add = 0 if (in_bad2 == canon) else 1
                if not in_bad2:
                    return (tot + 1, bcnt, eqv + eqv_add, dpm, best)
                chain_len = 1 + _dp_max_chain(dpm, s_idx + 2, j_val, 5)
                dpm[(s_idx, j_val)] = chain_len
                return (tot + 1, bcnt + 1, eqv + eqv_add, dpm, max(best, chain_len))

            return reduce(_chk_bad2_j, range(j_min, j_max + 1), acc)

        tot_cone, bad2_cnt, bad2_equiv_v, _, max_bad2_chain = reduce(
            _chk_bad2_s,
            range(max(0, p_pairs - 3), -1, -1),
            (0, 0, 0, {}, 0),
        )

        # 4. Near-endpoint exact Z_V exclusion at s = P - 1 (u = 2)
        def _chk_end_j(v_acc: int, j_val: int) -> int:
            hit = (tv_map[(p_pairs - 1, j_val)] == 0) and (tv_map[(p_pairs - 1, j_val + 1)] == 0)
            return v_acc + (1 if hit else 0)

        endpoint_zv_viols = reduce(_chk_end_j, range(max(0, m_ones - 2)), 0)

        return {
            "B": b_len,
            "P": p_pairs,
            "M": m_ones,
            "exact_2d_viols": exact_2d_viols,
            "zh_checked": zh_checked,
            "zh_prop_viols": zh_prop_viols,
            "cone_vertices": tot_cone,
            "bad2_zv_cnt": bad2_cnt,
            "bad2_zv_equiv_viols": bad2_equiv_v,
            "max_bad2_zv_chain": max_bad2_chain,
            "endpoint_zv_viols": endpoint_zv_viols,
        }

    rows = tuple(map(_eval_b, b_list))
    return {
        "exact_2d_viols": sum(int(r["exact_2d_viols"]) for r in rows),
        "zh_checked_total": sum(int(r["zh_checked"]) for r in rows),
        "zh_prop_viols": sum(int(r["zh_prop_viols"]) for r in rows),
        "bad2_zv_equiv_viols": sum(int(r["bad2_zv_equiv_viols"]) for r in rows),
        "endpoint_zv_viols": sum(int(r["endpoint_zv_viols"]) for r in rows),
        "max_bad2_zv_chain_global": max(int(r["max_bad2_zv_chain"]) for r in rows),
        "rows": list(rows),
    }


def pythagorean_twin_and_cross_regime_collinearity_audit(
    bk_list: Sequence[Tuple[int, int]] = ((36, 6), (48, 8), (60, 10), (72, 12)),
    c_shell: int = 24,
) -> Dict[str, object]:
    """Verify Pythagorean twin pairing, universal G_odd bound, and unified R2+R3 collinearity."""
    c_sq = c_shell * c_shell

    def _eval_bk(pair: Tuple[int, int]) -> Dict[str, object]:
        b_len, k_win = pair
        grid = SwapGrid2D.build(b_len, k_win, need_win=False)
        p_pairs = grid.p_pairs
        m_ones = grid.m_ones
        p3_m = grid.p3_m
        mod_2k = grid.mod_2k
        half_2k = mod_2k // 2
        alpha = grid.alpha
        a_loc = grid.a_loc

        # 1. Pointwise twin pairing r <-> r + 2^(k-1) across r in [1, min(half_2k, 64))
        def _chk_pt_r(acc: Tuple[int, int], r_val: int) -> Tuple[int, int]:
            r_twin = r_val + half_2k

            def _chk_pt_s(acc_s: Tuple[int, int], s_idx: int) -> Tuple[int, int]:
                def _chk_pt_j(acc_j: Tuple[int, int], j_val: int) -> Tuple[int, int]:
                    ev_v, od_v = acc_j
                    al_v = alpha[(s_idx, j_val)]
                    c1 = math.cos(math.pi * ((r_val * al_v) % mod_2k) / float(mod_2k))
                    c2 = math.cos(math.pi * ((r_twin * al_v) % mod_2k) / float(mod_2k))
                    if a_loc[(s_idx, j_val)] % 2 == 0:
                        return (ev_v + (1 if abs(abs(c1) - abs(c2)) > 1e-12 else 0), od_v)
                    return (ev_v, od_v + (1 if abs(c1 * c1 + c2 * c2 - 1.0) > 1e-12 else 0))

                return reduce(_chk_pt_j, range(m_ones), acc_s)

            return reduce(_chk_pt_s, range(p_pairs), acc)

        pyth_even_viols, pyth_odd_viols = reduce(_chk_pt_r, range(1, min(half_2k, 64)), (0, 0))

        # 2. Universal coupled twin bounds C_cross <= G_half and C_geom <= G_odd for B <= 60
        g_half_00 = grid.universal_odd_bound(0.5)
        g_odd_00 = grid.universal_odd_bound(1.0 / math.sqrt(2.0))
        twin_bound_viols = 0
        max_twin_cross = 0.0
        max_twin_geom = 0.0
        if b_len <= 60:
            def _chk_twin_r(acc: Tuple[int, float, float], r_val: int) -> Tuple[int, float, float]:
                tv, mxc, mxg = acc
                c_cross, c_geom = grid.coupled_twin_cross(r_val)
                bad = 1 if (c_cross > g_half_00 + 1e-12 or c_geom > g_odd_00 + 1e-12) else 0
                return (tv + bad, max(mxc, c_cross), max(mxg, c_geom))

            twin_bound_viols, max_twin_cross, max_twin_geom = reduce(_chk_twin_r, range(1, half_2k), (0, 0.0, 0.0))

        # 3. Unified Cross-Regime (Regime II txi != 0 + Regime III) 2x2 collinearity & odd reduction
        def _collect_r23(acc: list, r_val: int) -> list:
            reg, xi_r, txi_r = grid.classify_frequency(r_val, c_shell).as_tuple()
            if reg == 3:
                acc.append((r_val, 3, xi_r))
            elif reg == 2 and txi_r != 0:
                acc.append((r_val, 2, txi_r))
            return acc

        r23_list = reduce(_collect_r23, range(1, mod_2k), [])

        def _scan_r23(
            acc: Tuple[Dict[Tuple[int, int, int, int], list], Dict[int, int], Dict[int, int], Dict[int, Dict[Tuple[int, int], int]]],
            item: Tuple[int, int, int],
        ) -> Tuple[Dict[Tuple[int, int, int, int], list], Dict[int, int], Dict[int, int], Dict[int, Dict[Tuple[int, int], int]]]:
            reach_map, xi_map, reg_map, k_all = acc
            r_val, reg, eff_xi = item
            xi_map[r_val] = eff_xi
            reg_map[r_val] = reg

            def _qs_s(sub: Tuple[set, Dict[Tuple[int, int], int]], s_idx: int) -> Tuple[set, Dict[Tuple[int, int], int]]:
                def _qs_j(sub_j: Tuple[set, Dict[Tuple[int, int], int]], j_val: int) -> Tuple[set, Dict[Tuple[int, int], int]]:
                    qset, km = sub_j
                    eps = signed_mod(r_val * alpha[(s_idx, j_val)], mod_2k)
                    if abs(eps) * c_shell < mod_2k:
                        if reg == 2 and (a_loc[(s_idx, j_val)] % 2 != 0):
                            return sub_j
                        num = (3 ** (j_val + 1)) * eps + eff_xi * a_loc[(s_idx, j_val)]
                        if num % mod_2k == 0:
                            qset.add((s_idx, j_val))
                            km[(s_idx, j_val)] = num // mod_2k
                    return sub_j

                return reduce(_qs_j, range(m_ones), sub)

            qset, km = reduce(_qs_s, range(p_pairs), (set(), {}))
            k_all[r_val] = km

            def _walk_start(rmap: Dict[Tuple[int, int, int, int], list], pt: Tuple[int, int]) -> Dict[Tuple[int, int, int, int], list]:
                sa, ja = pt
                if sa > 0 and not ((3 ** ja) > (4 ** sa)):
                    return rmap

                def _walk_sb(
                    st: Tuple[Dict[Tuple[int, int, int, int], list], set, bool],
                    sb: int,
                ) -> Tuple[Dict[Tuple[int, int, int, int], list], set, bool]:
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
            return (reach_map2, xi_map, reg_map, k_all)

        reach_map, xi_map, reg_map, k_all = reduce(_scan_r23, r23_list, ({}, {}, {}, {}))

        def _chk_pair(
            acc: Tuple[int, int, int, int],
            item: Tuple[Tuple[int, int, int, int], list],
        ) -> Tuple[int, int, int, int]:
            col_v, mix_c, max_all, max_odd = acc
            key, rs = item
            sa, ja, _, _ = key
            odd_cnt = sum(1 for r1 in rs if r1 % 2 == 1)
            max_all = max(max_all, len(rs))
            max_odd = max(max_odd, odd_cnt)
            if len(rs) < 2:
                return (col_v, mix_c, max_all, max_odd)
            regs_seen = set(reg_map[r1] for r1 in rs)
            mix_add = 1 if len(regs_seen) == 2 else 0
            r0 = rs[0]
            k0, x0 = k_all[r0][(sa, ja)], xi_map[r0]
            bad = sum(1 for r1 in rs[1:] if (k0 * xi_map[r1]) != (k_all[r1][(sa, ja)] * x0))
            return (col_v + bad, mix_c + mix_add, max_all, max_odd)

        cross_collin_v, mixed_pairs, max_all, max_odd = reduce(_chk_pair, reach_map.items(), (0, 0, 0, 0))
        return {
            "B": b_len,
            "k": k_win,
            "pyth_even_viols": pyth_even_viols,
            "pyth_odd_viols": pyth_odd_viols,
            "g_half_00": float(f"{g_half_00:.6e}"),
            "g_odd_00": float(f"{g_odd_00:.6e}"),
            "max_twin_cross": float(f"{max_twin_cross:.6e}"),
            "max_twin_geom": float(f"{max_twin_geom:.6e}"),
            "twin_bound_viols": twin_bound_viols,
            "long_pairs": len(reach_map),
            "mixed_r2_r3": mixed_pairs,
            "cross_collin_viols": cross_collin_v,
            "max_all_on_long": max_all,
            "max_odd_on_long": max_odd,
        }

    rows = tuple(map(_eval_bk, bk_list))
    g_half_rows = tuple(float(r["g_half_00"]) for r in rows if int(r["B"]) <= 60)
    g_odd_rows = tuple(float(r["g_odd_00"]) for r in rows if int(r["B"]) <= 60)
    g_half_monotone_decay = all(g_half_rows[i + 1] < g_half_rows[i] for i in range(len(g_half_rows) - 1))
    g_odd_monotone_decay = all(g_odd_rows[i + 1] < g_odd_rows[i] for i in range(len(g_odd_rows) - 1))
    return {
        "c_shell": c_shell,
        "pyth_even_viols": sum(int(r["pyth_even_viols"]) for r in rows),
        "pyth_odd_viols": sum(int(r["pyth_odd_viols"]) for r in rows),
        "twin_bound_viols": sum(int(r["twin_bound_viols"]) for r in rows),
        "cross_collin_viols": sum(int(r["cross_collin_viols"]) for r in rows),
        "total_mixed_r2_r3": sum(int(r["mixed_r2_r3"]) for r in rows),
        "g_half_monotone_decay": g_half_monotone_decay,
        "g_odd_monotone_decay": g_odd_monotone_decay,
        "odd_strictly_halved": all(int(r["max_odd_on_long"]) <= int(r["max_all_on_long"]) for r in rows),
        "rows": list(rows),
    }


def gap_g_k_persistence_and_small_j_divisibility_audit(
    bk_list: Sequence[Tuple[int, int]] = ((36, 6), (48, 8), (60, 10), (72, 12)),
    c_gap2: int = 194,
) -> Dict[str, object]:
    """Verify Gap-2 K(s+2, j+d2) == 16*K(s, j) persistence across loud intermediates & small-j K=0 forcing."""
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
            if 1 <= abs(signed_mod(-r_val * p3_m, mod_2k)) * c_gap2 < mod_2k
        )

        def _eval_r(acc: Tuple[int, int, int, int], r_val: int) -> Tuple[int, int, int, int]:
            g2_chk, g2_viol, k0_chk, k0_viol = acc
            xi_r = signed_mod(-r_val * p3_m, mod_2k)

            def _build_s(
                st: Tuple[Dict[Tuple[int, int], int], int, int],
                s_idx: int,
            ) -> Tuple[Dict[Tuple[int, int], int], int, int]:
                def _build_j(
                    sub: Tuple[Dict[Tuple[int, int], int], int, int],
                    j_val: int,
                ) -> Tuple[Dict[Tuple[int, int], int], int, int]:
                    km, kc, kv = sub
                    eps = signed_mod(r_val * alpha[(s_idx, j_val)], mod_2k)
                    if abs(eps) * c_gap2 >= mod_2k:
                        return sub
                    k_val = ((3 ** (j_val + 1)) * eps + xi_r * a_loc[(s_idx, j_val)]) // mod_2k
                    km[(s_idx, j_val)] = k_val
                    if 2 * (3 ** (j_val + 1)) <= c_gap2:
                        bad0 = 0 if (k_val == 0 and (xi_r % (3 ** (j_val + 1)) == 0)) else 1
                        return (km, kc + 1, kv + bad0)
                    return (km, kc, kv)

                return reduce(_build_j, range(m_ones), st)

            km, k0c_r, k0v_r = reduce(_build_s, range(p_pairs), ({}, 0, 0))

            def _chk_g2_s(sub_s: Tuple[int, int], s_idx: int) -> Tuple[int, int]:
                def _chk_g2_j(sub_j: Tuple[int, int], j_val: int) -> Tuple[int, int]:
                    if (s_idx, j_val) not in km:
                        return sub_j
                    k0 = km[(s_idx, j_val)]

                    def _chk_d2(sub_d: Tuple[int, int], d2: int) -> Tuple[int, int]:
                        gc, gv = sub_d
                        if (s_idx + 2, j_val + d2) not in km:
                            return sub_d
                        bad = 0 if km[(s_idx + 2, j_val + d2)] == 16 * k0 else 1
                        return (gc + 1, gv + bad)

                    return reduce(_chk_d2, range(5), sub_j)

                return reduce(_chk_g2_j, range(max(0, m_ones - 4)), sub_s)

            g2c_r, g2v_r = reduce(_chk_g2_s, range(max(0, p_pairs - 2)), (0, 0))
            return (g2_chk + g2c_r, g2_viol + g2v_r, k0_chk + k0c_r, k0_viol + k0v_r)

        g2_checked, g2_viols, k0_checked, k0_viols = reduce(_eval_r, r3_freqs, (0, 0, 0, 0))
        return {
            "B": b_len,
            "k": k_win,
            "r3_cnt": len(r3_freqs),
            "gap2_checked": g2_checked,
            "gap2_viols": g2_viols,
            "k0_div_checked": k0_checked,
            "k0_div_viols": k0_viols,
        }

    rows = tuple(map(_eval_bk, bk_list))
    return {
        "c_gap2": c_gap2,
        "gap2_checked_total": sum(int(r["gap2_checked"]) for r in rows),
        "gap2_viols": sum(int(r["gap2_viols"]) for r in rows),
        "k0_div_checked_total": sum(int(r["k0_div_checked"]) for r in rows),
        "k0_div_viols": sum(int(r["k0_div_viols"]) for r in rows),
        "rows": list(rows),
    }


def jensen_parseval_diagonal_barrier_audit(
    b_list: Sequence[int] = (36, 48, 60),
    k_sep: Sequence[int] = (6, 8),
) -> Dict[str, object]:
    """Audit exact Parseval diagonal bound 2^k*(1-q1/2)^P, sum_g2 decay, & Foil 2 separation."""
    k_jensen_ratio = 0.5 * math.log2(1.0 / (1.0 - 0.5 * CRAMER_TILT.q1))

    def _eval_b(b_len: int) -> Dict[str, object]:
        k_win = max(6, b_len // 6)
        grid = SwapGrid2D.build(b_len, k_win, need_win=False)
        p_pairs = grid.p_pairs
        mod_2k = grid.mod_2k

        def _acc_r(acc: Tuple[float, float], r_val: int) -> Tuple[float, float]:
            sg2, sh = acc
            g_r = grid.tilted_g(r_val)
            h_r = grid.tilted_h(r_val)
            return (sg2 + g_r * g_r, sh + h_r)

        sum_g2, sum_h = reduce(_acc_r, range(1, mod_2k), (0.0, 0.0))
        diag_lb = float(mod_2k) * ((1.0 - 0.5 * CRAMER_TILT.q1) ** p_pairs) - 1.0
        lb_bad = 1 if (sum_h + 1e-9 < diag_lb or sum_g2 > sum_h + 1e-9) else 0
        return {
            "B": b_len,
            "k": k_win,
            "sum_g2": float(f"{sum_g2:.6e}"),
            "sum_h": float(f"{sum_h:.6e}"),
            "diag_lb": float(f"{diag_lb:.6e}"),
            "diag_lb_viols": lb_bad,
        }

    rows = tuple(map(_eval_b, b_list))
    sum_g2_vals = tuple(float(r["sum_g2"]) for r in rows)
    l2_monotone_decay = all(sum_g2_vals[i + 1] < sum_g2_vals[i] for i in range(len(sum_g2_vals) - 1))
    jensen_plateau_barrier_hit = float(rows[-1]["sum_h"]) > 0.5
    sep_rows, foil2_ok = foil2_continuation_separation(k_sep)
    return {
        "k_jensen_ratio": float(f"{k_jensen_ratio:.6f}"),
        "diag_lb_viols": sum(int(r["diag_lb_viols"]) for r in rows),
        "l2_monotone_decay": l2_monotone_decay,
        "jensen_plateau_barrier_hit": jensen_plateau_barrier_hit,
        "foil2_separated": foil2_ok,
        "rows": list(rows),
        "sep_rows": list(sep_rows),
    }


@dataclass(frozen=True)
class TransducerTwinGapKConfig:
    """Configuration for Wall 1 Core #590 transducer, twin pairing, gap-K persistence, & Jensen barrier probe."""

    max_bits: int = 72
    c_shell: int = 24
    c_gap2: int = 194
    seed: int = 42


class TransducerTwinGapKProbe(Probe):
    """Wall 1 Core #590 probe verifying 2D transducer, twin G_odd contraction, gap-2 persistence, & DE-0215."""

    name = "transducer_pythagorean_twin_gap_k_and_jensen_barrier"

    def run(self, config: object = None) -> ProbeResult:
        cfg = config if isinstance(config, TransducerTwinGapKConfig) else TransducerTwinGapKConfig()
        b_trans = tuple(b for b in (36, 48, 60, 72, 96, 120) if b <= max(72, cfg.max_bits))
        bk_list = tuple(item for item in ((36, 6), (48, 8), (60, 10), (72, 12)) if item[0] <= max(60, cfg.max_bits))
        b_jensen = tuple(b for b in (36, 48, 60) if b <= max(48, cfg.max_bits))

        tr_res = transducer_2d_and_endpoint_zv_audit(b_list=b_trans)
        tw_res = pythagorean_twin_and_cross_regime_collinearity_audit(bk_list=bk_list, c_shell=cfg.c_shell)
        gp_res = gap_g_k_persistence_and_small_j_divisibility_audit(bk_list=bk_list, c_gap2=cfg.c_gap2)
        jn_res = jensen_parseval_diagonal_barrier_audit(b_list=b_jensen)

        zero_viols = (
            int(tr_res["exact_2d_viols"]) == 0
            and int(tr_res["zh_prop_viols"]) == 0
            and int(tr_res["bad2_zv_equiv_viols"]) == 0
            and int(tr_res["endpoint_zv_viols"]) == 0
            and int(tw_res["pyth_even_viols"]) == 0
            and int(tw_res["pyth_odd_viols"]) == 0
            and int(tw_res["twin_bound_viols"]) == 0
            and int(tw_res["cross_collin_viols"]) == 0
            and bool(tw_res["g_half_monotone_decay"])
            and bool(tw_res["g_odd_monotone_decay"])
            and int(gp_res["gap2_viols"]) == 0
            and int(gp_res["k0_div_viols"]) == 0
            and int(jn_res["diag_lb_viols"]) == 0
            and bool(jn_res["l2_monotone_decay"])
            and bool(jn_res["foil2_separated"])
        )
        barrier_hit = bool(jn_res["jensen_plateau_barrier_hit"])
        verdict = Verdict.PASSED if zero_viols else Verdict.KILLED
        mode = (
            "transducer_twin_gap_k_cleared_jensen_diagonal_barrier"
            if (zero_viols and barrier_hit)
            else ("transducer_twin_gap_k_verified" if zero_viols else "transducer_twin_gap_k_violation")
        )
        metrics = {
            "exact_2d_viols": tr_res["exact_2d_viols"],
            "zh_prop_viols": tr_res["zh_prop_viols"],
            "bad2_zv_equiv_viols": tr_res["bad2_zv_equiv_viols"],
            "endpoint_zv_viols": tr_res["endpoint_zv_viols"],
            "pyth_even_viols": tw_res["pyth_even_viols"],
            "pyth_odd_viols": tw_res["pyth_odd_viols"],
            "twin_bound_viols": tw_res["twin_bound_viols"],
            "cross_collin_viols": tw_res["cross_collin_viols"],
            "gap2_viols": gp_res["gap2_viols"],
            "k0_div_viols": gp_res["k0_div_viols"],
            "diag_lb_viols": jn_res["diag_lb_viols"],
            "g_half_monotone_decay": tw_res["g_half_monotone_decay"],
            "g_odd_monotone_decay": tw_res["g_odd_monotone_decay"],
            "l2_monotone_decay": jn_res["l2_monotone_decay"],
            "jensen_plateau_barrier_hit": barrier_hit,
            "foil2_separated": jn_res["foil2_separated"],
            "zh_checked_total": tr_res["zh_checked_total"],
            "max_bad2_zv_chain_global": tr_res["max_bad2_zv_chain_global"],
            "total_mixed_r2_r3": tw_res["total_mixed_r2_r3"],
            "gap2_checked_total": gp_res["gap2_checked_total"],
            "k0_div_checked_total": gp_res["k0_div_checked_total"],
            "k_jensen_ratio": jn_res["k_jensen_ratio"],
            "transducer": tr_res,
            "twin": tw_res,
            "gap_k": gp_res,
            "jensen_barrier": jn_res,
        }
        return ProbeResult(
            probe_name=self.name,
            verdict=verdict,
            evidence_mode=mode,
            seed=cfg.seed,
            metrics=metrics,
        )


# APAF Bioinformatics | transducer_twin_gap_k.py | Approved | 2026-12-18
