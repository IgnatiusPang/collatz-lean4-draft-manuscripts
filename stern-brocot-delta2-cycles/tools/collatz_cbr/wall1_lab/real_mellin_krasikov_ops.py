"""Reusable Wall 1 real-Mellin Krasikov-Lagarias dual, zero-wrap tree, and backward-IFS primitives."""

from __future__ import annotations

from dataclasses import dataclass
from functools import reduce
from itertools import accumulate, chain, groupby, takewhile
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .cascade_bhargava_supercrit_ops import exact_ballot_address_tree
from .grid2d import LOG2_3
from .math_primitives import kl_uniform, shannon_entropy_counts
from .models import ShortcutMap
from .wu_target_sieve import detect_orbit_cycle, scan_record_champions, strict_ballot_depth

# Exact Cramér-optimal real-Mellin exponent minimising f(alpha) = 2^(-alpha) + (1/3)*(3/2)^alpha.
ALPHA_STAR: float = math.log(3.0 * math.log(2.0) / math.log(1.5)) / math.log(3.0)
F_ALPHA_STAR: float = (2.0 ** (-ALPHA_STAR)) + (1.0 / 3.0) * (1.5 ** ALPHA_STAR)
PI2_CRIT_SHARE: float = (1.0 - (2.0 ** (-ALPHA_STAR))) / (1.5 ** ALPHA_STAR)
LOG3_2: float = math.log(2.0) / math.log(3.0)
TERNARY_INJ_RATE: float = 2.0 * LOG3_2 - 1.0
ZERO_WRAP_CONST: float = 1.0 - LOG3_2
_NEG_INF: float = -1.0e300


def _prepend_transfer_check_level(s_len: int) -> int:
    """Verify exact 0-prepend and 1-prepend transfer identities for all `z in [0, 2^s)`."""
    mod_s = 1 << s_len
    mod_sp1 = 1 << (s_len + 1)
    min_wrap = (mod_sp1 - 1) // 3

    def _check_z(z_val: int) -> int:
        bad = 0
        z0 = 2 * z_val
        if not (0 <= z0 < mod_sp1 and (z0 & 1) == 0 and (z0 >> 1) == z_val):
            bad += 1
        sig_hits = tuple(filter(lambda sig: (2 * z_val - 1 + sig * mod_sp1) % 3 == 0, (0, 1, 2)))
        if len(sig_hits) != 1:
            return bad + 1
        sig = sig_hits[0]
        z1 = (2 * z_val - 1 + sig * mod_sp1) // 3
        if not (0 <= z1 < mod_sp1 and (z1 & 1) == 1 and (((3 * z1 + 1) >> 1) % mod_s) == z_val):
            bad += 1
        if (sig == 0) != ((z_val % 3) == 2):
            bad += 1
        if sig > 0 and z1 < min_wrap:
            bad += 1
        return bad

    return sum(map(_check_z, range(mod_s)))


def _build_mod3_graph(
    mod_n: int,
    alpha: float,
    excised: frozenset,
) -> Tuple[Tuple[int, ...], Dict[int, int], Tuple[Tuple[Tuple[int, float, int], ...], ...], Dict[Tuple[int, int], Tuple[float, int]]]:
    """Build restricted directed graph on `Z / 3^K Z \\ excised` with log-space edge weights.

    Each edge record in `in_edges[v_idx]` is `(u_idx, log_w, is_odd_step)`.
    """
    verts = tuple(filter(lambda r: r not in excised, range(mod_n)))
    v_to_idx = dict(map(lambda pair: (pair[1], pair[0]), enumerate(verts)))
    step_hi = mod_n // 3
    w0_log = -alpha * math.log(2.0)
    w1_log = alpha * math.log(1.5)

    def _out_edges(r_u: int) -> Tuple[Tuple[int, int, float, int], ...]:
        e0_v = (2 * r_u) % mod_n
        e0 = ((r_u, e0_v, w0_log, 0),) if e0_v not in excised else ()
        if (r_u % 3) != 2:
            return e0
        r_base = ((2 * r_u - 1) // 3) % step_hi

        def _lift(j_idx: int) -> Tuple[Tuple[int, int, float, int], ...]:
            v_r = r_base + j_idx * step_hi
            return ((r_u, v_r, w1_log, 1),) if v_r not in excised else ()

        return e0 + tuple(chain.from_iterable(map(_lift, (0, 1, 2))))

    all_edges = tuple(chain.from_iterable(map(_out_edges, verts)))
    edge_map: Dict[Tuple[int, int], Tuple[float, int]] = {}

    def _insert_edge(
        acc: Tuple[Dict[Tuple[int, int], Tuple[float, int]], List[List[Tuple[int, float, int]]]],
        edge: Tuple[int, int, float, int],
    ) -> Tuple[Dict[Tuple[int, int], Tuple[float, int]], List[List[Tuple[int, float, int]]]]:
        emap, in_lists = acc
        r_u, r_v, lw, is_odd = edge
        u_i = v_to_idx[r_u]
        v_i = v_to_idx[r_v]
        prev = emap.get((r_u, r_v))
        if prev is None or lw > prev[0]:
            emap[(r_u, r_v)] = (lw, is_odd)
        in_lists[v_i].append((u_i, lw, is_odd))
        return acc

    empty_in: List[List[Tuple[int, float, int]]] = [[] for _ in range(len(verts))]
    emap_final, in_lists_final = reduce(_insert_edge, all_edges, (edge_map, empty_in))
    in_edges = tuple(map(tuple, in_lists_final))
    return (verts, v_to_idx, in_edges, emap_final)


def _extract_best_simple_cycle(
    verts: Tuple[int, ...],
    preds: Tuple[Tuple[int, ...], ...],
    start_v: int,
    n_verts: int,
    edge_map: Dict[Tuple[int, int], Tuple[float, int]],
) -> Optional[Tuple[int, int, Tuple[int, ...], float]]:
    """Backtrack Karp DP predecessors to extract a simple cycle `(S, m, residues, mean_log_w)`."""

    def _back_step(
        acc: Tuple[int, Tuple[int, ...]],
        step_k: int,
    ) -> Tuple[int, Tuple[int, ...]]:
        cur_v, path = acc
        prv_v = preds[step_k][cur_v]
        if prv_v < 0:
            return acc
        return (prv_v, path + (prv_v,))

    _, rev_path = reduce(_back_step, range(n_verts, 0, -1), (start_v, (start_v,)))
    fwd_path = tuple(reversed(rev_path))

    # Scan for every repeated-vertex simple cycle slice along fwd_path.
    def _find_cycles(
        acc: Tuple[Dict[int, int], Tuple[Tuple[int, ...], ...]],
        item: Tuple[int, int],
    ) -> Tuple[Dict[int, int], Tuple[Tuple[int, ...], ...]]:
        seen, cycs = acc
        pos, node = item
        if node in seen:
            cyc_slice = fwd_path[seen[node] : pos]
            nxt_seen = dict(seen)
            nxt_seen[node] = pos
            return (nxt_seen, cycs + (cyc_slice,))
        nxt_seen = dict(seen)
        nxt_seen[node] = pos
        return (nxt_seen, cycs)

    _, cycles = reduce(_find_cycles, enumerate(fwd_path), ({}, ()))
    if not cycles:
        return None

    def _score_cycle(cyc_idx: Tuple[int, ...]) -> Tuple[int, int, Tuple[int, ...], float]:
        s_len = len(cyc_idx)
        res_cyc = tuple(map(lambda i: verts[i], cyc_idx))
        pairs = tuple(
            map(lambda p: (res_cyc[p], res_cyc[(p + 1) % s_len]), range(s_len))
        )
        lw_sum = sum(map(lambda uv: edge_map[uv][0], pairs))
        m_odd = sum(map(lambda uv: edge_map[uv][1], pairs))
        return (s_len, m_odd, res_cyc, lw_sum / float(s_len))

    scored = tuple(map(_score_cycle, cycles))
    return max(scored, key=lambda item: item[3])


def _karp_max_cycle_mean(
    mod_n: int,
    alpha: float,
    excised: frozenset,
) -> Dict[str, object]:
    """Compute exact Karp maximum cycle mean (LP dual optimal `rho_adv`) and phantom cycle."""
    verts, _v_to_idx, in_edges, edge_map = _build_mod3_graph(mod_n, alpha, excised)
    n_v = len(verts)
    if n_v == 0:
        return {
            "n_verts": 0,
            "n_excised": len(excised),
            "max_mean": _NEG_INF,
            "rho_adv": 0.0,
            "cycle_s": 0,
            "cycle_m": 0,
            "cycle_seed": None,
            "cycle_exact_rho": 0.0,
            "karp_viol": 0,
        }

    def _dp_step(
        acc: Tuple[Tuple[Tuple[float, ...], ...], Tuple[Tuple[int, ...], ...]],
        _t_idx: int,
    ) -> Tuple[Tuple[Tuple[float, ...], ...], Tuple[Tuple[int, ...], ...]]:
        dp_hist, pred_hist = acc
        prev = dp_hist[-1]

        def _relax(v_i: int) -> Tuple[float, int]:
            ins = in_edges[v_i]
            if not ins:
                return (_NEG_INF, -1)
            best_pair = max(
                map(lambda e: (prev[e[0]] + e[1] if prev[e[0]] > _NEG_INF * 0.5 else _NEG_INF, e[0]), ins),
                key=lambda pair: pair[0],
            )
            return best_pair if best_pair[0] > _NEG_INF * 0.5 else (_NEG_INF, -1)

        relaxed = tuple(map(_relax, range(n_v)))
        nxt_dp = tuple(map(lambda p: p[0], relaxed))
        nxt_pred = tuple(map(lambda p: p[1], relaxed))
        return (dp_hist + (nxt_dp,), pred_hist + (nxt_pred,))

    init_dp = (tuple(0.0 for _ in range(n_v)),)
    init_pred = (tuple(-1 for _ in range(n_v)),)
    dp_hist, pred_hist = reduce(_dp_step, range(n_v), (init_dp, init_pred))
    dp_n = dp_hist[n_v]

    def _karp_v(v_i: int) -> Tuple[float, int]:
        if dp_n[v_i] <= _NEG_INF * 0.5:
            return (_NEG_INF, v_i)
        ratios = tuple(
            map(
                lambda k: (dp_n[v_i] - dp_hist[k][v_i]) / float(n_v - k),
                filter(lambda k: dp_hist[k][v_i] > _NEG_INF * 0.5, range(n_v)),
            )
        )
        return (min(ratios), v_i) if ratios else (_NEG_INF, v_i)

    best_mean, best_v = max(map(_karp_v, range(n_v)), key=lambda p: p[0])
    if best_mean <= _NEG_INF * 0.5:
        return {
            "n_verts": n_v,
            "n_excised": len(excised),
            "max_mean": _NEG_INF,
            "rho_adv": 0.0,
            "cycle_s": 0,
            "cycle_m": 0,
            "cycle_seed": None,
            "cycle_exact_rho": 0.0,
            "karp_viol": 0,
        }
    rho_adv = math.exp(best_mean)
    cyc = _extract_best_simple_cycle(verts, pred_hist, best_v, n_v, edge_map)
    if cyc is None:
        return {
            "n_verts": n_v,
            "n_excised": len(excised),
            "max_mean": best_mean,
            "rho_adv": round(rho_adv, 6),
            "cycle_s": 0,
            "cycle_m": 0,
            "cycle_seed": None,
            "cycle_exact_rho": 0.0,
            "karp_viol": 1,
        }
    s_len, m_odd, res_cyc, cyc_mean = cyc
    exact_rho = ((1.5 ** m_odd) * (2.0 ** (-(s_len - m_odd)))) ** (alpha / float(s_len))
    viol = 1 if (abs(math.exp(cyc_mean) - exact_rho) > 1.0e-7 or exact_rho > rho_adv + 1.0e-7) else 0
    return {
        "n_verts": n_v, "n_excised": len(excised), "max_mean": round(best_mean, 7),
        "rho_adv": round(rho_adv, 6), "cycle_s": s_len, "cycle_m": m_odd,
        "cycle_seed": min(res_cyc), "cycle_exact_rho": round(exact_rho, 6), "karp_viol": viol,
    }


def _uniform_lift_perron(mod_n: int, alpha: float, n_iters: int = 250) -> Tuple[float, int]:
    """Compute Perron eigenvalue of uniform-lift mod-`3^K` transfer matrix via power iteration."""
    step_hi = mod_n // 3
    w0 = 2.0 ** (-alpha)
    w1_div3 = (1.5 ** alpha) / 3.0

    def _build_in(r_u: int) -> Tuple[Tuple[int, int, float], ...]:
        e0 = ((r_u, (2 * r_u) % mod_n, w0),)
        if (r_u % 3) != 2:
            return e0
        r_base = ((2 * r_u - 1) // 3) % step_hi
        return e0 + tuple(map(lambda j: (r_u, r_base + j * step_hi, w1_div3), (0, 1, 2)))

    edges = tuple(chain.from_iterable(map(_build_in, range(mod_n))))
    # Verify exact row sum of uniform-lift transfer operator: w0 + (3/2)^alpha on r==2 mod 3, w0 else.
    w1_full = 1.5 ** alpha
    row_sums = [0.0] * mod_n

    def _accum_rs(acc: List[float], e: Tuple[int, int, float]) -> List[float]:
        acc[e[0]] += e[2]
        return acc

    rs_vec = reduce(_accum_rs, edges, row_sums)
    rs_viol = sum(
        map(
            lambda r: 1
            if abs(rs_vec[r] - ((w0 + w1_full) if (r % 3) == 2 else w0)) > 1.0e-12
            else 0,
            range(mod_n),
        )
    )
    avg_rs = sum(rs_vec) / float(mod_n)
    if abs(avg_rs - F_ALPHA_STAR) > 1.0e-12:
        rs_viol += 1

    def _matvec(vec: Tuple[float, ...]) -> Tuple[float, ...]:
        nxt = [0.0] * mod_n

        def _add(acc: List[float], e: Tuple[int, int, float]) -> List[float]:
            acc[e[1]] += e[2] * vec[e[0]]
            return acc

        return tuple(reduce(_add, edges, nxt))

    def _iter(acc: Tuple[Tuple[float, ...], float], _step: int) -> Tuple[Tuple[float, ...], float]:
        vec, _prev_lam = acc
        nxt = _matvec(vec)
        tot = sum(nxt)
        return (tuple(map(lambda x: x / tot, nxt)), tot)

    init_v = tuple(1.0 / float(mod_n) for _ in range(mod_n))
    _, lam_est = reduce(_iter, range(n_iters), (init_v, 1.0))
    return (lam_est, rs_viol)


def integer_cycle_residues(mod_n: int, seeds: Sequence[int] = (1, 5, 17)) -> frozenset:
    """Return all residues mod `3^K` of negative `3x + 1` orbits of given positive `3x - 1` seeds."""

    def _one_seed(seed_pos: int) -> Tuple[int, ...]:
        neg_s = -seed_pos
        cyc = detect_orbit_cycle(neg_s, 3, 1, 64)
        if cyc is None:
            return (neg_s % mod_n,)
        t0, period_s, _m_cyc, _pk = cyc
        orb = ShortcutMap(3, 1).iterate(neg_s, t0 + period_s)
        return tuple(map(lambda xv: xv % mod_n, orb[t0 : t0 + period_s]))

    return frozenset(chain.from_iterable(map(_one_seed, seeds)))


_integer_cycle_residues = integer_cycle_residues


def supercrit_small_rat_residues(
    mod_n: int,
    max_len: int = 6,
    full_orbit: bool = False,
) -> frozenset:
    """Return mod-`3^K` residues of all supercritical `3`-adic rational cycles of period `<= max_len`."""

    def _len_group(s_len: int) -> Tuple[int, ...]:
        pow2_s = 1 << s_len

        def _word_res(mask: int) -> Tuple[int, ...]:
            bits = tuple(map(lambda j: (mask >> j) & 1, range(s_len)))
            m_ones = sum(bits)
            pow3_m = 3 ** m_ones
            if pow3_m <= pow2_s:
                return ()
            denom = pow3_m - pow2_s

            def _c_step(acc: Tuple[int, int], item: Tuple[int, int]) -> Tuple[int, int]:
                c_cur, m_cur = acc
                j_idx, b_val = item
                return (3 * c_cur + (1 << j_idx), m_cur + 1) if b_val == 1 else (c_cur, m_cur)

            c_val, _ = reduce(_c_step, enumerate(bits), (0, 0))
            inv_d = pow(denom, -1, mod_n)
            x_cur = (-c_val * inv_d) % mod_n
            if not full_orbit:
                return (x_cur,)
            inv2 = pow(2, -1, mod_n)

            def _orb_step(cur_r: int, b_val: int) -> int:
                return ((3 * cur_r + 1) * inv2) % mod_n if b_val == 1 else (cur_r * inv2) % mod_n

            return reduce(lambda acc, b_val: acc + (_orb_step(acc[-1], b_val),), bits[:-1], (x_cur,))

        return tuple(chain.from_iterable(map(_word_res, range(1 << s_len))))

    return frozenset(chain.from_iterable(map(_len_group, range(1, max_len + 1))))


_supercrit_small_rat_residues = supercrit_small_rat_residues


def _group_weights_mod3(
    z_vals: Tuple[int, ...],
    c_abs: int,
    mod_n: int,
    alpha: float,
) -> Dict[int, float]:
    """Accumulate real-Mellin weights `(z + c_abs)^(-alpha)` grouped by `z mod 3^K`."""
    pairs = sorted(map(lambda zv: (zv % mod_n, (float(zv) + float(c_abs)) ** (-alpha)), z_vals), key=lambda p: p[0])
    return dict(map(lambda kg: (kg[0], sum(map(lambda p: p[1], kg[1]))), groupby(pairs, key=lambda p: p[0])))


def _audit_exact_mellin_level(
    l_val: int,
    max_f5_l: int,
    alpha: float,
) -> Tuple[Dict[str, object], int, int]:
    """Compute real-Mellin & one-sided Laplace sums for `3x+c`, `Foil 1d`, and `5x+1` at `L`."""
    mod_2l = 1 << l_val
    mask_2l = mod_2l - 1
    tree_p1 = exact_ballot_address_tree(l_val, 3, 1)
    z_p1 = tuple(map(lambda node: node[0], tree_p1))
    rho_l = float(len(z_p1)) / float(mod_2l)
    lam_wu = 1.0 / max(1.0, float(l_val) ** 2)

    def _stats_for_c(c_val: int) -> Tuple[Dict[str, object], int]:
        c_abs = abs(c_val)
        z_c = z_p1 if c_val == 1 else tuple(map(lambda zv: (c_val * zv) & mask_2l, z_p1))
        mu_c = min(z_c)
        m_bare = sum(map(lambda zv: float(zv) ** (-alpha), z_c))
        m_cpl = sum(map(lambda zv: (float(zv) + float(c_abs)) ** (-alpha), z_c))
        l_lap = sum(map(lambda zv: math.exp(-lam_wu * (float(zv) + float(c_abs))), z_c))
        l_pois = sum(map(lambda zv: math.exp(-rho_l * (float(zv) + float(c_abs))), z_c))
        mv = 0
        if ((float(mu_c) + float(c_abs)) ** (-alpha)) > m_cpl + 1.0e-12:
            mv += 1
        if math.exp(-lam_wu * (float(mu_c) + float(c_abs))) > l_lap + 1.0e-12:
            mv += 1
        return (
            {
                "mu": mu_c,
                "m_bare": round(m_bare, 6),
                "m_cpl": round(m_cpl, 6),
                "l_lap": round(l_lap, 6),
                "l_pois": round(l_pois, 6),
            },
            mv,
        )

    st_p1, mv1 = _stats_for_c(1)
    st_m1, mv2 = _stats_for_c(-1)
    st_p5, mv3 = _stats_for_c(5)
    st_p13, mv4 = _stats_for_c(13)
    markov_v = mv1 + mv2 + mv3 + mv4

    f1d_weight = 2.0 ** (-alpha * float(l_val))
    m_cpl_p1 = float(st_p1["m_cpl"])
    zeta_rat = m_cpl_p1 / max(1.0e-30, rho_l ** alpha)

    f5_m_cpl: Optional[float] = None
    f5_viol = 0
    if l_val <= max_f5_l:
        tree_f5 = exact_ballot_address_tree(l_val, 5, 1)
        z_f5 = tuple(map(lambda node: node[0], tree_f5))
        f5_val = sum(map(lambda zv: (float(zv) + 1.0) ** (-alpha), z_f5))
        f5_m_cpl = round(f5_val, 6)
        if l_val >= 4 and f5_val + 1.0e-12 < (8.0 ** (-alpha)):
            f5_viol = 1

    row: Dict[str, object] = {
        "l_val": l_val, "n_words": len(z_p1), "rho_l": round(rho_l, 6),
        "mu_p1": st_p1["mu"], "m_p1": st_p1["m_cpl"], "l_p1": st_p1["l_lap"],
        "l_pois_p1": st_p1["l_pois"], "zeta_rat": round(zeta_rat, 4),
        "m_m1": st_m1["m_cpl"], "m_p5": st_p5["m_cpl"], "m_p13": st_p13["m_cpl"],
        "f1d_w": round(f1d_weight, 10), "m_f5": f5_m_cpl,
    }
    return (row, markov_v, f5_viol)


def real_mellin_krasikov_dual_profile(
    max_exact_l: int = 20,
    max_k_mod3: int = 5,
    max_emp_k: int = 4,
) -> Dict[str, object]:
    """Audit real-Mellin & Laplace sums, mod-`3^K` lifting defects, and Karp LP dual spectra."""
    eff_l = max(8, max_exact_l)
    eff_k_mod3 = max(2, max_k_mod3)
    eff_emp_k = max(1, max_emp_k)
    max_f5_l = min(14, eff_l)

    prepend_viols = sum(map(_prepend_transfer_check_level, range(1, 10)))

    # Exact #594 multiplicative residue dictionary verification at L = 10.
    l_chk = 10
    mask_chk = (1 << l_chk) - 1
    z_p1_chk = frozenset(map(lambda n: n[0], exact_ballot_address_tree(l_chk, 3, 1)))

    def _chk_dict_c(c_val: int) -> int:
        direct = frozenset(map(lambda n: n[0], exact_ballot_address_tree(l_chk, 3, c_val)))
        mapped = frozenset(map(lambda zv: (c_val * zv) & mask_chk, z_p1_chk))
        return 0 if direct == mapped else 1

    dict_viols = sum(map(_chk_dict_c, (-1, 5, 13)))

    l_grid = tuple(sorted(set(tuple(range(6, eff_l + 1, 2)) + (eff_l,))))
    level_res = tuple(map(lambda lv: _audit_exact_mellin_level(lv, max_f5_l, ALPHA_STAR), l_grid))
    level_rows = tuple(map(lambda item: item[0], level_res))
    markov_viols = sum(map(lambda item: item[1] + item[2], level_res))

    # Empirical mod-3^K real-Mellin stratification & 3-adic lifting defect.
    emp_ls = tuple(sorted(set(filter(lambda lv: lv <= eff_l, (12, 16, eff_l)))))

    def _emp_strat_for_l(l_val: int) -> Tuple[Dict[str, object], ...]:
        z_p1 = tuple(map(lambda n: n[0], exact_ballot_address_tree(l_val, 3, 1)))
        mask_2l = (1 << l_val) - 1
        z_m1 = tuple(map(lambda zv: (-zv) & mask_2l, z_p1))
        tot_p1 = sum(map(lambda zv: (float(zv) + 1.0) ** (-ALPHA_STAR), z_p1))
        tot_m1 = sum(map(lambda zv: (float(zv) + 1.0) ** (-ALPHA_STAR), z_m1))

        def _one_k(k_val: int) -> Dict[str, object]:
            mod_n = 3 ** k_val
            grp_p1 = _group_weights_mod3(z_p1, 1, mod_n, ALPHA_STAR)
            grp_m1 = _group_weights_mod3(z_m1, 1, mod_n, ALPHA_STAR)
            pi_2_p1 = sum(map(lambda kv: kv[1], filter(lambda kv: (kv[0] % 3) == 2, grp_p1.items()))) / tot_p1
            neg1_p1 = grp_p1.get(mod_n - 1, 0.0) / tot_p1
            pos1_m1 = grp_m1.get(1, 0.0) / tot_m1
            lift_max = 1.0
            if k_val >= 2:
                prev_n = mod_n // 3
                grp_prev = _group_weights_mod3(z_p1, 1, prev_n, ALPHA_STAR)

                def _ratio(r0: int) -> float:
                    den = grp_prev.get(r0, 0.0)
                    if den <= 0.0:
                        return 0.0
                    top_kid = max(map(lambda j: grp_p1.get(r0 + j * prev_n, 0.0), (0, 1, 2)))
                    return top_kid / den

                lift_max = max(map(_ratio, range(prev_n)))
            return {
                "l_val": l_val,
                "k_mod3": k_val,
                "mod_n": mod_n,
                "pi2_p1": round(pi_2_p1, 5),
                "neg1_p1": round(neg1_p1, 5),
                "pos1_m1": round(pos1_m1, 5),
                "lift_max": round(lift_max, 5),
            }

        return tuple(map(_one_k, range(1, eff_emp_k + 1)))

    emp_strat_rows = tuple(chain.from_iterable(map(_emp_strat_for_l, emp_ls)))

    # Uniform-lift Perron eigenvalue & exact Karp LP dual spectral audit on Z/3^K Z.
    def _karp_for_k(k_val: int) -> Tuple[Dict[str, object], int, int]:
        mod_n = 3 ** k_val
        rho_unif, uv = _uniform_lift_perron(mod_n, ALPHA_STAR, n_iters=250)
        ex_neg1 = frozenset((mod_n - 1,))
        ex_int = _integer_cycle_residues(mod_n, (1, 5, 17))
        ex_rat = ex_int | _supercrit_small_rat_residues(mod_n, max_len=6)
        r_full = _karp_max_cycle_mean(mod_n, ALPHA_STAR, frozenset())
        r_neg1 = _karp_max_cycle_mean(mod_n, ALPHA_STAR, ex_neg1)
        r_int = _karp_max_cycle_mean(mod_n, ALPHA_STAR, ex_int)
        r_rat = _karp_max_cycle_mean(mod_n, ALPHA_STAR, ex_rat)
        expected_full = 1.5 ** ALPHA_STAR
        full_chk = 1 if abs(float(r_full["rho_adv"]) - expected_full) > 1.0e-4 else 0
        kv = int(r_full["karp_viol"] + r_neg1["karp_viol"] + r_int["karp_viol"] + r_rat["karp_viol"] + full_chk)
        row: Dict[str, object] = {
            "k_mod3": k_val,
            "mod_n": mod_n,
            "rho_unif": round(rho_unif, 6),
            "full": r_full,
            "no_neg1": r_neg1,
            "no_int_cycles": r_int,
            "no_small_rat": r_rat,
        }
        return (row, uv, kv)

    karp_res = tuple(map(_karp_for_k, range(1, eff_k_mod3 + 1)))
    karp_rows = tuple(map(lambda item: item[0], karp_res))
    unif_viols = sum(map(lambda item: item[1], karp_res))
    karp_viols = sum(map(lambda item: item[2], karp_res))
    top_karp = karp_rows[-1]
    min_excised_rho = min(
        float(top_karp["no_neg1"]["rho_adv"]),
        float(top_karp["no_int_cycles"]["rho_adv"]),
        float(top_karp["no_small_rat"]["rho_adv"]),
    )

    return {
        "alpha_star": round(ALPHA_STAR, 8),
        "f_alpha_star": round(F_ALPHA_STAR, 8),
        "pi2_crit_share": round(PI2_CRIT_SHARE, 6),
        "prepend_viols": prepend_viols,
        "dict_viols": dict_viols,
        "markov_viols": markov_viols,
        "unif_viols": unif_viols,
        "karp_viols": karp_viols,
        "level_rows": level_rows,
        "emp_strat_rows": emp_strat_rows,
        "karp_rows": karp_rows,
        "top_k_rho_unif": float(top_karp["rho_unif"]),
        "top_k_min_excised_rho": round(min_excised_rho, 6),
        "top_k_no_int_rho": float(top_karp["no_int_cycles"]["rho_adv"]),
        "top_k_no_rat_rho": float(top_karp["no_small_rat"]["rho_adv"]),
    }


def _analyse_zero_wrap_orbit(spec: Tuple[str, int, int, int, int]) -> Tuple[Dict[str, object], int, int]:
    """Audit exact zero-wrap onset `s_nowrap / L`, suffix-ballot arches, and ternary injection."""
    label, a_val, c_val, x0, l_val = spec
    orb = ShortcutMap(a_val, c_val).orbit(x0, l_val)
    states = orb.states
    m_pref = tuple(accumulate(states[:l_val], lambda acc, xv: acc + (xv & 1), initial=0))
    log2_a = math.log2(float(a_val))
    c_abs = abs(c_val)

    # Check backward prepended residue z_s = y_{L - s} mod 2^s for s = 1..L.
    def _wrap_entry(s_val: int) -> Tuple[int, bool, int]:
        y_prev = states[l_val - s_val]
        mod_2s = 1 << s_val
        z_s = y_prev % mod_2s
        no_wrap_cond = mod_2s > y_prev
        viol = 1 if (no_wrap_cond and z_s != y_prev) else 0
        is_odd = (y_prev & 1) == 1
        y_after = states[l_val - s_val + 1]
        sig_zero_ok = True
        if is_odd and a_val == 3 and c_val == 1 and s_val >= 2:
            z_after = y_after % (1 << (s_val - 1))
            sig_zero_ok = (3 * z_s) == (2 * z_after - 1)
            if no_wrap_cond and (3 * y_prev + 1) < mod_2s and not sig_zero_ok:
                viol += 1
        return (s_val, (z_s == y_prev) and sig_zero_ok, viol)

    wrap_entries = tuple(map(_wrap_entry, range(1, l_val + 1)))
    zw_viols = sum(map(lambda e: e[2], wrap_entries))
    bad_s = tuple(map(lambda e: e[0], filter(lambda e: not e[1], wrap_entries)))
    s_nowrap = (max(bad_s) + 1) if bad_s else 1
    uncond_bd = (
        ZERO_WRAP_CONST + math.log2(float((l_val + 3) * (x0 + c_abs)) / 3.0) / float(l_val)
        if (a_val == 3 and c_val > 0)
        else 1.0
    )

    # Suffix-ballot arch decomposition via right-to-left running minima of Delta_t.
    delta_t = tuple(map(lambda t_i: m_pref[t_i] * log2_a - float(t_i), range(l_val + 1)))

    def _rtl_min(acc: Tuple[float, Tuple[int, ...]], t_i: int) -> Tuple[float, Tuple[int, ...]]:
        min_so_far, taus = acc
        if delta_t[t_i] < min_so_far - 1.0e-12:
            return (delta_t[t_i], (t_i,) + taus)
        return acc

    _, arch_taus = reduce(_rtl_min, range(l_val - 1, -1, -1), (delta_t[l_val], ()))
    # Verify every suffix starting at tau_j obeys strict ballot m_{tau_j + d} - m_{tau_j} > d / log2(a).
    def _chk_arch(tau_j: int) -> int:
        base_m = m_pref[tau_j]
        pow_a_check = tuple(
            filter(
                lambda d_len: (a_val ** (m_pref[tau_j + d_len] - base_m)) <= (1 << d_len),
                range(1, l_val - tau_j + 1),
            )
        )
        return len(pow_a_check)

    arch_viols = sum(map(_chk_arch, arch_taus)) if (a_val == 3 and orb.in_strict_ballot) else 0
    boundaries = arch_taus + (l_val,)
    arch_lens = tuple(map(lambda i: boundaries[i + 1] - boundaries[i], range(len(arch_taus))))
    max_arch_len = max(arch_lens) if arch_lens else l_val

    m_end = m_pref[l_val]
    y_end = states[l_val]
    inj_rate = (float(m_end) - (math.log(float(max(1, y_end + c_abs))) / math.log(3.0))) / float(l_val)
    row: Dict[str, object] = {
        "label": label,
        "l_val": l_val,
        "b_bits": max(1, x0.bit_length() - 1),
        "s_nowrap": s_nowrap,
        "s_nowrap_rat": round(float(s_nowrap) / float(l_val), 4),
        "uncond_bd": round(uncond_bd, 4),
        "n_arches": len(arch_taus),
        "max_arch_rat": round(float(max_arch_len) / float(l_val), 4),
        "inj_rate": round(inj_rate, 5),
        "m_over_l": round(float(m_end) / float(l_val), 5),
    }
    return (row, zw_viols, arch_viols)


def zero_wrap_backward_tree_and_arch_profile(
    max_record_bits: int = 17,
    cmp_record_bits: int = 15,
    record_l_cap: int = 600,
) -> Dict[str, object]:
    """Audit zero-wrap onset, suffix-ballot arches, ternary injection, and polynomial Foil 1c exit."""
    eff_l_cap = max(120, record_l_cap)
    pow_2 = tuple(1 << t for t in range(eff_l_cap + 4))
    pow_3 = tuple(3 ** m for m in range(eff_l_cap + 4))
    pow_5 = tuple(5 ** m for m in range(eff_l_cap + 4))

    p1_champs = scan_record_champions(3, 1, 1 << max(8, max_record_bits), eff_l_cap, pow_2, pow_3)
    p5_champs = scan_record_champions(3, 5, 1 << max(8, cmp_record_bits), eff_l_cap, pow_2, pow_3)
    p13_champs = scan_record_champions(3, 13, 1 << max(8, cmp_record_bits), eff_l_cap, pow_2, pow_3)

    p1_pick = p1_champs[-4:] if len(p1_champs) >= 4 else p1_champs
    p5_pick = p5_champs[-2:] if len(p5_champs) >= 2 else p5_champs
    p13_pick = p13_champs[-2:] if len(p13_champs) >= 2 else p13_champs
    specs: Tuple[Tuple[str, int, int, int, int], ...] = (
        tuple(map(lambda xd: (f"3x+1@{xd[0]}", 3, 1, xd[0], xd[1]), p1_pick))
        + tuple(map(lambda xd: (f"3x+5@{xd[0]}", 3, 5, xd[0], xd[1]), p5_pick))
        + tuple(map(lambda xd: (f"3x+13@{xd[0]}", 3, 13, xd[0], xd[1]), p13_pick))
        + (
            ("3x-1@5", 3, -1, 5, 120),
            ("3x-1@17", 3, -1, 17, 120),
            ("5x+1@7", 5, 1, 7, 120),
            ("Foil1d@60", 3, (1 << 60) - 1, 1, 60),
            ("Foil3@27+2^60", 3, 1, 27 + (1 << 60), 58),
        )
    )
    res = tuple(map(_analyse_zero_wrap_orbit, specs))
    orbit_rows = tuple(map(lambda r: r[0], res))
    zw_viols = sum(map(lambda r: r[1], res))
    arch_viols = sum(map(lambda r: r[2], res))

    # Contrast polynomial cycle-exit bound vs #594 exponential bound on Foil 1c orbits.
    foil1c_specs: Tuple[Tuple[str, int, int], ...] = (
        ("3x+5@19", 5, 19),
        ("3x+5@123", 5, 123),
        ("3x+5@171", 5, 171),
        ("3x+5@259", 5, 259),
        ("3x+13@35", 13, 35),
        ("3x+13@19", 13, 19),
    )

    def _audit_poly_exit(item: Tuple[str, int, int]) -> Tuple[Dict[str, object], int]:
        label, c_val, x0 = item
        exit_d = strict_ballot_depth(x0, 3, c_val, 2000, pow_2, pow_3)
        cyc = detect_orbit_cycle(x0, 3, c_val, 2000)
        if cyc is None:
            return ({"label": label, "exit_depth": exit_d, "poly_bd": None, "exp_log10": None}, 1)
        t0, period_s, m_cyc, s_peak = cyc
        deficit = float(period_s) - float(m_cyc) * LOG2_3
        turns = max(0, int(math.floor(s_peak / deficit))) + 1
        poly_bd = t0 + period_s * turns
        orb_pre = ShortcutMap(3, c_val).orbit(x0, t0)
        m0 = orb_pre.word.ones
        exp_log10 = math.log10(float(period_s)) + float(m0 + m_cyc) * math.log10(3.0)
        viol = 1 if (exit_d > poly_bd or deficit <= 0.0) else 0
        return (
            {
                "label": label,
                "exit_depth": exit_d,
                "t0": t0,
                "period_s": period_s,
                "m_cyc": m_cyc,
                "poly_bd": poly_bd,
                "exp_log10": round(exp_log10, 2),
            },
            viol,
        )

    f1c_res = tuple(map(_audit_poly_exit, foil1c_specs))
    foil1c_rows = tuple(map(lambda r: r[0], f1c_res))
    poly_exit_viols = sum(map(lambda r: r[1], f1c_res))
    p1_rows = tuple(filter(lambda r: str(r["label"]).startswith("3x+1@"), orbit_rows))
    return {
        "zero_wrap_viols": zw_viols,
        "arch_ballot_viols": arch_viols,
        "poly_exit_viols": poly_exit_viols,
        "ternary_inj_theory": round(TERNARY_INJ_RATE, 5),
        "zero_wrap_const": round(ZERO_WRAP_CONST, 5),
        "orbit_rows": orbit_rows,
        "foil1c_rows": foil1c_rows,
        "p1_mean_s_nowrap_rat": round(
            sum(map(lambda r: float(r["s_nowrap_rat"]), p1_rows)) / float(max(1, len(p1_rows))),
            4,
        ),
        "p1_mean_inj_rate": round(
            sum(map(lambda r: float(r["inj_rate"]), p1_rows)) / float(max(1, len(p1_rows))),
            5,
        ),
        "p1_champs": p1_champs,
        "p5_champs": p5_champs,
        "p13_champs": p13_champs,
    }


def _joint_mod_entropy_metrics(
    states: Sequence[int],
    mod_a: int,
    mod_b: int,
) -> Tuple[Dict[str, object], int]:
    """Compute marginal/joint entropies, mutual information, and uniform KL on `(mod 2^a, mod 3^b)`."""
    pairs = tuple(map(lambda yv: (yv % mod_a, yv % mod_b), states))
    n_tot = len(pairs)
    a_vals = tuple(map(lambda p: p[0], pairs))
    b_vals = tuple(map(lambda p: p[1], pairs))

    def _counts(seq: Sequence[object]) -> Dict[object, int]:
        return dict(map(lambda kg: (kg[0], len(tuple(kg[1]))), groupby(sorted(seq))))

    cnt_a = _counts(a_vals)
    cnt_b = _counts(b_vals)
    cnt_ab = _counts(pairs)
    h_a = shannon_entropy_counts(cnt_a)
    h_b = shannon_entropy_counts(cnt_b)
    h_ab = shannon_entropy_counts(cnt_ab)
    mi = h_a + h_b - h_ab
    n_states = mod_a * mod_b
    probs_ab = tuple(cnt_ab.get((i % mod_a, i // mod_a), 0) / float(max(1, n_tot)) for i in range(n_states))
    kl_ab = kl_uniform(probs_ab)
    viol = 1 if (mi < -1.0e-9 or h_ab > h_a + h_b + 1.0e-9 or n_tot == 0) else 0
    return (
        {
            "mod_a": mod_a, "mod_b": mod_b, "n_supp": len(cnt_ab),
            "h_a": round(h_a, 4), "h_b": round(h_b, 4), "h_ab": round(h_ab, 4),
            "mi": round(max(0.0, mi), 5), "kl_unif": round(kl_ab, 4),
        },
        viol,
    )


def backward_ifs_pole_and_joint_entropy_profile(
    max_exact_l: int = 14,
    champ_l_cap: int = 600,
    p1_champs: Optional[Tuple[Tuple[int, int], ...]] = None,
) -> Dict[str, object]:
    """Audit backward-IFS negative-pole exact identity and joint `(mod 2^a, mod 3^b)` entropy."""
    eff_l = max(8, min(16, max_exact_l))
    l_grid = tuple(sorted(set(filter(lambda lv: lv <= eff_l, (6, 8, 10, 12, eff_l)))))

    def _audit_ifs_l(l_val: int) -> Tuple[Dict[str, object], int, int]:
        mod_2l = 1 << l_val
        mask_2l = mod_2l - 1
        tree = exact_ballot_address_tree(l_val, 3, 1)

        def _one_node(node: Tuple[int, int, int]) -> Tuple[int, int, float, float, float]:
            z_p1, y_p1, m_l = node
            pow3_m = 3 ** m_l
            c_word = mod_2l * y_p1 - pow3_m * z_p1
            denom = pow3_m - mod_2l
            # Exact integer-cleared identity for both c = +1 and c = -1.
            z_m1 = (-z_p1) & mask_2l
            y_m1 = ((pow3_m * z_m1) - c_word) >> l_val
            lhs_p1 = pow3_m * (denom * z_p1 + c_word)
            rhs_p1 = mod_2l * (denom * y_p1 + c_word)
            lhs_m1 = pow3_m * (denom * z_m1 - c_word)
            rhs_m1 = mod_2l * (denom * y_m1 - c_word)
            id_v = 0 if (lhs_p1 == rhs_p1 and lhs_m1 == rhs_m1 and c_word >= 0 and denom > 0) else 1
            p_pos = -float(c_word) / float(denom)
            p_neg = float(c_word) / float(denom)
            sv = 0 if (p_pos <= 0.0 and p_neg >= 0.0) else 1
            return (id_v, sv, abs(p_pos), float(z_p1) - p_pos, abs(float(z_m1) - p_neg))

        recs = tuple(map(_one_node, tree))
        id_v_tot = sum(map(lambda r: r[0], recs))
        sv_tot = sum(map(lambda r: r[1], recs))
        abs_ps = tuple(map(lambda r: r[2], recs))
        gaps_p1 = tuple(map(lambda r: r[3], recs))
        gaps_m1 = tuple(map(lambda r: r[4], recs))
        row: Dict[str, object] = {
            "l_val": l_val, "n_words": len(tree),
            "min_abs_p": round(min(abs_ps), 5), "max_abs_p": round(max(abs_ps), 3),
            "min_gap_p1": round(min(gaps_p1), 5), "min_gap_m1": round(min(gaps_m1), 6),
            "mu_p1": min(map(lambda n: n[0], tree)),
        }
        return (row, id_v_tot, sv_tot)

    ifs_res = tuple(map(_audit_ifs_l, l_grid))
    ifs_rows = tuple(map(lambda r: r[0], ifs_res))
    ifs_id_viols = sum(map(lambda r: r[1], ifs_res))
    pole_sign_viols = sum(map(lambda r: r[2], ifs_res))

    if p1_champs is None:
        use_p1 = ((27, 58), (703, 80), (10087, 104))
    else:
        use_p1 = p1_champs[-3:] if len(p1_champs) >= 3 else p1_champs

    ent_specs: Tuple[Tuple[str, int, int, int, int], ...] = (
        tuple(map(lambda xd: (f"3x+1@{xd[0]}", 3, 1, xd[0], xd[1]), use_p1))
        + (
            ("3x+5@123", 3, 5, 123, 297),
            ("3x+13@19", 3, 13, 19, 240),
            ("3x-1@5", 3, -1, 5, 120),
            ("3x-1@17", 3, -1, 17, 120),
            ("5x+1@7", 5, 1, 7, 120),
            ("Foil1d@120", 3, (1 << 120) - 1, 1, 120),
            ("Foil3@27+2^120", 3, 1, 27 + (1 << 120), min(120, champ_l_cap)),
        )
    )

    def _audit_ent(spec: Tuple[str, int, int, int, int]) -> Tuple[Dict[str, object], int]:
        label, a_val, c_val, x0, l_val = spec
        states = ShortcutMap(a_val, c_val).iterate(x0, l_val)
        m49, v49 = _joint_mod_entropy_metrics(states, 4, 9)
        m89, v89 = _joint_mod_entropy_metrics(states, 8, 9)
        return (
            {
                "label": label, "l_val": l_val,
                "mi_4_9": m49["mi"], "kl_4_9": m49["kl_unif"], "h_4_9": m49["h_ab"],
                "mi_8_9": m89["mi"], "kl_8_9": m89["kl_unif"], "h_8_9": m89["h_ab"],
            },
            v49 + v89,
        )

    ent_res = tuple(map(_audit_ent, ent_specs))
    ent_rows = tuple(map(lambda r: r[0], ent_res))
    ent_viols = sum(map(lambda r: r[1], ent_res))
    p1_ent = tuple(filter(lambda r: str(r["label"]).startswith("3x+1@"), ent_rows))
    return {
        "ifs_id_viols": ifs_id_viols,
        "pole_sign_viols": pole_sign_viols,
        "ent_viols": ent_viols,
        "ifs_rows": ifs_rows,
        "ent_rows": ent_rows,
        "p1_mean_mi_4_9": round(
            sum(map(lambda r: float(r["mi_4_9"]), p1_ent)) / float(max(1, len(p1_ent))),
            5,
        ),
        "p1_mean_kl_4_9": round(
            sum(map(lambda r: float(r["kl_4_9"]), p1_ent)) / float(max(1, len(p1_ent))),
            4,
        ),
    }


@dataclass(frozen=True)
class RealMellinKrasikovAnalyzer:
    """Immutable OOP facade over real-Mellin Krasikov dual, zero-wrap tree, and backward-IFS audits."""

    real_mellin_krasikov_dual_profile = staticmethod(real_mellin_krasikov_dual_profile)
    zero_wrap_backward_tree_and_arch_profile = staticmethod(zero_wrap_backward_tree_and_arch_profile)
    backward_ifs_pole_and_joint_entropy_profile = staticmethod(
        backward_ifs_pole_and_joint_entropy_profile
    )


__all__ = [
    "ALPHA_STAR",
    "F_ALPHA_STAR",
    "PI2_CRIT_SHARE",
    "RealMellinKrasikovAnalyzer",
    "TERNARY_INJ_RATE",
    "ZERO_WRAP_CONST",
    "backward_ifs_pole_and_joint_entropy_profile",
    "integer_cycle_residues",
    "real_mellin_krasikov_dual_profile",
    "supercrit_small_rat_residues",
    "zero_wrap_backward_tree_and_arch_profile",
]

# APAF Bioinformatics | real_mellin_krasikov_ops.py | Approved | 2026-12-19
