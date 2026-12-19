"""Reusable Wall 1 cascade, Bhargava-Coppersmith LLL, and super-critical record-floor primitives."""

from __future__ import annotations

from dataclasses import dataclass

from collections import Counter
from functools import reduce
from itertools import accumulate, chain, groupby, takewhile
import math
from typing import Dict, List, Optional, Sequence, Tuple

from .fourier_2adic import radix2_fft
from .grid2d import foil2_continuation_separation, strict_ballot_word_counts, v2
from .models import ShortcutMap
from .probes import lll_reduce


def exact_ballot_address_tree(
    max_l: int,
    a_val: int = 3,
    c_val: int = 1,
) -> Tuple[Tuple[int, int, int], ...]:
    """Enumerate all strict-ballot triples `(z, T^L(z), m_L)` in `[0, 2^L)` without modular inverses."""
    if max_l <= 0:
        return ((0, 0, 0),)
    pow_a = tuple(a_val ** m for m in range(max_l + 2))

    def _expand_step(
        nodes: Tuple[Tuple[int, int, int], ...],
        t_idx: int,
    ) -> Tuple[Tuple[int, int, int], ...]:
        step_p2 = 1 << t_idx
        next_p2 = 1 << (t_idx + 1)

        def _lifts(item: Tuple[int, int, int]) -> Tuple[Tuple[int, int, int], ...]:
            z_cur, x_cur, m_cur = item
            b0 = x_cur & 1
            m0 = m_cur + b0
            x0_nxt = ((a_val * x_cur + c_val) >> 1) if b0 else (x_cur >> 1)
            x1_in = x_cur + pow_a[m_cur]
            b1 = x1_in & 1
            m1 = m_cur + b1
            x1_nxt = ((a_val * x1_in + c_val) >> 1) if b1 else (x1_in >> 1)
            k0 = ((z_cur, x0_nxt, m0),) if pow_a[m0] > next_p2 else ()
            k1 = ((z_cur | step_p2, x1_nxt, m1),) if pow_a[m1] > next_p2 else ()
            return k0 + k1

        return tuple(chain.from_iterable(map(_lifts, nodes)))

    final_nodes = reduce(_expand_step, range(max_l), ((0, 0, 0),))
    return tuple(sorted(final_nodes, key=lambda item: item[0]))


def bhargava_p_ordering_2adic(
    residues: Sequence[int],
    max_deg: int,
) -> Tuple[Tuple[int, ...], Tuple[int, ...]]:
    """Compute greedy 2-adic Bhargava P-ordering and factorial valuations `v_2(j!_S)`."""
    uniq = tuple(sorted(set(residues)))
    if not uniq:
        return ((), ())
    d_cap = min(max_deg, len(uniq) - 1)
    n_pts = len(uniq)
    init_scores = tuple(-1 if idx == 0 else 0 for idx in range(n_pts))

    def _step(
        acc: Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]],
        _j_idx: int,
    ) -> Tuple[Tuple[int, ...], Tuple[int, ...], Tuple[int, ...]]:
        chosen, fac_v2, scores = acc
        prev = chosen[-1]

        def _upd(idx: int) -> int:
            sc = scores[idx]
            if sc < 0:
                return -1
            return sc + v2(uniq[idx] - prev)

        upd_scores = tuple(map(_upd, range(n_pts)))
        cand_indices = tuple(filter(lambda idx: upd_scores[idx] >= 0, range(n_pts)))
        best_idx = min(cand_indices, key=lambda idx: (upd_scores[idx], uniq[idx]))
        best_val = uniq[best_idx]
        best_v2 = upd_scores[best_idx]
        next_scores = tuple(-1 if idx == best_idx else upd_scores[idx] for idx in range(n_pts))
        return (chosen + (best_val,), fac_v2 + (best_v2,), next_scores)

    ordering, fac_v2s, _ = reduce(_step, range(1, d_cap + 1), ((uniq[0],), (0,), init_scores))
    return (ordering, fac_v2s)


def _shifted_cont_density(
    k_len: int,
    l_cur: int,
    m_cur: int,
    pow_2: Tuple[int, ...],
    pow_a: Tuple[int, ...],
) -> float:
    """Compute exact c-invariant continuation density `|Y_k(L, m)| / 2^k` in `O(k^2)`."""

    def _dp_step(counts: Dict[int, int], step_t: int) -> Dict[int, int]:
        thr = pow_2[l_cur + step_t]
        nxt: Dict[int, int] = {}

        def _accum(acc: Dict[int, int], pair: Tuple[int, int]) -> Dict[int, int]:
            m_tot, cnt = pair
            if pow_a[m_tot] > thr:
                acc[m_tot] = acc.get(m_tot, 0) + cnt
            if pow_a[m_tot + 1] > thr:
                acc[m_tot + 1] = acc.get(m_tot + 1, 0) + cnt
            return acc

        return reduce(_accum, counts.items(), nxt)

    final_counts = reduce(_dp_step, range(1, k_len + 1), {m_cur: 1})
    return sum(final_counts.values()) / float(1 << k_len)


def _direct_cont_density(
    k_len: int,
    l_cur: int,
    m_cur: int,
    a_val: int,
    c_val: int,
    pow_2: Tuple[int, ...],
    pow_a: Tuple[int, ...],
) -> float:
    """Brute-force verify continuation density over `u in [0, 2^k)` for a concrete `(a, c)`."""

    def _ok(u_val: int) -> int:
        def _st(acc: Tuple[int, int, int], t_idx: int) -> Tuple[int, int, int]:
            x_v, m_v, alive = acc
            if not alive:
                return acc
            odd = x_v & 1
            m_n = m_v + odd
            x_n = ((a_val * x_v + c_val) >> 1) if odd else (x_v >> 1)
            ok = 1 if pow_a[m_n] > pow_2[l_cur + t_idx + 1] else 0
            return (x_n, m_n, ok)

        _, _, alive = reduce(_st, range(k_len), (u_val, m_cur, 1))
        return alive

    return sum(map(_ok, range(1 << k_len))) / float(1 << k_len)


def _advance_pair_steps(
    pair: Tuple[int, int],
    l_cur: int,
    k_len: int,
    a_val: int,
    c_val: int,
    pow_2: Tuple[int, ...],
    pow_a: Tuple[int, ...],
) -> Optional[Tuple[int, int]]:
    """Advance `(x_cur, m_cur)` by `k_len` shortcut steps; return `None` on strict-ballot exit."""

    def _st(acc: Tuple[int, int, int], t_idx: int) -> Tuple[int, int, int]:
        x_v, m_v, alive = acc
        if not alive:
            return acc
        odd = x_v & 1
        m_n = m_v + odd
        x_n = ((a_val * x_v + c_val) >> 1) if odd else (x_v >> 1)
        ok = 1 if pow_a[m_n] > pow_2[l_cur + t_idx + 1] else 0
        return (x_n, m_n, ok)

    x_fin, m_fin, alive = reduce(_st, range(k_len), (pair[0], pair[1], 1))
    return (x_fin, m_fin) if alive else None


def _run_cascade_for_shell(
    b_len: int,
    a_val: int,
    c_val: int,
    theta: float,
    label: str,
) -> Tuple[Dict[str, object], int, int]:
    """Run m-stratified multi-round conditional block cascade from `[2^B, 2^(B+1))`."""
    max_h = b_len + 25 * 8 + 8
    pow_2 = tuple(1 << t for t in range(max_h + 2))
    pow_a = tuple(a_val ** m for m in range(max_h + 2))
    lo = (1 << b_len) + 1
    hi = 1 << (b_len + 1)

    init_pairs = tuple(
        filter(
            lambda p: p is not None,
            map(lambda x0: _advance_pair_steps((x0, 0), 0, b_len, a_val, c_val, pow_2, pow_a), range(lo, hi, 2)),
        )
    )
    init_n = len(init_pairs)
    init_alpha = round(math.log2(init_n) / b_len, 5) if init_n > 0 else None

    def _round_step(
        acc: Tuple[Tuple[Tuple[int, int], ...], int, Tuple[Dict[str, object], ...], int, int, bool],
        r_idx: int,
    ) -> Tuple[Tuple[Tuple[int, int], ...], int, Tuple[Dict[str, object], ...], int, int, bool]:
        cur_pairs, l_cur, rows, p_viol, cs_viol, stopped = acc
        n_cur = len(cur_pairs)
        if stopped or n_cur < 4:
            return (cur_pairs, l_cur, rows, p_viol, cs_viol, True)
        k_j = max(2, min(8, int(theta * math.log2(n_cur))))
        m_size = 1 << k_j
        mask_k = m_size - 1
        sorted_p = sorted(cur_pairs, key=lambda p: p[1])
        strata = tuple(
            (m_v, tuple(grp)) for m_v, grp in groupby(sorted_p, key=lambda p: p[1])
        )

        def _stratum_stats(entry: Tuple[int, Tuple[Tuple[int, int], ...]]) -> Tuple[int, float, float, float, float, int]:
            m_v, items = entry
            n_m = len(items)
            rho = _shifted_cont_density(k_j, l_cur, m_v, pow_2, pow_a)
            cnts = Counter(map(lambda p: p[0] & mask_k, items))
            inv_nm = 1.0 / float(n_m)
            mu_vec = tuple(cnts.get(u, 0) * inv_nm for u in range(m_size))
            e_phys = m_size * sum(map(lambda val: val * val, mu_vec)) - 1.0
            fft_vals = radix2_fft(mu_vec)
            e_fft = sum(map(lambda val: (val.real * val.real + val.imag * val.imag), fft_vals[1:]))
            bad_p = 1 if abs(e_fft - e_phys) > 1e-9 else 0
            e_rand = (m_size - 1.0) / float(n_m)
            dist = e_phys / e_rand if e_rand > 0.0 else 0.0
            b_m = rho + math.sqrt(max(0.0, e_phys) * rho * max(0.0, 1.0 - rho))
            return (n_m, rho, e_phys, dist, b_m, bad_p)

        s_rows = tuple(map(_stratum_stats, strata))
        new_p_viol = p_viol + sum(map(lambda s: s[5], s_rows))
        gamma_raw = sum(map(lambda s: s[0] * s[4], s_rows)) / float(n_cur)
        gamma_cap = sum(map(lambda s: s[0] * min(1.0, s[4]), s_rows)) / float(n_cur)
        mean_dist = sum(map(lambda s: s[0] * s[3], s_rows)) / float(n_cur)
        mean_rho = sum(map(lambda s: s[0] * s[1], s_rows)) / float(n_cur)
        bulk_thr = 1 << (k_j // 2)
        bulk_rows = tuple(filter(lambda s: s[0] >= bulk_thr, s_rows))
        bulk_n = sum(map(lambda s: s[0], bulk_rows))
        bulk_gamma = (
            round(sum(map(lambda s: s[0] * min(1.0, s[4]), bulk_rows)) / float(bulk_n), 5)
            if bulk_n > 0
            else None
        )
        nxt_pairs = tuple(
            filter(
                lambda p: p is not None,
                map(lambda p: _advance_pair_steps(p, l_cur, k_j, a_val, c_val, pow_2, pow_a), cur_pairs),
            )
        )
        n_nxt = len(nxt_pairs)
        new_cs_viol = cs_viol + (1 if n_nxt > n_cur * gamma_cap + 1e-9 else 0)
        l_nxt = l_cur + k_j
        row = {
            "round": r_idx + 1,
            "l_cur": l_cur,
            "l_nxt": l_nxt,
            "l_over_b": round(l_nxt / float(b_len), 3),
            "n_cur": n_cur,
            "n_nxt": n_nxt,
            "k_j": k_j,
            "n_strata": len(strata),
            "mean_rho": round(mean_rho, 5),
            "mean_dist": round(mean_dist, 4),
            "gamma_raw": round(gamma_raw, 5),
            "gamma_cap": round(gamma_cap, 5),
            "bulk_gamma": bulk_gamma,
            "actual_ratio": round(n_nxt / float(n_cur), 5),
            "alpha_next": round(math.log2(n_nxt) / float(b_len), 5) if n_nxt > 0 else None,
        }
        return (nxt_pairs, l_nxt, rows + (row,), new_p_viol, new_cs_viol, False)

    final_pairs, l_end, round_rows, p_viols, cs_viols, _ = reduce(
        _round_step, range(25), (init_pairs, b_len, (), 0, 0, False)
    )
    endgame_rows = tuple(filter(lambda r: r["gamma_cap"] >= 1.0, round_rows))
    min_cap = min(map(lambda r: r["gamma_cap"], round_rows)) if round_rows else 1.0
    max_dist = max(map(lambda r: r["mean_dist"], round_rows)) if round_rows else 0.0
    first_r = round_rows[0] if round_rows else None
    summary: Dict[str, object] = {
        "system": label,
        "b": b_len,
        "theta": theta,
        "init_n": init_n,
        "init_alpha": init_alpha,
        "final_n": len(final_pairs),
        "final_l": l_end,
        "final_l_over_b": round(l_end / float(b_len), 3),
        "n_rounds": len(round_rows),
        "r1_gamma_cap": first_r["gamma_cap"] if first_r is not None else None,
        "r1_actual": first_r["actual_ratio"] if first_r is not None else None,
        "r1_dist": first_r["mean_dist"] if first_r is not None else None,
        "min_gamma_cap": round(min_cap, 5),
        "max_mean_dist": round(max_dist, 4),
        "endgame_n": endgame_rows[0]["n_cur"] if endgame_rows else len(final_pairs),
        "endgame_rounds": len(endgame_rows),
        "rounds": round_rows,
    }
    return (summary, p_viols, cs_viols)


def _round1_atom_sweep_row(b_len: int) -> Tuple[Tuple[Dict[str, object], ...], int]:
    """Compute exact Round-1 physical-atom max box density across `k/B` thresholds in `O(|C_B|)`."""
    tree = exact_ballot_address_tree(b_len, 3, 1)
    n_words = len(tree)
    alphas = (0.50, 0.70, 0.85, 0.90, 0.93, 0.95)
    raw_ks = tuple(map(lambda al: max(1, min(b_len - 1, int(round(al * b_len)))), alphas)) + (max(1, b_len - 2),)
    k_vals = tuple(sorted(set(raw_ks)))

    def _eval_k(k_val: int) -> Tuple[Dict[str, object], int]:
        shift = b_len - k_val
        cnts = Counter(map(lambda item: item[0] >> shift, tree))
        max_cnt = max(cnts.values())
        scale = float(1 << k_val) / float(n_words)
        max_dens = max_cnt * scale
        bad = 1 if max_dens + 1e-12 < scale else 0
        return (
            {
                "b": b_len,
                "k": k_val,
                "k_over_b": round(k_val / float(b_len), 4),
                "n_words": n_words,
                "max_cnt": max_cnt,
                "atom_lb": round(scale, 5),
                "max_box_dens": round(max_dens, 5),
            },
            bad,
        )

    pairs = tuple(map(_eval_k, k_vals))
    return (tuple(map(lambda p: p[0], pairs)), sum(map(lambda p: p[1], pairs)))


def iterated_block_cascade_profile(
    max_bits: int = 16,
    theta_list: Tuple[float, ...] = (0.50, 0.75),
    foil_bit: int = 12,
) -> Dict[str, object]:
    """Audit Round-1 physical-atom transition and m-stratified multi-round conditional block cascade."""
    b_vals = tuple(range(8, max(8, max_bits) + 1, 2))
    atom_pairs = tuple(map(_round1_atom_sweep_row, b_vals))
    atom_rows = tuple(chain.from_iterable(map(lambda p: p[0], atom_pairs)))
    atom_lb_viols = sum(map(lambda p: p[1], atom_pairs))

    # Verify c-invariance of shifted continuation density DP at small k.
    dp_p2 = tuple(1 << t for t in range(20))
    dp_pa = tuple(3 ** m for m in range(20))
    check_specs = ((2, 4, 3), (4, 6, 4), (6, 8, 6))

    def _check_c_inv(spec: Tuple[int, int, int]) -> int:
        k_v, l_v, m_v = spec
        d_dp = _shifted_cont_density(k_v, l_v, m_v, dp_p2, dp_pa)
        d_p1 = _direct_cont_density(k_v, l_v, m_v, 3, 1, dp_p2, dp_pa)
        d_m1 = _direct_cont_density(k_v, l_v, m_v, 3, -1, dp_p2, dp_pa)
        return 0 if (abs(d_dp - d_p1) < 1e-12 and abs(d_dp - d_m1) < 1e-12) else 1

    c_density_inv_viols = sum(map(_check_c_inv, check_specs))

    cascade_jobs = tuple(chain.from_iterable(map(lambda th: tuple(map(lambda b: (b, th), b_vals)), theta_list)))
    c_runs = tuple(map(lambda bt: _run_cascade_for_shell(bt[0], 3, 1, bt[1], "3x+1"), cascade_jobs))
    cascade_rows = tuple(map(lambda r: r[0], c_runs))

    map_specs = (
        ("3x+1", 3, 1),
        ("3x-1", 3, -1),
        ("3x+5", 3, 5),
        ("3x+13", 3, 13),
        ("5x+1", 5, 1),
    )
    eff_foil_b = min(foil_bit, max(8, max_bits))
    m_runs = tuple(map(lambda ms: _run_cascade_for_shell(eff_foil_b, ms[1], ms[2], 0.50, ms[0]), map_specs))
    map_rows = tuple(map(lambda r: r[0], m_runs))

    parseval_viols = sum(map(lambda r: r[1], c_runs)) + sum(map(lambda r: r[1], m_runs))
    strat_cs_viols = sum(map(lambda r: r[2], c_runs)) + sum(map(lambda r: r[2], m_runs))
    _, foil2_sep = foil2_continuation_separation()

    top_atom = tuple(filter(lambda r: r["b"] == b_vals[-1], atom_rows))
    top_cascade = tuple(filter(lambda r: r["b"] == b_vals[-1] and r["theta"] == theta_list[0], cascade_rows))[0]
    return {
        "parseval_viols": parseval_viols,
        "c_density_inv_viols": c_density_inv_viols,
        "strat_cs_viols": strat_cs_viols,
        "atom_lb_viols": atom_lb_viols,
        "foil2_separated": foil2_sep,
        "atom_rows": top_atom,
        "all_atom_rows": atom_rows,
        "cascade_rows": cascade_rows,
        "map_rows": map_rows,
        "foil_bit": eff_foil_b,
        "top_b": b_vals[-1],
        "top_r1_gamma_cap": top_cascade["r1_gamma_cap"],
        "top_min_gamma_cap": top_cascade["min_gamma_cap"],
        "top_max_mean_dist": top_cascade["max_mean_dist"],
        "top_endgame_n": top_cascade["endgame_n"],
        "top_final_l_over_b": top_cascade["final_l_over_b"],
        "top_b_atom_93": next(
            filter(lambda r: abs(r["k_over_b"] - 0.93) < 0.06, reversed(top_atom)), top_atom[-1]
        )["max_box_dens"],
        "lsb_msb_note": "LSB continuation equidistribution is dual to MSB windows (DE-0241..DE-0245); analytic Round-1 still faces DE-0213..DE-0218.",
    }


def _expand_monic_poly(roots: Sequence[int]) -> Tuple[int, ...]:
    """Expand monic polynomial `prod (X - r)` into ascending integer coefficients."""

    def _mul_linear(coeffs: Tuple[int, ...], root: int) -> Tuple[int, ...]:
        deg = len(coeffs)
        padded = coeffs + (0,)
        shifted = (0,) + coeffs
        return tuple(shifted[i] - root * padded[i] for i in range(deg + 1))

    return reduce(_mul_linear, roots, (1,))


def _eval_poly_mod(coeffs: Sequence[int], x_val: int, mod_val: int) -> int:
    """Evaluate integer polynomial `sum c_i x^i mod mod_val` via Horner's rule."""
    return reduce(lambda acc, coeff: (acc * x_val + coeff) % mod_val, reversed(coeffs), 0)


def _bhargava_level_stats(l_val: int, max_deg: int) -> Tuple[Dict[str, object], Dict[str, int]]:
    """Audit Bhargava P-orderings and exact Howgrave-Graham LLL shift matrix at horizon `L`."""
    tree_p1 = exact_ballot_address_tree(l_val, 3, 1)
    tree_m1 = exact_ballot_address_tree(l_val, 3, -1)
    tree_f5 = exact_ballot_address_tree(l_val, 5, 1)
    z_p1 = tuple(map(lambda r: r[0], tree_p1))
    z_m1 = tuple(map(lambda r: r[0], tree_m1))
    z_f5 = tuple(map(lambda r: r[0], tree_f5))
    odd_len = min(l_val, 10)
    odd_set = tuple(range(1, 1 << odd_len, 2))

    deg_p1 = min(max_deg, len(z_p1) - 1)
    deg_f5 = min(max_deg, 10, len(z_f5) - 1)
    deg_odd = min(max_deg, len(odd_set) - 1)
    ord_p1, v2_p1 = bhargava_p_ordering_2adic(z_p1, deg_p1)
    _, v2_m1 = bhargava_p_ordering_2adic(z_m1, deg_p1)
    _, v2_f5 = bhargava_p_ordering_2adic(z_f5, deg_f5)
    _, v2_odd = bhargava_p_ordering_2adic(odd_set, deg_odd)

    def _div_bad_j(j_idx: int) -> int:
        prefix = ord_p1[:j_idx]
        prefix_set = frozenset(prefix)
        thr = v2_p1[j_idx]

        def _bad_z(z_v: int) -> int:
            if z_v in prefix_set:
                return 0
            return 1 if sum(map(lambda a_v: v2(z_v - a_v), prefix)) < thr else 0

        return sum(map(_bad_z, z_p1))

    div_viols = sum(map(_div_bad_j, range(1, deg_p1 + 1)))
    f1a_iso_viols = 0 if v2_p1 == v2_m1 else 1

    def _legendre_v2(n_val: int) -> int:
        shifts = tuple(range(1, max(2, n_val.bit_length() + 1)))
        return sum(map(lambda s: n_val >> s, shifts))

    odd_leg_viols = sum(
        map(lambda j: 0 if v2_odd[j] == j + _legendre_v2(j) else 1, range(1, deg_odd + 1))
    )

    b_hg = max(4, l_val // 2)
    diag_viols = sum(
        map(lambda j: 0 if (j * b_hg) > v2_p1[j] else 1, range(1, deg_p1 + 1))
    )

    # Full-rank (d_hg + 1) x (d_hg + 1) Howgrave-Graham shift matrix.
    d_hg = min(6, deg_p1)
    v_tgt = l_val
    mod_tgt = 1 << v_tgt
    scale_x = tuple(1 << (i * b_hg) for i in range(d_hg + 1))

    def _hg_row(j_idx: int) -> List[int]:
        poly = _expand_monic_poly(ord_p1[:j_idx])
        pad_poly = poly + (0,) * (d_hg + 1 - len(poly))
        mult = 1 << max(0, v_tgt - v2_p1[j_idx])
        return [mult * pad_poly[i] * scale_x[i] for i in range(d_hg + 1)]

    hg_basis = list(map(_hg_row, range(d_hg + 1)))
    hg_red = lll_reduce(hg_basis)

    def _is_nontrivial_mod_row(row: List[int]) -> bool:
        if not all((row[i] % scale_x[i]) == 0 for i in range(d_hg + 1)):
            return False
        return any(((row[i] // scale_x[i]) % mod_tgt) != 0 for i in range(d_hg + 1))

    nt_rows = tuple(filter(_is_nontrivial_mod_row, hg_red))
    best_row = min(nt_rows, key=lambda r: sum(map(abs, r))) if nt_rows else ()
    hg_valid_bad = 0 if best_row else 1
    if hg_valid_bad == 0:
        unscaled_q = tuple(best_row[i] // scale_x[i] for i in range(d_hg + 1))
        if any(_eval_poly_mod(unscaled_q, z_v, mod_tgt) != 0 for z_v in z_p1):
            hg_valid_bad = 1
    hg_ratio = sum(map(abs, best_row)) / float(mod_tgt) if best_row else float("inf")

    row: Dict[str, object] = {
        "l_val": l_val,
        "n_p1": len(z_p1),
        "n_f5": len(z_f5),
        "deg_p1": deg_p1,
        "p1_rate": round(v2_p1[deg_p1] / float(deg_p1), 4) if deg_p1 > 0 else 0.0,
        "f5_rate": round(v2_f5[deg_f5] / float(deg_f5), 4) if deg_f5 > 0 else 0.0,
        "odd_rate": round(v2_odd[deg_odd] / float(deg_odd), 4) if deg_odd > 0 else 0.0,
        "d_hg": d_hg,
        "b_hg": b_hg,
        "hg_ratio": round(hg_ratio, 4),
        "hg_log2_ratio": round(math.log2(max(1e-12, hg_ratio)), 3),
    }
    viols = {
        "bhargava_div_viols": div_viols,
        "bhargava_f1a_iso_viols": f1a_iso_viols,
        "odd_legendre_viols": odd_leg_viols,
        "coppersmith_diag_viols": diag_viols,
        "hg_lll_valid_viols": hg_valid_bad,
    }
    return (row, viols)


def _longest_lived_seed_in_shell(
    b_len: int,
    a_val: int,
    c_val: int,
    horizon: int,
    is_foil3: bool = False,
) -> Tuple[int, Tuple[int, ...]]:
    """Select longest-lived strict-ballot orbit in `[2^B, 2^(B+1))` (or Foil 3 top shell)."""
    if is_foil3:
        x0 = (1 << horizon) - 5
        orb = ShortcutMap(a_val, c_val).orbit(x0, horizon)
        return (x0, orb.states)
    lo = (1 << b_len) + 1
    hi = 1 << (b_len + 1)

    def _pick(best: Tuple[int, int, Tuple[int, ...]], x0: int) -> Tuple[int, int, Tuple[int, ...]]:
        if best[0] >= horizon:
            return best
        orb = ShortcutMap(a_val, c_val).orbit(x0, horizon)
        if orb.ballot_depth > best[0]:
            return (orb.ballot_depth, x0, orb.states)
        return best

    _, best_x0, best_states = reduce(_pick, range(lo, hi, 2), (-1, lo, ()))
    return (best_x0, best_states)


def _checkpoint_relation_row(
    label: str,
    b_len: int,
    a_val: int,
    c_val: int,
    d_dim: int,
    is_foil3: bool = False,
) -> Tuple[Dict[str, object], int]:
    """Run LLL on `(d+1)`-dimensional checkpoint integer-relation lattice."""
    horizon = 2 * b_len
    x0, states = _longest_lived_seed_in_shell(b_len, a_val, c_val, horizon, is_foil3=is_foil3)
    ts = tuple(int(round(j * (len(states) - 1) / float(d_dim))) for j in range(d_dim + 1))
    pts = tuple(map(lambda t_i: states[t_i], ts))
    max_pt = max(1, max(pts))
    m_scale = max_pt + 1

    def _rel_basis_row(j_idx: int) -> List[int]:
        row_vec = [0] * (d_dim + 2)
        row_vec[j_idx] = 1
        row_vec[d_dim + 1] = m_scale * pts[j_idx]
        return row_vec

    basis = list(map(_rel_basis_row, range(d_dim + 1)))
    red = lll_reduce(basis)

    def _row_ok(row: List[int]) -> int:
        dot_val = sum(map(lambda j: row[j] * pts[j], range(d_dim + 1)))
        return 0 if (m_scale * dot_val == row[d_dim + 1]) else 1

    eval_bad = sum(map(_row_ok, red))
    kern_rows = tuple(filter(lambda r: r[d_dim + 1] == 0 and any(v != 0 for v in r[: d_dim + 1]), red))
    if kern_rows:
        best = min(kern_rows, key=lambda r: sum(map(lambda v: v * v, r[: d_dim + 1])))
        is_exact_rel = True
    else:
        nz = tuple(filter(lambda r: any(v != 0 for v in r[: d_dim + 1]), red))
        best = min(nz, key=lambda r: sum(map(lambda v: v * v, r[: d_dim + 1])) + (r[d_dim + 1] // m_scale) ** 2)
        is_exact_rel = False
    l2_norm = math.sqrt(sum(map(lambda v: v * v, best[: d_dim + 1])))
    mink_floor = float(max_pt) ** (1.0 / float(d_dim))
    return (
        {
            "system": label,
            "b": b_len,
            "d": d_dim,
            "x0": x0,
            "exact_rel": is_exact_rel,
            "l2_norm": round(l2_norm, 4),
            "mink_floor": round(mink_floor, 4),
            "mink_ratio": round(l2_norm / max(1e-12, mink_floor), 4),
        },
        eval_bad,
    )


def bhargava_coppersmith_lll_profile(
    max_bhargava_l: int = 14,
    max_deg: int = 12,
    foil_bit: int = 10,
) -> Dict[str, object]:
    """Audit 2-adic Bhargava P-orderings, Howgrave-Graham LLL, and checkpoint integer relations."""
    l_vals = tuple(range(6, max(6, max_bhargava_l) + 1, 2))
    bh_pairs = tuple(map(lambda lv: _bhargava_level_stats(lv, max_deg), l_vals))
    bh_rows = tuple(map(lambda p: p[0], bh_pairs))
    bh_viols = tuple(map(lambda p: p[1], bh_pairs))

    map_specs = (
        ("3x+1", 3, 1, False),
        ("3x-1", 3, -1, False),
        ("3x+5", 3, 5, False),
        ("3x+13", 3, 13, False),
        ("5x+1", 5, 1, False),
        ("Foil3", 3, 1, True),
    )
    rel_jobs = tuple(chain.from_iterable(map(lambda d_v: tuple(map(lambda ms: (ms, d_v), map_specs)), (3, 4))))
    rel_pairs = tuple(
        map(lambda job: _checkpoint_relation_row(job[0][0], foil_bit, job[0][1], job[0][2], job[1], job[0][3]), rel_jobs)
    )
    rel_rows = tuple(map(lambda p: p[0], rel_pairs))
    rel_eval_viols = sum(map(lambda p: p[1], rel_pairs))

    last_bh = bh_rows[-1]
    min_hg_ratio = min(map(lambda r: r["hg_ratio"], bh_rows))
    p1_rel_d3 = next(filter(lambda r: r["system"] == "3x+1" and r["d"] == 3, rel_rows))
    p1_rel_d4 = next(filter(lambda r: r["system"] == "3x+1" and r["d"] == 4, rel_rows))
    return {
        "bhargava_div_viols": sum(map(lambda v: v["bhargava_div_viols"], bh_viols)),
        "bhargava_f1a_iso_viols": sum(map(lambda v: v["bhargava_f1a_iso_viols"], bh_viols)),
        "odd_legendre_viols": sum(map(lambda v: v["odd_legendre_viols"], bh_viols)),
        "coppersmith_diag_viols": sum(map(lambda v: v["coppersmith_diag_viols"], bh_viols)),
        "hg_lll_valid_viols": sum(map(lambda v: v["hg_lll_valid_viols"], bh_viols)),
        "rel_lll_eval_viols": rel_eval_viols,
        "bh_rows": bh_rows,
        "rel_rows": rel_rows,
        "cantor_limit": round(1.0 / (2.0 ** 0.949956 - 1.0), 6),
        "last_l": last_bh["l_val"],
        "last_p1_rate": last_bh["p1_rate"],
        "last_f5_rate": last_bh["f5_rate"],
        "last_hg_ratio": last_bh["hg_ratio"],
        "min_hg_ratio": round(min_hg_ratio, 4),
        "p1_rel_d3_ratio": p1_rel_d3["mink_ratio"],
        "p1_rel_d4_ratio": p1_rel_d4["mink_ratio"],
    }


def _ballot_depth_fast(
    x0: int,
    a_val: int,
    c_val: int,
    l_cap: int,
    pow_2: Tuple[int, ...],
    pow_a: Tuple[int, ...],
) -> int:
    """Compute strict-ballot depth up to `l_cap` lazily via `takewhile + accumulate`."""

    def _step(state: Tuple[int, int, int, bool], t_idx: int) -> Tuple[int, int, int, bool]:
        x_cur, m_cur, _, _ = state
        odd = x_cur & 1
        m_nxt = m_cur + odd
        x_nxt = ((a_val * x_cur + c_val) >> 1) if odd else (x_cur >> 1)
        alive = pow_a[m_nxt] > pow_2[t_idx + 1]
        return (x_nxt, m_nxt, t_idx + 1, alive)

    stream = accumulate(range(l_cap), _step, initial=(x0, 0, 0, True))
    return sum(map(lambda _s: 1, takewhile(lambda st: st[3], stream))) - 1


def _scan_record_ladder(
    a_val: int,
    c_val: int,
    max_x: int,
    l_cap: int,
    targets: Tuple[int, ...],
    pow_2: Tuple[int, ...],
    pow_a: Tuple[int, ...],
    label: str,
) -> Tuple[Dict[str, object], int]:
    """Scan odd seeds `1..max_x-1` lazily for strict-ballot champion ladder and `mu_c(L)` floors."""

    def _upd(
        acc: Tuple[int, Tuple[Tuple[int, int], ...], Dict[int, Optional[int]]],
        x0: int,
    ) -> Tuple[int, Tuple[Tuple[int, int], ...], Dict[int, Optional[int]]]:
        best_bd, champs, floors = acc
        bd = _ballot_depth_fast(x0, a_val, c_val, l_cap, pow_2, pow_a)
        if bd <= best_bd:
            return acc
        new_champs = champs + ((x0, bd),)
        new_floors = {
            lv: (x0 if (floors[lv] is None and bd >= lv) else floors[lv])
            for lv in targets
        }
        return (bd, new_champs, new_floors)

    init_floors: Dict[int, Optional[int]] = {lv: None for lv in targets}
    best_bd, champions, floors = reduce(_upd, range(1, max_x, 2), (-1, (), init_floors))
    inf_val = max_x + 1

    def _mono_bad(idx: int) -> int:
        f_lo = floors[targets[idx]]
        f_hi = floors[targets[idx + 1]]
        v_lo = f_lo if f_lo is not None else inf_val
        v_hi = f_hi if f_hi is not None else inf_val
        return 1 if v_hi < v_lo else 0

    mono_viols = sum(map(_mono_bad, range(len(targets) - 1)))
    floor_rows = tuple(
        {
            "l_val": lv,
            "mu_c": floors[lv],
            "rate": round(math.log2(floors[lv]) / float(lv), 5) if (floors[lv] is not None and floors[lv] > 0) else None,
            "wu_poly_rate": round(10.0 * math.log2(float(lv)) / float(lv), 5),
        }
        for lv in targets
    )
    return (
        {
            "system": label,
            "max_x": max_x,
            "best_bd": best_bd,
            "n_champs": len(champions),
            "champions": champions[-10:],
            "floors": floors,
            "floor_rows": floor_rows,
        },
        mono_viols,
    )


def supercritical_shell_record_profile(
    max_exact_l: int = 21,
    max_record_bits: int = 17,
    record_l_cap: int = 200,
) -> Dict[str, object]:
    """Audit exact super-critical `L<=21` shells, negative-pole theorem, and record-floor ladder."""
    eff_l = max(6, max_exact_l)
    l_vals = tuple(sorted(set(filter(lambda v: v <= eff_l, (6, 8, 10, 12, 14, 16, 18, 20, eff_l)))))
    dp_counts = strict_ballot_word_counts(eff_l, 3)

    def _exact_level(l_v: int) -> Tuple[Dict[str, object], int, Tuple[Tuple[int, int, int], ...]]:
        tree = exact_ballot_address_tree(l_v, 3, 1)
        n_w = len(tree)
        stride = max(1, n_w // 32)
        sample = tree[::stride][:32]

        def _check_node(node: Tuple[int, int, int]) -> int:
            z_v, x_v, m_v = node
            orb = ShortcutMap(3, 1).orbit(z_v, l_v)
            m_orb = sum(map(lambda st: st & 1, orb.states[:-1]))
            ok = orb.ballot_depth >= l_v and orb.states[-1] == x_v and m_orb == m_v
            return 0 if ok else 1

        gen_bad = sum(map(_check_node, sample)) + (0 if n_w == dp_counts[l_v] else 1)
        mod_l = 1 << l_v
        mu_p = tree[0][0]
        mu_m = min(map(lambda node: mod_l - node[0], tree))
        ge3_vals = tuple(filter(lambda d_v: d_v >= 3, map(lambda node: mod_l - node[0], tree)))
        mu_m_ge3 = min(ge3_vals) if ge3_vals else None
        p_scale = float(mod_l) / float(n_w)
        row = {
            "l_val": l_v,
            "n_words": n_w,
            "poisson_scale": round(p_scale, 3),
            "mu_plus": mu_p,
            "mu_minus": mu_m,
            "mu_minus_ge3": mu_m_ge3,
            "gap_ratio": round(mu_p / p_scale, 4),
        }
        return (row, gen_bad, tree)

    lvl_results = tuple(map(_exact_level, l_vals))
    level_rows = tuple(map(lambda r: r[0], lvl_results))
    tree_gen_viols = sum(map(lambda r: r[1], lvl_results))
    top_tree = lvl_results[-1][2]
    top_n = len(top_tree)

    b_shells = tuple(filter(lambda b_v: b_v < eff_l, (1, 2, 3, 4, 5)))

    def _shell_stats(b_v: int) -> Tuple[Dict[str, object], int]:
        n_shells = 1 << (eff_l - b_v)
        cnts = Counter(map(lambda node: node[0] >> b_v, top_tree))
        occ_vals = tuple(cnts.values())
        sum_c = sum(occ_vals)
        sum_bad = 0 if (sum_c == top_n and top_n == dp_counts[eff_l]) else 1
        mean_v = float(top_n) / float(n_shells)
        var_v = (sum(map(lambda c: c * c, occ_vals)) / float(n_shells)) - mean_v * mean_v
        fano_v = var_v / mean_v if mean_v > 0.0 else 0.0
        h1 = sum(map(lambda c: 1 if c == 1 else 0, occ_vals))
        h2 = sum(map(lambda c: 1 if c == 2 else 0, occ_vals))
        h3p = sum(map(lambda c: 1 if c >= 3 else 0, occ_vals))
        return (
            {
                "b": b_v,
                "l_val": eff_l,
                "m_shells": n_shells,
                "zero_shells": n_shells - len(occ_vals),
                "hist_1": h1,
                "hist_2": h2,
                "hist_3p": h3p,
                "mean": round(mean_v, 5),
                "fano": round(fano_v, 4),
                "max_occ": max(occ_vals) if occ_vals else 0,
                "k_min": min(cnts.keys()) if cnts else None,
            },
            sum_bad,
        )

    sh_pairs = tuple(map(_shell_stats, b_shells))
    shell_rows = tuple(map(lambda p: p[0], sh_pairs))
    shell_sum_viols = sum(map(lambda p: p[1], sh_pairs))

    # Universal negative-pole theorem across 1 <= S <= min(12, eff_l).
    def _neg_pole_bad_s(s_v: int) -> int:
        s_tree = exact_ballot_address_tree(s_v, 3, 1)
        p2_s = 1 << s_v

        def _bad_node(node: Tuple[int, int, int]) -> int:
            z_v, x_v, m_v = node
            p3_m = 3 ** m_v
            c_s = p2_s * x_v - p3_m * z_v
            d_s = p3_m - p2_s
            return 0 if (c_s > 0 and d_s > 0) else 1

        return sum(map(_bad_node, s_tree))

    neg_pole_viols = sum(map(_neg_pole_bad_s, range(1, min(12, eff_l) + 1)))

    # Exact 3x + c multiplicative-translate dictionary.
    l_dict = min(14, eff_l)
    b_dict = min(8, l_dict - 2)
    mod_d = 1 << l_dict
    mask_d = mod_d - 1
    z_set_d = frozenset(map(lambda r: r[0], exact_ballot_address_tree(l_dict, 3, 1)))
    lo_d = (1 << b_dict) + 1
    hi_d = 1 << (b_dict + 1)

    def _dict_bad_c(c_v: int) -> int:
        inv_c = pow(c_v, -1, mod_d)
        sm = ShortcutMap(3, c_v)

        def _bad_x(x0: int) -> int:
            lhs = sm.orbit(x0, l_dict).ballot_depth >= l_dict
            rhs = ((inv_c * x0) & mask_d) in z_set_d
            return 0 if lhs == rhs else 1

        return sum(map(_bad_x, range(lo_d, hi_d, 2)))

    c_dict_viols = sum(map(_dict_bad_c, (1, -1, 5, 13)))

    # Lazy forward record-floor ladder across 5 maps.
    rec_targets = tuple(filter(lambda lv: lv <= record_l_cap, (10, 20, 40, 60, 80, 100, 120, 150, 200)))
    pow_2_r = tuple(1 << t for t in range(record_l_cap + 2))
    pow_3_r = tuple(3 ** m for m in range(record_l_cap + 2))
    pow_5_r = tuple(5 ** m for m in range(record_l_cap + 2))
    max_x_p1 = 1 << max(6, max_record_bits)
    max_x_cmp = min(4096, max_x_p1)

    p1_ladder, p1_mono = _scan_record_ladder(3, 1, max_x_p1, record_l_cap, rec_targets, pow_2_r, pow_3_r, "3x+1")
    cmp_specs = (
        ("3x-1", 3, -1, pow_3_r),
        ("3x+5", 3, 5, pow_3_r),
        ("3x+13", 3, 13, pow_3_r),
        ("5x+1", 5, 1, pow_5_r),
    )
    cmp_res = tuple(
        map(lambda cs: _scan_record_ladder(cs[1], cs[2], max_x_cmp, record_l_cap, rec_targets, pow_2_r, cs[3], cs[0]), cmp_specs)
    )
    record_mono_viols = p1_mono + sum(map(lambda r: r[1], cmp_res))
    last_lvl = level_rows[-1]
    return {
        "tree_gen_viols": tree_gen_viols,
        "shell_sum_viols": shell_sum_viols,
        "neg_pole_viols": neg_pole_viols,
        "c_dict_viols": c_dict_viols,
        "record_mono_viols": record_mono_viols,
        "level_rows": level_rows,
        "shell_rows": shell_rows,
        "p1_ladder": p1_ladder,
        "cmp_ladders": tuple(map(lambda r: r[0], cmp_res)),
        "last_exact_l": eff_l,
        "last_n_words": last_lvl["n_words"],
        "last_mu_plus": last_lvl["mu_plus"],
        "last_mu_minus": last_lvl["mu_minus"],
        "last_mu_minus_ge3": last_lvl["mu_minus_ge3"],
        "last_gap_ratio": last_lvl["gap_ratio"],
        "p1_best_bd": p1_ladder["best_bd"],
        "p1_n_champs": p1_ladder["n_champs"],
    }


@dataclass(frozen=True)
class CascadeBhargavaSupercritAnalyzer:
    """Immutable OOP facade over block cascade, Bhargava-Coppersmith LLL, & super-critical records."""

    exact_ballot_address_tree = staticmethod(exact_ballot_address_tree)
    bhargava_p_ordering_2adic = staticmethod(bhargava_p_ordering_2adic)
    iterated_block_cascade_profile = staticmethod(iterated_block_cascade_profile)
    bhargava_coppersmith_lll_profile = staticmethod(bhargava_coppersmith_lll_profile)
    supercritical_shell_record_profile = staticmethod(supercritical_shell_record_profile)


__all__ = [
    "CascadeBhargavaSupercritAnalyzer",
    "bhargava_coppersmith_lll_profile",
    "bhargava_p_ordering_2adic",
    "exact_ballot_address_tree",
    "iterated_block_cascade_profile",
    "supercritical_shell_record_profile",
]

# APAF Bioinformatics | cascade_bhargava_supercrit_ops.py | Approved | 2026-12-19
