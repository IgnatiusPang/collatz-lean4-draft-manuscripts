"""Exact pure-stdlib zero-loop Karr modular affine relations via Howell canonical form mod 2^k.

Implements Howell (1986) canonical form over Z/2^k Z with zero-divisor torsion injection,
exact dual affine-hull computation, universal `K3a` join-collapse verifier
(`r(a) = v_2(a - 1) + 1`: `mod 4` for `a = 3`, `mod 8` for `a = 5`), `K3b` odd-`c` isomorphism
check, and three planted positive controls. AST-auditable zero-loop, Python 3.9.6-safe.
"""

from __future__ import annotations

from functools import reduce
from typing import Dict, List, Sequence, Tuple

from .abstract_interp_domains_ops import (
    octagon_add_constraint,
    octagon_strong_closure,
    octagon_top,
)
from .models import ShortcutMap
from .overnight_common import v2_mod as _v2_mod

ModRow = Tuple[int, ...]

__all__ = (
    "ModRow",
    "build_abstract_interp_positive_controls",
    "howell_form_mod2k",
    "karr_affine_hull_from_points_mod2k",
    "karr_verify_join_collapse_mod4",
    "karr_verify_odd_c_iso",
)


def _inv_odd_mod2k(val: int, k_bits: int) -> int:
    return pow(val, -1, 1 << k_bits)


def _sub_row_mod(r_dst: ModRow, r_piv: ModRow, mult: int, mod_v: int) -> ModRow:
    return tuple(map(lambda ab: (ab[0] - mult * ab[1]) % mod_v, zip(r_dst, r_piv)))


def howell_form_mod2k(
    rows: Sequence[ModRow], n_vars: int, k_bits: int
) -> Tuple[Tuple[ModRow, ...], bool]:
    """Compute exact Howell canonical form over `Z/2^k Z` for `sum a_j x_j == b (mod 2^k)`."""
    mod_v = 1 << k_bits
    pool: List[ModRow] = list(
        filter(lambda r: any(map(lambda v: v != 0, r)), map(lambda r: tuple(map(lambda v: v % mod_v, r)), rows))
    )
    pivots: List[Tuple[int, int, ModRow]] = []

    def _col_step(acc: bool, col: int) -> bool:
        if acc:
            return True
        cands = tuple(filter(lambda r: r[col] != 0, pool))
        if not cands:
            return False
        best_r = min(cands, key=lambda r: _v2_mod(r[col], k_bits))
        v_p = _v2_mod(best_r[col], k_bits)
        inv_p = _inv_odd_mod2k(best_r[col] >> v_p, k_bits)
        piv_r = tuple(map(lambda v: (v * inv_p) % mod_v, best_r))
        rem_pool: List[ModRow] = []
        used_piv = False

        def _proc(_u: None, r: ModRow) -> None:
            nonlocal used_piv
            if (not used_piv) and r == best_r:
                used_piv = True
                return None
            if r[col] == 0:
                rem_pool.append(r)
                return None
            red = _sub_row_mod(r, piv_r, r[col] >> v_p, mod_v)
            if any(map(lambda v: v != 0, red)):
                rem_pool.append(red)
            return None

        reduce(_proc, pool, None)
        if v_p > 0:
            ann_r = tuple(map(lambda v: (v << (k_bits - v_p)) % mod_v, piv_r))
            if any(map(lambda v: v != 0, ann_r)):
                rem_pool.append(ann_r)
        new_pivs: List[Tuple[int, int, ModRow]] = []
        reduce(
            lambda _u, p: new_pivs.append(
                (p[0], p[1], _sub_row_mod(p[2], piv_r, p[2][col] >> v_p, mod_v) if (p[2][col] >> v_p) else p[2])
            ),
            pivots,
            None,
        )
        pivots.clear()
        pivots.extend(new_pivs)
        pivots.append((col, v_p, piv_r))
        pool.clear()
        pool.extend(rem_pool)
        return any(map(lambda r: all(map(lambda v: v == 0, r[:n_vars])) and r[n_vars] != 0, pool))

    is_unsat = reduce(_col_step, range(n_vars), False)
    if not is_unsat:
        is_unsat = any(map(lambda r: all(map(lambda v: v == 0, r[:n_vars])) and r[n_vars] != 0, pool))
    return (tuple(map(lambda p: p[2], pivots)), is_unsat)


def karr_affine_hull_from_points_mod2k(
    points: Sequence[Tuple[int, ...]], n_vars: int, k_bits: int
) -> Tuple[ModRow, ...]:
    """Compute exact Howell basis of all affine relations `sum a_j x_j == b (mod 2^k)` on `points`."""
    if not points:
        return ()
    mod_v = 1 << k_bits
    p0 = points[0]
    eqs = tuple(map(lambda p: tuple(map(lambda j: (p[j] - p0[j]) % mod_v, range(n_vars))) + (0,), points[1:]))
    basis, _ = howell_form_mod2k(eqs, n_vars, k_bits)
    piv_cols = dict(map(lambda r: (next(filter(lambda j: r[j] != 0, range(n_vars))), r), basis))
    gens: List[ModRow] = []

    def _null_from_col(col: int) -> None:
        pr = piv_cols.get(col)
        v_col = _v2_mod(pr[col], k_bits) if pr is not None else k_bits

        def _try_sh(done: bool, sh: int) -> bool:
            if done:
                return True
            vec = [0] * n_vars
            vec[col] = 1 << sh

            def _bs(ok_bs: bool, pc: int) -> bool:
                if not ok_bs:
                    return False
                rp = piv_cols[pc]
                pv = _v2_mod(rp[pc], k_bits)
                s_val = sum(map(lambda j: rp[j] * vec[j], range(pc + 1, n_vars))) % mod_v
                if (s_val % (1 << pv)) != 0:
                    return False
                vec[pc] = ((-s_val) >> pv) % mod_v
                return True

            if not reduce(_bs, sorted(filter(lambda pc: pc < col, piv_cols.keys()), reverse=True), True):
                return False
            b_val = sum(map(lambda j: vec[j] * p0[j], range(n_vars))) % mod_v
            if all(map(lambda p: (sum(map(lambda j: vec[j] * p[j], range(n_vars))) % mod_v) == b_val, points)):
                gens.append(tuple(vec) + (b_val,))
                return True
            return False

        reduce(_try_sh, range(max(0, k_bits - v_col), k_bits), False)
        return None

    reduce(lambda _u, c: _null_from_col(c), range(n_vars), None)
    out_basis, _ = howell_form_mod2k(gens, n_vars, k_bits)
    return out_basis


def karr_verify_join_collapse_mod4(a_val: int, c_val: int, max_k: int = 6) -> Dict[str, object]:
    """Certify `K3a`: across odd/even join, Karr mod `2^k` collapses strictly to `r(a) = v_2(a-1)+1`."""
    smap = ShortcutMap(a_val, c_val)
    r_a = _v2_mod(a_val - 1, max_k + 2) + 1

    def _check_k(k_bits: int) -> Dict[str, object]:
        mod_v = 1 << k_bits
        pts = tuple(map(lambda x: (x % mod_v, smap.step(x) % mod_v, x & 1), range(1 << (k_bits + 1))))
        hull = karr_affine_hull_from_points_mod2k(pts, 3, k_bits)
        e1 = (1 << (k_bits - 1), 0, (-(1 << (k_bits - 1))) % mod_v, 0)
        sh = max(0, k_bits - r_a)
        e2 = (((-a_val) << sh) % mod_v, (2 << sh) % mod_v, ((-c_val) << sh) % mod_v, 0)
        exp_hull, _ = howell_form_mod2k((e1, e2), 3, k_bits)
        all_sat = all(map(lambda r: all(map(lambda p: (r[0] * p[0] + r[1] * p[1] + r[2] * p[2]) % mod_v == r[3], pts)), hull))
        ok_match = (hull == exp_hull) and all_sat
        min_v2_nxt = min(map(lambda r: _v2_mod(r[1], k_bits), filter(lambda r: r[1] != 0, hull)), default=k_bits)
        return {"k_bits": k_bits, "r_a": r_a, "ok": ok_match and min_v2_nxt >= max(0, k_bits - r_a + 1), "n_gens": len(hull), "min_v2_nxt": min_v2_nxt}

    rows = tuple(map(_check_k, range(max(2, r_a), max_k + 1)))
    viols = sum(map(lambda r: int(not bool(r["ok"])), rows))
    return {"a_val": a_val, "c_val": c_val, "r_a": r_a, "k3a_viols": viols, "rows": rows}


def karr_verify_odd_c_iso(max_k: int = 6) -> Dict[str, object]:
    """Certify `K3b`: odd-`c` isomorphism along fixed parity words and `3x+17` clone."""
    word = (1, 1, 0, 1, 0, 1)
    t_len = len(word)

    def _check_c(c_val: int) -> int:
        smap1, smapc = ShortcutMap(3, 1), ShortcutMap(3, c_val)

        def _trace(sm: ShortcutMap, x0: int) -> Tuple[int, Tuple[int, ...]]:
            return reduce(lambda acc, _t: (sm.step(acc[0]), acc[1] + (acc[0] & 1,)), range(t_len), (x0, ()))

        mod_k = 1 << max_k
        x0_1 = next(filter(lambda x: _trace(smap1, x)[1] == word, range(1, 1 << (t_len + 2), 2)))
        xt_1, _ = _trace(smap1, x0_1)
        xt_c, wc = _trace(smapc, c_val * x0_1 if c_val > 0 else (c_val * x0_1) % (1 << (t_len + max_k)))
        return int(wc != word or ((xt_c - c_val * xt_1) % mod_k) != 0)

    v_iso = sum(map(_check_c, (-1, 5, 17)))
    s1, s17 = ShortcutMap(3, 1), ShortcutMap(3, 17)
    v_clone17 = sum(map(lambda x: int((s1.step(x) - s17.step(x)) % 8 != 0 or ((3 * x + 1) - (3 * x + 17)) % 16 != 0), range(32)))
    return {"k3b_viols": v_iso + v_clone17, "v_iso": v_iso, "v_clone17": v_clone17}


def build_abstract_interp_positive_controls() -> Dict[str, object]:
    """Three planted positive controls verifying Octagon, Karr mod-8 Howell, and reduced product."""
    d_u = octagon_top(2)
    d_u = reduce(lambda d, c: octagon_add_constraint(d, *c), ((1, 0, 1, 1, 8), (-1, 0, -1, 1, -8), (1, 0, -1, 1, 1), (-1, 0, 1, 1, -1)), d_u)
    d_s = octagon_top(2)
    d_s = reduce(lambda d, c: octagon_add_constraint(d, *c), ((1, 0, 1, 1, 8), (-1, 0, -1, 1, -8), (1, 0, -1, 1, 2), (-1, 0, 1, 1, -2)), d_s)
    c1_ok = octagon_strong_closure(d_u).is_bot and (not octagon_strong_closure(d_s).is_bot)

    _, k_unsat = howell_form_mod2k(((2, 4, 2), (1, 2, 0)), 2, 3)
    _, k_sat = howell_form_mod2k(((2, 4, 0), (1, 2, 0)), 2, 3)
    _, k_mod2_blind = howell_form_mod2k(((2, 4, 2), (1, 2, 0)), 2, 1)
    c2_ok = k_unsat and (not k_sat) and (not k_mod2_blind)

    hb_u, red_u = howell_form_mod2k(((1, 1, 1, 1), (1, 1, 0, 0)), 3, 1)
    c3_ok = (not red_u) and ((0, 0, 1, 1) in hb_u)
    return {
        "oct_wic_narrow_ok": c1_ok,
        "karr_mod8_ok": c2_ok,
        "reduced_product_ok": c3_ok,
        "positive_controls_ok": c1_ok and c2_ok and c3_ok,
    }


# APAF Bioinformatics | karr_mod2k_ops.py | Approved | 2026-12-22
