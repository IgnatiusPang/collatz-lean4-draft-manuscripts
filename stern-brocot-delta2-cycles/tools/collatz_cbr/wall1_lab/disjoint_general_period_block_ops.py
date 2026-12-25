"""Exact Fraction oracle for #633: arbitrary-period rational-centre finiteness & Wall-2 bridge.

Zero-loop, Python 3.9.6-safe, pure-stdlib module extending `collatz-disjoint-set-lab`:
1. Pillar 1: Exact rational-centre homogeneous identity
       2^(p * k) * (D_P * x_{t + k*p} - c * C_P) = 3^(m * k) * (D_P * x_t - c * C_P)
   for arbitrary parity blocks `P` (`false` = even, `true` = odd), generalised Pillai dual
   divisibility lock for `(P_1^L, P_2^M)` cycles, and explicit sharpness witnesses
   (`3x+5@19` for `(1^2, 3)`, `3x+5@23` for `(1, 2^2)`, and `3x-1@5` for `(1, 2)`).
2. Pillar 2: Universal constant-valuation `v`-run recurrence (`v = 1..5`):
       2^(v * k) * ((2^v - 3) * x_k - c) = 3^k * ((2^v - 3) * x_0 - c).
3. Pillar 3: Wall-2 suffix-minimum strict-ballot horizon verification on `3x + 1` champions.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
from itertools import combinations, product
import math
from typing import Dict, List, Sequence, Tuple

try:
    import numpy as np

    HAS_NUMPY = True
except ImportError:
    np = None  # type: ignore[assignment]
    HAS_NUMPY = False

from .disjoint_q1_primitives import (
    coprime_mod_p,
    dirichlet_char_table_np,
    enum_kesten_paths,
    eval_swap_graph_shell_np,
    kirchhoff_lam,
    p3_visit_parity_ok,
    path_l1_dist,
    q1_fwd_step_np,
    syracuse_rs_dp_np,
)
from .domain_base import BaseDomainAnalyzer


def block_ones(blk: Sequence[bool]) -> int:
    return sum(map(lambda b: 1 if b else 0, blk))


def block_carry(blk: Sequence[bool]) -> int:
    """Exact affine carry `C(P)` matching `2^p * x' = 3^m * x + c * C(P)`."""
    if not blk:
        return 0
    head = 1 if blk[0] else 0
    tail = blk[1:]
    return 2 * block_carry(tail) + head * (3 ** block_ones(tail))


def block_apply_frac(blk: Sequence[bool], c_offset: int, x_val: Fraction) -> Fraction:
    return reduce(
        lambda x, is_odd: (3 * x + c_offset) / 2 if is_odd else x / 2,
        blk,
        x_val,
    )


def _check_block_centre_case(blk: Sequence[bool], c_offset: int, x0: int, k_iter: int) -> bool:
    p_len = len(blk)
    m_cnt = block_ones(blk)
    d_p = (1 << p_len) - (3 ** m_cnt)
    c_p = block_carry(blk)
    xk = reduce(lambda x, _i: block_apply_frac(blk, c_offset, x), range(k_iter), Fraction(x0))
    lhs = Fraction(1 << (p_len * k_iter)) * (Fraction(d_p) * xk - Fraction(c_offset * c_p))
    rhs = Fraction(3 ** (m_cnt * k_iter)) * Fraction(d_p * x0 - c_offset * c_p)
    return lhs == rhs


def _check_two_block_pillai_pair(
    p1: Sequence[bool],
    p2: Sequence[bool],
    c_offset: int,
    l_cnt: int,
    m_cnt: int,
) -> Dict[str, object]:
    p1_len, m1 = len(p1), block_ones(p1)
    p2_len, m2 = len(p2), block_ones(p2)
    e1 = (3 ** m1) - (1 << p1_len)
    d2 = (1 << p2_len) - (3 ** m2)
    c1 = block_carry(p1)
    c2 = block_carry(p2)
    g_gap = e1 * c2 + d2 * c1
    s_tot = p1_len * l_cnt + p2_len * m_cnt
    a_tot = m1 * l_cnt + m2 * m_cnt
    d_tot = (1 << s_tot) - (3 ** a_tot)
    if d_tot == 0:
        return {"hit": False, "d_zero": True}
    rhs_p = c_offset * g_gap * (1 << (p1_len * l_cnt)) * ((1 << (p2_len * m_cnt)) - (3 ** (m2 * m_cnt)))
    rhs_m = c_offset * g_gap * (3 ** (m2 * m_cnt)) * ((3 ** (m1 * l_cnt)) - (1 << (p1_len * l_cnt)))
    # Solve d_tot * d2 * (e1 * x0 + c * c1) == rhs_p
    den_p = d_tot * d2 * e1
    if rhs_p % den_p != 0:
        return {"hit": False, "d_tot": d_tot}
    num_x = rhs_p // den_p - c_offset * c1
    if num_x % e1 != 0:
        return {"hit": False, "d_tot": d_tot}
    x0 = num_x // e1
    if x0 < 1:
        return {"hit": False, "d_tot": d_tot}
    eq_p_ok = d2 * d_tot * (e1 * x0 + c_offset * c1) == rhs_p
    eq_m_ok = e1 * d_tot * (d2 * x0 - c_offset * c2) == rhs_m
    div_2_ok = (d2 * (e1 * x0 + c_offset * c1)) % (1 << (p1_len * l_cnt)) == 0
    div_3_ok = (e1 * (d2 * x0 - c_offset * c2)) % (3 ** (m2 * m_cnt)) == 0
    return {
        "hit": bool(eq_p_ok and eq_m_ok),
        "x0": x0,
        "l_cnt": l_cnt,
        "m_cnt": m_cnt,
        "d_tot": d_tot,
        "g_gap": g_gap,
        "lock_ok": bool(eq_p_ok and eq_m_ok and div_2_ok and div_3_ok),
    }


def _verify_const_val_all_v(max_v: int = 5) -> Dict[str, object]:
    cases = tuple(product(range(1, max_v + 1), (1, -1, 5, 7), (1, 3, 7, 19), (1, 2, 3, 4)))

    def _one_ok(item: Tuple[int, int, int, int]) -> bool:
        v_val, c_off, x0, k_iter = item
        coeff = (1 << v_val) - 3
        xk = reduce(
            lambda x, _i: (3 * x + c_off) / Fraction(1 << v_val),
            range(k_iter),
            Fraction(x0),
        )
        lhs = Fraction(1 << (v_val * k_iter)) * (Fraction(coeff) * xk - Fraction(c_off))
        rhs = Fraction(3 ** k_iter) * Fraction(coeff * x0 - c_off)
        return lhs == rhs

    oks = tuple(map(_one_ok, cases))
    return {"n_cases": len(cases), "all_ok": all(oks)}


def _shortcut_step(x_val: int) -> int:
    return x_val // 2 if (x_val % 2 == 0) else (3 * x_val + 1) // 2


def _shortcut_orbit(x0: int, length: int) -> Tuple[int, ...]:
    def _step(acc: Tuple[Tuple[int, ...], int], _i: int) -> Tuple[Tuple[int, ...], int]:
        seq, cur = acc
        return (seq + (cur,), _shortcut_step(cur))

    return reduce(_step, range(length + 1), ((), x0))[0]


def _alt_run_count(bits: Sequence[bool]) -> int:
    if not bits:
        return 0
    return 1 + sum(map(lambda i: 1 if bits[i + 1] != bits[i] else 0, range(len(bits) - 1)))


def _check_champion_ballot_prefix(seed: int, max_steps: int = 24) -> Dict[str, object]:
    orb = _shortcut_orbit(seed, max_steps); bits = tuple(map(lambda x: (x % 2 == 1), orb[:max_steps]))
    ones_pref = reduce(lambda acc, b: acc + (acc[-1] + (1 if b else 0),), bits, (0,))
    valid_pref = tuple(map(lambda t: (1 << t) < (3 ** ones_pref[t]), range(1, max_steps + 1)))
    ballot_l = next(filter(lambda i: not valid_pref[i], range(len(valid_pref))), len(valid_pref))
    r_cnt = _alt_run_count(bits[:ballot_l])
    return {"seed": seed, "ballot_l": ballot_l, "alt_run_count": r_cnt, "ratio_over_log_seed": round(float(r_cnt) / max(1.0, math.log(float(seed))), 4)}


class GeneralPeriodBlockEngine(BaseDomainAnalyzer):
    """Exact rational oracle for `#633` general periodic-block finiteness & Wall-2 bridge."""

    @property
    def domain_name(self) -> str:
        return "general_period_block_oracle"

    def run_full_audit(self, max_lm: int = 12, max_v: int = 5) -> Dict[str, object]:
        blocks = ((True,), (True, False), (True, False, False), (True, True), (True, True, False), (True, False, True, False), (True, True, False, True, False))
        centre_cases = tuple(product(blocks, (1, -1, 5, 7), (1, 5, 19, 23), (1, 2, 3)))
        centre_ok = all(map(lambda t: _check_block_centre_case(*t), centre_cases))
        p_asc1, p_desc2, p_desc3 = (True,), (True, False), (True, False, False)
        w_3x5_19 = _check_two_block_pillai_pair(p_asc1, p_desc3, 5, 2, 1)
        w_3x5_23 = _check_two_block_pillai_pair(p_asc1, p_desc2, 5, 1, 2)
        w_3xm1_5 = _check_two_block_pillai_pair(p_asc1, p_desc2, -1, 1, 1)
        pairs = tuple(product(range(1, max_lm + 1), range(1, max_lm + 1)))
        scan_1_3 = tuple(map(lambda lm: _check_two_block_pillai_pair(p_asc1, p_desc3, 1, lm[0], lm[1]), pairs))
        scan_110_100 = tuple(map(lambda lm: _check_two_block_pillai_pair((True, True, False), p_desc3, 1, lm[0], lm[1]), pairs))
        z13, z110 = all(map(lambda r: not bool(r["hit"]), scan_1_3)), all(map(lambda r: not bool(r["hit"]), scan_110_100))
        p1_ok = centre_ok and bool(w_3x5_19["hit"]) and int(w_3x5_19["x0"]) == 19 and bool(w_3x5_19["lock_ok"]) and bool(w_3x5_23["hit"]) and int(w_3x5_23["x0"]) == 23 and bool(w_3x5_23["lock_ok"]) and bool(w_3xm1_5["hit"]) and int(w_3xm1_5["x0"]) == 5 and z13 and z110
        p2 = _verify_const_val_all_v(max_v=max_v)
        champs = tuple(map(lambda s: _check_champion_ballot_prefix(s, 30), (27, 703, 9663, 35655)))
        p3_ok = all(map(lambda r: int(r["ballot_l"]) >= 2 and int(r["alt_run_count"]) >= 1, champs))
        all_ok = p1_ok and bool(p2["all_ok"]) and p3_ok
        return {
            "verdict": "GENERAL_PERIOD_BLOCK_AND_WALL2_VERIFIED" if all_ok else "CHECK_FAIL",
            "pillar1_general_centre_ok": centre_ok, "pillar1_centre_cases": len(centre_cases),
            "witness_3x5_19": w_3x5_19, "witness_3x5_23": w_3x5_23, "witness_3xm1_5": w_3xm1_5,
            "c1_1_3_zero_hits": z13, "c1_110_100_zero_hits": z110, "pillar1_ok": p1_ok,
            "pillar2_const_val_all_v": p2, "pillar3_champion_ballot_prefixes": list(champs),
            "pillar3_ok": p3_ok, "collatz_conjecture_closed": False,
        }

    def run_corner_excised_bulk_and_ordp_swap_q1_audit(self, fast_mode: bool = False) -> Dict[str, object]:
        """Audit Track C1 (D_A(eta, tau_*)) and Track C2 (ord_p(2) swap graph & parity law)."""
        alg_check = _ce_pure_stdlib_swap_and_parity_check()
        if not HAS_NUMPY:
            return {"numpy_available": False, "algebraic_swap_and_parity_check": alg_check, "collatz_conjecture_closed": False}
        if fast_mode:
            return {
                "numpy_available": True, "fast_mode": True, "algebraic_swap_and_parity_check": alg_check,
                "c1_domain": [_ce_c1_domain_np("p3_a1", 3, 1.0, 1, (4, 5), (0.35,), (0.25,), 3.0, 14), _ce_c1_domain_np("p5_twin", 5, 0.65091864, 1, (3,), (0.35,), (0.25,), 7.0, 20)],
                "c2a_swap_scaling": [_ce_c2_swap_scaling_np("p3_a1", 3, 1.0, 5, 1, (20, 23), (4, 6)), _ce_c2_swap_scaling_np("p5_twin", 5, 0.65091864, 4, 1, (28, 32), (8, 12))],
                "c2b_parity": [_ce_c2_parity_law_np("p3_a1", 3, 1.0, 1, (5,), 3.0, 14)], "collatz_conjecture_closed": False,
            }
        c1_specs = (
            ("p3_a1", 3, 1.0, 1, (4, 5, 6, 7, 8), (0.20, 0.35), (0.10, 0.25, 0.50), 3.0, 14),
            ("p3_a2", 3, 2.0, 1, (4, 5, 6, 7, 8), (0.20, 0.35), (0.10, 0.25, 0.50), 3.0, 14),
            ("p3_a1", 3, 1.0, 2, (4, 5, 6, 7), (0.20, 0.35), (0.10, 0.25, 0.50), 3.0, 14),
            ("p3_a2", 3, 2.0, 2, (4, 5, 6, 7), (0.20, 0.35), (0.10, 0.25, 0.50), 3.0, 14),
            ("p5_twin", 5, 0.65091864, 1, (3, 4, 5), (0.20, 0.35), (0.10, 0.25, 0.50), 7.0, 20),
            ("p5_a1", 5, 1.0, 1, (3, 4, 5), (0.20, 0.35), (0.10, 0.25, 0.50), 5.0, 16),
        )
        c1_res = list(map(lambda sp: _ce_c1_domain_np(*sp), c1_specs))
        c2a_specs = (
            ("p3_a1", 3, 1.0, 5, 1, (20, 23, 24, 25, 26), (2, 4, 6, 8)), ("p3_a1", 3, 1.0, 6, 2, (24, 25, 26, 27, 28), (2, 4, 6, 8)),
            ("p3_a1", 3, 1.0, 7, 1, (28, 30, 32), (2, 4, 6, 8)), ("p3_a1", 3, 1.0, 7, 2, (26, 28, 30, 31, 32), (2, 4, 6, 8)),
            ("p3_a2", 3, 2.0, 6, 2, (24, 26, 28), (4, 6, 8)), ("p5_twin", 5, 0.65091864, 4, 1, (28, 32, 34, 36), (4, 8, 12, 16)),
            ("p5_twin", 5, 0.65091864, 5, 1, (36, 37, 38, 39, 40, 42, 44), (4, 8, 12, 16)),
        )
        c2b_specs = (("p3_a1", 3, 1.0, 1, (5, 6, 7, 8), 3.0, 14), ("p3_a1", 3, 1.0, 2, (5, 6, 7, 8), 3.0, 14), ("p3_a2", 3, 2.0, 2, (6, 7), 3.0, 14), ("p5_twin", 5, 0.65091864, 1, (4, 5), 7.0, 20), ("p5_a1", 5, 1.0, 1, (5,), 5.0, 16))
        return {
            "numpy_available": True, "fast_mode": False, "algebraic_swap_and_parity_check": alg_check,
            "c1_domain": c1_res, "c1_witnesses": [_ce_extract_witness_paths(c1_res[2], 7, 0.35, 0.25, 3, 2), _ce_extract_witness_paths(c1_res[4], 5, 0.35, 0.25, 5, 1)],
            "c2a_swap_scaling": list(map(lambda sp: _ce_c2_swap_scaling_np(*sp), c2a_specs)),
            "c2b_parity": list(map(lambda sp: _ce_c2_parity_law_np(*sp), c2b_specs)), "collatz_conjecture_closed": False,
        }

    def run_molchan_liu_cascade_and_doob_policy_dv_q1_audit(self, fast_mode: bool = False) -> Dict[str, object]:
        """Audit Tracks F1 (Molchan-Liu cascade, odometer, negative moments) and F2 (policy-indep, Doob DV, 0^N-free)."""
        pol_indep = _ml_exact_policy_indep_frac()
        b2_exact = _ml_exact_b2_p3_a1_frac()
        if not HAS_NUMPY:
            return {"tracks": ("F1", "F2"), "numpy_available": False, "policy_indep_frac": pol_indep, "b2_exact_frac": b2_exact, "collatz_conjecture_closed": False}
        f1_specs = ((3, 1.0, 4), (3, 2.0, 4), (5, 0.65091864, 3), (5, 1.0, 3)) if fast_mode else (
            (3, 1.0, 10), (3, 1.2, 10), (3, 1.36, 10), (3, 2.0, 10), (5, 0.65091864, 6), (5, 1.0, 6)
        )
        f1_res = list(map(lambda sp: _ml_run_f1_regime_np(sp[0], sp[1], sp[2], fast_mode), f1_specs))
        h2_p3 = f1_res[0]["rows"][0]["_h2_chk"]
        b2_err = abs(float(h2_p3["phi10"]) - float(b2_exact["phi10"]))
        tuple(map(lambda grp: tuple(map(lambda rw: rw.pop("_h2_chk", None), grp["rows"])), f1_res))
        f2a_specs = ((3, 1.0, (2, 3)), (5, 0.65091864, (2,))) if fast_mode else (
            (3, 1.0, (2, 3, 4, 5, 6, 7, 8)), (3, 2.0, (2, 3, 4, 5, 6, 7)),
            (5, 0.65091864, (2, 3, 4, 5)), (5, 1.0, (2, 3, 4, 5)),
        )
        f2b_specs = ((3, 1.0, (2, 3), (6, 12)),) if fast_mode else (
            (3, 1.0, (2, 3, 4, 5, 6, 7), (6, 8, 10, 12)), (3, 2.0, (2, 3, 4, 5, 6), (12,))
        )
        return {
            "tracks": ("F1", "F2"), "numpy_available": True, "fast_mode": fast_mode,
            "policy_indep_frac": pol_indep, "b2_exact_frac": b2_exact, "b2_parity_err": b2_err,
            "f1_regimes": f1_res, "f2a_doob_dv": list(map(lambda sp: _ml_run_f2a_regime_np(*sp), f2a_specs)),
            "f2b_subifs": list(map(lambda sp: _ml_run_f2b_regime_np(*sp), f2b_specs)), "collatz_conjecture_closed": False,
        }


def _ml_ord2(p: int, k: int) -> int:
    mod_pk, tot = p ** k, (p - 1) * (p ** (k - 1))
    return next(filter(lambda d: tot % d == 0 and pow(2, d, mod_pk) == 1, range(1, tot + 1)))


def _ml_exact_policy_indep_frac() -> Dict[str, object]:
    """Exact Fraction proof-check of full-wrap (P_sigma^k 1) policy independence for k <= B - 1."""
    def _one(item: Tuple[int, int]) -> Dict[str, object]:
        p, b = item; mb, mh, d1 = p ** b, p ** (b + 1), _ml_ord2(p, b + 1)
        st = coprime_mod_p(p, b); idx = dict(map(lambda pr: (pr[1], pr[0]), enumerate(st))); n = len(st)
        inv2 = (mh + 1) // 2; den = Fraction(1) - Fraction(1, 1 << d1); norm = Fraction(p, 2) / den
        orbs = tuple(map(lambda w: tuple(map(lambda i: (((p * w + 1) * pow(inv2, i + 1, mh)) % mh, norm * Fraction(1, 1 << i)), range(d1))), st))
        def _zks(pj: Tuple[int, ...]) -> Tuple[Tuple[Fraction, ...], ...]:
            adj = tuple(map(lambda w: tuple(filter(lambda rc: pj[idx[rc[0] % mb]] == rc[0] // mb, orbs[w])), range(n)))
            def _step(v: Tuple[Fraction, ...], _k: int) -> Tuple[Fraction, ...]:
                acc = [Fraction(0)] * n
                tuple(map(lambda w: tuple(map(lambda rc: acc.__setitem__(idx[rc[0] % mb], acc[idx[rc[0] % mb]] + rc[1] * v[w]), adj[w])), range(n)))
                return tuple(acc)
            return reduce(lambda acc, k: acc + (_step(acc[-1], k),), range(b), (tuple(map(lambda _i: Fraction(1), range(n))),))[1:]
        z1, z2 = _zks(tuple(map(lambda _u: 0, st))), _zks(tuple(map(lambda u: 1 if (u % p) == 1 else (p - 1 if p > 3 else 1), st)))
        diffs = tuple(map(lambda k: max(map(lambda i: abs(z1[k][i] - z2[k][i]), range(n))), range(b)))
        return {"p": p, "B": b, "d_B1": d1, "indep_lt_B": all(map(lambda d: d == 0, diffs[:b - 1])), "jump_at_B": diffs[b - 1] > 0, "diff_B_float": float(diffs[b - 1])}
    rows = list(map(_one, ((3, 2), (3, 3), (5, 2), (7, 2))))
    return {"rows": rows, "all_indep_lt_B": all(map(lambda r: bool(r["indep_lt_B"]), rows)), "p3_p5_jump_at_B": all(map(lambda r: bool(r["jump_at_B"]), filter(lambda r: int(r["p"]) in (3, 5), rows)))}


def _ml_exact_b2_p3_a1_frac() -> Dict[str, object]:
    """Exact Fraction h_2 on S_{B+1} (B=2, mod 27) at p=3, alpha=1.0, plus phi_2(10), M_1, M_2."""
    p = 3
    def _step(prev: Dict[int, Fraction], lvl: int) -> Dict[int, Fraction]:
        pk, pm = p ** lvl, p ** (lvl - 1); d = (p - 1) * pm; den = Fraction(1) - Fraction(1, 1 << d)
        def _ev(r0: int) -> Tuple[int, Fraction]:
            tot = reduce(lambda ac, j: ((2 * ac[0]) % pk, ac[1] + (Fraction(p, 2) * prev.get((((2 * ac[0] - 1) % pk) // p) % pm, Fraction(0)) if ((2 * ac[0] - 1) % pk) % p == 0 else Fraction(0)) * Fraction(1, 1 << j)), range(d), (r0, Fraction(0)))[1]
            return (r0, tot / den)
        return dict(map(_ev, coprime_mod_p(p, lvl)))
    h3 = reduce(_step, (1, 2, 3), {0: Fraction(1)})
    vals = tuple(map(float, h3.values())); mn = sum(vals) / len(vals); nv = tuple(map(lambda x: x / mn, vals))
    return {"n_st": len(nv), "mean": mn, "phi10": sum(map(lambda x: math.exp(-10.0 * x), nv)) / len(nv), "M1": sum(map(lambda x: 1.0 / x, nv)) / len(nv), "M2": sum(map(lambda x: 1.0 / (x * x), nv)) / len(nv)}


def _ml_branches(p: int, alpha: float, a_max: int = 60) -> Tuple[Tuple[float, ...], ...]:
    pref = float(p) * (2.0 ** alpha - 1.0)
    return tuple(map(lambda r0: tuple(map(lambda a: pref * (2.0 ** (-alpha * a)), filter(lambda a: ((1 << a) * r0 - 1) % p == 0 and ((1 << a) * r0 - 1) % (p * p) != 0, range(1, a_max + 1)))), coprime_mod_p(p, 2)))


def _ml_delta_star(branches: Tuple[Tuple[float, ...], ...]) -> Tuple[float, float]:
    def _mval(dl: float) -> float:
        return min(map(lambda cs: sum(map(lambda c: c ** dl, cs), 0.0), branches))
    lo, hi = reduce(lambda bd, _i: (lambda mid: (mid, bd[1]) if _mval(mid) > 1.0 else (bd[0], mid))(0.5 * (bd[0] + bd[1])), range(60), (0.01, 2.0))
    return (0.5 * (lo + hi), _mval(1.0))


def _ml_apply_t_np(branches: Tuple[Tuple[float, ...], ...], log_t: "np.ndarray", t_grid: "np.ndarray", psi: "np.ndarray", ana_fn: object) -> "np.ndarray":
    def _one_br(cs: Tuple[float, ...]) -> "np.ndarray":
        def _mul(lp: "np.ndarray", c_a: float) -> "np.ndarray":
            sc = t_grid * c_a
            iv = np.interp(np.log10(np.maximum(sc, 1e-12)), log_t, psi, left=psi[0], right=psi[-1])
            return lp + np.log(np.maximum(np.where(sc < 1e-4, ana_fn(sc), iv), 1e-300))  # type: ignore[operator]
        return np.exp(reduce(_mul, cs, np.zeros_like(t_grid)))
    return reduce(lambda ac, br: ac + _one_br(br), branches, np.zeros_like(t_grid)) / float(len(branches))


def _ml_run_f1_regime_np(p: int, alpha: float, b_max: int, fast_mode: bool) -> Dict[str, object]:
    branches = _ml_branches(p, alpha, 60); d_star, min_br_sum1 = _ml_delta_star(branches)
    log_t = np.linspace(-4.0, 4.0, 641); t_grid = 10.0 ** log_t
    psi_hist = reduce(lambda ac, _k: ac + (_ml_apply_t_np(branches, log_t, t_grid, ac[-1], lambda x: np.exp(-x)),), range(max(b_max, 25)), (np.exp(-t_grid),))
    t_rep = (1.0, 5.0, 10.0, 30.0, 100.0, 300.0)
    psi25_nl = list(map(lambda tv: round(-math.log(max(float(psi_hist[25][int(np.argmin(np.abs(t_grid - tv)))]), 1e-300)), 5), t_rep))
    c_eff = max(psi25_nl[-1], 1e-9) / (300.0 ** d_star)
    # Smooth barrier Psi_*(t) = exp(-c0 * t / (1 + b0 * t)^(1 - delta))
    def _chk_bar(cfg: Tuple[float, float, float]) -> Dict[str, object]:
        dl, c0, b0 = cfg[0] * d_star, cfg[1], cfg[2]
        fn = lambda x: np.exp(-c0 * x / np.power(1.0 + b0 * x, 1.0 - dl))
        pv = fn(t_grid); sd = float(np.max(_ml_apply_t_np(branches, log_t, t_grid, pv, fn) - pv))
        asym = min(map(lambda cs: sum(map(lambda c: c ** dl, cs), 0.0), branches))
        return {"delta": round(dl, 5), "c0": c0, "b0": b0, "sup_diff": round(sd, 6), "asym_min_sum": round(asym, 5), "passes": bool(sd <= 1e-6 and c0 <= 1.0 and asym > 1.0)}
    bar_grid = tuple(product((0.65, 0.78, 0.88, 0.94), (0.20, 0.40, 0.60, 0.80), (0.10, 0.30, 0.80, 2.0, 5.0)))
    best_bar = min(map(_chk_bar, bar_grid), key=lambda d: float(d["sup_diff"]))
    # Exact h_1..h_{b_max} via q1_fwd_step_np
    lam = kirchhoff_lam(p, alpha)
    h_seq = reduce(lambda ac, lv: ac + (q1_fwd_step_np(p, lv, ac[-1], alpha, lam),), range(1, b_max + 2), (np.ones(1, dtype=np.float64),))
    a_max = 32 if p == 3 else 40; ts_phi = (1.0, 5.0, 10.0, 30.0, 100.0, 300.0, 1000.0); ts_l = (10.0, 30.0, 100.0, 300.0, 1000.0)
    deltas = (2, 4, 6, 8, 12) if p == 3 else (4, 8, 12, 16)
    def _one_b(b: int) -> Dict[str, object]:
        pk, pm = p ** (b + 1), p ** b
        rs = np.arange(pk, dtype=np.int64); lt = rs[(rs % p) != 0]; hb = h_seq[b + 1][lt]; hb = hb / float(np.mean(hb))
        us = np.arange(pm, dtype=np.int64); ul = us[(us % p) != 0]; hp = h_seq[b][ul]; hp = hp / float(np.mean(hp))
        r_to_u = np.full(pm, -1, dtype=np.int64); r_to_u[ul] = np.arange(ul.shape[0], dtype=np.int64)
        t_star = min(1e4, ((3.0 * b * math.log(float(p))) / max(c_eff, 1e-6)) ** (1.0 / max(d_star, 0.05)))
        def _psi_at(tv: float) -> float:
            return float(np.interp(math.log10(max(tv, 1e-4)), log_t, psi_hist[b]))
        phi_rat = dict(map(lambda tv: (str(int(tv)), round(float(np.mean(np.exp(-tv * hb))) / max(_psi_at(tv), 1e-300), 4)), ts_phi))
        phi_ts = float(np.mean(np.exp(-t_star * hb))); psi_ts = max(_psi_at(t_star), 1e-300)
        # 1-step L_ratio (unconditioned, mod p, and optionally mod p^2)
        do_p2 = (not fast_mode) and ((p == 5 and alpha < 0.8 and 3 <= b <= 6) or (p == 3 and abs(alpha - 1.0) < 1e-6 and 4 <= b <= 8))
        u_mp, u_mp2 = ul % p, ul % (p * p)
        valid_a = tuple(filter(lambda t: bool(np.any(t[1])), map(lambda a: (a, ((1 << a) * lt - 1) % pk), range(1, a_max + 1))))
        vp = tuple(filter(lambda x: bool(np.any(x[1])), map(lambda am: (am[0], (am[1] % p == 0) & (am[1] % (p * p) != 0), am[1]), valid_a)))
        h_tr = np.zeros(lt.shape[0], dtype=np.float64)
        vp_d = tuple(map(lambda x: (float(p) * (2.0 ** alpha - 1.0) * (2.0 ** (-alpha * x[0])), x[1], r_to_u[(x[2][x[1]] // p) % pm]), vp))
        tuple(map(lambda xd: h_tr.__setitem__(xd[1], h_tr[xd[1]] + xd[0] * hp[xd[2]]), vp_d))
        def _lr_t(tv: float) -> Tuple[float, float, Optional[float]]:
            ph_a = float(np.mean(np.exp(-tv * h_tr)))
            lu, l1, l2 = np.zeros(lt.shape[0]), np.zeros(lt.shape[0]), np.zeros(lt.shape[0])
            def _acc(xd: Tuple[float, "np.ndarray", "np.ndarray"]) -> None:
                ca, ok, ui = xd; ex = np.exp(-tv * ca * hp)
                lu[ok] += math.log(max(float(np.mean(ex)), 1e-300))
                l1_lut = np.array(list(map(lambda c: math.log(max(float(np.mean(ex[u_mp == c])), 1e-300)) if c % p != 0 else 0.0, range(p))), dtype=np.float64)
                l1[ok] += l1_lut[u_mp[ui]]
                if do_p2:
                    l2_lut = np.array(list(map(lambda c: math.log(max(float(np.mean(ex[u_mp2 == c])), 1e-300)) if c % p != 0 else 0.0, range(p * p))), dtype=np.float64)
                    l2[ok] += l2_lut[u_mp2[ui]]
            tuple(map(_acc, vp_d))
            return (round(ph_a / max(float(np.mean(np.exp(lu))), 1e-300), 4), round(ph_a / max(float(np.mean(np.exp(l1))), 1e-300), 4), round(ph_a / max(float(np.mean(np.exp(l2))), 1e-300), 4) if do_p2 else None)
        lr_rows = dict(map(lambda tv: (str(int(tv)), _lr_t(tv)), ts_l))
        # Odometer correlation C_Delta(B, t, t)
        def _odo(dl: int) -> Dict[str, object]:
            sh = (pow(2, dl, pm) * ul + ((1 << dl) - 1) // p) % pm
            ok = (sh % p) != 0; hp_v, hs_v, mp_v = hp[ok], hp[r_to_u[sh[ok]]], u_mp[ok]
            vcs = tuple(filter(lambda c: bool(np.any(mp_v == c)), range(1, p)))
            def _ct(tv: float) -> Dict[str, float]:
                e1, e2 = np.exp(-tv * hp_v), np.exp(-tv * hs_v)
                cu = float(np.mean(e1 * e2)) / max(float(np.mean(e1)) * float(np.mean(e2)), 1e-300)
                c1 = max(map(lambda c: float(np.mean((e1 * e2)[mp_v == c])) / max(float(np.mean(e1[mp_v == c])) * float(np.mean(e2[mp_v == c])), 1e-300), vcs)) if vcs else 0.0
                return {"uncond": round(cu, 4), "modp_max": round(c1, 4)}
            return {"delta": dl, "by_t": dict(map(lambda tv: (str(int(tv)), _ct(tv)), (10.0, 30.0, 100.0)))}
        # Negative-q moments
        def _mq(qv: int) -> Tuple[str, Dict[str, float]]:
            lv = -float(qv) * np.log(np.maximum(hb, 1e-300)); mx = float(np.max(lv))
            lm = mx + math.log(float(np.mean(np.exp(lv - mx))))
            return (str(qv), {"log_M": round(lm, 4), "beta": round(lm / (b * math.log(float(p))), 4)})
        row: Dict[str, object] = {
            "B": b, "min_h": round(float(hb.min()), 6), "min_h_root": round(float(hb.min()) ** (1.0 / b), 5),
            "t_star": round(t_star, 2), "phi_over_psi_tstar": round(phi_ts / psi_ts, 4), "phi_over_psi": phi_rat,
            "L_ratio": lr_rows, "odometer": list(map(_odo, deltas)) if (b <= 7 or b == b_max) else [],
            "neg_moments": dict(map(_mq, (1, 2, 4, 8, 16))),
        }
        if b == 2 and p == 3 and abs(alpha - 1.0) < 1e-6:
            row["_h2_chk"] = {"phi10": float(np.mean(np.exp(-10.0 * hb)))}
        return row
    return {"p": p, "alpha": alpha, "delta_star": round(d_star, 5), "min_br_sum1": round(min_br_sum1, 5), "psi25_neg_log": psi25_nl, "best_barrier": best_bar, "rows": list(map(_one_b, range(2, b_max + 1)))}


def _ml_inv2_pows_np(mh: int, m_cap: int) -> "np.ndarray":
    inv2 = (mh + 1) // 2
    return reduce(lambda a, _s: np.concatenate((a, (a * int(pow(inv2, len(a), mh))) % mh))[:m_cap], range(max(1, (m_cap - 1).bit_length())), np.array([inv2 % mh], dtype=np.int64))[:m_cap]


def _ml_sparse_kern(p: int, alpha: float, b: int, m_limit: Optional[int] = None) -> Dict[str, object]:
    d_b, d_b1, mb, mh = _ml_ord2(p, b), _ml_ord2(p, b + 1), p ** b, p ** (b + 1)
    m_cap = min(d_b1, m_limit if m_limit is not None else 160)
    st = np.arange(1, mb, dtype=np.int64); st = st[st % p != 0]; n = int(st.shape[0])
    rtu = np.full(mb, -1, dtype=np.int64); rtu[st] = np.arange(n, dtype=np.int64)
    idx = np.arange(m_cap, dtype=np.int64); qb = 2.0 ** (-alpha)
    den = (1.0 - (qb ** d_b1)) if m_limit is None else (1.0 - (qb ** m_cap))
    wi = (float(p) * (1.0 - qb) / den) * np.power(qb, idx.astype(np.float64))
    rm = (((p * st + 1) % mh)[:, None] * _ml_inv2_pows_np(mh, m_cap)[None, :]) % mh
    return {"n": n, "d_b": d_b, "d_b1": d_b1, "lf": (rtu[rm % mb] * p + (rm // mb)).ravel(), "ws": np.repeat(np.arange(n, dtype=np.int64), m_cap), "wt": np.tile(wi, n), "step": np.tile(idx, n)}


def _ml_run_f2a_regime_np(p: int, alpha: float, b_list: Tuple[int, ...]) -> Dict[str, object]:
    def _one_b(b: int) -> Dict[str, object]:
        k = _ml_sparse_kern(p, alpha, b); n, d_b, lf, ws, wt, step = int(k["n"]), int(k["d_b"]), k["lf"], k["ws"], k["wt"], k["step"]
        it = 700 if b >= 6 else 450
        v_s = reduce(lambda v, _i: (lambda r: r / max(float(r.max()), 1e-300))(np.bincount(lf, weights=wt * v[ws], minlength=n * p).reshape(n, p).min(axis=1)), range(it), np.ones(n))
        ra = np.bincount(lf, weights=wt * v_s[ws], minlength=n * p).reshape(n, p); oj = np.argmin(ra, axis=1)
        pos = v_s > 1e-15; rho = float(np.mean(ra[np.arange(n), oj][pos] / v_s[pos]))
        h_b = reduce(lambda v, _i: np.bincount(lf // p, weights=(wt / p) * v[ws], minlength=n), range(b + 3), np.ones(n))
        h_b = h_b / float(np.mean(h_b)); pi = h_b / float(np.sum(h_b))
        sel = (lf % p) == oj[lf // p]; se, de, we, ste = ws[sel], lf[sel] // p, wt[sel], step[sel]
        def _lb_h(k_st: int) -> float:
            pf = reduce(lambda v, _i: np.bincount(de, weights=we * v[se], minlength=n), range(k_st), h_b)
            rt = np.maximum(pf / np.maximum(h_b, 1e-300), 1e-300)
            mu = reduce(lambda m, _i: (lambda nx: nx / max(float(nx.sum()), 1e-300))(reduce(lambda v, _j: np.bincount(se, weights=we * v[de], minlength=n), range(k_st), m / np.maximum(pf, 1e-300)) * h_b), range(220 if k_st == 1 else 130), pi.copy())
            return math.exp(float(np.sum(mu * np.log(rt))) / float(k_st))
        lb1, lbb = _lb_h(1), _lb_h(b)
        ph1 = np.bincount(de, weights=we * h_b[se], minlength=n); gam = ph1 / np.maximum(h_b, 1e-300)
        mu1 = reduce(lambda m, _i: (lambda nx: nx / max(float(nx.sum()), 1e-300))(np.bincount(se, weights=we * (m / np.maximum(ph1, 1e-300))[de], minlength=n) * h_b), range(350), pi.copy())
        # Unwrapped dead ends & Sinkhorn active KL
        unw = ste < d_b; se_u, de_u, we_u = se[unw], de[unw], we[unw]
        z_u = np.bincount(se_u, weights=we_u / p, minlength=n)
        dead_mask = z_u <= 1e-18; dead_mass = float(np.sum(pi[dead_mask]))
        # Sinkhorn on active unwrapped (rows & cols restricted to non-dead iterative? 100 steps on full with small floor for non-dead)
        def _sk(mat_q: np.ndarray, pi_v: np.ndarray) -> Tuple[float, float]:
            act = (np.bincount(se_u, weights=we_u / p, minlength=n) > 1e-18) & (np.bincount(de_u, weights=we_u / p, minlength=n) > 1e-18)
            am = act[se_u] & act[de_u]; sa, da, qa = se_u[am], de_u[am], (we_u[am] / p)
            pa = pi_v[act]; pa = pa / max(float(pa.sum()), 1e-300)
            rm = np.full(n, -1, dtype=np.int64); rm[act] = np.arange(int(act.sum()), dtype=np.int64)
            s0, d0 = rm[sa], rm[da]; na = int(act.sum())
            if na == 0:
                return (0.0, float("inf"))
            def _it(uv: Tuple["np.ndarray", "np.ndarray"], _i: int) -> Tuple["np.ndarray", "np.ndarray"]:
                u_s, v_s_ = uv
                rs = np.bincount(s0, weights=qa * v_s_[d0], minlength=na); u_n = np.where(rs > 1e-300, pa / np.maximum(rs, 1e-300), 0.0)
                cs = np.bincount(d0, weights=qa * u_n[s0], minlength=na); v_n = np.where(cs > 1e-300, pa / np.maximum(cs, 1e-300), 0.0)
                return (u_n, v_n)
            u_f, v_f = reduce(_it, range(120), (np.ones(na), np.ones(na)))
            fl = u_f[s0] * qa * v_f[d0]; p_f = fl > 1e-300
            kl = float(np.sum(fl[p_f] * np.log((fl[p_f] / np.maximum(pa[s0[p_f]], 1e-300)) / qa[p_f])))
            return (float(act.sum()) / float(n), kl)
        act_frac, sk_kl = _sk(we_u, pi)
        return {
            "B": b, "rho": round(rho, 6), "B_neg_log_rho": round(b * (-math.log(max(rho, 1e-300))), 4),
            "exp_doob_lb1": round(lb1, 6), "exp_doob_lbB": round(lbb, 6),
            "policy_jensen_gap": round(math.log(max(rho, 1e-300)) - math.log(max(lb1, 1e-300)), 5),
            "exp_pi_log_gam": round(math.exp(float(np.sum(pi * np.log(np.maximum(gam, 1e-300))))), 5),
            "tv_mu_pi": round(0.5 * float(np.sum(np.abs(mu1 - pi))), 5),
            "l2_mu_over_pi": round(math.sqrt(float(np.sum(pi * ((mu1 / np.maximum(pi, 1e-300)) ** 2)))), 4),
            "dead_end_count": int(dead_mask.sum()), "dead_end_pi_mass": round(dead_mass, 6),
            "wrap_penalty_floor": round(dead_mass * float(d_b) * alpha * math.log(2.0), 5),
            "active_unw_frac": round(act_frac, 4), "sinkhorn_active_kl": round(sk_kl, 5) if math.isfinite(sk_kl) else None,
        }
    return {"p": p, "alpha": alpha, "rows": list(map(_one_b, b_list))}


def _ml_run_f2b_regime_np(p: int, alpha: float, b_list: Tuple[int, ...], n_list: Tuple[int, ...]) -> Dict[str, object]:
    def _one_nb(nb: Tuple[int, int]) -> Dict[str, object]:
        n_lim, b = nb; k = _ml_sparse_kern(p, alpha, b, m_limit=n_lim); n, lf, ws, wt = int(k["n"]), k["lf"], k["ws"], k["wt"]
        v_s = reduce(lambda v, _i: (lambda r: r / max(float(r.max()), 1e-300))(np.bincount(lf, weights=wt * v[ws], minlength=n * p).reshape(n, p).min(axis=1)), range(550 if b >= 6 else 350), np.ones(n))
        ra = np.bincount(lf, weights=wt * v_s[ws], minlength=n * p).reshape(n, p).min(axis=1); pos = v_s > 1e-15; rho = float(np.mean(ra[pos] / v_s[pos]))
        return {"N": n_lim, "B": b, "rho_tilde": round(rho, 6), "B_neg_log_rho_tilde": round(b * (-math.log(max(rho, 1e-300))), 4)}
    return {"p": p, "alpha": alpha, "rows": list(map(_one_nb, product(n_list, b_list)))}


def _ce_pure_stdlib_swap_and_parity_check() -> Dict[str, object]:
    cases = ((3, 5, 1, 565, 23), (3, 5, 1, 565, 24), (5, 4, 1, 2011, 28), (5, 4, 1, 2011, 32))

    def _one_case(item: Tuple[int, int, int, int, int]) -> Dict[str, object]:
        p_val, a_s, b_s, r_s, s_val = item; ord_p = p_val - 1
        seqs = tuple(map(lambda pu: pu[0], enum_kesten_paths(p_val, a_s, r_s, s_val, p_val ** (b_s + 1), ord_p)))
        min_d = min(map(lambda xy: path_l1_dist(xy[0], xy[1]), combinations(seqs, 2))) if len(seqs) >= 2 else 0
        par_ok = all(map(lambda sq: p3_visit_parity_ok(r_s, sq), seqs)) if p_val == 3 else True
        return {"p": p_val, "A": a_s, "s": s_val, "N": len(seqs), "min_l1_dist": min_d, "ge_2ord": (min_d >= 2 * ord_p) if len(seqs) >= 2 else True, "p3_parity_ok": par_ok}

    rows = list(map(_one_case, cases))
    return {"rows": rows, "min_l1_dist_ge_2ord": all(map(lambda r: bool(r["ge_2ord"]), rows)), "p3_visit_parity_exact_ok": all(map(lambda r: bool(r["p3_parity_ok"]), rows))}


def _ce_extract_witness_paths(c1_entry: Dict[str, object], a_target: int, eta_t: float, tau_t: float, p_val: int, b_s: int) -> Dict[str, object]:
    pb, ord_p = p_val ** (b_s + 1), p_val - 1
    row_a = next(iter(filter(lambda r: int(r["A"]) == a_target, c1_entry["rows"])))
    cell = next(iter(filter(lambda c: abs(float(c["eta"]) - eta_t) < 1e-9 and abs(float(c["tau_star"]) - tau_t) < 1e-9, row_a["cells"])))
    wit = cell["worst_unnorm_witness"]; r_w, s_min = int(wit["r"]), int(wit["s_min"])
    s_list = list(range(s_min, s_min + 4)) if s_min > 0 else []

    def _one_sv(sv: int) -> Dict[str, object]:
        ps = enum_kesten_paths(p_val, a_target, r_w, sv, pb, ord_p)
        return {"s": sv, "N": len(ps), "paths": list(map(lambda pu: {"a_seq": list(pu[0]), "u_mod_pb": int(pu[1])}, ps[:8]))}

    return {"regime": c1_entry["regime"], "A": a_target, "B": b_s, "eta": eta_t, "tau_star": tau_t, "r_worst": r_w, "r_worst_mod_pb": r_w % pb, "y_star_mod_pb": (-pow(p_val - 2, -1, pb)) % pb, "by_s": list(map(_one_sv, s_list))}


def _ce_c1_domain_np(name: str, p: int, alpha: float, b_s: int, a_vals: Sequence[int], etas: Sequence[float], taus: Sequence[float], s_mult: float, s_pad: int) -> Dict[str, object]:
    pb, live_b, em, ord_g = dirichlet_char_table_np(p, b_s)
    one_b = np.zeros(pb, dtype=np.float64); one_b[live_b] = 1.0; half = ord_g // 2

    def _one_a(a_s: int) -> Dict[str, object]:
        s_max = int(math.ceil(a_s * s_mult)) + s_pad; pk = p ** (a_s + b_s + 1)
        rs = np.arange(pk, dtype=np.int64); lt = rs[(rs % p) != 0]
        m1 = syracuse_rs_dp_np(p, alpha, a_s, b_s, one_b, s_max)[lt, :]
        hf = m1.sum(axis=1); i_star = int(np.argmin(hf)); tail = float(m1[:, -1].max()) / max(float(hf.min()), 1e-300)

        def _mk_chi(k_idx: int) -> "np.ndarray":
            ck = np.zeros(pb, dtype=np.complex128); ck[live_b] = np.exp(2j * math.pi * k_idx * em[live_b] / ord_g)
            return syracuse_rs_dp_np(p, alpha, a_s, b_s, ck, s_max)[lt, :]

        chi_mats = tuple(map(_mk_chi, range(1, half + 1)))
        sc_map = dict(map(lambda et: (et, int(math.ceil(a_s * (math.log2(float(p)) + et)))), etas))
        hb_cache = dict(map(lambda et: (et, m1[:, sc_map[et] :].sum(axis=1)), etas))
        chi_cache = dict(map(lambda et: (et, np.stack(tuple(map(lambda cm: np.abs(cm[:, sc_map[et] :].sum(axis=1)), chi_mats)), axis=0)), etas))

        def _one_cell(et_tau: Tuple[float, float]) -> Dict[str, object]:
            eta, tau_star = et_tau; sc, hb, chi_abs = sc_map[eta], hb_cache[eta], chi_cache[eta]
            mean_all = float(hb.mean())
            w1 = ((float(p) * (1.0 - 2.0 ** (-alpha))) ** a_s) * (2.0 ** (-alpha * float(sc - a_s)))
            mask = (hb > 1e-12) & (hb <= tau_star); mask_mid = (hb >= 0.05) & (hb <= tau_star); d_cnt = int(mask.sum())
            rstar_hb, rstar_u = float(hb[i_star]), float(chi_abs[:, i_star].max())
            rstar_n = rstar_u / max(rstar_hb, 1e-300)
            if d_cnt == 0:
                return {"eta": eta, "tau_star": tau_star, "s_cut": sc, "d_count": 0, "d_haar_frac": 0.0, "mean_h_bulk_all": round(mean_all, 6), "mean_h_bulk_D": 0.0, "w_single_scut": round(w1, 6), "max_unnorm_D": 0.0, "max_norm_D": 0.0, "max_norm_mid_D": 0.0, "p95_norm_D": 0.0, "bad_norm_ge_half_frac": 0.0, "rms_unnorm_D": 0.0, "l2_haar_D": 0.0, "l2_over_mean_D": 0.0, "rms_norm_D": 0.0, "rstar_in_D": False, "rstar_h_bulk": round(rstar_hb, 6), "rstar_unnorm_chi": round(rstar_u, 6), "rstar_norm_chi": round(rstar_n, 6), "worst_unnorm_witness": {"r": -1, "h_full": 0.0, "h_bulk": 0.0, "s_min": -1, "s_top": -1, "top_s_share": 0.0}}
            hb_d = hb[mask]; chi_d = chi_abs[:, mask]; norm_d = chi_d / hb_d[None, :]
            max_u_r, max_n_r = chi_d.max(axis=0), norm_d.max(axis=0)
            iw_glob = int(np.where(mask)[0][int(np.argmax(max_u_r))])
            nz_s = np.where(m1[iw_glob, sc:] > 1e-15)[0]
            s_min_w = int(sc + nz_s[0]) if nz_s.size > 0 else -1
            s_top_w = int(sc + np.argmax(m1[iw_glob, sc:]))
            top_sh = float(m1[iw_glob, s_top_w] / max(float(hb[iw_glob]), 1e-300))
            l2_haar = float(np.sqrt(np.mean((chi_abs * mask[None, :]) ** 2, axis=1)).max())
            return {
                "eta": eta, "tau_star": tau_star, "s_cut": sc, "d_count": d_cnt, "d_haar_frac": round(float(mask.mean()), 6),
                "mean_h_bulk_all": round(mean_all, 6), "mean_h_bulk_D": round(float(hb_d.mean()), 6), "w_single_scut": round(w1, 6),
                "max_unnorm_D": round(float(max_u_r.max()), 6), "max_norm_D": round(float(max_n_r.max()), 6),
                "max_norm_mid_D": round(float((chi_abs[:, mask_mid] / hb[mask_mid][None, :]).max()) if bool(np.any(mask_mid)) else 0.0, 6),
                "p95_norm_D": round(float(np.percentile(max_n_r, 95)), 6), "bad_norm_ge_half_frac": round(float(np.mean(max_n_r >= 0.5)), 6),
                "rms_unnorm_D": round(float(np.sqrt(np.mean(chi_d ** 2, axis=1)).max()), 6), "l2_haar_D": round(l2_haar, 6),
                "l2_over_mean_D": round(l2_haar / max(mean_all, 1e-300), 6), "rms_norm_D": round(float(np.sqrt(np.mean(norm_d ** 2, axis=1)).max()), 6),
                "rstar_in_D": bool(mask[i_star]), "rstar_h_bulk": round(rstar_hb, 6), "rstar_unnorm_chi": round(rstar_u, 6), "rstar_norm_chi": round(rstar_n, 6),
                "worst_unnorm_witness": {"r": int(lt[iw_glob]), "h_full": round(float(hf[iw_glob]), 6), "h_bulk": round(float(hb[iw_glob]), 6), "s_min": s_min_w, "s_top": s_top_w, "top_s_share": round(top_sh, 4)},
            }

        return {"A": a_s, "s_max": s_max, "tail_share": round(tail, 6), "cells": list(map(_one_cell, product(etas, taus)))}

    return {"regime": name, "p": p, "alpha": alpha, "B": b_s, "n_b": ord_g, "rows": list(map(_one_a, a_vals))}


def _ce_c2_swap_scaling_np(name: str, p: int, alpha: float, a_s: int, b_s: int, s_vals: Sequence[int], radii: Sequence[int]) -> Dict[str, object]:
    pb, ord_p, pk = p ** (b_s + 1), p - 1, p ** (a_s + b_s + 1)
    one_b = np.zeros(pb, dtype=np.float64); rs = np.arange(pb, dtype=np.int64); one_b[(rs % p) != 0] = 1.0
    m1 = syracuse_rs_dp_np(p, alpha, a_s, b_s, one_b, max(s_vals) + 2)
    lt = np.arange(pk, dtype=np.int64); lt = lt[(lt % p) != 0]; r_star = int(lt[int(np.argmin(m1[lt, :].sum(axis=1)))])
    shells = list(map(lambda sv: eval_swap_graph_shell_np(p, enum_kesten_paths(p, a_s, r_star, sv, pb, ord_p), radii, a_s=a_s, s_val=sv), s_vals))
    return {"regime": name, "p": p, "alpha": alpha, "A": a_s, "B": b_s, "r_star": r_star, "all_min_l1_ge_2ord": all(map(lambda sh: bool(sh["min_l1_ge_2ord"]), shells)), "shells": shells}


def _ce_c2_parity_law_np(name: str, p: int, alpha: float, b_s: int, a_vals: Sequence[int], s_mult: float, s_pad: int) -> Dict[str, object]:
    pb, live_b, em, ord_g = dirichlet_char_table_np(p, b_s)
    one_b = np.zeros(pb, dtype=np.float64); one_b[live_b] = 1.0; ord_p, half = p - 1, ord_g // 2

    def _one_a(a_s: int) -> Dict[str, object]:
        s_max = int(math.ceil(a_s * s_mult)) + s_pad; pk = p ** (a_s + b_s + 1)
        rs = np.arange(pk, dtype=np.int64); lt = rs[(rs % p) != 0]
        m1 = syracuse_rs_dp_np(p, alpha, a_s, b_s, one_b, s_max)[lt, :]; hf = m1.sum(axis=1)
        i_s = int(np.argmin(hf)); r_s, h_s = int(lt[i_s]), float(hf[i_s])

        def _mk_r(k: int) -> "np.ndarray":
            ck = np.zeros(pb, dtype=np.complex128); ck[live_b] = np.exp(2j * math.pi * k * em[live_b] / ord_g)
            return syracuse_rs_dp_np(p, alpha, a_s, b_s, ck, s_max)[r_s, :]

        cr = dict(map(lambda k: (k, _mk_r(k)), range(1, half + 1)))
        hv = m1[i_s, :]; s_nz = tuple(filter(lambda sv: hv[sv] > 1e-18, range(s_max + 1)))

        def _one_s(sv: int) -> Dict[str, object]:
            hs = float(hv[sv]); n_as = max(1, int(round(hs * ((2.0 ** (alpha * sv)) / (float(p) ** (alpha * a_s))))))
            q_sq = float(abs(cr[half][sv] / hs) ** 2); o_sq = sum(map(lambda k: 2.0 * float(abs(cr[k][sv] / hs) ** 2), range(1, half)))
            l2r = 1.0 + float(ord_g - 1) / float(n_as)
            return {"s": sv, "a_plus_s_mod": (a_s + sv) % ord_p, "N_AS": n_as, "gamma": hs / max(h_s, 1e-300), "chi_p_sq": q_sq, "sub_poisson_ratio": (q_sq + o_sq) / max(l2r - 1.0, 1e-300)}

        sh = list(map(_one_s, s_nz))

        def _strat(min_n: int) -> Dict[str, Dict[str, object]]:
            sub = tuple(filter(lambda x: int(x["N_AS"]) >= min_n, sh))

            def _bin(rv: int) -> Tuple[str, Dict[str, object]]:
                grp = tuple(filter(lambda x: int(x["a_plus_s_mod"]) == rv, sub))
                if not grp:
                    return (str(rv), {"count": 0, "mean_sub_poisson": None, "mean_chi_p_sq": None, "gamma_sum": 0.0})
                cnt = len(grp)
                return (str(rv), {"count": cnt, "mean_sub_poisson": round(sum(map(lambda x: float(x["sub_poisson_ratio"]), grp)) / float(cnt), 5), "mean_chi_p_sq": round(sum(map(lambda x: float(x["chi_p_sq"]), grp)) / float(cnt), 5), "gamma_sum": round(sum(map(lambda x: float(x["gamma"]), grp)), 5)})

            return dict(map(_bin, range(ord_p)))

        return {"A": a_s, "r_star": r_s, "h_A_star": round(h_s, 6), "n_b": ord_g, "num_nonzero_shells": len(sh), "gamma_high": round(sum(map(lambda x: float(x["gamma"]), filter(lambda x: int(x["N_AS"]) >= ord_g, sh))), 6), "gamma_4x": round(sum(map(lambda x: float(x["gamma"]), filter(lambda x: int(x["N_AS"]) >= 4 * ord_g, sh))), 6), "by_mod_all": _strat(1), "by_mod_n_ge_4": _strat(4), "by_mod_n_ge_nb": _strat(ord_g)}

    return {"regime": name, "p": p, "alpha": alpha, "B": b_s, "rows": list(map(_one_a, a_vals))}


__all__ = [
    "GeneralPeriodBlockEngine",
    "block_apply_frac",
    "block_carry",
    "block_ones",
]

# APAF Bioinformatics | disjoint_general_period_block_ops.py | Approved | 2026-12-25
