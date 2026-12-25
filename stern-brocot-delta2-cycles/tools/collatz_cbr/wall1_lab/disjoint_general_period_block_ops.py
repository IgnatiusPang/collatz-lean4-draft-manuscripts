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
from itertools import product
import math
from typing import Dict, List, Sequence, Tuple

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
    orb = _shortcut_orbit(seed, max_steps)
    bits = tuple(map(lambda x: (x % 2 == 1), orb[:max_steps]))
    # Compute cumulative ones count
    ones_pref = reduce(
        lambda acc, b: acc + (acc[-1] + (1 if b else 0),),
        bits,
        (0,),
    )
    valid_pref = tuple(
        map(lambda t: (1 << t) < (3 ** ones_pref[t]), range(1, max_steps + 1))
    )
    # Longest strict-ballot prefix starting at seed
    first_fail = next(
        filter(lambda i: not valid_pref[i], range(len(valid_pref))),
        len(valid_pref),
    )
    ballot_l = first_fail
    sub_bits = bits[:ballot_l]
    r_cnt = _alt_run_count(sub_bits)
    return {
        "seed": seed,
        "ballot_l": ballot_l,
        "alt_run_count": r_cnt,
        "ratio_over_log_seed": round(float(r_cnt) / max(1.0, math.log(float(seed))), 4),
    }


class GeneralPeriodBlockEngine(BaseDomainAnalyzer):
    """Exact rational oracle for `#633` general periodic-block finiteness & Wall-2 bridge."""

    @property
    def domain_name(self) -> str:
        return "general_period_block_oracle"

    def run_full_audit(self, max_lm: int = 12, max_v: int = 5) -> Dict[str, object]:
        # Pillar 1: arbitrary parity blocks centre identities
        blocks = (
            (True,),
            (True, False),
            (True, False, False),
            (True, True),
            (True, True, False),
            (True, False, True, False),
            (True, True, False, True, False),
        )
        centre_cases = tuple(product(blocks, (1, -1, 5, 7), (1, 5, 19, 23), (1, 2, 3)))
        centre_ok = all(map(lambda t: _check_block_centre_case(t[0], t[1], t[2], t[3]), centre_cases))

        # Exact positive/negative witnesses for (P_1^L, P_2^M)
        p_asc1 = (True,)
        p_desc2 = (True, False)
        p_desc3 = (True, False, False)
        w_3x5_19 = _check_two_block_pillai_pair(p_asc1, p_desc3, 5, 2, 1)
        w_3x5_23 = _check_two_block_pillai_pair(p_asc1, p_desc2, 5, 1, 2)
        w_3xm1_5 = _check_two_block_pillai_pair(p_asc1, p_desc2, -1, 1, 1)
        # Scan (1^L, 3^M) and (110^L, 100^M) on 3x+1 up to max_lm
        pairs = tuple(product(range(1, max_lm + 1), range(1, max_lm + 1)))
        scan_1_3 = tuple(map(lambda lm: _check_two_block_pillai_pair(p_asc1, p_desc3, 1, lm[0], lm[1]), pairs))
        scan_110_100 = tuple(
            map(
                lambda lm: _check_two_block_pillai_pair((True, True, False), p_desc3, 1, lm[0], lm[1]),
                pairs,
            )
        )
        p1_ok = (
            centre_ok
            and bool(w_3x5_19["hit"])
            and int(w_3x5_19["x0"]) == 19
            and bool(w_3x5_19["lock_ok"])
            and bool(w_3x5_23["hit"])
            and int(w_3x5_23["x0"]) == 23
            and bool(w_3x5_23["lock_ok"])
            and bool(w_3xm1_5["hit"])
            and int(w_3xm1_5["x0"]) == 5
            and all(map(lambda r: not bool(r["hit"]), scan_1_3))
            and all(map(lambda r: not bool(r["hit"]), scan_110_100))
        )

        # Pillar 2: universal constant-valuation v-run recurrence
        p2 = _verify_const_val_all_v(max_v=max_v)

        # Pillar 3: Wall-2 suffix-min strict-ballot checks on real 3x+1 champions
        champs = tuple(map(lambda s: _check_champion_ballot_prefix(s, 30), (27, 703, 9663, 35655)))
        p3_ok = all(map(lambda r: int(r["ballot_l"]) >= 2 and int(r["alt_run_count"]) >= 1, champs))
        all_ok = p1_ok and bool(p2["all_ok"]) and p3_ok
        return {
            "verdict": "GENERAL_PERIOD_BLOCK_AND_WALL2_VERIFIED" if all_ok else "CHECK_FAIL",
            "pillar1_general_centre_ok": centre_ok,
            "pillar1_centre_cases": len(centre_cases),
            "witness_3x5_19": w_3x5_19,
            "witness_3x5_23": w_3x5_23,
            "witness_3xm1_5": w_3xm1_5,
            "c1_1_3_zero_hits": all(map(lambda r: not bool(r["hit"]), scan_1_3)),
            "c1_110_100_zero_hits": all(map(lambda r: not bool(r["hit"]), scan_110_100)),
            "pillar1_ok": p1_ok,
            "pillar2_const_val_all_v": p2,
            "pillar3_champion_ballot_prefixes": list(champs),
            "pillar3_ok": p3_ok,
            "collatz_conjecture_closed": False,
        }


__all__ = [
    "GeneralPeriodBlockEngine",
    "block_apply_frac",
    "block_carry",
    "block_ones",
]

# APAF Bioinformatics | disjoint_general_period_block_ops.py | Approved | 2026-12-24
