"""Functional (loop-free) probes for Korec phase transition (#571) and rational ghost density (#572)."""

from __future__ import annotations

from functools import reduce
import math
from typing import Dict, List, Tuple

from .core import foil_shortcut_step, shortcut_step


def _step_fn(map_name: str):
    return shortcut_step if map_name == "3x+1" else (lambda v: foil_shortcut_step(v, map_name))


def _orbit_prefix(x0: int, L: int, map_name: str = "3x+1") -> Tuple[int, Tuple[int, ...], int]:
    """Return (T^L(x0), parity_tuple, min_{t < L} T^t(x0)) recursively without imperative loops."""
    step = _step_fn(map_name)

    def rec(rem: int, cur: int, bits: Tuple[int, ...], mn: int) -> Tuple[int, Tuple[int, ...], int]:
        if rem == 0:
            return cur, bits, mn
        nxt = step(cur)
        nxt_mn = mn if rem == 1 else min(mn, nxt)
        return rec(rem - 1, nxt, bits + (cur & 1,), nxt_mn)

    return rec(L, x0, (), x0)


def _word_stats(L: int, bits: Tuple[int, ...]) -> Tuple[int, int, int]:
    """Return (onesTotal, wordC, zeroWordC) for parity word bits[0..L)."""

    def step(acc: Tuple[int, int, int, int], item: Tuple[int, int]) -> Tuple[int, int, int, int]:
        k, b = item
        ones, wc, zc, rem = acc
        if b:
            return (ones + 1, wc + (1 << k) * (3 ** (rem - 1)), zc, rem - 1)
        return (ones, wc, zc + (1 << k) * (3 ** rem), rem)

    total_ones = sum(bits[:L])
    ones, wc, zc, _ = reduce(step, enumerate(bits[:L]), (0, 0, 0, total_ones))
    return ones, wc, zc


def _is_strict_ballot(bits: Tuple[int, ...]) -> bool:
    def step(acc: Tuple[bool, int, int], b: int) -> Tuple[bool, int, int]:
        ok, p2, p3 = acc
        np2 = p2 * 2
        np3 = p3 * 3 if b else p3
        return (ok and (np2 < np3), np2, np3)

    return reduce(step, bits, (True, 1, 1))[0]


def _single_zero_run_word(u: int, r: int, m: int) -> Tuple[int, ...]:
    S = m + r
    return tuple(1 if (k < u or u + r <= k) else 0 for k in range(S))


def _check_shell_bijection_row(B: int) -> Dict[str, int]:
    lo = 1 << B
    hi = 1 << (B + 1)
    stats = tuple(map(lambda x0: (x0, _orbit_prefix(x0, B, "3x+1")), range(lo, hi)))
    words = {st[1][1] for st in stats}
    bijection_mismatches = abs(len(words) - (1 << B))
    telescoping_viol = sum(
        map(
            lambda st: int(
                not (
                    ((1 << B) * (st[1][2] ** sum(st[1][1])) * st[1][0])
                    <= (((3 * st[1][2] + 1) ** sum(st[1][1])) * st[0])
                )
            ),
            stats,
        )
    )
    lower_bound_viol = sum(
        map(lambda st: int(not ((3 ** sum(st[1][1])) <= st[1][0])), stats)
    )
    mid_count = sum(map(lambda st: int((3 ** B) <= (st[1][0] ** 2)), stats))
    midpoint_viol = int(2 * mid_count < (1 << B))

    minus_viol = sum(
        map(
            lambda x0: (
                lambda st: int(((1 << B) * st[0]) > ((3 ** sum(st[1])) * x0))
            )(_orbit_prefix(x0, B, "3x-1")),
            range(lo, hi),
        )
    )
    return {
        "B": B,
        "bijection_mismatches": bijection_mismatches,
        "telescoping_violations": telescoping_viol,
        "lower_bound_violations": lower_bound_viol,
        "midpoint_count": mid_count,
        "midpoint_violations": midpoint_viol,
        "minus_upper_violations": minus_viol,
    }


def _survival_frac(B: int, theta: float) -> float:
    lo = 1 << B
    hi = 1 << (B + 1)

    def survives(x0: int) -> bool:
        def rec(t: int, cur: int) -> bool:
            if (cur * 1.0) < (x0 ** theta):
                return False
            if t == B:
                return True
            return rec(t + 1, shortcut_step(cur))

        return rec(0, x0)

    cnt = sum(map(lambda x0: int(survives(x0)), range(lo, hi)))
    return round(cnt / (1 << B), 6)


def _check_even_defect_L(L: int) -> int:
    def check_mask(mask: int) -> int:
        bits = tuple((mask >> k) & 1 for k in range(L))
        ones, wc, zc = _word_stats(L, bits)
        return int((wc + (1 << L)) != ((3 ** ones) + zc))

    return sum(map(check_mask, range(1 << L)))


def _check_single_zero_run_row(params: Tuple[int, int, int]) -> int:
    m, u, r = params
    S = m + r
    w = _single_zero_run_word(u, r, m)
    ones, _wc, zc = _word_stats(S, w)
    expected_zc = ((1 << r) - 1) * (1 << u) * (3 ** (m - u))
    bad_formula = int(ones != m or zc != expected_zc)
    bad_ballot = int(((1 << (u + r)) < (3 ** u)) and (not _is_strict_ballot(w)))
    return bad_formula + bad_ballot


def _ghost_decile_candidates() -> List[Dict[str, object]]:
    u_r_pairs = tuple(
        (u, r)
        for u in range(2, 24)
        for r in range(1, 20)
        if ((1 << (u + r)) < (3 ** u))
        and (0.0 < (((1 << r) - 1) * ((2.0 / 3.0) ** u)) < 1.0)
    )

    def pick_decile(d: int) -> Dict[str, object]:
        lo = d * 0.1
        hi = (d + 1) * 0.1
        matches = tuple(
            filter(
                lambda ur: lo < (((1 << ur[1]) - 1) * ((2.0 / 3.0) ** ur[0])) < hi,
                u_r_pairs,
            )
        )
        best_u, best_r = min(matches, key=lambda ur: ur[0] + ur[1]) if matches else (-1, -1)
        if best_u < 0:
            return {"decile": d, "found": False, "ratio": -1.0}
        # Choose smallest m >= u such that 2^(m+r) < 3^m and Z < D (D = 3^m - 2^(m+r))
        m_min = next(
            m
            for m in range(best_u, best_u + 15)
            if ((1 << (m + best_r)) < (3 ** m))
            and (((1 << best_r) - 1) * (1 << best_u) * (3 ** (m - best_u)) < ((3 ** m) - (1 << (m + best_r))))
            and (lo < ((((1 << best_r) - 1) * (1 << best_u) * (3 ** (m - best_u))) / ((3 ** m) - (1 << (m + best_r)))) < hi)
        )
        D = (3 ** m_min) - (1 << (m_min + best_r))
        Z = ((1 << best_r) - 1) * (1 << best_u) * (3 ** (m_min - best_u))
        return {
            "decile": d,
            "found": True,
            "u": best_u,
            "r": best_r,
            "m": m_min,
            "limit_ratio": round(((1 << best_r) - 1) * ((2.0 / 3.0) ** best_u), 6),
            "Z_over_D": round(Z / D, 6),
        }

    return list(map(pick_decile, range(10)))


def _totient(n: int) -> int:
    return sum(map(lambda k: int(math.gcd(k, n) == 1), range(1, n + 1)))


def _verify_exact_lifted_decile_shell(u: int, r: int, m: int) -> Dict[str, object]:
    """Lift a concrete small single-zero-run rational ghost into nonEmptyTranslatedShells B."""
    S = m + r
    w = _single_zero_run_word(u, r, m)
    _ones, wc, zc = _word_stats(S, w)
    D = (3 ** m) - (1 << S)
    phi_D = _totient(D)
    B = phi_D
    L = 21 * B
    num = zc * (1 << L) - (D + zc)
    div_ok = (D + zc < (1 << L)) and (num % D == 0)
    zB = num // D if div_ok else -1
    kB = zB >> B if div_ok else -1
    return {
        "u": u,
        "r": r,
        "m": m,
        "D": D,
        "B": B,
        "div_ok": div_ok,
        "shell_ratio": round(kB / (1 << (20 * B)), 8) if div_ok else -1.0,
        "Z_over_D": round(zc / D, 8),
    }


def _check_linear_weight_evac_B(B: int) -> int:
    m_max = 11 * B
    lhs = (3 ** m_max) * (1 << (B + 1)) + (m_max * (3 ** m_max)) // 3
    return int(lhs >= (1 << (21 * B)))


def probe_korec_phase_transition_and_ghost_topological_density() -> Dict[str, object]:
    """Verify #571 (Korec phase transition) and #572 (ghost [0, 1] density & m <= 11*B evacuation)."""
    bijection_rows = list(map(_check_shell_bijection_row, range(1, 9)))
    theta_crit = round(math.log(3.0) / (2.0 * math.log(2.0)), 6)
    phase_rows = list(
        map(
            lambda B: {
                "B": B,
                "subcritical_theta_065": _survival_frac(B, 0.65),
                "supercritical_theta_090": _survival_frac(B, 0.90),
            },
            (8, 10, 12),
        )
    )

    even_defect_viol = sum(map(_check_even_defect_L, range(8)))
    single_zero_params = tuple(
        (m, u, r)
        for m in range(2, 9)
        for u in range(1, m + 1)
        for r in range(1, 6)
    )
    single_zero_viol = sum(map(_check_single_zero_run_row, single_zero_params))
    decile_rows = _ghost_decile_candidates()
    covered_deciles = sum(map(lambda r: int(bool(r["found"])), decile_rows))
    exact_lift_witness = _verify_exact_lifted_decile_shell(4, 1, 5)
    linear_weight_viol = sum(map(_check_linear_weight_evac_B, range(2, 9)))

    return {
        "theta_crit": theta_crit,
        "bijection_rows": bijection_rows,
        "bijection_mismatches": sum(map(lambda r: r["bijection_mismatches"], bijection_rows)),
        "telescoping_violations": sum(map(lambda r: r["telescoping_violations"], bijection_rows)),
        "lower_bound_violations": sum(map(lambda r: r["lower_bound_violations"], bijection_rows)),
        "midpoint_violations": sum(map(lambda r: r["midpoint_violations"], bijection_rows)),
        "minus_upper_violations": sum(map(lambda r: r["minus_upper_violations"], bijection_rows)),
        "phase_transition_rows": phase_rows,
        "even_defect_violations": even_defect_viol,
        "single_zero_run_violations": single_zero_viol,
        "decile_rows": decile_rows,
        "covered_deciles": covered_deciles,
        "exact_lift_witness": exact_lift_witness,
        "linear_weight_evacuation_violations": linear_weight_viol,
    }
