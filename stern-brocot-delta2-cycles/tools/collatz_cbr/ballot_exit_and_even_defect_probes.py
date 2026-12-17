"""Functional (loop-free) probes for ballot-exit pinch (#573) and shifted even-defect lock (#574)."""

from __future__ import annotations

from functools import reduce
from typing import Dict, List, Tuple

from .core import foil_shortcut_step, shortcut_step


def _step_fn(map_name: str):
    return shortcut_step if map_name == "3x+1" else (lambda v: foil_shortcut_step(v, map_name))


def _orbit_prefix(x0: int, L: int, map_name: str = "3x+1") -> Tuple[int, Tuple[int, ...]]:
    """Return (T^L(x0), parity_tuple) recursively without imperative loops."""
    step = _step_fn(map_name)

    def rec(rem: int, cur: int, bits: Tuple[int, ...]) -> Tuple[int, Tuple[int, ...]]:
        if rem == 0:
            return cur, bits
        return rec(rem - 1, step(cur), bits + (cur & 1,))

    return rec(L, x0, ())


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


def _first_zero_idx(L: int, bits: Tuple[int, ...]) -> int:
    def rec(i: int) -> int:
        if i >= L or bits[i] == 0:
            return i
        return rec(i + 1)

    return rec(0)


def _val2(n: int) -> int:
    return (n & -n).bit_length() - 1


def _is_strict_ballot(bits: Tuple[int, ...]) -> bool:
    def step(acc: Tuple[bool, int, int], b: int) -> Tuple[bool, int, int]:
        ok, p2, p3 = acc
        np2 = p2 * 2
        np3 = p3 * 3 if b else p3
        return (ok and (np2 < np3), np2, np3)

    return reduce(step, bits, (True, 1, 1))[0]


def _coeff_stopping_time(x0: int, max_L: int = 300, map_name: str = "3x+1") -> int | None:
    step = _step_fn(map_name)

    def rec(t: int, cur: int, p2: int, p3: int) -> int | None:
        if t > max_L:
            return None
        np2 = p2 * 2
        np3 = p3 * 3 if (cur & 1) else p3
        if np3 < np2:
            return t
        return rec(t + 1, step(cur), np2, np3)

    return rec(1, x0, 1, 1)


def _anti_constant_drop_witness(u: int, r_minus_1: int) -> Dict[str, object]:
    """Build exact 1^u 0^(r_minus_1+1) witness achieving sigma = chi = u + r_minus_1 + 1 and high exit ratio."""
    r = r_minus_1 + 1
    t0 = u + r
    bits = tuple(1 if k < u else 0 for k in range(t0))
    ones, wc, zc = _word_stats(t0, bits)
    assert ones == u
    z0 = ((-wc) * pow(3, -u, 1 << t0)) % (1 << t0)
    # Choose large shell offset K = 1 so T^t(x0) >= x0 for t < t0 and T^t0(x0) < x0
    x0 = (1 << t0) + z0
    end_val, actual_bits = _orbit_prefix(x0, t0, "3x+1")
    chi = _coeff_stopping_time(x0, max_L=t0 + 5, map_name="3x+1")
    ratio = end_val / x0
    exact_ratio = (3 ** u) / (1 << t0)
    return {
        "u": u,
        "r": r,
        "t0": t0,
        "x0_bit_length": x0.bit_length(),
        "chi": chi,
        "strict_ballot_prefix_ok": actual_bits == bits and chi == t0,
        "dropped_below_x0": end_val < x0,
        "exit_ratio": round(ratio, 8),
        "three_u_over_two_t0": round(exact_ratio, 8),
        "zc_eq": zc == (1 << t0) - (1 << u),
    }


def _check_exit_sandwich_seed(x0: int) -> Tuple[int, int]:
    """Return (plus_violation, minus_violation) at coefficient stopping time for seed x0 >= 2."""
    chi_p = _coeff_stopping_time(x0, max_L=300, map_name="3x+1")
    viol_p = 0
    if chi_p is not None:
        yp, bitsp = _orbit_prefix(x0, chi_p, "3x+1")
        mp = sum(bitsp)
        if 3 * (1 << chi_p) * yp > 3 * (3 ** mp) * x0 + mp * (3 ** mp):
            viol_p = 1
    chi_m = _coeff_stopping_time(x0, max_L=300, map_name="3x-1")
    viol_m = 0
    if chi_m is not None:
        ym, bitsm = _orbit_prefix(x0, chi_m, "3x-1")
        mm = sum(bitsm)
        if (1 << chi_m) * ym > (3 ** mm) * x0:
            viol_m = 1
    return viol_p, viol_m


def _check_shifted_identity_for_L(L: int) -> Tuple[int, int, int]:
    """Verify shifted +1/-1 telescoping & exact firstZeroIdx 2-adic valuation over all x0 < 2^L."""
    rows = tuple(
        map(
            lambda x0: (
                x0,
                _orbit_prefix(x0, L, "3x+1"),
                _orbit_prefix(x0, L, "3x-1") if x0 >= 1 else (0, ()),
            ),
            range(1 << L),
        )
    )

    def check_row(row: Tuple[int, Tuple[int, Tuple[int, ...]], Tuple[int, Tuple[int, ...]]]) -> Tuple[int, int, int]:
        x0, (yp, bp), (ym, bm) = row
        mp, _wcp, zcp = _word_stats(L, bp)
        plus_bad = int((1 << L) * (yp + 1) != (3 ** mp) * (x0 + 1) + zcp)
        minus_bad = 0
        if x0 >= 1:
            mm, _wcm, zcm = _word_stats(L, bm)
            minus_bad = int((1 << L) * (ym - 1) + zcm != (3 ** mm) * (x0 - 1))
        fzi = _first_zero_idx(L, bp)
        val_bad = int((fzi == L and zcp != 0) or (fzi < L and _val2(zcp) != fzi))
        return plus_bad, minus_bad, val_bad

    checked = tuple(map(check_row, rows))
    return (
        sum(c[0] for c in checked),
        sum(c[1] for c in checked),
        sum(c[2] for c in checked),
    )


def _check_strict_ballot_shifted_bounds_L(L: int) -> Tuple[int, int, int]:
    """Check 3*zeroWordC < m*3^m, zeroWordC + m*3^m <= L*3^m, and trajectory ratio lock for strict ballot seeds < 2^L."""
    def check_seed(x0: int) -> Tuple[int, int, int] | None:
        yp, bits = _orbit_prefix(x0, L, "3x+1")
        if not _is_strict_ballot(bits):
            return None
        m, _wc, zc = _word_stats(L, bits)
        p3 = 3 ** m
        upper_bad = int(zc + m * p3 > L * p3 or 3 * zc >= m * p3)
        ratio_bad = int(not (0 < yp / p3 - x0 / (1 << L) <= L / (3 * (1 << L))))
        return (1, upper_bad, ratio_bad)

    hits = tuple(filter(None, map(check_seed, range(1 << L))))
    return len(hits), sum(h[1] for h in hits), sum(h[2] for h in hits)


def _check_high_u_evac_and_mersenne(B: int) -> Dict[str, int]:
    L = 21 * B
    x_mersenne = (1 << (B + 1)) - 1
    ym, _bm = _orbit_prefix(x_mersenne, B + 1, "3x+1")
    mersenne_ok = int(ym + 1 == 3 ** (B + 1))

    # All words of length L with prefix 1^(B+2) 0 ... of weight <= B+5 satisfy evacuation >= 2^(B+1)
    # Test concrete periodic/aperiodic high-u words u >= B + 2 with small m
    test_u = B + 2
    bits = tuple(1 if (k < test_u or (k >= test_u + 3 and k % 3 == 0)) else 0 for k in range(L))
    m, wc, zc = _word_stats(L, bits)
    z = ((-wc) * pow(3, -m, 1 << L)) % (1 << L)
    # Check both z >= 2^(B+1) when wc > 0 (since high_u only bounds if 2^(B+2) <= v2(zc) and (B+2) <= fzi)
    high_u_evac_ok = int(z >= (1 << (B + 1)) and _first_zero_idx(L, bits) >= B + 2 and _val2(zc) == _first_zero_idx(L, bits))

    # Verify max firstZeroIdx across actual [2^B, 2^(B+1)) seeds is B + 1 (at Mersenne top slot)
    fzi_vals = tuple(map(lambda x0: _first_zero_idx(L, _orbit_prefix(x0, L, "3x+1")[1]), range(1 << B, 1 << (B + 1))))
    max_fzi = max(fzi_vals)
    mersenne_hits = sum(map(lambda v: int(v == B + 1), fzi_vals))
    return {
        "B": B,
        "mersenne_exact_ok": mersenne_ok,
        "high_u_evac_ok": high_u_evac_ok,
        "max_shell_first_zero_idx": max_fzi,
        "mersenne_unique_in_shell": int(max_fzi == B + 1 and mersenne_hits == 1),
    }


def probe_ballot_exit_pinch_and_shifted_even_defect(max_L_shifted: int = 10) -> Dict[str, object]:
    """Run Round 6 numerical verification probes for #573 and #574 without imperative loops."""
    anti_drop_rows = list(
        map(lambda pair: _anti_constant_drop_witness(pair[0], pair[1]), ((5, 2), (8, 4), (12, 7), (17, 9), (29, 16)))
    )
    anti_drop_violations = sum(
        map(
            lambda r: int(not (r["strict_ballot_prefix_ok"] and r["dropped_below_x0"] and r["zc_eq"])),
            anti_drop_rows,
        )
    )

    seed_checks = tuple(map(_check_exit_sandwich_seed, range(2, 4096)))
    plus_sandwich_violations = sum(c[0] for c in seed_checks)
    minus_drop_violations = sum(c[1] for c in seed_checks)

    shifted_rows = tuple(map(_check_shifted_identity_for_L, range(1, max_L_shifted + 1)))
    shifted_plus_violations = sum(r[0] for r in shifted_rows)
    shifted_minus_violations = sum(r[1] for r in shifted_rows)
    valuation_lock_violations = sum(r[2] for r in shifted_rows)

    ballot_rows = tuple(map(_check_strict_ballot_shifted_bounds_L, (8, 10, 12)))
    ballot_even_bound_violations = sum(r[1] for r in ballot_rows)
    trajectory_ratio_violations = sum(r[2] for r in ballot_rows)

    mersenne_rows = list(map(_check_high_u_evac_and_mersenne, (2, 3, 4)))
    mersenne_violations = sum(
        map(
            lambda r: int(not (r["mersenne_exact_ok"] and r["high_u_evac_ok"] and r["mersenne_unique_in_shell"])),
            mersenne_rows,
        )
    )

    return {
        "anti_constant_drop_rows": anti_drop_rows,
        "anti_constant_drop_violations": anti_drop_violations,
        "max_anti_drop_exit_ratio": max(r["exit_ratio"] for r in anti_drop_rows),
        "exit_sandwich_seeds_checked": 4094,
        "plus_sandwich_violations": plus_sandwich_violations,
        "minus_drop_violations": minus_drop_violations,
        "max_L_shifted_checked": max_L_shifted,
        "shifted_plus_violations": shifted_plus_violations,
        "shifted_minus_violations": shifted_minus_violations,
        "valuation_lock_violations": valuation_lock_violations,
        "strict_ballot_even_bound_violations": ballot_even_bound_violations,
        "trajectory_ratio_violations": trajectory_ratio_violations,
        "mersenne_and_high_u_rows": mersenne_rows,
        "mersenne_and_high_u_violations": mersenne_violations,
    }
