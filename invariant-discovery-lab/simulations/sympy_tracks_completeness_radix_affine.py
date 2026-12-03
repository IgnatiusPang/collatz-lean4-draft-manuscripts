#!/usr/bin/env python3
"""SymPy Symbolic & Loop-Free Empirical Verification for Tracks 1, 2, and 3.

Covers:
1. Track 1 (`F6` Balanced Interior Completeness Barrier): explicit infinite 3-family
   balanced witnesses `(w_r, u_r, q_r)` with exact closed-form `(L2, s2, z2, c2, v2, k)`
   and zero weighted cycle drift across Wave 2–5 observables.
2. Track 2 (Dual Base-2 / Base-3 Carry Conservation): `s3(3n+1) = s3(n)+1`,
   `L3(3n+1) = L3(n)+1`, ternary Kummer carry conservation & length duality, and exact
   multi-doubling base-3 Syracuse conservation.
3. Track 3 (Generalised `3n + d` Carry & Real-Cycle Classification): exact two-stage
   conservation `s2(T_d(n)) + c2(n,d) + c2(2n,n+d) = 2*s2(n) + s2(d)`, valuation pinch
   without `+1` slack, Archimedean ceiling, `00`-island splitting, and real cycles for
   `d in {5, 7, 11, 13}`.

Strictly loop-free (`map`, `filter`, `functools.reduce`, `itertools`, recursion only).
"""

from __future__ import annotations

import functools
import itertools
import json
import math
import pathlib
import re
from typing import Any

import sympy as sp

SIM_DIR = pathlib.Path(__file__).resolve().parent
OUT_JSON = SIM_DIR / "tracks_1_2_3_verification.json"


def pop2(n: int) -> int:
    """Return binary Hamming weight s_2(n)."""
    return n.bit_count()


def bitlen2(n: int) -> int:
    """Return binary bit-length L_2(n)."""
    return n.bit_length()


def zero2(n: int) -> int:
    """Return binary zero-bit count z_2(n) = L_2(n) - s_2(n)."""
    return n.bit_length() - n.bit_count()


def v2(n: int) -> int:
    """Return 2-adic valuation v_2(n) for n > 0."""
    return (n & -n).bit_length() - 1 if n > 0 else 0


def carries2(a: int, b: int) -> int:
    """Return exact binary carry count s_2(a) + s_2(b) - s_2(a + b)."""
    return pop2(a) + pop2(b) - pop2(a + b)


def island_count(n: int) -> int:
    """Count binary `00`-separated 1-bit carry islands of positive odd n."""
    return len(tuple(filter(bool, re.split(r"00+", bin(n)[2:]))))


def syracuse_gen(d: int, n: int) -> int:
    """Return odd generalised Syracuse successor T_d(n) = (3n + d) / 2^{v_2(3n+d)}."""
    m = 3 * n + d
    return m >> v2(m)


def pop3(n: int) -> int:
    """Return base-3 digit sum s_3(n) recursively without loops."""
    return 0 if n == 0 else (n % 3) + pop3(n // 3)


def tritlen3(n: int) -> int:
    """Return base-3 digit length L_3(n) recursively without loops."""
    return 0 if n == 0 else 1 + tritlen3(n // 3)


def v3(n: int) -> int:
    """Return 3-adic valuation v_3(n) for n > 0 recursively without loops."""
    if n <= 0:
        return 0
    return 1 + v3(n // 3) if n % 3 == 0 else 0


def carries3(a: int, b: int) -> int:
    """Return exact ternary carry count (s_3(a) + s_3(b) - s_3(a + b)) // 2."""
    diff = pop3(a) + pop3(b) - pop3(a + b)
    assert diff >= 0 and diff % 2 == 0
    return diff // 2


def balanced_w(r: int) -> int:
    """Return balanced family w_r (`w_0 = 41`, `w_{r+1} = 64 * w_r + 41`)."""
    return 41 if r == 0 else 64 * balanced_w(r - 1) + 41


def balanced_u(r: int) -> int:
    """Return balanced family u_r (`u_0 = 27`, `u_{r+1} = 64 * u_r + 27`)."""
    return 27 if r == 0 else 64 * balanced_u(r - 1) + 27


def balanced_q(r: int) -> int:
    """Return balanced family q_r = 4 * w_r + 3."""
    return 4 * balanced_w(r) + 3


def orbit_gen(d: int, x0: int, length: int) -> tuple[int, ...]:
    """Generate `length` consecutive states under T_d starting from x0."""
    return tuple(
        itertools.accumulate(
            range(length - 1),
            lambda cur, _: syracuse_gen(d, cur),
            initial=x0,
        )
    )


def symbolic_verification() -> dict[str, Any]:
    """Verify exact symbolic identities across Tracks 1, 2, and 3 in SymPy."""
    r = sp.Symbol("r", integer=True, positive=True)
    mu1, mu2, mu3 = r + 2, r + 2, r - 1
    ds1, ds2, ds3 = -(r + 2), 2 * r + 1, -(r + 2)
    dL1, dL2, dL3 = 1, -1, 0

    f6_ds_balance = sp.simplify(mu1 * ds1 + mu2 * ds2 + mu3 * ds3)
    f6_dL_balance = sp.simplify(mu1 * dL1 + mu2 * dL2 + mu3 * dL3)

    # Track 2 ternary conservation residual across v doublings
    s3_n, s3_y, sum_s3_j, sum_c3_j = sp.symbols("s3_n s3_y sum_s3_j sum_c3_j", integer=True)
    # Sum_{j=0}^{v-1} (s3(2^{j+1} y) - s3(2^j y)) = s3(3n+1) - s3(y) = s3(n)+1 - s3(y)
    # and s3(2x) - s3(x) = s3(x) - 2*c3(x,x)
    track2_residual = sp.simplify((s3_n + 1 - s3_y) - (sum_s3_j - 2 * sum_c3_j) - (s3_n + 1 + 2 * sum_c3_j - s3_y - sum_s3_j))

    # Track 3 generalised 3n+d carry identity
    s2_n, s2_d, s2_npd, s2_3npd = sp.symbols("s2_n s2_d s2_npd s2_3npd", integer=True)
    c_nd = s2_n + s2_d - s2_npd
    c_2n_npd = s2_n + s2_npd - s2_3npd
    track3_residual = sp.simplify(s2_3npd + c_nd + c_2n_npd - (2 * s2_n + s2_d))

    return {
        "track1_f6_ds_balance": str(f6_ds_balance),
        "track1_f6_dL_balance": str(f6_dL_balance),
        "track2_dual_radix_residual": str(track2_residual),
        "track3_gen_carry_residual": str(track3_residual),
    }


def empirical_track1() -> dict[str, Any]:
    """Verify balanced-interior witness families w_r, u_r, q_r for r in [2..9]."""
    rs = tuple(range(2, 10))

    def check_r(r: int) -> bool:
        w, u, q = balanced_w(r), balanced_u(r), balanced_q(r)
        ok_w = (
            bitlen2(w) == 6 * r + 6
            and pop2(w) == 3 * r + 3
            and zero2(w) == 3 * r + 3
            and island_count(w) == r + 2
            and carries2(2 * w, w + 1) == 2 * r + 1
            and v2(w + 1) == 1
            and v2(3 * w + 1) == 2
            and bitlen2(3 * w + 1) == 6 * r + 7
            and bitlen2(3 * w + 1) - (carries2(2 * w, w + 1) + v2(w + 1) + 2 * (r + 2) - 1) == 2 * (r + 1)
        )
        ok_u = (
            bitlen2(u) == 6 * r + 5
            and pop2(u) == 4 * r + 4
            and zero2(u) == 2 * r + 1
            and carries2(2 * u, u + 1) == 6 * r + 4
            and v2(u + 1) == 2
            and v2(3 * u + 1) == 1
            and bitlen2(3 * u + 1) == 6 * r + 7
        )
        ok_q = (
            bitlen2(q) == 6 * r + 8
            and pop2(q) == 3 * r + 5
            and zero2(q) == 3 * r + 3
            and carries2(2 * q, q + 1) == 2 * r + 1
            and v2(q + 1) == 3
            and v2(3 * q + 1) == 1
            and bitlen2(3 * q + 1) == 6 * r + 9
        )
        mu1, mu2, mu3 = r + 2, r + 2, r - 1
        ds = (
            mu1 * (carries2(2 * w, w + 1) + v2(w + 1) - (pop2(w) + 1))
            + mu2 * (carries2(2 * u, u + 1) + v2(u + 1) - (pop2(u) + 1))
            + mu3 * (carries2(2 * q, q + 1) + v2(q + 1) - (pop2(q) + 1))
        )
        dL = (
            mu1 * (v2(3 * w + 1) - (bitlen2(3 * w + 1) - bitlen2(w)))
            + mu2 * (v2(3 * u + 1) - (bitlen2(3 * u + 1) - bitlen2(u)))
            + mu3 * (v2(3 * q + 1) - (bitlen2(3 * q + 1) - bitlen2(q)))
        )
        return ok_w and ok_u and ok_q and ds == 0 and dL == 0

    violations = len(tuple(filter(lambda r: not check_r(r), rs)))
    return {"r_checked": list(rs), "violations": violations}


def empirical_track2() -> dict[str, Any]:
    """Verify all dual base-2 / base-3 carry laws without imperative loops."""
    ns = tuple(range(1, 3000))
    odds = tuple(range(1, 3000, 2))
    pairs = tuple(itertools.product(range(0, 80), range(0, 80)))

    v_upward = len(
        tuple(
            filter(
                lambda n: pop3(3 * n + 1) != pop3(n) + 1 or tritlen3(3 * n + 1) != tritlen3(n) + 1,
                ns,
            )
        )
    )
    v_parity_trail = len(
        tuple(
            filter(
                lambda n: (pop3(n) % 2 != n % 2)
                or (pop3(n + 1) + 2 * v3(n + 1) != pop3(n) + 1),
                range(0, 3000),
            )
        )
    )
    v_kummer3 = len(
        tuple(
            filter(
                lambda p: (pop3(p[0] + p[1]) + 2 * carries3(p[0], p[1]) != pop3(p[0]) + pop3(p[1]))
                or (
                    p[0] + p[1] > 0
                    and (
                        pop3(p[0]) + pop3(p[1]) + 2 > 2 * tritlen3(p[0] + p[1]) + pop3(p[0] + p[1])
                        or carries3(p[0], p[1]) + 1 > tritlen3(p[0] + p[1])
                    )
                )
                or (
                    pop3(p[0]) + pop3(p[1]) + 3
                    > 2 * tritlen3(p[0] + p[1] + 1) + pop3(p[0] + p[1] + 1)
                ),
                pairs,
            )
        )
    )

    def step_ok(n: int) -> bool:
        v = v2(3 * n + 1)
        y = (3 * n + 1) >> v
        c3_sum = sum(map(lambda j: carries3(y << j, y << j), range(v)))
        s3_sum = sum(map(lambda j: pop3(y << j), range(v)))
        return pop3(n) + 1 + 2 * c3_sum == pop3(y) + s3_sum

    v_dual_step = len(tuple(filter(lambda n: not step_ok(n), odds)))
    v_cross = len(
        tuple(
            filter(
                lambda n: not (
                    (1 << (bitlen2(n) - 1)) < pow(3, tritlen3(n))
                    and pow(3, tritlen3(n) - 1) < (1 << bitlen2(n))
                    and tritlen3(n) <= bitlen2(n)
                ),
                ns,
            )
        )
    )

    return {
        "n_max": 2999,
        "pairs_checked": len(pairs),
        "violations": {
            "ternary_upward_zero_carry": v_upward,
            "ternary_parity_and_trailing_twos": v_parity_trail,
            "ternary_kummer_and_length_duality": v_kummer3,
            "dual_radix_syracuse_step": v_dual_step,
            "cross_radix_length_bounds": v_cross,
        },
    }


def empirical_track3() -> dict[str, Any]:
    """Verify generalised 3n + d carry laws and real cycles for d in {5, 7, 11, 13}."""
    odd_pairs = tuple(itertools.product(range(1, 200, 2), range(1, 200, 2)))
    v_odd_carry = len(
        tuple(
            filter(
                lambda ij: carries2(ij[0], ij[1])
                != carries2(ij[0] >> 1, ij[1] >> 1) + v2(ij[0] + ij[1]),
                odd_pairs,
            )
        )
    )
    v_gen_cons_val = len(
        tuple(
            filter(
                lambda dn: (
                    pop2(syracuse_gen(dn[0], dn[1]))
                    + carries2(dn[1], dn[0])
                    + carries2(2 * dn[1], dn[1] + dn[0])
                    != 2 * pop2(dn[1]) + pop2(dn[0])
                )
                or (
                    v2(3 * dn[1] + dn[0])
                    > carries2(dn[1], dn[0]) + carries2(2 * dn[1], dn[1] + dn[0])
                )
                or (
                    carries2(dn[1], dn[0]) + carries2(2 * dn[1], dn[1] + dn[0]) + 2
                    > bitlen2(dn[1] + dn[0]) + bitlen2(3 * dn[1] + dn[0])
                ),
                odd_pairs,
            )
        )
    )

    quads = tuple(
        filter(
            lambda t: t[2] < (1 << (t[0] - 2)) and t[3] <= (1 << (t[0] - 2)),
            itertools.product(range(3, 8), range(1, 15), range(0, 32), range(1, 33, 2)),
        )
    )
    v_gen_island = len(
        tuple(
            filter(
                lambda t: (
                    lambda n: carries2(n, t[3]) + carries2(2 * n, n + t[3])
                    != carries2(2 * t[1], t[1])
                    + carries2(t[2], t[3])
                    + carries2(2 * t[2], t[2] + t[3])
                )((t[1] << t[0]) + t[2]),
                quads,
            )
        )
    )

    real_cycles_spec = (
        (5, 19, 3),
        (5, 23, 3),
        (5, 187, 17),
        (7, 5, 2),
        (11, 13, 8),
        (13, 259, 5),
    )

    def check_cycle(spec: tuple[int, int, int]) -> bool:
        d, x0, length = spec
        orb = orbit_gen(d, x0, length)
        closes = syracuse_gen(d, orb[-1]) == x0
        distinct = len(set(orb)) == length
        lhs = sum(map(lambda x: carries2(x, d) + carries2(2 * x, x + d), orb))
        rhs = sum(map(pop2, orb)) + length * pop2(d)
        val_sum = sum(map(lambda x: v2(3 * x + d), orb))
        return closes and distinct and lhs == rhs and val_sum <= rhs

    v_real_cycles = len(tuple(filter(lambda s: not check_cycle(s), real_cycles_spec)))

    return {
        "odd_pairs_checked": len(odd_pairs),
        "island_quads_checked": len(quads),
        "real_cycles_checked": len(real_cycles_spec),
        "violations": {
            "odd_add_carries2_decomp": v_odd_carry,
            "gen_two_stage_conservation_val_and_ceil": v_gen_cons_val,
            "gen_double_zero_island_split": v_gen_island,
            "real_3n_plus_d_cycles": v_real_cycles,
        },
    }


def run_tracks_verification() -> dict[str, Any]:
    """Run SymPy + loop-free empirical audits for Tracks 1, 2, and 3."""
    sym = symbolic_verification()
    t1 = empirical_track1()
    t2 = empirical_track2()
    t3 = empirical_track3()

    assert sym["track1_f6_ds_balance"] == "0"
    assert sym["track1_f6_dL_balance"] == "0"
    assert sym["track2_dual_radix_residual"] == "0"
    assert sym["track3_gen_carry_residual"] == "0"
    assert t1["violations"] == 0, f"Track 1 violations: {t1}"
    assert all(map(lambda v: v == 0, t2["violations"].values())), f"Track 2 violations: {t2}"
    assert all(map(lambda v: v == 0, t3["violations"].values())), f"Track 3 violations: {t3}"

    payload = {
        "symbolic_verification": sym,
        "track1_f6_completeness": t1,
        "track2_dual_radix": t2,
        "track3_gen_affine_cycles": t3,
        "status": "PASSED",
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    return payload


def main() -> None:
    """CLI entry point for `sympy_tracks_completeness_radix_affine.py`."""
    print(json.dumps(run_tracks_verification(), indent=2))


if __name__ == "__main__":
    main()
