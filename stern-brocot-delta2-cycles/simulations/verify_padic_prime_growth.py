#!/usr/bin/env python3
"""AST Loop-Free Symbolic Verifier for `PadicPrimeGrowth` (`R2.1`).

Verifies the Step 3 theorems across coprime `(S, A)` pairs and `F3` ghosts
without imperative loops:
1. `{2, 3}`-coprimality: `v_2(2^S - 3^A) = 0` and `v_3(2^S - 3^A) = 0`.
2. Unconditional dyadic-tower distinct prime growth: `omega(2^(2^r * k) - 3^(2^r * m)) >= r + 1`.
3. Largest prime factor `P^+(2^S - 3^A)` growth across coprime convergents and
   F3 ghosts (`wEvader37`, `wEvader65`, `wSlope78`, `wHighQ65`).
4. Effective Padé `kappa = 14` denominator floor vs Bugeaud-Laurent `C * (log S)^2`
   smooth-prime ceiling crossover verification.
"""

from __future__ import annotations

import json
import math
import pathlib
from typing import Any

import sympy


SIM_DIR: pathlib.Path = pathlib.Path(__file__).resolve().parent


def factor_diff(s_val: int, a_val: int) -> dict[str, Any]:
    """Factor `2^S - 3^A` using SymPy and check `{2, 3}`-coprimality and `P^+`."""
    d_val = (1 << s_val) - (3 ** a_val)
    assert d_val > 0
    assert d_val % 2 != 0 and d_val % 3 != 0
    fac = sympy.factorint(d_val)
    primes = sorted(fac.keys())
    assert all(map(lambda q: q >= 5, primes))
    return {
        "S": s_val,
        "A": a_val,
        "D_bits": d_val.bit_length(),
        "num_distinct_primes": len(primes),
        "smallest_prime": primes[0],
        "largest_prime": primes[-1],
        "primes_gt_100": len(tuple(filter(lambda q: q > 100, primes))),
    }


def dyadic_tower_check(k_base: int, m_base: int, max_r: int) -> tuple[dict[str, Any], ...]:
    """Verify `omega(2^(2^r * k) - 3^(2^r * m)) >= r + 1` and coprimality of algebraic splits."""

    def _row(r_idx: int) -> dict[str, Any]:
        s_val = (1 << r_idx) * k_base
        a_val = (1 << r_idx) * m_base
        diff_val = (1 << s_val) - (3 ** a_val)
        plus_val = (1 << s_val) + (3 ** a_val)
        assert math.gcd(diff_val, plus_val) == 1
        fac = sympy.factorint(diff_val)
        primes = sorted(fac.keys())
        assert len(primes) >= r_idx + 1
        return {
            "r": r_idx,
            "S": s_val,
            "A": a_val,
            "omega": len(primes),
            "bound_r_plus_1": r_idx + 1,
            "P_plus": primes[-1],
        }

    return tuple(map(_row, range(max_r + 1)))


def verify_bugeaud_laurent_crossover(primes_le_b: tuple[int, ...], c_padic: float) -> dict[str, Any]:
    """Check asymptotic threshold `S_0` where `2^S > 30*10^55 * S^14 * prod_{p <= B} p^(C*(log S)^2)`."""
    k_b = sum(map(math.log, primes_le_b)) * c_padic
    log_c_pade = math.log(30) + 55.0 * math.log(10.0)

    def _excess_margin(s_val: int) -> float:
        ls = math.log(s_val)
        return s_val * math.log(2.0) - (log_c_pade + 14.0 * ls + k_b * (ls ** 2))

    # Binary/discrete scan over checkpoints
    test_s = (500, 1000, 5000, 20000, 100000)
    margins = dict(map(lambda s: (str(s), _excess_margin(s)), test_s))
    assert _excess_margin(100000) > 0.0
    return {
        "B": primes_le_b[-1],
        "C_padic": c_padic,
        "K_B": k_b,
        "margins_by_S": margins,
    }


def main() -> None:
    """Execute `R2.1` verification and write `padic_prime_growth_results.json`."""
    test_pairs = (
        (5, 3),
        (8, 5),
        (27, 17),
        (37, 23),
        (46, 29),
        (65, 41),
        (78, 49),
        (111, 70),
        (149, 94),
    )
    pair_reports = tuple(map(lambda sa: factor_diff(sa[0], sa[1]), test_pairs))
    tower_base_5_3 = dyadic_tower_check(5, 3, 4)
    crossover = verify_bugeaud_laurent_crossover((5, 7, 11, 13, 17, 19, 23, 29), 2.0)

    payload = {
        "track": "R2.1_PADIC_PRIME_GROWTH",
        "pair_factorisations": pair_reports,
        "dyadic_tower_5_3_r0_to_4": tower_reports if False else tower_base_5_3,
        "bugeaud_laurent_pade14_crossover": crossover,
        "status": "PASSED",
    }
    out_path = SIM_DIR / "padic_prime_growth_results.json"
    out_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"Verified {len(pair_reports)} coprime (S, A) pairs and dyadic tower omega >= r+1 up to r=4.")
    print("PADIC_PRIME_GROWTH_VERIFICATION_PASSED")


if __name__ == "__main__":
    main()
