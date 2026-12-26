"""Pure-stdlib zero-loop oracle for Lean `#629` (`MacroChainResolventKirchhoffCore`) and `DE-0339`.

Provides three reproducible audits extending `collatz-disjoint-set-lab`:
1. Exact `Fraction` and float certification of the finite degree-`r` resolvent polynomial
   `R = sum_{k=0}^{r-1} A^k + (1 - alpha_p)^{-1} A^r` for the `a = 1` chain operator
   `A_{p,r}(s)`, the chain-collapsed macro-step Kirchhoff operator `M_{p,r}(s) = R (K - A)`,
   its `r`-step rank-`1` nilpotency, exact Sherman-Morrison eigenvalue
   `mu_p(s) = p^(s - 1) / ((2^s - p^(s - 1)) (2^s - 1))`, and `s = 1` stationary-weight
   invariance (matching `#625` / `#627` / `#389`).
2. Nonlinear min-over-lifts macro-step Perron envelope `T_{min, macro}^(m)` versus standard
   `T_min^(m)` (`DE-0334` / `DE-0339`), demonstrating that chain collapsing amplifies the
   starvation deficit strictly below `T_min^(m)` rather than curing it.
3. Maximal ascending `a = 1` chain partition across odd integers in `[1, 2^B)` for
   `3x+1`, `3x-1`, `3x+5`, `3x+9`, and `5x+1`, verifying exact endpoint locking
   `2^L (x_last + c) = a^L (x_first + c)` and `1`-circuit Diophantine solutions.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product
from typing import Dict, Sequence, Tuple

from .disjoint_macro_chain_helpers import (
    audit_single_exact_case,
    audit_single_float_case,
    find_small_one_circuits,
    partition_ascending_chains,
    solve_nonlinear_min_envelope_m,
)
from .domain_base import BaseDomainAnalyzer


class MacroChainResolventEngine(BaseDomainAnalyzer):
    """Oracle and negative-result auditor for `#629` and `DE-0339`."""

    @property
    def domain_name(self) -> str:
        return "macro_chain_resolvent"

    def audit_exact_resolvent_polynomial_oracle(self) -> Dict[str, object]:
        """Certify exact `Fraction` and float resolvent / Sherman-Morrison identities."""
        exact_specs: Tuple[Tuple[int, int, int, Fraction, Fraction], ...] = (
            (3, 1, 1, Fraction(1), Fraction(1, 2)),
            (3, 2, 1, Fraction(1), Fraction(1, 2)),
            (3, 2, -1, Fraction(1), Fraction(1, 2)),
            (3, 3, 5, Fraction(1), Fraction(1, 2)),
            (5, 1, 1, Fraction(1), Fraction(1, 2)),
            (5, 2, -1, Fraction(1), Fraction(1, 2)),
            (7, 1, 1, Fraction(1), Fraction(1, 2)),
            (7, 2, 1, Fraction(1), Fraction(1, 2)),
            (3, 2, 1, Fraction(3, 4), Fraction(3, 5)),
            (5, 2, 1, Fraction(4, 5), Fraction(2, 3)),
            (7, 1, -1, Fraction(3, 4), Fraction(3, 5)),
        )
        exact_rows = tuple(map(audit_single_exact_case, exact_specs))
        all_exact_ok = all(
            map(
                lambda r: bool(
                    r["minpoly_ok"]
                    and r["resolvent_two_sided_ok"]
                    and r["mr_rank1_ok"]
                    and r["eig_ok"]
                    and r["fixes_h_ok"]
                ),
                exact_rows,
            )
        )
        float_specs = (
            (3, 1, 0.60),
            (3, 1, 0.84),
            (3, 1, 1.00),
            (3, 2, 0.60),
            (3, 2, 0.84),
            (3, 2, 1.00),
            (3, 3, 0.84),
            (3, 3, 1.00),
            (5, 1, 0.84),
            (5, 1, 1.00),
            (5, 2, 0.84),
            (5, 2, 1.00),
            (7, 1, 0.84),
            (7, 1, 1.00),
            (7, 2, 0.84),
            (7, 2, 1.00),
        )
        float_rows = tuple(map(audit_single_float_case, float_specs))
        max_mu_err = max(map(lambda r: float(r["mu_abs_err"]), float_rows))
        s1_rows = tuple(filter(lambda r: abs(float(r["s"]) - 1.0) < 1e-12, float_rows))
        max_k_err_s1 = max(map(lambda r: float(r["stat_vec_k_max_err"]), s1_rows))
        return {
            "exact_rows": exact_rows,
            "all_exact_ok": all_exact_ok,
            "float_rows": float_rows,
            "max_mu_abs_err": max_mu_err,
            "max_stat_vec_k_err": max_k_err_s1,
            "all_float_ok": bool(max_mu_err < 1e-10 and max_k_err_s1 < 1e-10),
        }

    def audit_nonlinear_macro_min_envelope(self, max_m: int = 5) -> Dict[str, object]:
        """Compare nonlinear `T_{min, macro}^(m)` against `T_min^(m)` for `m = 2..max_m`."""
        rows = tuple(map(solve_nonlinear_min_envelope_m, range(2, max_m + 1)))
        all_worse = all(map(lambda r: bool(r["macro_strictly_worse"]), rows))
        return {
            "max_m": max_m,
            "rows": rows,
            "all_macro_strictly_worse": all_worse,
            "de_0339_confirmed": all_worse,
        }

    def audit_first_to_last_chain_partition(
        self,
        bits_list: Sequence[int] = (10, 12, 14, 16),
    ) -> Dict[str, object]:
        """Audit maximal ascending `a = 1` chain partitions and `1`-circuit solutions."""
        map_specs = ((3, 1), (3, -1), (3, 5), (3, 9), (5, 1))
        rows = tuple(
            map(
                lambda bm: partition_ascending_chains(bm[1][0], bm[1][1], bm[0]),
                product(bits_list, map_specs),
            )
        )
        all_endpoints_ok = all(map(lambda r: int(r["endpoint_id_errors"]) == 0, rows))
        one_circuits = {
            "3x+1": find_small_one_circuits(1),
            "3x-1": find_small_one_circuits(-1),
            "3x+5": find_small_one_circuits(5),
        }
        return {
            "bits_list": tuple(bits_list),
            "rows": rows,
            "all_endpoints_ok": all_endpoints_ok,
            "one_circuits": one_circuits,
        }

    def run_full_audit(
        self,
        bits_list: Sequence[int] = (10, 12, 14, 16),
        max_m: int = 5,
    ) -> Dict[str, object]:
        """Run the full `#629` + `DE-0339` audit suite."""
        resolvent = self.audit_exact_resolvent_polynomial_oracle()
        envelope = self.audit_nonlinear_macro_min_envelope(max_m=max_m)
        chains = self.audit_first_to_last_chain_partition(bits_list=bits_list)
        verdict = (
            "LEAN629_CONFIRMED_AND_DE0339_FALSIFIED_STARVATION_IMPROVEMENT"
            if (
                bool(resolvent["all_exact_ok"])
                and bool(resolvent["all_float_ok"])
                and bool(envelope["de_0339_confirmed"])
                and bool(chains["all_endpoints_ok"])
            )
            else "AUDIT_DISCREPANCY"
        )
        return {
            "domain": self.domain_name,
            "verdict": verdict,
            "resolvent_oracle": resolvent,
            "nonlinear_macro_min_envelope": envelope,
            "first_to_last_chain_partition": chains,
            "collatz_conjecture_closed": False,
        }


__all__ = ("MacroChainResolventEngine",)

# APAF Bioinformatics | disjoint_macro_chain_ops.py | Approved | 2026-12-26
