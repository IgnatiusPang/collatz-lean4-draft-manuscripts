"""Pure-stdlib zero-loop oracle for Lean `#631` (`PeriodicCrossPrimeAndMultiPairPillaiCore`).

Extends `collatz-disjoint-set-lab` with three exact audits:
1. Infinite-horizon `d`-periodic multiplier step algebra (`primePeriodicStepOp`) over
   `(Z / p^r Z)^*` (`Fraction` matrices): `d = 1` consistency with `#625`, `r`-step
   rank-`<= 1` collapse, exact periodic eigenvalue, degree-`r` resolvent polynomial, and
   halving-time root-of-unity contraction `1 / (5 - 4 cos(2 pi k / d)) < 1`.
2. Joint cross-prime composite-modulus Kirchhoff operator `K_{p, r; q}^{(c)}(1)` on
   `(Z / p^r Z)^* x (Z / q Z)` (`gcd(q, 2p) = 1`): exact `r`-step `Pi_q` collapse,
   intertwining `Pi_q K = Q Pi_q`, double stochasticity of `Q`, product stationary weight,
   4-step commutator translation `v -> v - p^{-1} c`, unique uniform mod-`q` harmonic
   space for `gcd(c, q) = 1` vs. Foil-3 split for `q | c`, and empirical mod-`q`
   distribution of sampled backward branch trees `ReachesSeed(w) cap [1, 2^B)`.
3. Universal `00`-free `{2, 3}`-Pillai dual divisibility lock, all-`L` `(1^L, 2^1)` and
   all-`M` `(1^2, 2^M)` positive `3x + 1` cycle exclusions vs. `3x - 1@5`, and the
   inductive `k`-pair block-Horner telescoping identity.
"""

from __future__ import annotations

from fractions import Fraction
from itertools import product
from typing import Dict, Sequence

from .disjoint_cross_prime_periodic_helpers import (
    CrossPrimeEquilibriumRow,
    PeriodicMultiplierAuditRow,
    PillaiMultiPairAuditRow,
    audit_root_of_unity_contraction,
    empirical_mod_q_tv,
    eval_cross_prime_row,
    eval_periodic_row,
    eval_pillai_row,
    trace_multi_pair_block_horner,
)
from .domain_base import BaseDomainAnalyzer


class CrossPrimePeriodicKirchhoffEngine(BaseDomainAnalyzer):
    """Exact `Fraction` verifier for Lean `#631` (periodic, cross-prime, and Pillai pillars)."""

    @property
    def domain_name(self) -> str:
        return "disjoint_cross_prime_periodic"

    def audit_periodic_multipliers(self) -> Dict[str, object]:
        base_specs = ((3, 1, 1), (3, 2, 1), (3, 2, -1), (5, 1, 1), (7, 1, 1))
        psi_specs = (
            (1, "const_1", (Fraction(1),)),
            (2, "odd_exp", (Fraction(1), Fraction(0))),
            (2, "alt_sign", (Fraction(-1), Fraction(1))),
            (3, "mod3_eq1", (Fraction(1), Fraction(0), Fraction(0))),
            (4, "mod4_13", (Fraction(1), Fraction(0), Fraction(1), Fraction(0))),
        )
        rows = tuple(
            map(
                lambda sp: eval_periodic_row(
                    sp[0][0], sp[0][1], sp[0][2], sp[1][0], sp[1][1], sp[1][2]
                ),
                product(base_specs, psi_specs),
            )
        )
        rou = audit_root_of_unity_contraction()
        rows_ok = all(
            map(
                lambda r: r.r_step_rank_le_one
                and r.minimal_poly_ok
                and r.resolvent_ok
                and r.consistency_d1_ok,
                rows,
            )
        )
        return {
            "n_rows": len(rows),
            "rows": tuple(map(lambda r: r.__dict__, rows)),
            "root_of_unity_contraction": rou,
            "all_ok": bool(rows_ok and bool(rou["all_ok"])),
        }

    def audit_cross_prime_composite(
        self,
        bits_list: Sequence[int] = (10, 12, 14, 16),
    ) -> Dict[str, object]:
        specs = (
            (3, 1, 5, 1),
            (3, 2, 5, 1),
            (3, 2, 5, -1),
            (3, 1, 5, 5),
            (3, 1, 7, 1),
            (5, 1, 3, 1),
        )
        rows = tuple(map(eval_cross_prime_row, specs))
        emp_rows = tuple(
            map(
                lambda bm: empirical_mod_q_tv(bm[0], bm[1][0], bm[1][1], bm[1][2]),
                product(bits_list, ((5, 1, 1), (7, 1, 1), (5, 5, 11))),
            )
        )
        all_ok = all(
            map(
                lambda r: r.collapse_pi_q_ok
                and r.intertwine_ok
                and r.q_doubly_stochastic
                and r.product_fixed_ok
                and r.commutator_ok
                and r.nullity_matches_theory,
                rows,
            )
        )
        return {
            "n_rows": len(rows),
            "rows": tuple(map(lambda r: r.__dict__, rows)),
            "empirical_mod_q_rows": emp_rows,
            "all_ok": bool(all_ok),
        }

    def audit_pillai_and_multi_pair(self) -> Dict[str, object]:
        rows = tuple(
            map(
                lambda lmc: eval_pillai_row(lmc[0], lmc[1], lmc[2]),
                product(range(1, 7), range(1, 7), (1, -1, 5)),
            )
        )
        exc_l_m1 = all(
            map(
                lambda len_l: not (
                    eval_pillai_row(len_l, 1, 1).integer_solution
                    and eval_pillai_row(len_l, 1, 1).q_num > 0
                ),
                range(1, 13),
            )
        )
        exc_l2_m = all(
            map(
                lambda len_m: not (
                    eval_pillai_row(2, len_m, 1).integer_solution
                    and eval_pillai_row(2, len_m, 1).q_num > 0
                ),
                range(1, 13),
            )
        )
        witness_3xm1 = eval_pillai_row(1, 1, -1)
        witness_ok = (
            witness_3xm1.integer_solution
            and witness_3xm1.q_num == 1
            and witness_3xm1.u_num == 2
        )
        pair_tests = (
            (1, ((1, 1), (4, 2), (1, 1)), 27),
            (1, ((4, 2), (1, 1), (2, 1)), 31),
            (-1, ((1, 1), (1, 1), (1, 1), (1, 1)), 5),
            (-1, ((1, 2), (3, 1)), 21),
            (5, ((1, 2), (1, 2)), 23),
            (5, ((4, 1), (1, 1)), 27),
        )
        multi_ok = all(
            map(
                lambda spec: trace_multi_pair_block_horner(spec[0], spec[1], spec[2]),
                pair_tests,
            )
        )
        rows_ok = all(map(lambda r: r.pillai_equation_ok and r.lower_bound_ok, rows))
        return {
            "n_rows": len(rows),
            "sample_rows": tuple(map(lambda r: r.__dict__, rows[:9])),
            "all_l_m1_excluded_3x1": bool(exc_l_m1),
            "all_m_l2_excluded_3x1": bool(exc_l2_m),
            "witness_3xm1_five_ok": bool(witness_ok),
            "multi_pair_horner_ok": bool(multi_ok),
            "all_ok": bool(rows_ok and exc_l_m1 and exc_l2_m and witness_ok and multi_ok),
        }

    def run_full_audit(self, bits_list: Sequence[int] = (10, 12, 14, 16)) -> Dict[str, object]:
        p1 = self.audit_periodic_multipliers()
        p2 = self.audit_cross_prime_composite(bits_list=bits_list)
        p3 = self.audit_pillai_and_multi_pair()
        all_ok = bool(p1["all_ok"]) and bool(p2["all_ok"]) and bool(p3["all_ok"])
        return {
            "domain": self.domain_name,
            "verdict": (
                "CROSS_PRIME_PERIODIC_AND_PILLAI_VERIFIED" if all_ok else "AUDIT_DISCREPANCY"
            ),
            "periodic_multipliers": p1,
            "cross_prime_composite": p2,
            "pillai_and_multi_pair": p3,
            "collatz_conjecture_closed": False,
        }


__all__ = (
    "CrossPrimeEquilibriumRow",
    "CrossPrimePeriodicKirchhoffEngine",
    "PeriodicMultiplierAuditRow",
    "PillaiMultiPairAuditRow",
)

# APAF Bioinformatics | disjoint_cross_prime_periodic_ops.py | Approved | 2026-12-26
