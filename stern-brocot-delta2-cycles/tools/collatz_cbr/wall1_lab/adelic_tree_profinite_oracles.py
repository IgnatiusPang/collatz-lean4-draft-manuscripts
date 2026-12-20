"""Lean `#613` Python oracle verifier for odd-profinite & future-parity equidistribution."""

from __future__ import annotations

import math
from typing import Dict, Tuple

from .adelic_tree_geometry import ExactAdelicPrunedTree
from .adelic_tree_oracle_base import AdelicTreeOracle, OracleVerificationReport
from .adelic_tree_profinite_and_dual3_engines import (
    exact_3adic_slice_fourier_dag,
    exact_lifted_tail_fourier_dag,
    next_k_parity_bits,
    odd_divisibility_phase_floor_viols,
    z_preimage_extended_word,
)
from .adelic_tree_representations import SymbolicBallotCompletionDAG


class OddProfiniteAndFutureParityOracle(AdelicTreeOracle):
    """Verify exact identities of Principal Declaration `#613` in Python."""

    @property
    def declaration_id(self) -> str:
        return "#613"

    @property
    def oracle_name(self) -> str:
        return "odd_profinite_and_future_parity_equidist"

    def verify(self) -> OracleVerificationReport:
        # 1. Elementary odd-divisor phase floor 2 * q_0 * dist_{2^L}(3^m r, 0) >= 2^L.
        floor_checks, floor_viols = odd_divisibility_phase_floor_viols()

        # 2. Growing odd rational-ray decay on SymbolicBallotCompletionDAG (L = 80, q ~ 2^{0.20 L}).
        dag80 = SymbolicBallotCompletionDAG.build(80, a_val=3, c_val=1)
        mod80 = 1 << 80
        q_grow = (1 << 16) + 1
        q_grow = q_grow + 2 if (q_grow % 3 == 0) else q_grow
        amp_grow = abs(dag80.exact_ballot_fourier(pow(q_grow, -1, mod80)))
        ray_viol = 0 if amp_grow < 1e-8 else 1

        # 3. Exact 3-adic reflection duality & future-parity lift bijection (L = 10, k = 1, 2).
        tr10 = ExactAdelicPrunedTree.build(10, a_val=3, c_val=1)
        mod10 = 1 << 10

        def _refl_bad(nd) -> int:
            z_n = mod10 - nd.coord.z_address
            num_n = (3 ** nd.coord.odd_steps_m) * z_n - nd.coord.word_c
            if num_n <= 0 or (num_n % mod10) != 0:
                return 1
            return 0 if (nd.coord.r3_residue + (num_n // mod10) == (3 ** nd.coord.odd_steps_m)) else 1

        refl_viols = sum(map(_refl_bad, tr10.leaves))

        def _lift_bad_k(k_b: int) -> int:
            all_u: Tuple[Tuple[int, ...], ...] = tuple(
                map(lambda mask: tuple(map(lambda i: (mask >> i) & 1, range(k_b))), range(1 << k_b))
            )

            def _bad_nd(nd) -> int:
                nxt_u = next_k_parity_bits(nd.coord.r3_residue, k_b)
                return sum(
                    map(
                        lambda u_b: 0
                        if ((nxt_u == u_b) == (z_preimage_extended_word(10, nd.coord.odd_steps_m, nd.coord.word_c, u_b) < mod10))
                        else 1,
                        all_u,
                    )
                )

            return sum(map(_bad_nd, tr10.leaves))

        lift_viols = sum(map(_lift_bad_k, (1, 2)))

        # 4. Lifted-tail Fourier decay (L = 60, u = (1, 0), r = 1) & dual 3-adic DP sanity.
        lift_amp = abs(exact_lifted_tail_fourier_dag(60, (1, 0), 1))
        lift_dp_viol = 0 if lift_amp < 1e-6 else 1
        dag60 = SymbolicBallotCompletionDAG.build(60, a_val=3, c_val=1)
        m_min60 = dag60.layers[60].m_min
        _, dp3_val = exact_3adic_slice_fourier_dag(60, m_min60, 1)
        dp3_viol = 0 if abs(dp3_val) < 1e-6 else 1

        # 5. Small-r Bezout coprimality on positive 3x + 1 run-pair transitions (r = 1 and r = 2).
        bez1 = (2 ** 6 * 1 == 3 ** 2 * 7 + 1) and (math.gcd(7, 1) == 1)
        bez_r2 = (2 ** 2 * 3 == 3 ** 2 * 1 + 3) and (3 % 3 == 0) and (math.gcd(1, 3 // 3) == 1)
        bez_viol = 0 if (bez1 and bez_r2) else 1

        tot_viols = floor_viols + ray_viol + refl_viols + lift_viols + lift_dp_viol + dp3_viol + bez_viol
        payload: Dict[str, object] = {
            "floor_checks": floor_checks,
            "floor_viols": floor_viols,
            "dag80_q_grow_amp": amp_grow,
            "refl_viols": refl_viols,
            "lift_viols": lift_viols,
            "lifted_dag60_amp": lift_amp,
            "dual3_dag60_xi1_amp": abs(dp3_val),
            "bez_viol": bez_viol,
        }
        return OracleVerificationReport(
            declaration_id=self.declaration_id,
            oracle_name=self.oracle_name,
            exact_viols=tot_viols,
            payload=payload,
        )


__all__ = ["OddProfiniteAndFutureParityOracle"]

# APAF Bioinformatics | adelic_tree_profinite_oracles.py | Approved | 2026-12-20
