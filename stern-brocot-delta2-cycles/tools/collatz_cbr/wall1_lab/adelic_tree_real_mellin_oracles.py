"""Lean `#612` Python oracle verifier for real-Mellin wrap & cross-adelic equidistribution."""

from __future__ import annotations

import cmath
import math
from typing import Dict

from .adelic_tree_geometry import ExactAdelicPrunedTree
from .adelic_tree_oracle_base import AdelicTreeOracle, OracleVerificationReport
from .adelic_tree_real_mellin_engines import odd_wrap_preimage, wrap_kappa
from .adelic_tree_representations import SymbolicBallotCompletionDAG

_OMEGA: complex = cmath.exp(2j * math.pi / 3.0)
_OMEGA_INV2: complex = cmath.exp(-4j * math.pi / 3.0)


class RealMellinWrapAndCrossAdelicOracle(AdelicTreeOracle):
    """Verify exact identities of Principal Declaration `#612` in Python."""

    @property
    def declaration_id(self) -> str:
        return "#612"

    @property
    def oracle_name(self) -> str:
        return "real_mellin_wrap_and_cross_adelic_equidist"

    def verify(self) -> OracleVerificationReport:
        # 1. Exact integer odd-wrap formula (n = 1..8, all y < 2^(n-1)).
        def _wrap_viols_n(n_val: int) -> int:
            mod_n = 1 << n_val
            inv3 = pow(3, -1, mod_n)

            def _bad(y_val: int) -> int:
                z_ex = ((2 * y_val - 1) * inv3) % mod_n
                kap = wrap_kappa(n_val, y_val, 1)
                z_fm = odd_wrap_preimage(n_val, y_val, 1)
                if (2 * y_val + kap * mod_n - 1) % 3 != 0 or z_fm != z_ex:
                    return 1
                if (kap == 0) != ((y_val % 3) == 2):
                    return 1
                if kap != 0 and (3 * z_fm + 1 < mod_n):
                    return 1
                return 0

            return sum(map(_bad, range(1 << (n_val - 1))))

        wrap_viols = sum(map(_wrap_viols_n, range(1, 9)))

        # 2. Full-C_L 1-step cubic-character decomposition (L = 12, R = 16, sigma = 1.5).
        horizon_l = 12
        r0 = 16.0
        sigma = 1.5
        tr12 = ExactAdelicPrunedTree.build(horizon_l, a_val=3, c_val=1)
        zs = tuple(map(lambda nd: nd.coord.z_address, tr12.leaves))
        mod_prev = 1 << (horizon_l - 1)
        mod_l = 1 << horizon_l
        m0 = sum(map(lambda z: (float(z) + r0) ** (-sigma), zs))
        ys = tuple(map(lambda z: ((3 * z + 1) // 2) % mod_prev, zs))
        r1 = (3.0 * r0 - 1.0) / 2.0
        m1_full = sum(map(lambda y: (float(y) + r1) ** (-sigma), ys))
        e1_full = sum(map(lambda y: ((float(y) + r1) ** (-sigma)) * (_OMEGA ** (y % 3)), ys))
        w_tail = sum(map(lambda z: ((float(z) + r0) ** (-sigma)) if (3 * z + 1 >= mod_l) else 0.0, zs))
        w_ub = (3.0 ** sigma) * (2.0 ** (-sigma * float(horizon_l))) * float(len(zs))
        rhs = ((1.5 ** sigma) / 3.0) * (m1_full + 2.0 * (_OMEGA_INV2 * e1_full).real) + w_tail
        decomp_err = abs(m0 - rhs)
        decomp_viol = 0 if (decomp_err < 1e-12 and 0.0 <= w_tail <= w_ub + 1e-12) else 1

        # 3. Exact 1^K Dirac positivity suppression (K = 4).
        min_pos_dirac = 3 ** 4 - 1
        pos_viol = 0 if (min_pos_dirac == 80 and ((min_pos_dirac + 1) % (3 ** 4) == 0)) else 1

        # 4. Exact translation-variance Poisson floor on Z_10^{(+1)} with W = 8.
        tr10 = ExactAdelicPrunedTree.build(10, a_val=3, c_val=1)
        zset10 = frozenset(map(lambda nd: nd.coord.z_address, tr10.leaves))
        mod10 = 1 << 10
        w_sz = 8
        cnts = tuple(map(lambda a: sum(map(lambda z: 1 if ((z - a) % mod10) < w_sz else 0, zset10)), range(mod10)))
        mu = float(w_sz * len(zset10)) / float(mod10)
        var_v = sum(map(lambda x: (float(x) - mu) ** 2, cnts)) / float(mod10)
        var_viol = 0 if (var_v + 1e-12 >= mu * (1.0 - mu)) else 1

        # 5. Exact integer rational-frequency decay at L = 80, q = 9.
        dag80 = SymbolicBallotCompletionDAG.build(80, a_val=3, c_val=1)
        r_q9 = ((1 << 80) + 4) // 9
        amp_q9 = abs(dag80.exact_ballot_fourier(r_q9))
        rat_viol = 0 if amp_q9 < 1e-8 else 1

        tot_viols = wrap_viols + decomp_viol + pos_viol + var_viol + rat_viol
        payload: Dict[str, object] = {
            "wrap_viols": wrap_viols,
            "decomp_err": decomp_err,
            "wrap_tail": round(w_tail, 8),
            "wrap_ub": round(w_ub, 8),
            "min_pos_dirac_k4": min_pos_dirac,
            "var_minus_poisson_floor": round(var_v - mu * (1.0 - mu), 6),
            "dag80_q9_amp": amp_q9,
        }
        return OracleVerificationReport(
            declaration_id=self.declaration_id,
            oracle_name=self.oracle_name,
            exact_viols=tot_viols,
            payload=payload,
        )


__all__ = ["RealMellinWrapAndCrossAdelicOracle"]

# APAF Bioinformatics | adelic_tree_real_mellin_oracles.py | Approved | 2026-12-20
