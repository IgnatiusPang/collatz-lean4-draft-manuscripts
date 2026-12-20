"""Lean `#614` Python oracle verifier for `z3Output` profinite & reflection barrier."""

from __future__ import annotations

from typing import Dict

from .adelic_tree_oracle_base import AdelicTreeOracle, OracleVerificationReport
from .adelic_tree_z3_profinite import (
    parity_wave_and_mod18_viols,
    weighted_reflection_audit,
)
from .adelic_tree_z3_profinite_engines import (
    exact_twisted_q2_dag_amp,
    q2_streak_persistence_viols,
    z3_mod_q0_factorisation_viols,
)


class Z3ProfiniteOutputAndReflectionBarrierOracle(AdelicTreeOracle):
    """Verify exact identities of Principal Declaration `#614` in Python."""

    @property
    def declaration_id(self) -> str:
        return "#614"

    @property
    def oracle_name(self) -> str:
        return "z3_profinite_output_and_reflection_barrier"

    def verify(self) -> OracleVerificationReport:
        fac_chks, fac_viols, max_err, div3_viols = z3_mod_q0_factorisation_viols((8, 10), (5, 7, 11))
        p_chks, p_viols = q2_streak_persistence_viols((5, 7, 11), (8, 12))
        tw_amp = abs(exact_twisted_q2_dag_amp(60, 5, 1, 1))
        tw_viol = 0 if tw_amp < 1e-6 else 1
        ref_row = weighted_reflection_audit(10)
        ref_viols = int(ref_row["disj_viol"]) + int(ref_row["eq_viol"]) + int(ref_row["tilt_viols"])  # type: ignore[arg-type]
        w_chk, w_bad, m18_chk, m18_bad = parity_wave_and_mod18_viols((7, 8, 10))
        tot_viols = fac_viols + p_viols + tw_viol + ref_viols + w_bad + m18_bad
        payload: Dict[str, object] = {
            "fac_checks": fac_chks,
            "fac_viols": fac_viols,
            "div3_viols": div3_viols,
            "max_phase_err": max_err,
            "persistence_checks": p_chks,
            "persistence_viols": p_viols,
            "twisted_dag60_q5_h1_amp": tw_amp,
            "reflection_viols": ref_viols,
            "wave_checks": w_chk,
            "wave_viols": w_bad,
            "mod18_checks": m18_chk,
            "mod18_viols": m18_bad,
        }
        return OracleVerificationReport(
            declaration_id=self.declaration_id,
            oracle_name=self.oracle_name,
            exact_viols=tot_viols,
            payload=payload,
        )


__all__ = ["Z3ProfiniteOutputAndReflectionBarrierOracle"]

# APAF Bioinformatics | adelic_tree_z3_profinite_oracles.py | Approved | 2026-12-20
