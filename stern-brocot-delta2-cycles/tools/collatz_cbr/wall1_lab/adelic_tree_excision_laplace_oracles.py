"""Lean `#615` Python oracle verifier for excision, Laplace, Malliavin, & `00`-free subshift."""

from __future__ import annotations

from typing import Dict

from .adelic_tree_excision_laplace import (
    all_shell_malliavin_audit,
    double_r1_mod12_and_subshift_extinction_audit,
    subshift_dp_and_spike_audit,
)
from .adelic_tree_excision_laplace_engines import (
    bilinear_tree_split_audit,
    prefix_subtree_affine_audit,
    three_pole_excision_and_signed_parseval_audit,
    tree_laplace_recursion_audit,
)
from .adelic_tree_oracle_base import AdelicTreeOracle, OracleVerificationReport


class TreeExcisionLaplaceMalliavinAndSubshiftOracle(AdelicTreeOracle):
    """Verify exact identities of Principal Declaration `#615` in Python."""

    @property
    def declaration_id(self) -> str:
        return "#615"

    @property
    def oracle_name(self) -> str:
        return "tree_excision_laplace_malliavin_and_subshift"

    def verify(self) -> OracleVerificationReport:
        aff = prefix_subtree_affine_audit(10)
        exc = three_pole_excision_and_signed_parseval_audit(3, 10)
        lap = tree_laplace_recursion_audit(4, (8, 10))
        spl = bilinear_tree_split_audit(((4, 10), (4, 12)))
        mal = all_shell_malliavin_audit((8, 10), (40, 80))
        sub = subshift_dp_and_spike_audit((20, 40, 80), (20, 40))
        ext = double_r1_mod12_and_subshift_extinction_audit(12)
        tot_viols = (
            int(aff["aff_viols"])  # type: ignore[arg-type]
            + int(aff["merger_viol"])  # type: ignore[arg-type]
            + int(exc["pos_loss"])  # type: ignore[arg-type]
            + int(exc["signed_eq_viols"])  # type: ignore[arg-type]
            + int(exc["pair_viol"])  # type: ignore[arg-type]
            + int(lap["rec_viols"])  # type: ignore[arg-type]
            + int(lap["dual_viols"])  # type: ignore[arg-type]
            + int(spl["exact_viols"])  # type: ignore[arg-type]
            + int(mal["mono_viols"])  # type: ignore[arg-type]
            + int(mal["wav_viols"])  # type: ignore[arg-type]
            + int(mal["parseval_viols"])  # type: ignore[arg-type]
            + int(sub["bd_viols"])  # type: ignore[arg-type]
            + int(ext["mod12_viols"])  # type: ignore[arg-type]
        )
        payload: Dict[str, object] = {
            "aff_viols": aff["aff_viols"],
            "signed_eq_viols": exc["signed_eq_viols"],
            "lap_max_err": lap["max_err"],
            "split_viols": spl["exact_viols"],
            "malliavin_max_err": mal["max_wav_err"],
            "parseval_rel_err": mal["max_parseval_rel_err"],
            "subshift_bd_viols": sub["bd_viols"],
            "mod12_checks": ext["mod12_checks"],
            "mod12_viols": ext["mod12_viols"],
        }
        return OracleVerificationReport(
            declaration_id=self.declaration_id,
            oracle_name=self.oracle_name,
            exact_viols=tot_viols,
            payload=payload,
        )


__all__ = ["TreeExcisionLaplaceMalliavinAndSubshiftOracle"]

# APAF Bioinformatics | adelic_tree_excision_laplace_oracles.py | Approved | 2026-12-20
