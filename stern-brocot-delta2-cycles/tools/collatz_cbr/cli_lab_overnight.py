"""Declarative loop-free CLI registration for overnight Wall 1 campaigns (`Round 6+`)."""

from __future__ import annotations

import argparse
from typing import Dict

from .cli_framework import ArgSpec, AsciiTable, CliCommandRegistry, CliOutputEmitter, SubcommandSpec
from .wall1_lab import (
    ABSTRACT_HYBRID_MODE_CHOICES,
    BRUHAT_TITS_IHARA_MODE_CHOICES,
    CHEVALLEY_MODE_CHOICES,
    COVERING_SYSTEM_MODE_CHOICES,
    KLOOSTERMAN_MODE_CHOICES,
    K00K000PhaseFrontierAnalyzer,
    K00K000PhaseFrontierConfig,
    ORIENTED_MATROID_MODE_CHOICES,
    TENSOR_BP_MODE_CHOICES,
    TERMINATION_THEORY_MODE_CHOICES,
    WITT_DWORK_FG_MODE_CHOICES,
    UnconditionalBlockCount598Analyzer,
    UnconditionalBlockCount598Config,
    AbstractInterpHybridAnalyzer,
    AbstractInterpHybridConfig,
    BruhatTitsIharaAnalyzer,
    BruhatTitsIharaConfig,
    ChevalleyStickelbergerAnalyzer,
    ChevalleyStickelbergerConfig,
    CoveringSystemAnalyzer,
    CoveringSystemConfig,
    KloostermanHyperbolicAnalyzer,
    KloostermanHyperbolicConfig,
    OrientedMatroidAnalyzer,
    OrientedMatroidConfig,
    TensorBPConfig,
    TerminationTheoryAnalyzer,
    TerminationTheoryConfig,
    TensorNetworkBPAnalyzer,
    WittDworkFormalGroupAnalyzer,
    WittDworkFormalGroupConfig,
)

_EMITTER = CliOutputEmitter()
_TABLE = AsciiTable()


def _print_termination_theory(payload: Dict[str, object]) -> None:
    print(f"Round 6 Termination Theory Verdict: {payload['verdict']} | survived={payload['survived_pillars']}/3")
    rows = [
        ("exact_viols", payload["exact_viols"]),
        ("farkas_unverified", payload["farkas_unverified_count"]),
        ("sct_soundness_viols", payload["sct_soundness_viols"]),
        ("positive_controls_ok", payload["positive_controls_ok"]),
        ("foil2_separated", payload["foil2_separated"]),
        ("collatz_conjecture_closed", payload["collatz_conjecture_closed"]),
    ]
    print(_TABLE.format_table(("Metric", "Value"), rows))


def _handle_termination_theory(args: argparse.Namespace) -> None:
    cfg = TerminationTheoryConfig(
        mode=str(args.mode),
        max_m=int(args.max_m),
        max_depth=int(args.max_depth),
        max_k=int(args.max_k),
        seed=int(args.seed),
    )
    payload = TerminationTheoryAnalyzer().run(cfg)
    _EMITTER.emit(payload, bool(args.json), _print_termination_theory)


def _print_tensor_bp(payload: Dict[str, object]) -> None:
    print(f"Round 7 Tensor MPS & Bethe BP Verdict: {payload['verdict']} | survived={payload['survived_pillars']}/3")
    rows = [
        ("exact_viols", payload["exact_viols"]),
        ("spatial_compl_viols", payload["spatial_compl_viols"]),
        ("post_b_k3_viols", payload["post_b_k3_viols"]),
        ("factor_orbit_viols", payload["factor_orbit_viols"]),
        ("false_refutes", payload["false_refutes"]),
        ("positive_controls_ok", payload["positive_controls_ok"]),
        ("foil2_separated", payload["foil2_separated"]),
        ("collatz_conjecture_closed", payload["collatz_conjecture_closed"]),
    ]
    print(_TABLE.format_table(("Metric", "Value"), rows))


def _handle_tensor_bp(args: argparse.Namespace) -> None:
    cfg = TensorBPConfig(
        mode=str(args.mode),
        max_b_mps=int(args.max_b_mps),
        max_b_bp=int(args.max_b_bp),
        min_pos_surv=int(args.min_pos_surv),
        bp_iters=int(args.bp_iters),
        seed=int(args.seed),
    )
    payload = TensorNetworkBPAnalyzer().run(cfg)
    _EMITTER.emit(payload, bool(args.json), _print_tensor_bp)


def _print_oriented_matroid(payload: Dict[str, object]) -> None:
    print(f"Round 8 Oriented Matroid & Chirotope Verdict: {payload['verdict']} | survived={payload['survived_pillars']}/3")
    rows = [
        ("exact_viols", payload["exact_viols"]),
        ("gp_axiom_viols", payload["gp_axiom_viols"]),
        ("ortho_viols", payload["ortho_viols"]),
        ("sound_viols", payload["sound_viols"]),
        ("false_refutes", payload["false_refutes"]),
        ("positive_controls_ok", payload["positive_controls_ok"]),
        ("foil2_separated", payload["foil2_separated"]),
        ("collatz_conjecture_closed", payload["collatz_conjecture_closed"]),
    ]
    print(_TABLE.format_table(("Metric", "Value"), rows))


def _handle_oriented_matroid(args: argparse.Namespace) -> None:
    cfg = OrientedMatroidConfig(
        mode=str(args.mode),
        max_b=int(args.max_b),
        max_nodes=int(args.max_nodes),
        seed=int(args.seed),
    )
    payload = OrientedMatroidAnalyzer().run(cfg)
    _EMITTER.emit(payload, bool(args.json), _print_oriented_matroid)


def _print_covering_system(payload: Dict[str, object]) -> None:
    print(f"Round 9 Covering Systems & Korec-Znam Verdict: {payload['verdict']} | survived={payload['survived_pillars']}/3")
    rows = [
        ("exact_viols", payload["exact_viols"]),
        ("k2_refl_viols", payload["k2_refl_viols"]),
        ("cover_exact_viols", payload["cover_exact_viols"]),
        ("lll_cert_viols", payload["lll_cert_viols"]),
        ("shearer_sound_viols", payload["shearer_sound_viols"]),
        ("positive_controls_ok", payload["positive_controls_ok"]),
        ("foil2_separated", payload["foil2_separated"]),
        ("collatz_conjecture_closed", payload["collatz_conjecture_closed"]),
    ]
    print(_TABLE.format_table(("Metric", "Value"), rows))


def _handle_covering_system(args: argparse.Namespace) -> None:
    cfg = CoveringSystemConfig(
        mode=str(args.mode),
        min_l=int(args.min_l),
        max_l=int(args.max_l),
        seed=int(args.seed),
    )
    payload = CoveringSystemAnalyzer().run(cfg)
    _EMITTER.emit(payload, bool(args.json), _print_covering_system)


def _print_kloosterman_hyperbolic(payload: Dict[str, object]) -> None:
    print(f"Round 10 Kloosterman & Hyperbolic Verdict: {payload['verdict']} | survived={payload['survived_pillars']}/3")
    rows = [
        ("exact_viols", payload["exact_viols"]),
        ("k1_rescale_viols", payload["k1_rescale_viols"]),
        ("k2_parseval_viols", payload["k2_parseval_viols"]),
        ("k3_free_depth_viols", payload["k3_free_depth_viols"]),
        ("k4_collapse_viols", payload["k4_collapse_viols"]),
        ("k5_foil3_viols", payload["k5_foil3_viols"]),
        ("k6_weil_salie_viols", payload["k6_weil_salie_viols"]),
        ("positive_controls_ok", payload["positive_controls_ok"]),
        ("foil2_separated", payload["foil2_separated"]),
        ("collatz_conjecture_closed", payload["collatz_conjecture_closed"]),
    ]
    print(_TABLE.format_table(("Metric", "Value"), rows))


def _handle_kloosterman_hyperbolic(args: argparse.Namespace) -> None:
    cfg = KloostermanHyperbolicConfig(
        mode=str(args.mode),
        min_l=int(args.min_l),
        max_l=int(args.max_l),
        seed=int(args.seed),
    )
    payload = KloostermanHyperbolicAnalyzer().run(cfg)
    _EMITTER.emit(payload, bool(args.json), _print_kloosterman_hyperbolic)


def _print_chevalley_stickelberger(payload: Dict[str, object]) -> None:
    print(f"Round 11 Ax-Katz & Stickelberger Verdict: {payload['verdict']} | survived={payload['survived_pillars']}/3")
    rows = [
        ("exact_viols", payload["exact_viols"]),
        ("ak_bound_viols", payload["ak_bound_viols"]),
        ("k1_ak_viols", payload["k1_ak_viols"]),
        ("k2_wrap_compl_viols", payload["k2_wrap_compl_viols"]),
        ("k3_stick_viols", payload["k3_stick_viols"]),
        ("k4_refl_viols", payload["k4_refl_viols"]),
        ("k5_odd_c_viols", payload["k5_odd_c_viols"]),
        ("k6_nonbool_viols", payload["k6_nonbool_viols"]),
        ("positive_controls_ok", payload["positive_controls_ok"]),
        ("foil2_separated", payload["foil2_separated"]),
        ("collatz_conjecture_closed", payload["collatz_conjecture_closed"]),
    ]
    print(_TABLE.format_table(("Metric", "Value"), rows))


def _handle_chevalley_stickelberger(args: argparse.Namespace) -> None:
    cfg = ChevalleyStickelbergerConfig(
        mode=str(args.mode),
        max_b=int(args.max_b),
        min_l=int(args.min_l),
        max_l=int(args.max_l),
        min_pos_surv=int(args.min_pos_surv),
        seed=int(args.seed),
    )
    payload = ChevalleyStickelbergerAnalyzer().run(cfg)
    _EMITTER.emit(payload, bool(args.json), _print_chevalley_stickelberger)


def _print_bruhat_tits_ihara(payload: Dict[str, object]) -> None:
    print(f"Round 12 Bruhat-Tits & Ihara Zeta Verdict: {payload['verdict']} | survived={payload['survived_pillars']}/3")
    rows = [
        ("exact_viols", payload["exact_viols"]),
        ("k1_conj_viols", payload["k1_conj_viols"]),
        ("k2_borel_viols", payload["k2_borel_viols"]),
        ("k3_iso_viols", payload["k3_iso_viols"]),
        ("k4_bass_viols", payload["k4_bass_viols"]),
        ("k5_twist_viols", payload["k5_twist_viols"]),
        ("k6_wrap_breaks_cov", payload["k6_wrap_breaks_cov"]),
        ("max_trace_err", payload["max_trace_err"]),
        ("positive_controls_ok", payload["positive_controls_ok"]),
        ("foil2_separated", payload["foil2_separated"]),
        ("foil3_mod3_separated", payload["foil3_mod3_separated"]),
        ("collatz_conjecture_closed", payload["collatz_conjecture_closed"]),
    ]
    print(_TABLE.format_table(("Metric", "Value"), rows))


def _handle_bruhat_tits_ihara(args: argparse.Namespace) -> None:
    cfg = BruhatTitsIharaConfig(
        mode=str(args.mode),
        max_q=int(args.max_q),
        min_l=int(args.min_l),
        max_l=int(args.max_l),
        max_b=int(args.max_b),
        seed=int(args.seed),
    )
    payload = BruhatTitsIharaAnalyzer().run(cfg)
    _EMITTER.emit(payload, bool(args.json), _print_bruhat_tits_ihara)


def _print_witt_dwork_formal_group(payload: Dict[str, object]) -> None:
    print(f"Round 13 Witt, Dwork, & Formal Groups Verdict: {payload['verdict']} | survived={payload['survived_pillars']}/3")
    rows = [
        ("exact_viols", payload["exact_viols"]),
        ("k1_witt_viols", payload["k1_witt_viols"]),
        ("k2_dwork_viols", payload["k2_dwork_viols"]),
        ("k3_fg_viols", payload["k3_fg_viols"]),
        ("k4_compl_viols", payload["k4_compl_viols"]),
        ("k5_pdiv_viols", payload["k5_pdiv_viols"]),
        ("k6_wrap_breaks_cov", payload["k6_wrap_breaks_cov"]),
        ("positive_controls_ok", payload["positive_controls_ok"]),
        ("foil2_separated", payload["foil2_separated"]),
        ("foil3_mod3_separated", payload["foil3_mod3_separated"]),
        ("collatz_conjecture_closed", payload["collatz_conjecture_closed"]),
    ]
    print(_TABLE.format_table(("Metric", "Value"), rows))


def _handle_witt_dwork_formal_group(args: argparse.Namespace) -> None:
    cfg = WittDworkFormalGroupConfig(
        mode=str(args.mode),
        max_k=int(args.max_k),
        min_l=int(args.min_l),
        max_l=int(args.max_l),
        max_b=int(args.max_b),
        seed=int(args.seed),
    )
    payload = WittDworkFormalGroupAnalyzer().run(cfg)
    _EMITTER.emit(payload, bool(args.json), _print_witt_dwork_formal_group)


def _print_abstract_interp_hybrid(payload: Dict[str, object]) -> None:
    print(f"Round 14 Abstract Interpretation & Hybrid Cut-SAT Verdict: {payload['verdict']} | survived={payload['survived_pillars']}/3")
    rows = [
        ("exact_viols", payload["exact_viols"]),
        ("k1_oct_viols", payload["k1_oct_viols"]),
        ("k2_wic_viols", payload["k2_wic_viols"]),
        ("k3_karr_viols", payload["k3_karr_viols"]),
        ("k4_leak_fix_viols", payload["k4_leak_fix_viols"]),
        ("sound_viols", payload["sound_viols"]),
        ("false_refutes", payload["false_refutes"]),
        ("farkas_unverified", payload["farkas_unverified"]),
        ("proof_verify_errors", payload["proof_verify_errors"]),
        ("positive_controls_ok", payload["positive_controls_ok"]),
        ("foil2_separated", payload["foil2_separated"]),
        ("foil3_mod3_separated", payload["foil3_mod3_separated"]),
        ("collatz_conjecture_closed", payload["collatz_conjecture_closed"]),
    ]
    print(_TABLE.format_table(("Metric", "Value"), rows))


def _handle_abstract_interp_hybrid(args: argparse.Namespace) -> None:
    cfg = AbstractInterpHybridConfig(
        mode=str(args.mode),
        max_b=int(args.max_b),
        max_k_karr=int(args.max_k_karr),
        max_narrow_rounds=int(args.max_narrow_rounds),
        max_conflicts=int(args.max_conflicts),
        maps=tuple(args.maps or ()),
        seed=int(args.seed),
    )
    payload = AbstractInterpHybridAnalyzer(cfg).run_all()
    _EMITTER.emit(payload, bool(args.json), _print_abstract_interp_hybrid)


def _print_k00_k000_phase_frontier(payload: Dict[str, object]) -> None:
    metrics = payload["metrics"]
    assert isinstance(metrics, dict)
    corners = metrics.get("corners", {})
    print(f"Overnight W06 2D (k_00, k_000) Frontier Verdict: {metrics['verdict']}")
    rows = [
        ("exact_viols", metrics["exact_viols"]),
        ("sympy_viols", metrics["sympy_viols"]),
        ("max_cov_err", metrics["max_cov_err"]),
        ("max_critical_entropy_bits", corners.get("max_critical_entropy_bits") if isinstance(corners, dict) else None),
        ("clumped_gain_over_620_pct", corners.get("clumped_gain_over_620_pct") if isinstance(corners, dict) else None),
        ("collatz_conjecture_closed", metrics["collatz_conjecture_closed"]),
    ]
    print(_TABLE.format_table(("Metric", "Value"), rows))


def _handle_k00_k000_phase_frontier(args: argparse.Namespace) -> None:
    cfg = K00K000PhaseFrontierConfig(
        max_l=int(args.max_l),
        fourier_max_l=int(args.fourier_max_l),
    )
    payload: Dict[str, object] = {
        "probe": "k00-k000-phase-frontier",
        "metrics": K00K000PhaseFrontierAnalyzer(cfg).run_all(),
    }
    _EMITTER.emit(payload, bool(args.json), _print_k00_k000_phase_frontier)


def _print_unconditional_blockcount_598(payload: Dict[str, object]) -> None:
    metrics = payload["metrics"]
    assert isinstance(metrics, dict)
    sym = metrics.get("sympy_contraction", {})
    orb = metrics.get("orbit_run_pair_audit", {})
    print(f"Overnight W08 Unconditional Block-Count #598 Verdict: {metrics['verdict']}")
    rows = [
        ("exact_viols", metrics["exact_viols"]),
        ("sympy_viols", metrics["sympy_viols"]),
        ("lte_viols", metrics["lte_viols"]),
        ("sandwich_viols", metrics["sandwich_viols"]),
        ("two_over_log_gamma_bi", sym.get("two_over_log_gamma_bi") if isinstance(sym, dict) else None),
        ("lte_viols_foil3", orb.get("lte_viols_foil3") if isinstance(orb, dict) else None),
        ("collatz_conjecture_closed", metrics["collatz_conjecture_closed"]),
    ]
    print(_TABLE.format_table(("Metric", "Value"), rows))


def _handle_unconditional_blockcount_598(args: argparse.Namespace) -> None:
    cfg = UnconditionalBlockCount598Config(
        max_l_tree=int(args.max_l_tree),
        max_r_lte=int(args.max_r_lte),
    )
    payload: Dict[str, object] = {
        "probe": "unconditional-blockcount-598",
        "metrics": UnconditionalBlockCount598Analyzer(cfg).run_all(),
    }
    _EMITTER.emit(payload, bool(args.json), _print_unconditional_blockcount_598)


_REGISTRY = CliCommandRegistry(
    specs=(
        SubcommandSpec(
            name="termination-theory",
            help_text="Run Round 6 MLRF/NRF, Lee-Jones-Ben-Amram SCT, and Parikh/Presburger VASS triage",
            args=(
                ArgSpec(("--mode",), {"choices": TERMINATION_THEORY_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-m",), {"type": int, "default": 72}),
                ArgSpec(("--max-depth",), {"type": int, "default": 4}),
                ArgSpec(("--max-k",), {"type": int, "default": 4}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_termination_theory,
        ),
        SubcommandSpec(
            name="tensor-bp",
            help_text="Run Round 7 spatial/temporal MPS Schmidt spectra and full-adder damped loopy Bethe BP triage",
            args=(
                ArgSpec(("--mode",), {"choices": TENSOR_BP_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-b-mps",), {"type": int, "default": 14}),
                ArgSpec(("--max-b-bp",), {"type": int, "default": 8}),
                ArgSpec(("--min-pos-surv",), {"type": int, "default": 5}),
                ArgSpec(("--bp-iters",), {"type": int, "default": 450}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_tensor_bp,
        ),
        SubcommandSpec(
            name="oriented-matroid",
            help_text="Run Round 8 oriented-matroid chirotope, active-basis QQ cocircuit, and sign-vector elimination triage",
            args=(
                ArgSpec(("--mode",), {"choices": ORIENTED_MATROID_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-b",), {"type": int, "default": 7}),
                ArgSpec(("--max-nodes",), {"type": int, "default": 2048}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_oriented_matroid,
        ),
        SubcommandSpec(
            name="covering-system",
            help_text="Run Round 9 covering-system BBMST distortion, Korec-Znam packing, and LLL/Shearer slack triage",
            args=(
                ArgSpec(("--mode",), {"choices": COVERING_SYSTEM_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--min-l",), {"type": int, "default": 6}),
                ArgSpec(("--max-l",), {"type": int, "default": 18}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_covering_system,
        ),
        SubcommandSpec(
            name="kloosterman-hyperbolic",
            help_text="Run Round 10 Kloosterman, Salie, and twisted hyperbolic sum triage",
            args=(
                ArgSpec(("--mode",), {"choices": KLOOSTERMAN_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--min-l",), {"type": int, "default": 8}),
                ArgSpec(("--max-l",), {"type": int, "default": 16}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_kloosterman_hyperbolic,
        ),
        SubcommandSpec(
            name="chevalley-stickelberger",
            help_text="Run Round 11 Chevalley-Warning, Ax-Katz, and Stickelberger p-adic triage",
            args=(
                ArgSpec(("--mode",), {"choices": CHEVALLEY_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-b",), {"type": int, "default": 14}),
                ArgSpec(("--min-l",), {"type": int, "default": 6}),
                ArgSpec(("--max-l",), {"type": int, "default": 18}),
                ArgSpec(("--min-pos-surv",), {"type": int, "default": 5}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_chevalley_stickelberger,
        ),
        SubcommandSpec(
            name="bruhat-tits-ihara",
            help_text="Run Round 12 Bruhat-Tits tree and Hashimoto/Ihara zeta spectral triage",
            args=(
                ArgSpec(("--mode",), {"choices": BRUHAT_TITS_IHARA_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-q",), {"type": int, "default": 512}),
                ArgSpec(("--min-l",), {"type": int, "default": 6}),
                ArgSpec(("--max-l",), {"type": int, "default": 16}),
                ArgSpec(("--max-b",), {"type": int, "default": 14}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_bruhat_tits_ihara,
        ),
        SubcommandSpec(
            name="witt-dwork-formal-group",
            help_text="Run Round 13 truncated Witt vectors, Dwork exponentials, and formal-group log triage",
            args=(
                ArgSpec(("--mode",), {"choices": WITT_DWORK_FG_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-k",), {"type": int, "default": 14}),
                ArgSpec(("--min-l",), {"type": int, "default": 6}),
                ArgSpec(("--max-l",), {"type": int, "default": 16}),
                ArgSpec(("--max-b",), {"type": int, "default": 14}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_witt_dwork_formal_group,
        ),
        SubcommandSpec(
            name="abstract-interp-hybrid",
            help_text="Run Round 14 abstract interpretation (Octagon, WIC, Karr mod 2^k) and hybrid Cut-SAT triage",
            args=(
                ArgSpec(("--mode",), {"choices": ABSTRACT_HYBRID_MODE_CHOICES, "default": "all"}),
                ArgSpec(("--max-b",), {"type": int, "default": 9}),
                ArgSpec(("--max-k-karr",), {"type": int, "default": 6}),
                ArgSpec(("--max-narrow-rounds",), {"type": int, "default": 4}),
                ArgSpec(("--max-conflicts",), {"type": int, "default": 2048}),
                ArgSpec(("--maps",), {"nargs": "*", "default": ()}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_abstract_interp_hybrid,
        ),
        SubcommandSpec(
            name="k00-k000-phase-frontier",
            help_text="Run Overnight W06 exact 2D (k_00, k_000) phase-transition frontier audit past #620",
            args=(
                ArgSpec(("--max-l",), {"type": int, "default": 120}),
                ArgSpec(("--fourier-max-l",), {"type": int, "default": 14}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_k00_k000_phase_frontier,
        ),
        SubcommandSpec(
            name="unconditional-blockcount-598",
            help_text="Run Overnight W08 unconditional 0-axiom block-count #598 upgrade audit (#622 spec)",
            args=(
                ArgSpec(("--max-l-tree",), {"type": int, "default": 16}),
                ArgSpec(("--max-r-lte",), {"type": int, "default": 500}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_unconditional_blockcount_598,
        ),
    ),
    dest_attr="lab_command",
)


def register_lab_overnight_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register overnight `lab` subcommands (`Round 6+`) under `cbr.py lab`."""
    _REGISTRY.register_all(lab_sub)


def dispatch_lab_overnight_command(args: argparse.Namespace) -> bool:
    """Dispatch overnight `lab` subcommands, returning True if handled."""
    return _REGISTRY.dispatch(args)


__all__ = [
    "dispatch_lab_overnight_command",
    "register_lab_overnight_subcommands",
]

# APAF Bioinformatics | cli_lab_overnight.py | Approved | 2026-12-22
