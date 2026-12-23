"""Declarative loop-free CLI registration for Disjoint-Set, Hypercube, and Cordoba-Kakeya Lab."""

from __future__ import annotations

import argparse
from typing import Dict

from .cli_framework import ArgSpec, AsciiTable, CliCommandRegistry, CliOutputEmitter, SubcommandSpec
from .wall1_lab import (
    BoundaryAntichainBuilder,
    CordobaKakeyaTubeAnalyzer,
    DisjointBranchSetSampler,
    DisjointSetConfig,
    DisjointSetViewAnalyzer,
    DualWeightedTruncationAuditEngine,
    HypercubePartitionAnalyzer,
    MinEnvelopePerronEngine,
    Stage1VbarProbeEngine,
    TruncatedSubshiftKirchhoffOracleEngine,
    random_matched_hypercube_partition,
)

_EMITTER = CliOutputEmitter()
_TABLE = AsciiTable()


def _print_branch_sample(payload: Dict[str, object]) -> None:
    dchk = payload["disjoint_check"]
    print(
        f"Disjoint Branch Sample ({payload['a_mult']}x+{payload['c_offset']}, B={payload['bits']}) "
        f"| disjoint={dchk['pairwise_disjoint']} | chain({payload['sample_chain_root']})={payload['sample_chain_size']}"
    )
    fit = payload.get("density_fit") or {}
    if isinstance(fit, dict) and fit.get("rows"):
        print(f"Kirchhoff fit: mean_kappa={fit['mean_kappa']:.6f}, max_rel_err={fit['max_rel_err']:.6f}")
        print(
            _TABLE.format_dicts(
                ("seed", "mod_3r", "count", "h_r", "kappa_est"),
                ("seed", "mod_3r", "count", "h_r", "kappa_est"),
                fit["rows"],  # type: ignore[arg-type]
            )
        )


def _handle_branch_sample(args: argparse.Namespace) -> None:
    payload = DisjointSetViewAnalyzer().summarize_branch_sample(
        a_mult=int(args.a_mult),
        c_offset=int(args.c_offset),
        bits=int(args.bits),
        max_root=int(args.root),
    )
    _EMITTER.emit(payload, bool(args.json), _print_branch_sample)


def _print_kirchhoff(payload: Dict[str, object]) -> None:
    print(
        f"Kirchhoff Symbolic Suite (max_level={payload['max_level']}) "
        f"| nilpotency_ok={payload['all_nilpotency_ok']} | lean389_parity_ok={payload['all_lean389_parity_ok']}"
    )
    print(
        _TABLE.format_dicts(
            ("r_level", "n_states", "min_h", "max_h", "spread_ratio", "satisfies_de0136"),
            ("r_level", "n_states", "min_h", "max_h", "spread_ratio", "satisfies_de0136"),
            payload["de0136_singularity"],  # type: ignore[arg-type]
        )
    )


def _handle_kirchhoff(args: argparse.Namespace) -> None:
    payload = DisjointSetViewAnalyzer().run_kirchhoff_suite(max_level=int(args.max_level))
    _EMITTER.emit(payload, bool(args.json), _print_kirchhoff)


def _print_hypercube_kakeya(payload: Dict[str, object]) -> None:
    print(
        f"Hypercube & Cordoba-Kakeya (B={payload['bits']}) "
        f"| max_plancherel_defect={payload['hypercube']['max_plancherel_defect']:.3e} "
        f"| cut/rnd={payload['hypercube']['cut_over_random']:.4f} "
        f"| cordoba={payload['cordoba']['cordoba_lhs_over_rhs']:.4f}"
    )


def _handle_hypercube_kakeya(args: argparse.Namespace) -> None:
    bits = int(args.bits)
    a_mult = int(args.a_mult)
    c_offset = int(args.c_offset)
    sampler = DisjointBranchSetSampler(a_mult=a_mult, c_offset=c_offset)
    builder = BoundaryAntichainBuilder(a_mult=a_mult, c_offset=c_offset)
    hyp = HypercubePartitionAnalyzer()
    kak = CordobaKakeyaTubeAnalyzer()
    roots = builder.four_pow_live_roots(6) if (a_mult, c_offset) == (3, 1) else builder.cycle_basin_roots()
    part = sampler.partition_odd_cube_fast(bits=bits, target_roots=roots, max_steps=400)
    selected = dict(filter(lambda kv: kv[0] in roots and len(kv[1]) > 0, part.items()))
    hyp_sum = hyp.partition_cut_and_walsh_summary(selected, bits=bits)
    sizes = tuple(map(len, selected.values()))
    rand_map = random_matched_hypercube_partition(sizes, bits=bits, seed=int(args.seed))
    mod2_b = min(int(args.mod2_bits), max(2, bits - 2))
    mod3_r = int(args.mod3_exp)
    cb_real = kak.cordoba_l2_bush_ratio(tuple(selected.values()), mod2_b, mod3_r)
    cb_rand = kak.cordoba_l2_bush_ratio(tuple(rand_map.values()), mod2_b, mod3_r)
    payload: Dict[str, object] = {
        "a_mult": a_mult,
        "c_offset": c_offset,
        "bits": bits,
        "roots": list(roots),
        "hypercube": hyp_sum,
        "cordoba": cb_real,
        "cordoba_random": cb_rand,
        "shadow_overlap": kak.shadow_overlap_matrix(selected, mod2_b, mod3_r),
    }
    _EMITTER.emit(payload, bool(args.json), _print_hypercube_kakeya)


def _print_audit(payload: Dict[str, object]) -> None:
    print(
        f"Disjoint-Set 5-Foil Audit: verdict={payload['verdict']} "
        f"| kirchhoff_ok={payload['stage1_kirchhoff_ok']} "
        f"| stage3_sep={payload['stage3_separates_pos_from_foils']} "
        f"| max_defect={payload['max_plancherel_defect']:.3e} "
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )
    print(
        _TABLE.format_dicts(
            ("label", "bits", "cut_over_random_analytic", "cordoba_over_random", "stage1_late_tv", "stage1_late_frac_7_mod9"),
            ("label", "bits", "cut_over_random_analytic", "cordoba_over_random", "stage1_late_tv", "stage1_late_frac_7_mod9"),
            payload["foil_rows_at_max_b"],  # type: ignore[arg-type]
        )
    )


def _handle_audit(args: argparse.Namespace) -> None:
    bits_list = tuple(AsciiTable.parse_int_csv(str(args.bits)))
    cfg = DisjointSetConfig(
        bits_list=bits_list,
        max_kirchhoff_level=int(args.max_level),
        shadow_mod2_bits=int(args.mod2_bits),
        shadow_mod3_exp=int(args.mod3_exp),
        max_generations=int(args.max_generations),
        seed=int(args.seed),
    )
    report = DisjointSetViewAnalyzer().run_audit(cfg)
    _EMITTER.emit(report.payload, bool(args.json), _print_audit)


def _print_stage1_vbar(payload: Dict[str, object]) -> None:
    print(
        f"Stage 1 vBar / TopShellMaxEnv Probe: verdict={payload['verdict']} "
        f"| parity_ok={payload['solver_parity']['parity_ok']} "
        f"| min_log_floor={payload['b1_vbar_and_neg_moments']['min_de0142_log_floor']:.4f} "
        f"| neg_submart={payload['b1_vbar_and_neg_moments']['all_neg_moments_submartingale']} "
        f"| wiener_growth={payload['b2_top_shell_and_fourier']['wiener_l1_growth_ratio']:.3f} "
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )
    print(
        _TABLE.format_dicts(
            ("k_level", "mod_3k", "dc_mean", "wiener_l1", "max_ac_coeff", "wiener_over_dc"),
            ("k_level", "mod_3k", "dc_mean", "wiener_l1", "max_ac_coeff", "wiener_over_dc"),
            payload["b2_top_shell_and_fourier"]["dft_rows"],  # type: ignore[arg-type]
        )
    )


def _handle_stage1_vbar(args: argparse.Namespace) -> None:
    bits_list = tuple(AsciiTable.parse_int_csv(str(args.bits)))
    payload = Stage1VbarProbeEngine(c_offset=1).run_full_probe(
        max_k=int(args.max_k),
        bits_list=bits_list,
        fourier_max_k=int(args.fourier_max_k),
        max_generations=int(args.max_generations),
    )
    _EMITTER.emit(payload, bool(args.json), _print_stage1_vbar)


def _print_min_envelope(payload: Dict[str, object]) -> None:
    fit = payload["gap_power_law_fit"]
    print(
        f"Min-Envelope Perron Probe: verdict={payload['verdict']} "
        f"| implied_gamma={fit['implied_gamma']:.4f} "
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )
    print(
        _TABLE.format_dicts(
            ("m_depth", "mod_3m", "n_states", "rho_min", "gap_1_minus_rho", "m_times_gap"),
            ("m_depth", "mod_3m", "n_states", "rho_min", "gap_1_minus_rho", "m_times_gap"),
            payload["perron_rows"],  # type: ignore[arg-type]
        )
    )


def _handle_min_envelope(args: argparse.Namespace) -> None:
    payload = MinEnvelopePerronEngine().run_full_probe(
        max_m=int(args.max_m),
        max_r=int(args.max_r),
    )
    _EMITTER.emit(payload, bool(args.json), _print_min_envelope)


def _print_truncation_subshift(payload: Dict[str, object]) -> None:
    s1 = payload["summary_3x1_s1"]
    sub = payload["lean626_subshift_oracle"]
    print(
        f"W3-B Truncation & #626 Subshift Audit: verdict={payload['verdict']} "
        f"| top_h_mean=[{s1['min_top_h_mean']:.4f}, {s1['max_top_h_mean']:.4f}] "
        f"| max_corner={s1['max_corner_spike_h']:.4f} "
        f"| exact_s1_ok={sub['exact_s1_all_ok']} "
        f"| collatz_closed={payload['collatz_conjecture_closed']}"
    )
    print(
        _TABLE.format_dicts(
            ("r_level", "mod_3r", "corner_s050", "corner_s_sing", "corner_s084", "corner_s100"),
            ("r_level", "mod_3r", "corner_s050", "corner_s_sing", "corner_s084", "corner_s100"),
            payload["corner_spike_rows"],  # type: ignore[arg-type]
        )
    )


def _handle_truncation_subshift(args: argparse.Namespace) -> None:
    bits_list = tuple(map(int, filter(None, str(args.bits).split(","))))
    payload = DualWeightedTruncationAuditEngine().run_full_audit(
        bits_list=bits_list,
        max_r=int(args.max_r),
    )
    _EMITTER.emit(payload, bool(args.json), _print_truncation_subshift)


_REGISTRY = CliCommandRegistry(
    specs=(
        SubcommandSpec(
            name="disjoint-branch-sample",
            help_text="Sample disjoint backward branch sets, maximal unbranched chains, and Kirchhoff density fits",
            args=(
                ArgSpec(("--a-mult",), {"type": int, "default": 3}),
                ArgSpec(("--c-offset",), {"type": int, "default": 1}),
                ArgSpec(("--bits",), {"type": int, "default": 12}),
                ArgSpec(("--root",), {"type": int, "default": 11}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_branch_sample,
        ),
        SubcommandSpec(
            name="disjoint-kirchhoff-formula",
            help_text="Certify exact rational K_r nilpotency, #389 towerEigVec parity, and DE-0136 growth",
            args=(
                ArgSpec(("--max-level",), {"type": int, "default": 4}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_kirchhoff,
        ),
        SubcommandSpec(
            name="disjoint-hypercube-kakeya",
            help_text="Compute Q_{B-1} Walsh orthogonality, Hamming cut boundaries, and Cordoba-Kakeya tube overlaps",
            args=(
                ArgSpec(("--a-mult",), {"type": int, "default": 3}),
                ArgSpec(("--c-offset",), {"type": int, "default": 1}),
                ArgSpec(("--bits",), {"type": int, "default": 12}),
                ArgSpec(("--mod2-bits",), {"type": int, "default": 4}),
                ArgSpec(("--mod3-exp",), {"type": int, "default": 2}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_hypercube_kakeya,
        ),
        SubcommandSpec(
            name="disjoint-set-audit",
            help_text="Run full Stage 1 & Stage 3 5-Foil disjoint-set, hypercube, and Cordoba-Kakeya audit",
            args=(
                ArgSpec(("--bits",), {"type": str, "default": "10,12,14,16"}),
                ArgSpec(("--max-level",), {"type": int, "default": 4}),
                ArgSpec(("--mod2-bits",), {"type": int, "default": 4}),
                ArgSpec(("--mod3-exp",), {"type": int, "default": 2}),
                ArgSpec(("--max-generations",), {"type": int, "default": 18}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_audit,
        ),
        SubcommandSpec(
            name="disjoint-stage1-vbar-probe",
            help_text="Run Stage 1 vBar/DE-0142/negative-moment, TopShellMaxEnv mod-3^k DFT, and starvation-escape probe",
            args=(
                ArgSpec(("--max-k",), {"type": int, "default": 12}),
                ArgSpec(("--bits",), {"type": str, "default": "10,12,14,16"}),
                ArgSpec(("--fourier-max-k",), {"type": int, "default": 6}),
                ArgSpec(("--max-generations",), {"type": int, "default": 24}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_stage1_vbar,
        ),
        SubcommandSpec(
            name="disjoint-min-envelope-probe",
            help_text="Run nonlinear min-over-lifts Perron probe T_min^(m) and level-r min(h_r) adversary",
            args=(
                ArgSpec(("--max-m",), {"type": int, "default": 6}),
                ArgSpec(("--max-r",), {"type": int, "default": 13}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_min_envelope,
        ),
        SubcommandSpec(
            name="disjoint-truncation-subshift-audit",
            help_text="Run W3-B dual-weighted finite-cutoff truncation audit, DE-0141 Doob balance, and #626 oracle",
            args=(
                ArgSpec(("--bits",), {"type": str, "default": "10,12,14,16,18"}),
                ArgSpec(("--max-r",), {"type": int, "default": 10}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_truncation_subshift,
        ),
    ),
    dest_attr="lab_command",
)


def register_lab_disjoint_set_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register disjoint-set `lab` subcommands under `cbr.py lab`."""
    _REGISTRY.register_all(lab_sub)


def dispatch_lab_disjoint_set_command(args: argparse.Namespace) -> bool:
    """Dispatch disjoint-set `lab` subcommands, returning True if handled."""
    return _REGISTRY.dispatch(args)


__all__ = [
    "dispatch_lab_disjoint_set_command",
    "register_lab_disjoint_set_subcommands",
]

# APAF Bioinformatics | cli_lab_disjoint_sets.py | Approved | 2026-12-23
