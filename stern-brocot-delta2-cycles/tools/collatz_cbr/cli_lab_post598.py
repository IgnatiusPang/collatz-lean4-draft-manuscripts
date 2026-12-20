"""Declarative loop-free CLI handlers for post-#598/#599 Baby Problem & Big-Picture workbenches."""

from __future__ import annotations

import argparse
from typing import Dict, Sequence

from .cli_framework import (
    ArgSpec,
    AsciiTable,
    CliCommandRegistry,
    CliOutputEmitter,
    SubcommandSpec,
    format_dict_table as _tbl,
    parse_int_csv,
)
from .wall1_lab.post598_baby_frontier import (
    BabyAShortRunAnalyzer,
    BabyAShortRunConfig,
    BabyBOffBackboneAnalyzer,
    BabyBOffBackboneConfig,
    BabyCMultiSplitAnalyzer,
    BabyCMultiSplitConfig,
)
from .wall1_lab.post598_big_picture_synthesizer import (
    BigPictureAperiodicCoreAnalyzer,
    BigPictureConfig,
)

_TABLE = AsciiTable()
_EMITTER = CliOutputEmitter()


def _print_baby_a(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(
        f"=== Post-#598 Baby Problem A: Regime-B Short-Run (h_min=2) Collective Carry Probe "
        f"(verdict={payload['verdict']}, exact_viols={metrics['exact_viols']}) ==="
    )
    print(
        _tbl(
            ("map", "L", "pairs", "h_min", "r<=2", "n_unc", "n_comp", "recip", "cap", "w4_ex"),
            (
                "label",
                "horizon",
                "num_pairs",
                "h_min",
                "r_le2_frac",
                "n_uncomp",
                "n_comp",
                "recip_sum",
                "recip_log_cap",
                "w4_excess",
            ),
            metrics["rows"],  # type: ignore[arg-type]
        )
    )


def _handle_baby_a(ns: argparse.Namespace) -> None:
    wins = parse_int_csv(str(ns.windows))
    cfg = BabyAShortRunConfig(
        window_sizes=wins if wins else (3, 4, 6),
        max_orbit_steps=int(ns.max_steps),
    )
    res = BabyAShortRunAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_baby_a)


def _print_baby_b(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    bench: Dict[str, object] = metrics["clearance_benchmarks"]  # type: ignore[assignment]
    print(
        f"=== Post-#598 Baby Problem B: O(B*m) Rank-Position DP & Physical Twin-Difference Halo "
        f"(verdict={payload['verdict']}, exact_viols={metrics['exact_viols']}) ==="
    )
    print(
        f"Benchmarks(delta={bench['delta']}): #593_V={bench['alpha_593_V']} -> "
        f"#595_H={bench['alpha_595_slice_l4']} (unsigned g4=0 CS ceiling={bench['unsigned_cs_ceiling_slice_g4_0']}, "
        f"headroom={bench['unsigned_headroom_exhausted']})"
    )
    print(
        f"rho={metrics['rho_base']} vs 1/3-resonance rho_1/3={metrics['rho_third_resonance']} | "
        f"dp_err={metrics['dp_recon_max_err']:.2e} | twin_err={metrics['mellin_phys_twin_max_err']:.2e}"
    )
    print("\n[1] Mellin CS Dual Leakage vs Physical [1, 2^k) Twin Differences:")
    print(
        _tbl(
            ("B", "k", "cs_mellin", "l1_phys_tot", "l1_phys_off", "s_phys_tot", "s_phys_off"),
            (
                "B",
                "k",
                "cs_mellin_over_main",
                "l1_phys_tot_over_main",
                "l1_phys_off_over_main",
                "s_phys_tot_over_main",
                "s_phys_off_over_main",
            ),
            metrics["fft_vs_physical_rows"],  # type: ignore[arg-type]
        )
    )
    print("\n[2] Large-B 100%-Conductor Physical Window Scaling:")
    print(
        _tbl(
            ("B", "k", "n_odd_r", "win/main", "l1_tot/main", "l1_off/main"),
            (
                "B",
                "k",
                "n_odd_r",
                "win_over_main",
                "l1_phys_tot_over_main",
                "l1_phys_off_over_main",
            ),
            metrics["large_b_100pct_rows"],  # type: ignore[arg-type]
        )
    )
    pascal = metrics.get("pascal_supermartingale_audit")
    if isinstance(pascal, dict):
        emp: Dict[str, object] = pascal["empirical_scaling"]  # type: ignore[assignment]
        bases: Dict[str, object] = emp["eff_sq_bases"]  # type: ignore[assignment]
        m1: Dict[str, object] = pascal["m1_audit"]  # type: ignore[assignment]
        m2: Dict[str, object] = pascal["m2_audit"]  # type: ignore[assignment]
        m3: Dict[str, object] = pascal["m3_audit"]  # type: ignore[assignment]
        t1_end = m2["periodic_t_ej_1_rows"][-1]  # type: ignore[index]
        t2_end = m2["periodic_t_ej_2_rows"][-1]  # type: ignore[index]
        fk_end = m2["fixed_k_len9_rows"][-1]  # type: ignore[index]
        print(
            "\n[3] Coherent D-Step Pascal Supermartingale & M1/M2/M3 Multi-Streak Gate:\n"
            f"  branch={pascal['branch_decision']} | "
            f"any_beats_96693={pascal['any_analytical_beats_96693']} | "
            f"d2_err={pascal['d2_cosine_max_err']:.2e}\n"
            f"  empirical sq bases: D2={bases.get('D2_eff_sq_base')}, "
            f"D4={bases.get('D4_eff_sq_base')} (target < {emp['target_sq_base']})\n"
            f"  M1_pass={m1['m1_passes']} (occ_viols={m1['occ_viols']}) | "
            f"M2_pass={m2['m2_passes']} (B={t1_end['B']} sum_ub: t1={t1_end['sum_ub']:.2e}, "
            f"t2={t2_end['sum_ub']:.2e}, fk9={fk_end['sum_ub']:.2e}) | "
            f"M3_pass={m3['m3_passes']}"
        )


def _handle_baby_b(ns: argparse.Namespace) -> None:
    scales = parse_int_csv(str(ns.scales))
    cfg = BabyBOffBackboneConfig(
        delta=float(ns.delta),
        large_b_scales=scales if scales else (24, 40, 64, 96, 128),
    )
    res = BabyBOffBackboneAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_baby_b)


def _print_baby_c(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(
        f"=== Post-#598 Baby Problem C: m={metrics['num_interior_cuts']}-Cut MITM & "
        f"s={metrics['jet_multiplicity']} Hasse Jets "
        f"(verdict={payload['verdict']}, exact_viols={metrics['exact_viols']}) ==="
    )
    print("\n[1] Simultaneous Multi-Cut Past-3-Adic / Future-2-Adic MITM Locks:")
    print(
        _tbl(
            ("champion", "L", "cuts", "locked", "total_cuts", "bridge_viols"),
            (
                "label",
                "horizon",
                "interior_cuts",
                "exact_integer_locked_cuts",
                "total_cuts",
                "bridge_viols",
            ),
            metrics["champion_mitm_rows"],  # type: ignore[arg-type]
        )
    )
    print("\n[2] Order-s >= 4 Integer Hasse-Schmidt Jet Rank & Valuation vs Random Null:")
    print(
        _tbl(
            ("L", "cols", "s", "pos_qq", "neg_qq", "rnd_qq", "pos_f2", "rnd_f2", "pos_v2", "rnd_v2"),
            (
                "L",
                "n_cols",
                "jet_s",
                "pos_rk_qq",
                "neg_rk_qq",
                "rnd_rk_qq",
                "pos_rk_f2",
                "rnd_rk_f2",
                "pos_minor_v2",
                "rnd_minor_v2",
            ),
            metrics["hasse_jet_null_rows"],  # type: ignore[arg-type]
        )
    )


def _handle_baby_c(ns: argparse.Namespace) -> None:
    cfg = BabyCMultiSplitConfig(
        num_interior_cuts=max(3, int(ns.cuts)),
        jet_multiplicity=max(4, int(ns.jet_order)),
        jet_max_degree=max(3, int(ns.max_degree)),
    )
    res = BabyCMultiSplitAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_baby_c)


def _print_big_picture(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(
        f"=== Post-#598/#599 Big-Picture Aperiodic Collatz Core Synthesiser "
        f"(exact_viols={metrics['exact_viols']}, closed={metrics['collatz_conjecture_closed']}) ==="
    )
    print(f"Open Target: {metrics['open_target_formula']}")
    print(
        f"#595 Mellin Cleared: {metrics['mellin_595_cleared_fraction']} "
        f"(unsigned CS ceiling: {metrics['mellin_unsigned_cs_ceiling']}) | "
        f"B=128 100%-cond win/main={metrics['b128_100pct_conductor_win_over_main']} "
        f"(off-backbone L1/main={metrics['b128_phys_offbackbone_l1_over_main']})"
    )
    print("\n[1] #596 Aperiodic Ballot Corpus (3x + 1 vs Foil 1a 3x - 1):")
    print(
        _tbl(
            ("L", "total_C_L", "aperiodic", "periodic", "min_aper_z", "hmin2_share"),
            (
                "horizon_L",
                "total_strict_ballot",
                "aperiodic_count",
                "periodic_count",
                "min_aperiodic_z",
                "aperiodic_hmin2_fraction",
            ),
            metrics["aperiodic_corpus_rows"],  # type: ignore[arg-type]
        )
    )
    neg = metrics["foil1a_negative_corpus_row"]  # type: ignore[assignment]
    print(
        f"Foil 1a (3x - 1) @ L={neg['horizon_L']}: periodic_count={neg['periodic_count']}, "
        f"periodic_seeds={neg['periodic_seeds']}"
    )
    print("\n[2] Shell [2^B, 2^{B+1}) Phase-Transition Stratification:")
    print(
        _tbl(
            ("B", "mults", "survivors", "aperiodic", "regime_b_hmin2"),
            ("B", "multipliers", "survivor_counts", "aperiodic_counts", "regime_b_hmin2_counts"),
            metrics["phase_transition_rows"],  # type: ignore[arg-type]
        )
    )
    print("\n[3] Remaining Cliff-Face Bottlenecks:")
    _ = tuple(map(lambda line: print(f"  - {line}"), metrics["remaining_cliff_face_bottlenecks"]))  # type: ignore[arg-type]


def _handle_big_picture(ns: argparse.Namespace) -> None:
    shells = parse_int_csv(str(ns.shells))
    cfg = BigPictureConfig(
        shell_bits=shells if shells else (8, 10),
        delta=float(ns.delta),
    )
    res = BigPictureAperiodicCoreAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_big_picture)


_POST598_WORKBENCH_REGISTRY = CliCommandRegistry(
    specs=(
        SubcommandSpec(
            name="baby-a-shortrun",
            help_text="Run post-#598 Baby Problem A collective h_min=2 short-run carry, #599 unit compression, & #596/#597 conservation probe",
            args=(
                ArgSpec(("--windows",), {"type": str, "default": "3,4,6", "help": "Comma-separated collective window sizes (default 3,4,6)"}),
                ArgSpec(("--max-steps",), {"type": int, "default": 220, "help": "Max strict-ballot steps per benchmark orbit (default 220)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_baby_a,
        ),
        SubcommandSpec(
            name="baby-b-offbackbone",
            help_text="Run post-#598 Baby Problem B O(B*m) rank-position DP & physical twin-difference off-backbone halo probe up to B=128+",
            args=(
                ArgSpec(("--delta",), {"type": float, "default": 0.06, "help": "Linear window ratio delta = k/B (default 0.06)"}),
                ArgSpec(("--scales",), {"type": str, "default": "24,40,64,96,128", "help": "Comma-separated large-B scales (default 24,40,64,96,128)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_baby_b,
        ),
        SubcommandSpec(
            name="baby-c-multisplit",
            help_text="Run post-#598 Baby Problem C simultaneous m>=3 interior MITM locks & s>=4 integer Hasse-Schmidt jet probe",
            args=(
                ArgSpec(("--cuts",), {"type": int, "default": 3, "help": "Number of interior MITM cuts m >= 3 (default 3)"}),
                ArgSpec(("--jet-order",), {"type": int, "default": 4, "help": "Hasse-Schmidt jet multiplicity s >= 4 (default 4)"}),
                ArgSpec(("--max-degree",), {"type": int, "default": 4, "help": "Polynomial max degree (default 4)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_baby_c,
        ),
        SubcommandSpec(
            name="big-picture-core",
            help_text="Run unified post-#598/#599 Big-Picture Aperiodic Collatz Core synthesiser across C_L^{aper} and Baby Problems A-C",
            args=(
                ArgSpec(("--shells",), {"type": str, "default": "8,10", "help": "Comma-separated shell bit-depths B (default 8,10)"}),
                ArgSpec(("--delta",), {"type": float, "default": 0.06, "help": "Window ratio delta = k/B for Baby B summary (default 0.06)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_big_picture,
        ),
    ),
    dest_attr="lab_command",
)


def register_lab_post598_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register post-#598/#599 OOP workbench subcommands via `CliCommandRegistry`."""
    _POST598_WORKBENCH_REGISTRY.register_all(lab_sub)


def dispatch_lab_post598_command(args: argparse.Namespace) -> bool:
    """Dispatch post-#598/#599 OOP workbench subcommands in `O(1)` via `CliCommandRegistry`."""
    return _POST598_WORKBENCH_REGISTRY.dispatch(args)


# APAF Bioinformatics | cli_lab_post598.py | Approved | 2026-12-20
