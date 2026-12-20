"""Declarative loop-free CLI handlers for the Adelic Pruned-Tree OOP subsystem."""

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
from .wall1_lab.adelic_tree_base import (
    AdelicTreeCancellationConfig,
    AdelicTreeScanConfig,
    AdelicTreeTechniqueConfig,
)
from .wall1_lab.adelic_tree_probes import (
    AdelicPrunedTreeSynthesisAnalyzer,
    AdelicTreeCancellationAnalyzer,
    AdelicTreeGeometryConfig,
    AdelicTreeScannerAnalyzer,
    DynamicalTreeSubspaceAnalyzer,
    TreeBranchingHarmonicAnalyzer,
)
from .wall1_lab.adelic_tree_techniques import AdelicTreeTechniqueAnalyzer
from .wall1_lab.adelic_tree_profinite_and_dual3 import (
    AdelicTreeProfiniteAnalyzer,
    AdelicTreeProfiniteConfig,
)
from .wall1_lab.adelic_tree_real_mellin_and_cross_adelic import (
    AdelicTreeRealMellinAnalyzer,
    AdelicTreeRealMellinConfig,
)
from .wall1_lab.adelic_tree_tilt_and_bidir_bl import AdelicTreeFrontierAnalyzer, AdelicTreeFrontierConfig
from .wall1_lab.adelic_tree_z3_profinite import (
    AdelicTreeZ3ProfiniteAnalyzer,
    AdelicTreeZ3ProfiniteConfig,
)
from .wall1_lab.adelic_tree_excision_laplace import (
    AdelicTreeExcisionLaplaceAnalyzer,
    AdelicTreeExcisionLaplaceConfig,
)

_TABLE = AsciiTable()
_EMITTER = CliOutputEmitter()


def _print_harmonic(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    reentry: Dict[str, object] = metrics["multi_streak_reentry"]  # type: ignore[assignment]
    print(
        "=== Adelic Pruned-Tree Direction 1: Tree-Branching Harmonic Analysis "
        f"(verdict={payload['verdict']}, exact_viols={metrics['exact_viols']}) ==="
    )
    print(f"Coupled projections: {', '.join(metrics['coupled_projections'])}")  # type: ignore[arg-type]
    print("\n[1] Pruned-Fork Differential Transfer:")
    print(
        _tbl(
            ("L", "leaves", "free_steps", "free_max_e", "dft_err", "coord_v", "fork_v"),
            (
                "horizon_l",
                "leaf_count",
                "pure_free_step_count",
                "pure_free_max_odd_energy",
                "max_dft_cross_check_err",
                "coord_viols",
                "fork_viols",
            ),
            metrics["horizon_results"],  # type: ignore[arg-type]
        )
    )
    print(f"\n[2] DE-0257 Multi-Streak Re-Entry Orbit Graph (h_quiet={reentry['h_quiet']}):")
    print(
        _tbl(
            ("B", "k", "n_r", "max_q", "mean_q", "mean_loud", "mean_mu/U2", "max_mu/U2"),
            (
                "B",
                "k_eff",
                "n_odd_r",
                "max_quiet_streaks",
                "mean_quiet_streaks",
                "mean_loud_gaps",
                "mean_signed_over_u2",
                "max_signed_over_u2",
            ),
            reentry["scale_rows"],  # type: ignore[arg-type]
        )
    )


def _handle_harmonic(ns: argparse.Namespace) -> None:
    horizons = parse_int_csv(str(ns.horizons))
    p_bits = parse_int_csv(str(ns.pascal_bits))
    cfg = AdelicTreeGeometryConfig(
        horizons=horizons if horizons else (10, 12),
        pascal_bits=p_bits if p_bits else (24, 40, 64),
        h_quiet=int(ns.h_quiet),
    )
    res = TreeBranchingHarmonicAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_harmonic)


def _print_subspace(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(
        "=== Adelic Pruned-Tree Direction 2: Dynamical / Tree-Coupled Subspace Theory "
        f"(verdict={payload['verdict']}, exact_viols={metrics['exact_viols']}) ==="
    )
    print(f"Coupled projections: {', '.join(metrics['coupled_projections'])}")  # type: ignore[arg-type]

    def _print_h(h_row: Dict[str, object]) -> None:
        sib: Dict[str, object] = h_row["sibling_prefix_elimination"]  # type: ignore[assignment]
        lock: Dict[str, object] = h_row["multi_cut_lock"]  # type: ignore[assignment]
        print(
            f"\n[L={h_row['horizon_l']}] leaves={h_row['leaf_count']}, "
            f"coord_viols={h_row['coord_viols']}, sib_viols={sib['exact_viols']} | "
            f"two-cut({lock['cut_t1']},{lock['cut_t2']}) colls={lock['collision_count']}, "
            f"hmin2_frac={lock['hmin2_fraction']}"
        )
        print(
            _tbl(
                ("map", "t_cut", "rows", "cols", "rk_Q", "rk_F101", "deficit", "backend"),
                (
                    "label",
                    "cut_depth_t",
                    "sibling_rows",
                    "cols",
                    "rank_q",
                    "rank_f101",
                    "rank_deficit",
                    "backend",
                ),
                h_row["coupled_rank_rows"],  # type: ignore[arg-type]
            )
        )

    _ = tuple(map(_print_h, metrics["horizon_results"]))  # type: ignore[arg-type]


def _handle_subspace(ns: argparse.Namespace) -> None:
    horizons = parse_int_csv(str(ns.horizons))
    cfg = AdelicTreeGeometryConfig(
        horizons=horizons if horizons else (10, 12),
        max_steps=int(ns.max_steps),
    )
    res = DynamicalTreeSubspaceAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_subspace)


def _print_synthesis(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(
        "=== Adelic Pruned-Tree Unified Synthesis "
        f"(verdict={payload['verdict']}, exact_viols={metrics['exact_viols']}, "
        f"closed={metrics['collatz_conjecture_closed']}) ==="
    )
    print(
        f"Violations: coord={metrics['coordinate_viols']}, "
        f"projections={metrics['projection_viols']}, couplers={metrics['coupler_viols']}"
    )
    print("\n[1] Four Projection Shadows:")
    print(
        _tbl(
            ("projection", "L", "a", "c", "viols"),
            ("projection_name", "horizon_l", "a_val", "c_val", "exact_viols"),
            metrics["projection_shadows"],  # type: ignore[arg-type]
        )
    )
    harm: Dict[str, object] = metrics["harmonic_summary"]  # type: ignore[assignment]
    sub: Dict[str, object] = metrics["subspace_summary"]  # type: ignore[assignment]
    print(
        f"\n[2] Coupler Summaries: harmonic_viols={harm['exact_viols']}, "
        f"subspace_viols={sub['exact_viols']}"
    )


def _handle_synthesis(ns: argparse.Namespace) -> None:
    horizons = parse_int_csv(str(ns.horizons))
    p_bits = parse_int_csv(str(ns.pascal_bits))
    cfg = AdelicTreeGeometryConfig(
        horizons=horizons if horizons else (10, 12),
        pascal_bits=p_bits if p_bits else (24, 40),
        h_quiet=int(ns.h_quiet),
        max_steps=int(ns.max_steps),
    )
    res = AdelicPrunedTreeSynthesisAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_synthesis)


def _print_scan(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    funnel: Dict[str, object] = metrics["funnel_summary"]  # type: ignore[assignment]
    print(
        "=== Adelic Pruned-Tree Automated Systematic Scanner "
        f"(mode={metrics['mode']}, verdict={payload['verdict']}, "
        f"exact_viols={metrics['exact_viols']}, closed={metrics['collatz_conjecture_closed']}) ==="
    )
    print(
        f"Funnel summary: total={funnel['total']}, survived={funnel['survived']}, "
        f"killed_mirage={funnel['killed_mirage']}, "
        f"killed_foil_symmetric={funnel['killed_foil_symmetric']}, "
        f"diagnostic_only={funnel['diagnostic_only']}"
    )
    print("\n[1] Screened Findings:")
    print(
        _tbl(
            ("finding_id", "scanner", "status", "persists", "foil_sep", "viols"),
            (
                "finding_id",
                "scanner_name",
                "status",
                "persists_across_horizons",
                "separates_3x_plus_1_from_foils",
                "exact_viols",
            ),
            funnel["screened_findings"],  # type: ignore[arg-type]
        )
    )

    def _print_comp(rep: Dict[str, object]) -> None:
        sc_name = str(rep["scanner_name"])
        sc_m: Dict[str, object] = rep["metrics"]  # type: ignore[assignment]
        if sc_name == "pruned_fork_phase_cancellation":
            print("\n[2] Pruned-Fork Signed Phase Ratios (3x+1):")
            print(
                _tbl(
                    ("L", "total_ratio", "intra_ratio", "inter_ratio", "viols"),
                    ("horizon_l", "mean_total_ratio", "mean_intra_ratio", "mean_inter_ratio", "exact_viols"),
                    sc_m["pos_horizon_rows"],  # type: ignore[arg-type]
                )
            )
        elif sc_name == "differential_tree_diff":
            print("\n[3] Word-Aligned 3x+1 / 3x-1 Reflection Law:")
            print(
                _tbl(
                    ("L", "vertices", "viols"),
                    ("horizon_l", "vertices_checked", "exact_viols"),
                    sc_m["reflection_rows"],  # type: ignore[arg-type]
                )
            )
        elif sc_name == "all_cuts_adelic_syzygy":
            print("\n[4] All-Cuts Non-Tautological Syzygy Scan:")
            print(
                _tbl(
                    ("L", "cuts", "pos_A_def", "pos_B_def", "neg_B_def", "viols"),
                    (
                        "horizon_l",
                        "cuts_scanned",
                        "pos_mat_a_deficit_cuts",
                        "pos_mat_b_deficit_cuts",
                        "neg_mat_b_deficit_cuts",
                        "exact_viols",
                    ),
                    sc_m["horizon_rows"],  # type: ignore[arg-type]
                )
            )
        elif sc_name == "deep_corridor_tree_walker":
            print(
                f"\n[5] Deep Corridor Beam Walk (L={sc_m['corridor_horizon']}, beam={sc_m['beam_width']}):"
            )
            print(
                _tbl(
                    ("map", "low_z_min", "per_top8", "high_z_dist", "tight_min_z", "viols"),
                    (
                        "label",
                        "low_z_min",
                        "low_z_per_top8",
                        "high_z_min_dist",
                        "tight_margin_min_z",
                        "exact_viols",
                    ),
                    sc_m["map_summaries"],  # type: ignore[arg-type]
                )
            )

    _ = tuple(map(_print_comp, metrics["scanner_reports"]))  # type: ignore[arg-type]


def _handle_scan(ns: argparse.Namespace) -> None:
    horizons = parse_int_csv(str(ns.horizons))
    cfg = AdelicTreeScanConfig(
        horizons=horizons if horizons else (8, 10, 12),
        corridor_horizon=int(ns.corridor_horizon),
        beam_width=int(ns.beam_width),
        mode=str(ns.mode),
    )
    res = AdelicTreeScannerAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_scan)


def _print_cancel(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    funnel: Dict[str, object] = metrics["funnel_summary"]  # type: ignore[assignment]
    print(
        "=== Adelic Pruned-Tree Algebraic Cancellation Hunter "
        f"(mode={metrics['mode']}, verdict={payload['verdict']}, "
        f"exact_viols={metrics['exact_viols']}, closed={metrics['collatz_conjecture_closed']}) ==="
    )
    print(
        "\n[1] 6-Stage Cancellation Screening Funnel: "
        f"total={funnel['total']}, survived={funnel['survived']}, "
        f"killed_tautology={funnel['killed_tautology']}, "
        f"killed_mirage={funnel['killed_mirage']}, "
        f"killed_foil_symmetric={funnel['killed_foil_symmetric']}, "
        f"diagnostic_only={funnel['diagnostic_only']}"
    )
    print(
        _tbl(
            ("candidate_id", "target_wall", "status", "taut", "viols", "sep_aper", "null_ok"),
            (
                "candidate_id",
                "target_wall",
                "status",
                "is_tautological",
                "exact_viols",
                "separates_aperiodic_foils",
                "beats_random_null",
            ),
            funnel["screened_candidates"],  # type: ignore[arg-type]
        )
    )

    def _print_finder(rep: Dict[str, object]) -> None:
        fname = str(rep["finder_name"])
        fm: Dict[str, object] = rep["metrics"]  # type: ignore[assignment]
        if fname == "sibling_fork_commutator":
            print("\n[2] Sibling-Fork Commutator & c mod 4 Crossing (3x+1):")
            print(
                _tbl(
                    ("L", "nodes", "cross_frac", "aper_lowz_v2", "cross_v", "elim_v"),
                    (
                        "horizon_l",
                        "nodes_checked",
                        "cross_frac",
                        "aper_low_z_mean_v2_shift",
                        "cross_viols",
                        "elim_viols",
                    ),
                    fm["pos_rows"],  # type: ignore[arg-type]
                )
            )
        elif fname == "dual_cyclotomic_twisted_tree":
            print("\n[3] Dual Cyclotomic P_L vs P_{L,alt} & DE-0267 Boundary Spike:")
            print(
                _tbl(
                    ("L", "free", "alt_sum", "xm1_D", "r_spk", "|nu_spk|", "|nu_alt_spk|", "viols"),
                    (
                        "horizon_l",
                        "is_free",
                        "alt_sum",
                        "xm1_mult_Delta",
                        "r_spike",
                        "nu_spike_abs",
                        "nu_alt_spike_abs",
                        "viol",
                    ),
                    fm["depth_rows"],  # type: ignore[arg-type]
                )
            )
        elif fname == "signed_inter_motif_window":
            print("\n[4] Signed Inter-Motif Pairing vs DE-0219 Unsigned Bulk (3x+1):")
            print(
                _tbl(
                    ("L", "B", "main", "uns/main", "im/main", "null/main", "r1_s0s1"),
                    (
                        "horizon_l",
                        "b_win",
                        "main",
                        "unsigned_over_main",
                        "exact_im_over_main",
                        "null_signed_over_main",
                        "low_r1_s0_s1_ratio",
                    ),
                    fm["pos_pruned_rows"],  # type: ignore[arg-type]
                )
            )
        elif fname == "aperiodic_sibling_elimination":
            print("\n[5] Aperiodic Sibling Elimination & Deep Corridor Walk:")
            print(
                _tbl(
                    ("map", "L", "beam", "min_aper_z", "h_min", "r<=2_frac", "max_r2_stk", "viols"),
                    (
                        "label",
                        "corridor_horizon",
                        "beam_width",
                        "min_aper_z",
                        "h_min",
                        "r_le_2_frac",
                        "max_r_le_2_streak",
                        "exact_viols",
                    ),
                    fm["beam_rows"],  # type: ignore[arg-type]
                )
            )

    _ = tuple(map(_print_finder, metrics["finder_reports"]))  # type: ignore[arg-type]


def _handle_cancel(ns: argparse.Namespace) -> None:
    horizons = parse_int_csv(str(ns.horizons))
    cfg = AdelicTreeCancellationConfig(
        horizons=horizons if horizons else (8, 10, 12, 14),
        corridor_horizon=int(ns.corridor_horizon),
        beam_width=int(ns.beam_width),
        mode=str(ns.mode),
    )
    res = AdelicTreeCancellationAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_cancel)


def _print_techniques(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    funnel: Dict[str, object] = metrics["funnel_summary"]  # type: ignore[assignment]
    print(f"Adelic Pruned-Tree Techniques (`mode={metrics['mode']}`)")
    print(
        f"exact_viols={metrics['exact_viols']} | "
        f"collatz_conjecture_closed={metrics['collatz_conjecture_closed']}"
    )
    print(
        f"Funnel: total={funnel['total']} survived={funnel['survived']} "
        f"killed_tautology={funnel['killed_tautology']} killed_mirage={funnel['killed_mirage']} "
        f"killed_foil_symmetric={funnel['killed_foil_symmetric']} "
        f"diagnostic_only={funnel['diagnostic_only']}"
    )
    cands = funnel.get("screened_candidates", ())
    if cands:
        print(
            _tbl(
                ("candidate_id", "status", "viols", "persists", "sep_foils", "beats_null"),
                ("candidate_id", "status", "exact_viols", "persists_across_horizons", "separates_aperiodic_foils", "beats_random_null"),
                cands,  # type: ignore[arg-type]
            )
        )


def _handle_techniques(ns: argparse.Namespace) -> None:
    horizons = tuple(parse_int_csv(str(ns.horizons)))
    dag_horizons = tuple(parse_int_csv(str(ns.dag_horizons)))
    cfg = AdelicTreeTechniqueConfig(
        horizons=horizons if horizons else (8, 10, 12, 14),
        dag_horizons=dag_horizons if dag_horizons else (12, 24, 40, 80, 120),
        corridor_horizon=int(ns.corridor_horizon),
        beam_width=int(ns.beam_width),
        mode=str(ns.mode),
    )
    res = AdelicTreeTechniqueAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_techniques)


def _print_frontier(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    funnel: Dict[str, object] = metrics["funnel_summary"]  # type: ignore[assignment]
    print(f"Adelic Pruned-Tree Frontier (`mode={metrics['mode']}`)")
    print(
        f"exact_viols={metrics['exact_viols']} | "
        f"collatz_conjecture_closed={metrics['collatz_conjecture_closed']}"
    )
    print(
        f"Funnel: total={funnel['total']} survived={funnel['survived']} "
        f"killed_tautology={funnel['killed_tautology']} killed_mirage={funnel['killed_mirage']} "
        f"killed_foil_symmetric={funnel['killed_foil_symmetric']} "
        f"diagnostic_only={funnel['diagnostic_only']}"
    )
    cands = funnel.get("screened_candidates", ())
    if cands:
        print(
            _tbl(
                ("candidate_id", "status", "viols", "persists", "sep_foils", "beats_null"),
                ("candidate_id", "status", "exact_viols", "persists_across_horizons", "separates_aperiodic_foils", "beats_random_null"),
                cands,  # type: ignore[arg-type]
            )
        )


def _handle_frontier(ns: argparse.Namespace) -> None:
    horizons = tuple(parse_int_csv(str(ns.horizons)))
    dag_horizons = tuple(parse_int_csv(str(ns.dag_horizons)))
    mitm_bits = tuple(parse_int_csv(str(ns.mitm_bits)))
    cfg = AdelicTreeFrontierConfig(
        horizons=horizons if horizons else (8, 10, 12, 14, 16),
        dag_horizons=dag_horizons if dag_horizons else (40, 80, 120, 200, 400, 600),
        corridor_horizon=int(ns.corridor_horizon),
        beam_width=int(ns.beam_width),
        mitm_bits=mitm_bits if mitm_bits else (10, 12),
        mode=str(ns.mode),
    )
    res = AdelicTreeFrontierAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_frontier)


def _print_real_mellin(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    funnel: Dict[str, object] = metrics["funnel_summary"]  # type: ignore[assignment]
    print(f"Adelic Pruned-Tree Real-Mellin & Cross-Adelic (`mode={metrics['mode']}`)")
    print(
        f"exact_viols={metrics['exact_viols']} | "
        f"collatz_conjecture_closed={metrics['collatz_conjecture_closed']}"
    )
    print(
        f"Funnel: total={funnel['total']} survived={funnel['survived']} "
        f"killed_tautology={funnel['killed_tautology']} killed_mirage={funnel['killed_mirage']} "
        f"killed_foil_symmetric={funnel['killed_foil_symmetric']} "
        f"diagnostic_only={funnel['diagnostic_only']}"
    )
    cands = funnel.get("screened_candidates", ())
    if cands:
        print(
            _tbl(
                ("candidate_id", "status", "viols", "persists", "sep_foils", "beats_null"),
                ("candidate_id", "status", "exact_viols", "persists_across_horizons", "separates_aperiodic_foils", "beats_random_null"),
                cands,  # type: ignore[arg-type]
            )
        )


def _handle_real_mellin(ns: argparse.Namespace) -> None:
    horizons = tuple(parse_int_csv(str(ns.horizons)))
    dag_horizons = tuple(parse_int_csv(str(ns.dag_horizons)))
    cfg = AdelicTreeRealMellinConfig(
        horizons=horizons if horizons else (8, 10, 12, 14, 16),
        dag_horizons=dag_horizons if dag_horizons else (20, 40, 80, 120, 200),
        corridor_horizon=int(ns.corridor_horizon),
        beam_width=int(ns.beam_width),
        mode=str(ns.mode),
    )
    res = AdelicTreeRealMellinAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_real_mellin)


def _print_profinite(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    funnel: Dict[str, object] = metrics["funnel_summary"]  # type: ignore[assignment]
    print(f"Adelic Pruned-Tree Odd-Profinite & Dual-3-Adic (`mode={metrics['mode']}`)")
    print(
        f"exact_viols={metrics['exact_viols']} | "
        f"collatz_conjecture_closed={metrics['collatz_conjecture_closed']}"
    )
    print(
        f"Funnel: total={funnel['total']} survived={funnel['survived']} "
        f"killed_tautology={funnel['killed_tautology']} killed_mirage={funnel['killed_mirage']} "
        f"killed_foil_symmetric={funnel['killed_foil_symmetric']} "
        f"diagnostic_only={funnel['diagnostic_only']}"
    )
    cands = funnel.get("screened_candidates", ())
    if cands:
        print(
            _tbl(
                ("candidate_id", "status", "viols", "persists", "sep_foils", "beats_null"),
                ("candidate_id", "status", "exact_viols", "persists_across_horizons", "separates_aperiodic_foils", "beats_random_null"),
                cands,  # type: ignore[arg-type]
            )
        )


def _handle_profinite(ns: argparse.Namespace) -> None:
    horizons = tuple(parse_int_csv(str(ns.horizons)))
    dag_horizons = tuple(parse_int_csv(str(ns.dag_horizons)))
    cfg = AdelicTreeProfiniteConfig(
        horizons=horizons if horizons else (8, 10, 12, 14, 16),
        dag_horizons=dag_horizons if dag_horizons else (20, 40, 80, 120, 160),
        corridor_horizon=int(ns.corridor_horizon),
        beam_width=int(ns.beam_width),
        mode=str(ns.mode),
    )
    res = AdelicTreeProfiniteAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_profinite)


def _print_z3_profinite(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    funnel: Dict[str, object] = metrics["funnel_summary"]  # type: ignore[assignment]
    print(f"Adelic Pruned-Tree z3Output Profinite & Reflection Barrier (`mode={metrics['mode']}`)")
    print(
        f"exact_viols={metrics['exact_viols']} | "
        f"collatz_conjecture_closed={metrics['collatz_conjecture_closed']}"
    )
    print(
        f"Funnel: total={funnel['total']} survived={funnel['survived']} "
        f"killed_tautology={funnel['killed_tautology']} killed_mirage={funnel['killed_mirage']} "
        f"killed_foil_symmetric={funnel['killed_foil_symmetric']} "
        f"diagnostic_only={funnel['diagnostic_only']}"
    )
    cands = funnel.get("screened_candidates", ())
    if cands:
        print(
            _tbl(
                ("candidate_id", "status", "viols", "persists", "sep_foils", "beats_null"),
                ("candidate_id", "status", "exact_viols", "persists_across_horizons", "separates_aperiodic_foils", "beats_random_null"),
                cands,  # type: ignore[arg-type]
            )
        )


def _handle_z3_profinite(ns: argparse.Namespace) -> None:
    horizons = tuple(parse_int_csv(str(ns.horizons)))
    dag_horizons = tuple(parse_int_csv(str(ns.dag_horizons)))
    cfg = AdelicTreeZ3ProfiniteConfig(
        horizons=horizons if horizons else (8, 10, 12, 14),
        dag_horizons=dag_horizons if dag_horizons else (20, 40, 80, 120, 160),
        corridor_horizon=int(ns.corridor_horizon),
        beam_width=int(ns.beam_width),
        mode=str(ns.mode),
    )
    res = AdelicTreeZ3ProfiniteAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_z3_profinite)


def _print_excision_laplace(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    funnel: Dict[str, object] = metrics["funnel_summary"]  # type: ignore[assignment]
    print(f"Adelic Pruned-Tree Excision, Laplace, Malliavin & Subshift (`mode={metrics['mode']}`)")
    print(
        f"exact_viols={metrics['exact_viols']} | "
        f"collatz_conjecture_closed={metrics['collatz_conjecture_closed']}"
    )
    print(
        f"Funnel: total={funnel['total']} survived={funnel['survived']} "
        f"killed_tautology={funnel['killed_tautology']} killed_mirage={funnel['killed_mirage']} "
        f"killed_foil_symmetric={funnel['killed_foil_symmetric']} "
        f"diagnostic_only={funnel['diagnostic_only']}"
    )
    cands = funnel.get("screened_candidates", ())
    if cands:
        print(
            _tbl(
                ("candidate_id", "status", "viols", "persists", "sep_foils", "beats_null"),
                ("candidate_id", "status", "exact_viols", "persists_across_horizons", "separates_aperiodic_foils", "beats_random_null"),
                cands,  # type: ignore[arg-type]
            )
        )


def _handle_excision_laplace(ns: argparse.Namespace) -> None:
    horizons = tuple(parse_int_csv(str(ns.horizons)))
    dag_horizons = tuple(parse_int_csv(str(ns.dag_horizons)))
    cfg = AdelicTreeExcisionLaplaceConfig(
        horizons=horizons if horizons else (8, 10, 12, 14),
        dag_horizons=dag_horizons if dag_horizons else (20, 40, 80, 160, 400),
        mode=str(ns.mode),
    )
    res = AdelicTreeExcisionLaplaceAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_excision_laplace)


_ADELIC_TREE_REGISTRY = CliCommandRegistry(
    specs=(
        SubcommandSpec(
            name="adelic-tree-harmonic",
            help_text="Run Adelic Pruned-Tree Direction 1 (Pascal light-cone + pruned-fork branching, DE-0257 re-entry)",
            args=(
                ArgSpec(("--horizons",), {"type": str, "default": "10,12", "help": "Comma-separated tree horizons L (default 10,12)"}),
                ArgSpec(("--pascal-bits",), {"type": str, "default": "24,40,64", "help": "Comma-separated Pascal B scales (default 24,40,64)"}),
                ArgSpec(("--h-quiet",), {"type": int, "default": 4, "help": "Quiet-node threshold bits h (default 4)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_harmonic,
        ),
        SubcommandSpec(
            name="adelic-tree-subspace",
            help_text="Run Adelic Pruned-Tree Direction 2 (shared-prefix sibling hyperplanes, Q/F_101 rank, multi-cut locks)",
            args=(
                ArgSpec(("--horizons",), {"type": str, "default": "10,12", "help": "Comma-separated tree horizons L (default 10,12)"}),
                ArgSpec(("--max-steps",), {"type": int, "default": 180, "help": "Max orbit steps for h_min=2 run-pair extraction (default 180)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_subspace,
        ),
        SubcommandSpec(
            name="adelic-tree-synthesis",
            help_text="Run unified Adelic Pruned-Tree synthesis across all 4 projection shadows and both Gate-6 couplers",
            args=(
                ArgSpec(("--horizons",), {"type": str, "default": "10,12", "help": "Comma-separated tree horizons L (default 10,12)"}),
                ArgSpec(("--pascal-bits",), {"type": str, "default": "24,40", "help": "Comma-separated Pascal B scales (default 24,40)"}),
                ArgSpec(("--h-quiet",), {"type": int, "default": 4, "help": "Quiet-node threshold bits h (default 4)"}),
                ArgSpec(("--max-steps",), {"type": int, "default": 180, "help": "Max orbit steps for h_min=2 run-pair extraction (default 180)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_synthesis,
        ),
        SubcommandSpec(
            name="adelic-tree-scan",
            help_text="Run automated 4-scanner Gate-6 Adelic Pruned-Tree scan with 5-stage Kill-and-Bank Funnel",
            args=(
                ArgSpec(("--mode",), {"type": str, "choices": ("all", "fork-phase", "diff", "syzygy", "corridor"), "default": "all", "help": "Scanner selection mode (default all)"}),
                ArgSpec(("--horizons",), {"type": str, "default": "8,10,12", "help": "Comma-separated tree horizons L (default 8,10,12)"}),
                ArgSpec(("--corridor-horizon",), {"type": int, "default": 40, "help": "Deep corridor beam horizon L (default 40)"}),
                ArgSpec(("--beam-width",), {"type": int, "default": 48, "help": "Deep corridor beam width per step (default 48)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_scan,
        ),
        SubcommandSpec(
            name="adelic-tree-cancel",
            help_text="Run 4-finder Gate-6 algebraic cancellation hunter with NonTautologyGuard and 6-stage funnel",
            args=(
                ArgSpec(("--mode",), {"type": str, "choices": ("all", "fork-comm", "cyclotomic", "inter-motif", "sibling-elim"), "default": "all", "help": "Finder selection mode (default all)"}),
                ArgSpec(("--horizons",), {"type": str, "default": "8,10,12,14", "help": "Comma-separated tree horizons L (default 8,10,12,14)"}),
                ArgSpec(("--corridor-horizon",), {"type": int, "default": 60, "help": "Strictly aperiodic deep corridor horizon L (default 60)"}),
                ArgSpec(("--beam-width",), {"type": int, "default": 64, "help": "Strictly aperiodic beam width per step (default 64)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_cancel,
        ),
        SubcommandSpec(
            name="adelic-tree-techniques",
            help_text="Run 4 post-#610/DE-0268 Gate-6 Collatz techniques over AbstractAdelicTree",
            args=(
                ArgSpec(("--mode",), {"type": str, "choices": ("all", "boundary-neut", "signed-kernel", "carry-monoid", "bidir-mitm"), "default": "all", "help": "Technique selection mode (default all)"}),
                ArgSpec(("--horizons",), {"type": str, "default": "8,10,12,14", "help": "Comma-separated exact tree horizons L (default 8,10,12,14)"}),
                ArgSpec(("--dag-horizons",), {"type": str, "default": "12,24,40,80,120", "help": "Comma-separated compressed DAG horizons L (default 12,24,40,80,120)"}),
                ArgSpec(("--corridor-horizon",), {"type": int, "default": 60, "help": "SyracuseRunPairTree corridor horizon L (default 60)"}),
                ArgSpec(("--beam-width",), {"type": int, "default": 48, "help": "SyracuseRunPairTree beam width (default 48)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_techniques,
        ),
        SubcommandSpec(
            name="adelic-tree-frontier",
            help_text="Run 4 Stage-1 Gate-6 frontier engines (tilted measure, hyperuniformity/signed Mellin, bi-directional BL, deep MITM)",
            args=(
                ArgSpec(("--mode",), {"type": str, "choices": ("all", "tilted-measure", "hyperuniformity", "bidir-bl", "deep-mitm"), "default": "all", "help": "Frontier engine selection mode (default all)"}),
                ArgSpec(("--horizons",), {"type": str, "default": "8,10,12,14,16", "help": "Comma-separated exact tree horizons L (default 8,10,12,14,16)"}),
                ArgSpec(("--dag-horizons",), {"type": str, "default": "40,80,120,200,400,600", "help": "Comma-separated compressed DAG horizons L (default 40,80,120,200,400,600)"}),
                ArgSpec(("--corridor-horizon",), {"type": int, "default": 60, "help": "SyracuseRunPairTree corridor horizon L (default 60)"}),
                ArgSpec(("--beam-width",), {"type": int, "default": 48, "help": "SyracuseRunPairTree beam width (default 48)"}),
                ArgSpec(("--mitm-bits",), {"type": str, "default": "10,12", "help": "Comma-separated bit-lengths B for deep MITM phase transition (default 10,12)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_frontier,
        ),
        SubcommandSpec(
            name="adelic-tree-real-mellin",
            help_text="Run 4 Stage-1 Gate-6 real-Mellin wrap & cross-adelic engines over AbstractAdelicTree",
            args=(
                ArgSpec(("--mode",), {"type": str, "choices": ("all", "real-mellin-wrap", "pos-3adic-transfer", "cross-adelic-eq", "aper-macro-jets"), "default": "all", "help": "Engine selection mode (default all)"}),
                ArgSpec(("--horizons",), {"type": str, "default": "8,10,12,14,16", "help": "Comma-separated exact tree horizons L (default 8,10,12,14,16)"}),
                ArgSpec(("--dag-horizons",), {"type": str, "default": "20,40,80,120,200", "help": "Comma-separated compressed DAG horizons L (default 20,40,80,120,200)"}),
                ArgSpec(("--corridor-horizon",), {"type": int, "default": 80, "help": "SyracuseRunPairTree corridor horizon L (default 80)"}),
                ArgSpec(("--beam-width",), {"type": int, "default": 48, "help": "SyracuseRunPairTree beam width (default 48)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_real_mellin,
        ),
        SubcommandSpec(
            name="adelic-tree-profinite",
            help_text="Run 4 Stage-1 Gate-6 odd-profinite, dual 3-adic & future-parity engines over AbstractAdelicTree",
            args=(
                ArgSpec(("--mode",), {"type": str, "choices": ("all", "odd-profinite", "dual-3adic-future", "multistep-mellin-lp", "syracuse-bezout"), "default": "all", "help": "Engine selection mode (default all)"}),
                ArgSpec(("--horizons",), {"type": str, "default": "8,10,12,14,16", "help": "Comma-separated exact tree horizons L (default 8,10,12,14,16)"}),
                ArgSpec(("--dag-horizons",), {"type": str, "default": "20,40,80,120,160", "help": "Comma-separated compressed DAG horizons L (default 20,40,80,120,160)"}),
                ArgSpec(("--corridor-horizon",), {"type": int, "default": 80, "help": "SyracuseRunPairTree corridor horizon L (default 80)"}),
                ArgSpec(("--beam-width",), {"type": int, "default": 48, "help": "SyracuseRunPairTree beam width (default 48)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_profinite,
        ),
        SubcommandSpec(
            name="adelic-tree-z3-profinite",
            help_text="Run 4 Stage-1 Gate-6 z3Output profinite, growing-codim, reflection-barrier & boundary-ejection engines",
            args=(
                ArgSpec(("--mode",), {"type": str, "choices": ("all", "z3-profinite", "growing-codim", "reflection-barrier", "boundary-ejection"), "default": "all", "help": "Engine selection mode (default all)"}),
                ArgSpec(("--horizons",), {"type": str, "default": "8,10,12,14", "help": "Comma-separated exact tree horizons L (default 8,10,12,14)"}),
                ArgSpec(("--dag-horizons",), {"type": str, "default": "20,40,80,120,160", "help": "Comma-separated compressed DAG horizons L (default 20,40,80,120,160)"}),
                ArgSpec(("--corridor-horizon",), {"type": int, "default": 80, "help": "SyracuseRunPairTree corridor horizon L (default 80)"}),
                ArgSpec(("--beam-width",), {"type": int, "default": 48, "help": "SyracuseRunPairTree beam width (default 48)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_z3_profinite,
        ),
        SubcommandSpec(
            name="adelic-tree-excision-laplace",
            help_text="Run 4 Stage-1 Gate-6 prefix-excision, Tree Laplace/split, Malliavin Parseval & subshift phase engines",
            args=(
                ArgSpec(("--mode",), {"type": str, "choices": ("all", "prefix-excision", "laplace-split", "malliavin-parseval", "subshift-phase"), "default": "all", "help": "Engine selection mode (default all)"}),
                ArgSpec(("--horizons",), {"type": str, "default": "8,10,12,14", "help": "Comma-separated exact tree horizons L (default 8,10,12,14)"}),
                ArgSpec(("--dag-horizons",), {"type": str, "default": "20,40,80,160,400", "help": "Comma-separated compressed DAG horizons L (default 20,40,80,160,400)"}),
                ArgSpec(("--json",), {"action": "store_true", "help": "Emit JSON output"}),
            ),
            handler=_handle_excision_laplace,
        ),
    ),
    dest_attr="lab_command",
)


def register_lab_adelic_tree_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register Adelic Pruned-Tree OOP subcommands via `CliCommandRegistry`."""
    _ADELIC_TREE_REGISTRY.register_all(lab_sub)


def dispatch_lab_adelic_tree_command(args: argparse.Namespace) -> bool:
    """Dispatch Adelic Pruned-Tree OOP subcommands in `O(1)` via `CliCommandRegistry`."""
    return _ADELIC_TREE_REGISTRY.dispatch(args)


# APAF Bioinformatics | cli_lab_adelic_tree.py | Approved | 2026-12-20
