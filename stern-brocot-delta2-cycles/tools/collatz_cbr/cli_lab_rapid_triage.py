"""Declarative loop-free CLI handlers for `symbolic-triage` and `rapid-triage`."""

from __future__ import annotations

import argparse
from typing import Dict

from .cli_framework import (
    ArgSpec,
    CliCommandRegistry,
    CliOutputEmitter,
    SubcommandSpec,
    format_dict_table as _tbl,
    parse_int_csv,
)
from .wall1_lab.rapid_triage import RapidTriageAnalyzer, RapidTriageConfig
from .wall1_lab.symbolic_triage import SymbolicTriageAnalyzer, SymbolicTriageConfig

_EMITTER = CliOutputEmitter()


def _print_symbolic_triage(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(
        "=== Surgical SymPy Triage "
        f"(mode={metrics['mode']}, has_sympy={metrics['has_sympy']}, "
        f"exact_viols={metrics['exact_viols']}, closed={metrics['collatz_conjecture_closed']}) ==="
    )
    t_rows = metrics.get("transfer_results", ())
    if t_rows:
        print("\n[1] Transfer-Matrix Resolvents:")
        print(
            _tbl(
                ("family", "dim", "dom_eig", "viols", "charpoly"),
                ("family", "dim", "dominant_eigenvalue", "exact_viols", "charpoly_factored"),
                t_rows,  # type: ignore[arg-type]
            )
        )
    c_res = metrics.get("cyclotomic_result")
    if isinstance(c_res, dict):
        print(
            f"\n[2] Cyclotomic Ray Syzygy (L={c_res['horizon_l']}, deg={c_res['degree_m']}, "
            f"a={c_res['odd_a']}): rank_Q={c_res['rank_q']}, nullity_Q={c_res['nullity_q']}, "
            f"exc_rank_Q={c_res['excised_rank_q']}, exc_nullity_Q={c_res['excised_nullity_q']}, "
            f"foil1a_sep={c_res['foil1a_separated']}, refl_viols={c_res['reflection_viols']}"
        )
    snips = metrics.get("lean_templates", ())
    if snips:
        print(f"\n[3] Lean 4 Candidate Templates Emitted: {len(snips)}")  # type: ignore[arg-type]


def _handle_symbolic_triage(ns: argparse.Namespace) -> None:
    v_vals = parse_int_csv(str(ns.v_range))
    cfg = SymbolicTriageConfig(
        mode=str(ns.mode),
        horizon_l=int(ns.horizon_l),
        odd_a=int(ns.odd_a),
        v_range=tuple(v_vals) if v_vals else (0, 1, 2, 3),
    )
    res = SymbolicTriageAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_symbolic_triage)


def _print_rapid_triage(payload: Dict[str, object]) -> None:
    metrics: Dict[str, object] = payload["metrics"]  # type: ignore[assignment]
    print(
        "=== Rapid Sub-Wall Triage Funnel "
        f"(subwall={metrics['subwall_filter']}, horizons={metrics['horizons']}, "
        f"total={metrics['total_tested']}, survived={metrics['survived_count']}, "
        f"exact_viols={metrics['exact_viols']}, closed={metrics['collatz_conjecture_closed']}) ==="
    )
    print(f"Killed counts: {metrics['killed_counts']}")
    print("\n[1] Scoreboard:")
    print(
        _tbl(
            ("id", "sw", "verdict", "stage", "foil1a_gap", "m_first", "m_last", "trend", "fp"),
            (
                "hypothesis_id",
                "subwall",
                "verdict",
                "stage_killed",
                "foil1a_gap_max",
                "null_margin_first",
                "null_margin_last",
                "slope_trend",
                "champion_false_kills",
            ),
            metrics["scoreboard"],  # type: ignore[arg-type]
        )
    )
    de_batch = str(metrics.get("dead_end_markdown_batch", ""))
    if de_batch:
        print("\n[2] Dead-End Skeleton Batch:\n" + de_batch)


def _handle_rapid_triage(ns: argparse.Namespace) -> None:
    horizons = parse_int_csv(str(ns.horizons))
    cfg = RapidTriageConfig(
        subwall=str(ns.subwall),
        horizons=tuple(horizons) if horizons else (6, 8, 10, 12),
        seed=int(ns.seed),
        emit_de_skeletons=bool(ns.emit_de_skeletons),
        batch=str(ns.batch),
    )
    res = RapidTriageAnalyzer(cfg).as_probe().run(cfg)
    _EMITTER.emit(res.to_dict(), bool(ns.json), _print_rapid_triage)


_REGISTRY = CliCommandRegistry(
    specs=(
        SubcommandSpec(
            name="symbolic-triage",
            help_text="Run surgical SymPy transfer-matrix, cyclotomic-ray, and Lean-template triage",
            args=(
                ArgSpec(
                    ("--mode",),
                    {
                        "choices": ("all", "transfer", "trivariate", "cyclotomic", "lean-emit"),
                        "default": "all",
                    },
                ),
                ArgSpec(("--horizon-l",), {"type": int, "default": 6}),
                ArgSpec(("--odd-a",), {"type": int, "default": 5}),
                ArgSpec(("--v-range",), {"type": str, "default": "0,1,2,3"}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_symbolic_triage,
        ),
        SubcommandSpec(
            name="rapid-triage",
            help_text="Run 3-stage batch triage funnel over Sub-walls A, B, and C",
            args=(
                ArgSpec(("--subwall",), {"choices": ("all", "A", "B", "C"), "default": "all"}),
                ArgSpec(("--batch",), {"choices": ("default", "post615", "all"), "default": "default"}),
                ArgSpec(("--horizons",), {"type": str, "default": "6,8,10,12"}),
                ArgSpec(("--seed",), {"type": int, "default": 42}),
                ArgSpec(("--emit-de-skeletons",), {"action": "store_true"}),
                ArgSpec(("--json",), {"action": "store_true"}),
            ),
            handler=_handle_rapid_triage,
        ),
    ),
    dest_attr="lab_command",
)


def register_lab_rapid_triage_subcommands(lab_sub: argparse._SubParsersAction) -> None:
    """Register `symbolic-triage` and `rapid-triage` subcommands under `cbr.py lab`."""
    _REGISTRY.register_all(lab_sub)


def dispatch_lab_rapid_triage_command(args: argparse.Namespace) -> bool:
    """Dispatch `symbolic-triage` or `rapid-triage`, returning True if handled."""
    return _REGISTRY.dispatch(args)


__all__ = [
    "dispatch_lab_rapid_triage_command",
    "register_lab_rapid_triage_subcommands",
]

# APAF Bioinformatics | cli_lab_rapid_triage.py | Approved | 2026-12-21
