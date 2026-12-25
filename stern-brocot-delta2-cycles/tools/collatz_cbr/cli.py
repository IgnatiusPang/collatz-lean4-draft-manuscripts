"""Command-line interface router for the Carry-Ballot-Reciprocity (CBR) Collatz toolset."""

from __future__ import annotations

import argparse
from typing import Optional, Sequence

from .cli_lab_core import dispatch_lab_core_command, register_lab_core_subcommands
from .cli_lab_sprints_a import dispatch_lab_sprint_a_command, register_lab_sprint_a_subcommands
from .cli_lab_sprints_b import dispatch_lab_sprint_b_command, register_lab_sprint_b_subcommands
from .cli_lab_sprints_c import dispatch_lab_sprint_c_command, register_lab_sprint_c_subcommands
from .cli_lab_sprints_d import dispatch_lab_sprint_d_command, register_lab_sprint_d_subcommands
from .cli_lab_sprints_e import dispatch_lab_sprint_e_command, register_lab_sprint_e_subcommands
from .cli_lab_wu_workbench import (
    dispatch_lab_wu_workbench_command,
    register_lab_wu_workbench_subcommands,
)
from .cli_lab_wu_workbench_b import (
    dispatch_lab_wu_workbench_b_command,
    register_lab_wu_workbench_b_subcommands,
)
from .cli_lab_post598 import (
    dispatch_lab_post598_command,
    register_lab_post598_subcommands,
)
from .cli_lab_adelic_tree import (
    dispatch_lab_adelic_tree_command,
    register_lab_adelic_tree_subcommands,
)
from .cli_lab_rapid_triage import (
    dispatch_lab_rapid_triage_command,
    register_lab_rapid_triage_subcommands,
)
from .cli_lab_overnight import (
    dispatch_lab_overnight_command,
    register_lab_overnight_subcommands,
)
from .cli_lab_disjoint_sets import (
    dispatch_lab_disjoint_set_command,
    register_lab_disjoint_set_subcommands,
)
from .cli_lab_disjoint_sets_b import (
    dispatch_lab_disjoint_set_b_command,
    register_lab_disjoint_set_b_subcommands,
)
from .cli_framework import emit_output, format_table, parse_int_csv
from .cli_legacy import dispatch_legacy_command, register_legacy_subcommands


def build_parser() -> argparse.ArgumentParser:
    """Create the argument parser for the CBR CLI."""
    parser = argparse.ArgumentParser(
        prog="cbr.py",
        description="Carry-Ballot-Reciprocity (CBR): easy-to-use Collatz research workbench.",
    )
    sub = parser.add_subparsers(dest="command", required=True)
    register_legacy_subcommands(sub)

    p_lab = sub.add_parser(
        "lab",
        help="Run Layers 5-7 SymPy Wall 1 OOP lab subcommands",
    )
    lab_sub = p_lab.add_subparsers(dest="lab_command", required=True)
    register_lab_core_subcommands(lab_sub)
    register_lab_sprint_a_subcommands(lab_sub)
    register_lab_sprint_b_subcommands(lab_sub)
    register_lab_sprint_c_subcommands(lab_sub)
    register_lab_sprint_d_subcommands(lab_sub)
    register_lab_sprint_e_subcommands(lab_sub)
    register_lab_wu_workbench_subcommands(lab_sub)
    register_lab_wu_workbench_b_subcommands(lab_sub)
    register_lab_post598_subcommands(lab_sub)
    register_lab_adelic_tree_subcommands(lab_sub)
    register_lab_rapid_triage_subcommands(lab_sub)
    register_lab_overnight_subcommands(lab_sub)
    register_lab_disjoint_set_subcommands(lab_sub)
    register_lab_disjoint_set_b_subcommands(lab_sub)
    return parser


def main(argv: Optional[Sequence[str]] = None) -> int:
    """CLI entrypoint."""
    parser = build_parser()
    args = parser.parse_args(argv)

    if dispatch_legacy_command(args):
        return 0
    if args.command == "lab":
        if (
            dispatch_lab_core_command(args)
            or dispatch_lab_sprint_a_command(args)
            or dispatch_lab_sprint_b_command(args)
            or dispatch_lab_sprint_c_command(args)
            or dispatch_lab_sprint_d_command(args)
            or dispatch_lab_sprint_e_command(args)
            or dispatch_lab_wu_workbench_command(args)
            or dispatch_lab_wu_workbench_b_command(args)
            or dispatch_lab_post598_command(args)
            or dispatch_lab_adelic_tree_command(args)
            or dispatch_lab_rapid_triage_command(args)
            or dispatch_lab_overnight_command(args)
            or dispatch_lab_disjoint_set_command(args)
            or dispatch_lab_disjoint_set_b_command(args)
        ):
            return 0
    parser.error(f"Unhandled command: {args.command}")
    return 2


# APAF Bioinformatics | cli.py | Approved | 2026-12-22
