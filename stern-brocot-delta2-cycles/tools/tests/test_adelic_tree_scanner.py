"""Unit tests for the Adelic Pruned-Tree Automated Systematic Scanner subsystem."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab.adelic_tree_geometry import (
    AdelicPrunedTree,
    AdelicTreeStepEngine,
)
from collatz_cbr.wall1_lab.adelic_tree_base import (
    AdelicTreeScanConfig,
    AdelicTreeScanner,
    CandidateScreeningFunnel,
    ScanComponentReport,
    ScannerFinding,
    TreeScanContext,
)
from collatz_cbr.wall1_lab.adelic_tree_probes import (
    AdelicTreeFullScanReport,
    AdelicTreeScannerAnalyzer,
    AdelicTreeScannerProbe,
)
from collatz_cbr.wall1_lab.adelic_tree_scanners import (
    AllCutsAdelicSyzygyScanner,
    DeepCorridorTreeWalker,
    DifferentialTreeDiffScanner,
    PrunedForkPhaseCancellationScanner,
)
from collatz_cbr.wall1_lab.cascade_bhargava_supercrit_ops import exact_ballot_address_tree
from collatz_cbr.wall1_lab.post598_workbench_base import (
    Post598WorkbenchProbe,
    WorkbenchAnalyzer,
)
from collatz_cbr.wall1_lab.probes import Probe


class TestAdelicTreeScanner(unittest.TestCase):
    """Verify Gate 6 ABC, shared step engine, 4 scanners, 5-stage funnel, and CLI."""

    def test_scanner_oop_hierarchy_and_gate6_single_projection_rejection(self) -> None:
        scanner_classes = (
            PrunedForkPhaseCancellationScanner,
            DifferentialTreeDiffScanner,
            AllCutsAdelicSyzygyScanner,
            DeepCorridorTreeWalker,
        )
        tuple(map(lambda cls: self.assertTrue(issubclass(cls, AdelicTreeScanner)), scanner_classes))
        tuple(
            map(
                lambda cls: self.assertGreaterEqual(len(set(cls.coupled_projections)), 2),
                scanner_classes,
            )
        )
        self.assertTrue(issubclass(AdelicTreeScannerProbe, Post598WorkbenchProbe))
        self.assertTrue(issubclass(AdelicTreeScannerProbe, Probe))
        az = AdelicTreeScannerAnalyzer()
        self.assertIsInstance(az, WorkbenchAnalyzer)
        self.assertIsInstance(az.as_probe(), Post598WorkbenchProbe)

        with self.assertRaises(TypeError):

            class _IllegalSingleProjectionScanner(AdelicTreeScanner):
                scanner_name = "illegal_single"
                coupled_projections = ("pascal_light_cone",)
                _abstract_scanner = False

                def scan(self, ctx: TreeScanContext) -> ScanComponentReport:
                    _ = ctx
                    return ScanComponentReport("illegal_single", ("pascal_light_cone",), 0, (), {})

            _ = _IllegalSingleProjectionScanner

    def test_step_engine_matches_exact_ballot_address_tree(self) -> None:
        engine = AdelicTreeStepEngine(a_val=3, c_val=1)
        root = engine.root_node()
        self.assertEqual(root.coord.depth_t, 0)
        tree10 = AdelicPrunedTree.build(10, a_val=3, c_val=1)
        ref10 = exact_ballot_address_tree(10, 3, 1)
        triples = tuple(
            map(lambda n: (n.coord.z_address, n.coord.x_state, n.coord.odd_steps_m), tree10.leaves)
        )
        self.assertEqual(triples, ref10)
        self.assertEqual(tree10.verify_all_coordinates(), 0)
        lvl5_map = tree10.nodes_by_word_bits(5)
        self.assertEqual(len(lvl5_map), len(tree10.levels[5]))

    def test_all_four_scanners_zero_viols_and_reflection_laws(self) -> None:
        cfg = AdelicTreeScanConfig(
            horizons=(8, 10),
            corridor_horizon=40,
            beam_width=48,
            max_syzygy_rows=16,
        )
        ctx = TreeScanContext.build(cfg)

        r_fork = PrunedForkPhaseCancellationScanner().scan(ctx)
        self.assertEqual(r_fork.exact_viols, 0)
        self.assertGreaterEqual(len(r_fork.findings), 1)

        r_diff = DifferentialTreeDiffScanner().scan(ctx)
        self.assertEqual(r_diff.exact_viols, 0)
        refl_rows = r_diff.metrics["reflection_rows"]
        self.assertEqual(sum(map(lambda r: int(r["exact_viols"]), refl_rows)), 0)

        r_syz = AllCutsAdelicSyzygyScanner().scan(ctx)
        self.assertEqual(r_syz.exact_viols, 0)
        self.assertGreaterEqual(len(r_syz.findings), 2)

        r_corr = DeepCorridorTreeWalker().scan(ctx)
        self.assertEqual(r_corr.exact_viols, 0)
        by_lbl = dict(map(lambda m: (str(m["label"]), m), r_corr.metrics["map_summaries"]))
        # 3x-1 pins small positive cycles (1, 5, 17) while 3x+1 ejects upward.
        self.assertLessEqual(int(by_lbl["3x-1"]["low_z_min"]), 5)
        self.assertGreater(int(by_lbl["3x+1"]["low_z_min"]), int(by_lbl["3x-1"]["low_z_min"]))

    def test_candidate_screening_funnel_kills_mirages_and_foils(self) -> None:
        funnel = CandidateScreeningFunnel(target_threshold=1.0)
        mirage = ScannerFinding(
            finding_id="synthetic_mirage",
            scanner_name="test_scanner",
            coupled_projections=("pascal_light_cone", "archimedean_funnel"),
            description="Single-horizon mirage",
            persists_across_horizons=False,
            separates_3x_plus_1_from_foils=True,
            quantitative_series=((8.0, 0.5), (10.0, 0.9)),
            exact_viols=0,
            status="SURVIVED_FUNNEL",
            evidence={},
        )
        symmetric = ScannerFinding(
            finding_id="synthetic_foil_sym",
            scanner_name="test_scanner",
            coupled_projections=("pascal_light_cone", "archimedean_funnel"),
            description="Foil-symmetric identity",
            persists_across_horizons=True,
            separates_3x_plus_1_from_foils=False,
            quantitative_series=(),
            exact_viols=0,
            status="SURVIVED_FUNNEL",
            evidence={},
        )
        survivor = ScannerFinding(
            finding_id="synthetic_survivor",
            scanner_name="test_scanner",
            coupled_projections=("pascal_light_cone", "archimedean_funnel"),
            description="Persistent foil-separating signal",
            persists_across_horizons=True,
            separates_3x_plus_1_from_foils=True,
            quantitative_series=((10.0, 0.8), (20.0, 0.6), (30.0, 0.4)),
            exact_viols=0,
            status="SURVIVED_FUNNEL",
            evidence={},
        )
        summary = funnel.screen_all((mirage, symmetric, survivor))
        self.assertEqual(summary["total"], 3)
        self.assertEqual(summary["killed_mirage"], 1)
        self.assertEqual(summary["killed_foil_symmetric"], 1)
        self.assertEqual(summary["survived"], 1)

        rep = AdelicTreeScannerAnalyzer(
            AdelicTreeScanConfig(horizons=(8, 10), corridor_horizon=24, beam_width=24)
        ).analyze()
        self.assertIsInstance(rep, AdelicTreeFullScanReport)
        self.assertEqual(rep.exact_viols, 0)
        self.assertFalse(rep.collatz_conjecture_closed)

    def test_adelic_tree_scan_cli_modes_json_and_ascii(self) -> None:
        modes = ("all", "fork-phase", "diff", "syzygy", "corridor")

        def _check_mode(mode_name: str) -> None:
            buf_j = io.StringIO()
            with contextlib.redirect_stdout(buf_j):
                rc_j = cli_main(
                    (
                        "lab",
                        "adelic-tree-scan",
                        "--mode",
                        mode_name,
                        "--horizons",
                        "8,10",
                        "--corridor-horizon",
                        "24",
                        "--beam-width",
                        "24",
                        "--json",
                    )
                )
            self.assertEqual(rc_j, 0)
            payload = json.loads(buf_j.getvalue())
            self.assertEqual(payload["metrics"]["exact_viols"], 0)
            self.assertFalse(payload["metrics"]["collatz_conjecture_closed"])

            buf_a = io.StringIO()
            with contextlib.redirect_stdout(buf_a):
                rc_a = cli_main(
                    (
                        "lab",
                        "adelic-tree-scan",
                        "--mode",
                        mode_name,
                        "--horizons",
                        "8",
                        "--corridor-horizon",
                        "20",
                        "--beam-width",
                        "16",
                    )
                )
            self.assertEqual(rc_a, 0)
            self.assertIn("Adelic Pruned-Tree Automated Systematic Scanner", buf_a.getvalue())

        tuple(map(_check_mode, modes))


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_adelic_tree_scanner.py | Approved | 2026-12-20