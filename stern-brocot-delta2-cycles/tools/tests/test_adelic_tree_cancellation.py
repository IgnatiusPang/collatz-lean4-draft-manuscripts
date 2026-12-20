"""Unit tests for the Adelic Pruned-Tree Algebraic Cancellation Hunter subsystem."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab import (
    AdelicTreeCancellationAnalyzer,
    AdelicTreeCancellationConfig,
    AdelicTreeCancellationProbe,
    AdelicTreeCancellationReport,
    AperiodicSiblingEliminationFinder,
    CancellationCandidate,
    CancellationComponentReport,
    CancellationScreeningFunnel,
    DualCyclotomicTwistedTreeFinder,
    NonTautologyGuard,
    SiblingForkCommutatorFinder,
    SignedInterMotifWindowFinder,
    TreeCancellationFinder,
    TreeScanContext,
)


class TestAdelicTreeCancellation(unittest.TestCase):
    """Verify Gate 6, NonTautologyGuard, 6-stage funnel, 4 finders, and all 5 CLI modes."""

    def test_gate6_rejects_single_projection_finder(self) -> None:
        with self.assertRaises(TypeError):

            class BadSingleFinder(TreeCancellationFinder):  # pylint: disable=unused-variable
                scanner_name = "bad_single_finder"
                coupled_projections = ("pascal_light_cone",)
                _abstract_scanner = False

                def find_cancellations(
                    self,
                    ctx: TreeScanContext,
                    cfg: AdelicTreeCancellationConfig,
                ) -> CancellationComponentReport:
                    _ = (ctx, cfg)
                    return CancellationComponentReport(
                        finder_name="bad_single_finder",
                        coupled_projections=("pascal_light_cone",),
                        exact_viols=0,
                        candidates=(),
                        metrics={},
                    )

    def test_non_tautology_guard_and_six_stage_funnel(self) -> None:
        guard = NonTautologyGuard()
        funnel = CancellationScreeningFunnel()

        taut_cand = CancellationCandidate(
            candidate_id="re_im_reflection_split_demo",
            finder_name="demo",
            coupled_projections=("pascal_light_cone", "ultrametric_cantor_cut"),
            target_wall="parseval_bulk_de0219",
            description="tautology test",
            symbolic_identity="Re + Im = N_+",
            exact_viols=0,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=True,
            separates_aperiodic_foils=True,
            beats_random_null=True,
            quantitative_series=((8.0, 0.5), (10.0, 0.4), (12.0, 0.3)),
            status="SURVIVED_FUNNEL",
            evidence={"tautology_tags": ["re_im_reflection_split_de0263"]},
        )
        is_t, _reason = guard.inspect(taut_cand)
        self.assertTrue(is_t)
        self.assertEqual(funnel.screen_candidate(taut_cand).status, "KILLED_TAUTOLOGY")

        foil_blind = CancellationCandidate(
            candidate_id="foil_blind_demo",
            finder_name="demo",
            coupled_projections=("pascal_light_cone", "archimedean_funnel"),
            target_wall="boundary_spike_de0267",
            description="foil blind test",
            symbolic_identity="x_1 - x_0",
            exact_viols=0,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=True,
            separates_aperiodic_foils=False,
            beats_random_null=True,
            quantitative_series=(),
            status="SURVIVED_FUNNEL",
            evidence={},
        )
        self.assertEqual(funnel.screen_candidate(foil_blind).status, "KILLED_FOIL_SYMMETRIC")

        mirage = CancellationCandidate(
            candidate_id="mirage_demo",
            finder_name="demo",
            coupled_projections=("archimedean_funnel", "ultrametric_cantor_cut"),
            target_wall="regime_b_hmin2_de0254",
            description="mirage test",
            symbolic_identity="small_L_only",
            exact_viols=0,
            is_tautological=False,
            tautology_reason="",
            persists_across_horizons=False,
            separates_aperiodic_foils=True,
            beats_random_null=True,
            quantitative_series=(),
            status="SURVIVED_FUNNEL",
            evidence={},
        )
        self.assertEqual(funnel.screen_candidate(mirage).status, "KILLED_SMALL_L_MIRAGE")

    def test_four_finders_exact_zero_violations(self) -> None:
        cfg = AdelicTreeCancellationConfig(horizons=(6, 8, 10), corridor_horizon=28, beam_width=24)
        ctx = TreeScanContext.build(cfg.to_scan_config())

        r1 = SiblingForkCommutatorFinder().find_cancellations(ctx, cfg)
        r2 = DualCyclotomicTwistedTreeFinder().find_cancellations(ctx, cfg)
        r3 = SignedInterMotifWindowFinder().find_cancellations(ctx, cfg)
        r4 = AperiodicSiblingEliminationFinder().find_cancellations(ctx, cfg)

        tuple(map(lambda r: self.assertEqual(r.exact_viols, 0), (r1, r2, r3, r4)))
        # L=6 is a pure-free depth: verify dual cyclotomic annihilation.
        l6_row = next(filter(lambda row: row["horizon_l"] == 6, r2.metrics["depth_rows"]))  # type: ignore[arg-type]
        self.assertTrue(bool(l6_row["is_free"]))
        self.assertEqual(int(l6_row["alt_sum"]), 0)
        self.assertIn(6, l6_row["div_P"])
        self.assertEqual(len(l6_row["div_Palt"]), 5)
        # Verify NonTautologyGuard blocks the intentional DE-0263 check candidate.
        scr = CancellationScreeningFunnel().screen_all(r3.candidates)
        self.assertEqual(int(scr["killed_tautology"]), 1)
        # Verify all deep beam walks ran with zero congruence violations.
        self.assertGreaterEqual(len(r4.metrics["beam_rows"]), 4)  # type: ignore[arg-type]

    def test_analyzer_gate_spec_and_all_five_cli_modes(self) -> None:
        cfg = AdelicTreeCancellationConfig(horizons=(8, 10), corridor_horizon=24, beam_width=20)
        an = AdelicTreeCancellationAnalyzer(cfg)
        rep = an.analyze()
        self.assertIsInstance(rep, AdelicTreeCancellationReport)
        self.assertEqual(rep.exact_viols, 0)
        self.assertFalse(rep.collatz_conjecture_closed)

        probe = AdelicTreeCancellationProbe()
        res = probe.run(cfg)
        spec = probe.to_gate_idea_spec(res)
        self.assertEqual(spec["idea_name"], "adelic_pruned_tree_algebraic_cancellation_hunter")
        self.assertEqual(int(spec["exact_viols"]), 0)

        modes = ("all", "fork-comm", "cyclotomic", "inter-motif", "sibling-elim")

        def _check_mode(mode_name: str) -> None:
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(
                    [
                        "lab",
                        "adelic-tree-cancel",
                        "--mode",
                        mode_name,
                        "--horizons",
                        "8,10",
                        "--corridor-horizon",
                        "24",
                        "--beam-width",
                        "20",
                        "--json",
                    ]
                )
            self.assertEqual(rc, 0)
            data = json.loads(buf.getvalue())
            self.assertEqual(data["metrics"]["mode"], mode_name)
            self.assertEqual(data["metrics"]["exact_viols"], 0)
            self.assertFalse(data["metrics"]["collatz_conjecture_closed"])

        tuple(map(_check_mode, modes))

        ascii_buf = io.StringIO()
        with contextlib.redirect_stdout(ascii_buf):
            rc_ascii = cli_main(
                [
                    "lab",
                    "adelic-tree-cancel",
                    "--mode",
                    "all",
                    "--horizons",
                    "8,10",
                    "--corridor-horizon",
                    "24",
                    "--beam-width",
                    "20",
                ]
            )
        self.assertEqual(rc_ascii, 0)
        self.assertIn("6-Stage Cancellation Screening Funnel", ascii_buf.getvalue())


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_adelic_tree_cancellation.py | Approved | 2026-12-20
