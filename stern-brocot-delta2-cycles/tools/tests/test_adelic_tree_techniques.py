"""Unit tests for the refactored OOP hierarchies, 4 tree representations, and 4 techniques."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab import (
    AbstractAdelicTree,
    AbstractScreeningFunnel,
    AdelicTreeExcisionLaplaceAnalyzer,
    AdelicTreeExcisionLaplaceConfig,
    AdelicTreeExcisionLaplaceProbe,
    AdelicTreeExcisionLaplaceReport,
    AdelicTreeFrontierAnalyzer,
    AdelicTreeFrontierConfig,
    AdelicTreeFrontierProbe,
    AdelicTreeFrontierReport,
    AdelicTreeOracle,
    AdelicTreeProfiniteAnalyzer,
    AdelicTreeProfiniteConfig,
    AdelicTreeProfiniteProbe,
    AdelicTreeProfiniteReport,
    AdelicTreeRealMellinAnalyzer,
    AdelicTreeRealMellinConfig,
    AdelicTreeRealMellinProbe,
    AdelicTreeRealMellinReport,
    AdelicTreeTechniqueAnalyzer,
    AdelicTreeTechniqueConfig,
    AdelicTreeTechniqueEngine,
    AdelicTreeTechniqueProbe,
    AdelicTreeTechniqueReport,
    AdelicTreeZ3ProfiniteAnalyzer,
    AdelicTreeZ3ProfiniteConfig,
    AdelicTreeZ3ProfiniteProbe,
    AdelicTreeZ3ProfiniteReport,
    AllShellMalliavinParsevalEngine,
    AperiodicCarryMonoidEngine,
    AperiodicMacroBlockAndHighDegJetEngine,
    BaseDomainAnalyzer,
    BidirectionalAdelicMITMTree,
    BidirectionalBugeaudLaurentRunPairEngine,
    BidirectionalTreeEliminationEngine,
    BoundarySliceNeutralisationEngine,
    CancellationScreeningFunnel,
    CandidateScreeningFunnel,
    CriticalTiltedBallotTreeEngine,
    CrossAdelicRationalFreqEngine,
    DeepPhaseTransitionMITMTreeEngine,
    DualThreeAdicFourierAndFutureParityEngine,
    ExactAdelicPrunedTree,
    ExactLinearAlgebraEngine,
    Gate6MultiProjectionOperator,
    GrowingCodimensionAndModulusEngine,
    HyperuniformityAndSignedMellinEngine,
    MultiStepRealMellinAndLpAuditEngine,
    OddProfiniteRationalRayEngine,
    PhaseTransitionBoundaryEjectionEngine,
    PositivityProjected3AdicTransferEngine,
    PrefixExcisionAndSignedBarrierEngine,
    ReflectionFourierBarrierAndSubcriticalTiltEngine,
    RegimeBSubshiftPhaseTransitionEngine,
    SignedWindowKernelCancellationEngine,
    SmoothedRealMellinWrapEngine,
    SymbolicBallotCompletionDAG,
    SyracuseBezoutChainEngine,
    SyracuseRunPairTree,
    TreeLaplaceAndBilinearSplitEngine,
    TreeScanContext,
    Z3OutputOddProfiniteEngine,
    default_adelic_tree_oracle_suite,
)
from collatz_cbr.wall1_lab.fourier_2adic import TwoAdicFourierAnalyzer
from collatz_cbr.wall1_lab.grid2d import BohrSlabAnalyzer
from collatz_cbr.wall1_lab.harmonic_barriers import HarmonicBarrierAnalyzer
from collatz_cbr.wall1_lab.math_primitives import (
    Base3BitOps,
    InformationMetrics,
    Lattice2DReducer,
    TwoAdicSpectrumEngine,
)
from collatz_cbr.wall1_lab.orbit_census import OrbitCensusAnalyzer
from collatz_cbr.wall1_lab.post598_workbench_base import Post598WorkbenchProbe, WorkbenchAnalyzer
from collatz_cbr.wall1_lab.spectral_operators import SpectralOperatorAnalyzer
from collatz_cbr.wall1_lab.three_adic_ops import ThreeAdicAnalyzer


class TestAdelicTreeTechniques(unittest.TestCase):
    """Verify OOP roots, 4 tree representations, oracle suite, 4 techniques, & CLI modes."""

    def test_unified_oop_hierarchies_and_gate6_guard(self) -> None:
        domain_classes = (
            ExactLinearAlgebraEngine,
            TwoAdicSpectrumEngine,
            Lattice2DReducer,
            InformationMetrics,
            Base3BitOps,
            TwoAdicFourierAnalyzer,
            HarmonicBarrierAnalyzer,
            ThreeAdicAnalyzer,
            SpectralOperatorAnalyzer,
            OrbitCensusAnalyzer,
            BohrSlabAnalyzer,
            WorkbenchAnalyzer,
        )
        tuple(map(lambda cls: self.assertTrue(issubclass(cls, BaseDomainAnalyzer)), domain_classes))

        self.assertTrue(issubclass(CandidateScreeningFunnel, AbstractScreeningFunnel))
        self.assertTrue(issubclass(CancellationScreeningFunnel, AbstractScreeningFunnel))
        self.assertTrue(issubclass(AdelicTreeTechniqueEngine, Gate6MultiProjectionOperator))
        self.assertTrue(issubclass(AdelicTreeTechniqueProbe, Post598WorkbenchProbe))
        self.assertIsInstance(AdelicTreeTechniqueAnalyzer(), WorkbenchAnalyzer)

        suite = default_adelic_tree_oracle_suite()
        self.assertEqual(suite.declaration_ids, ("#603", "#604", "#605", "#606", "#607", "#608", "#609", "#610", "#611", "#612", "#613", "#614", "#615"))
        self.assertEqual(suite.run("#612").exact_viols, 0)
        self.assertEqual(suite.run("#613").exact_viols, 0)
        self.assertEqual(suite.run("#615").exact_viols, 0)
        tuple(map(lambda o: self.assertIsInstance(o, AdelicTreeOracle), suite.oracles))

        with self.assertRaises(TypeError):

            class _IllegalSingleTech(AdelicTreeTechniqueEngine):
                technique_name = "bad_single"
                coupled_projections = ("pascal_light_cone",)

                def evaluate(self, ctx: TreeScanContext, cfg: AdelicTreeTechniqueConfig) -> object:  # type: ignore[override]
                    _ = (ctx, cfg)
                    return {}

            _ = _IllegalSingleTech

    def test_four_abstract_adelic_tree_representations(self) -> None:
        tree_classes = (
            ExactAdelicPrunedTree,
            SymbolicBallotCompletionDAG,
            SyracuseRunPairTree,
            BidirectionalAdelicMITMTree,
        )
        tuple(map(lambda cls: self.assertTrue(issubclass(cls, AbstractAdelicTree)), tree_classes))

        exact = ExactAdelicPrunedTree.build(10, a_val=3, c_val=1)
        dag = exact.to_compressed_dag()
        assert isinstance(dag, SymbolicBallotCompletionDAG)
        self.assertEqual(exact.leaf_count, dag.leaf_count)
        self.assertEqual(len(exact.boundary_slice()), dag.layers[10].boundary_count)
        self.assertGreater(len(exact.aperiodic_leaves), 0)
        self.assertGreater(len(exact.edges_at_depth(5)), 0)
        twins = exact.twin_pairs_at_depth(5, max_pairs=8)
        self.assertGreater(len(twins), 0)
        self.assertEqual(exact.boundary_slice(10)[0].coord.odd_steps_m, dag.layers[10].m_min)

        # Verify compressed DAG scales cleanly to L = 120 and full/interior Fourier match L = 10.
        dag120 = SymbolicBallotCompletionDAG.build(120, 3, 1)
        self.assertGreater(dag120.leaf_count, 0)
        cnt120, mean_carry = dag120.exact_weighted_carry_ratio()
        self.assertEqual(cnt120, dag120.leaf_count)
        self.assertGreater(mean_carry, 0.0)
        self.assertLess(mean_carry, 20.0)
        self.assertAlmostEqual(abs(dag120.exact_ballot_fourier(1)), 0.0, places=10)

        # Verify SyracuseRunPairTree corridor & BidirectionalAdelicMITMTree interior locks.
        corr = SyracuseRunPairTree.build_corridor(40, a_val=3, c_val=1, beam_width=24, aperiodic_only=True)
        self.assertGreater(corr.leaf_count, 0)
        self.assertGreater(corr.min_aperiodic_z, 0)

        bidir = BidirectionalAdelicMITMTree.build(10, a_val=3, c_val=1, target_y_max=48, max_bwd_per_level=64)
        locks = bidir.mitm_interior_locks()
        self.assertEqual(len(locks), 3)
        self.assertGreater(max(map(lambda lk: lk.branching_product, locks)), 0)

    def test_four_technique_engines_and_all_five_cli_modes(self) -> None:
        cfg = AdelicTreeTechniqueConfig(
            horizons=(8, 10),
            dag_horizons=(12, 24, 40),
            corridor_horizon=36,
            beam_width=24,
            mode="all",
        )
        ctx = TreeScanContext.build(cfg.to_scan_config())
        engines = (
            BoundarySliceNeutralisationEngine(),
            SignedWindowKernelCancellationEngine(),
            AperiodicCarryMonoidEngine(),
            BidirectionalTreeEliminationEngine(),
        )
        reps = tuple(map(lambda e: e.evaluate(ctx, cfg), engines))
        self.assertEqual(sum(map(lambda r: r.exact_viols, reps)), 0)

        probe_res = AdelicTreeTechniqueAnalyzer(cfg).analyze()
        self.assertIsInstance(probe_res, AdelicTreeTechniqueReport)
        self.assertEqual(probe_res.exact_viols, 0)
        self.assertFalse(probe_res.collatz_conjecture_closed)

        modes = ("all", "boundary-neut", "signed-kernel", "carry-monoid", "bidir-mitm")

        def _check_mode(mode: str) -> None:
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main((
                    "lab", "adelic-tree-techniques",
                    "--mode", mode,
                    "--horizons", "8,10",
                    "--dag-horizons", "12,24",
                    "--corridor-horizon", "30",
                    "--beam-width", "16",
                    "--json",
                ))
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["metrics"]["exact_viols"], 0)
            self.assertFalse(payload["metrics"]["collatz_conjecture_closed"])

        tuple(map(_check_mode, modes))

        buf_ascii = io.StringIO()
        with contextlib.redirect_stdout(buf_ascii):
            rc_ascii = cli_main((
                "lab", "adelic-tree-techniques",
                "--mode", "boundary-neut",
                "--horizons", "8",
                "--dag-horizons", "12,24",
            ))
        self.assertEqual(rc_ascii, 0)
        self.assertIn("Adelic Pruned-Tree Techniques", buf_ascii.getvalue())

    def test_frontier_engines_and_cli_modes(self) -> None:
        cfg = AdelicTreeFrontierConfig(
            horizons=(8, 10, 12),
            dag_horizons=(40, 80),
            corridor_horizon=36,
            beam_width=24,
            mitm_bits=(8, 10),
            mode="all",
        )
        tuple(
            map(
                lambda cls: self.assertTrue(issubclass(cls, AdelicTreeTechniqueEngine)),
                (
                    CriticalTiltedBallotTreeEngine,
                    HyperuniformityAndSignedMellinEngine,
                    BidirectionalBugeaudLaurentRunPairEngine,
                    DeepPhaseTransitionMITMTreeEngine,
                ),
            )
        )
        self.assertTrue(issubclass(AdelicTreeFrontierProbe, Post598WorkbenchProbe))
        self.assertIsInstance(AdelicTreeFrontierAnalyzer(cfg), WorkbenchAnalyzer)

        rep = AdelicTreeFrontierAnalyzer(cfg).analyze()
        self.assertIsInstance(rep, AdelicTreeFrontierReport)
        self.assertEqual(rep.exact_viols, 0)
        self.assertFalse(rep.collatz_conjecture_closed)

        modes = ("all", "tilted-measure", "hyperuniformity", "bidir-bl", "deep-mitm")

        def _check_mode(mode: str) -> None:
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main((
                    "lab", "adelic-tree-frontier",
                    "--mode", mode,
                    "--horizons", "8,10",
                    "--dag-horizons", "40,80",
                    "--corridor-horizon", "32",
                    "--beam-width", "16",
                    "--mitm-bits", "8",
                    "--json",
                ))
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["metrics"]["exact_viols"], 0)
            self.assertFalse(payload["metrics"]["collatz_conjecture_closed"])

        tuple(map(_check_mode, modes))

        buf_ascii = io.StringIO()
        with contextlib.redirect_stdout(buf_ascii):
            rc_ascii = cli_main((
                "lab", "adelic-tree-frontier",
                "--mode", "tilted-measure",
                "--horizons", "8,10",
                "--dag-horizons", "40,80",
            ))
        self.assertEqual(rc_ascii, 0)
        self.assertIn("Adelic Pruned-Tree Frontier", buf_ascii.getvalue())

    def test_real_mellin_engines_and_cli_modes(self) -> None:
        cfg = AdelicTreeRealMellinConfig(
            horizons=(8, 10, 12),
            dag_horizons=(20, 40),
            corridor_horizon=40,
            beam_width=24,
            mode="all",
        )
        tuple(
            map(
                lambda cls: self.assertTrue(issubclass(cls, AdelicTreeTechniqueEngine)),
                (
                    SmoothedRealMellinWrapEngine,
                    PositivityProjected3AdicTransferEngine,
                    CrossAdelicRationalFreqEngine,
                    AperiodicMacroBlockAndHighDegJetEngine,
                ),
            )
        )
        self.assertTrue(issubclass(AdelicTreeRealMellinProbe, Post598WorkbenchProbe))
        self.assertIsInstance(AdelicTreeRealMellinAnalyzer(cfg), WorkbenchAnalyzer)

        rep = AdelicTreeRealMellinAnalyzer(cfg).analyze()
        self.assertIsInstance(rep, AdelicTreeRealMellinReport)
        self.assertEqual(rep.exact_viols, 0)
        self.assertFalse(rep.collatz_conjecture_closed)

        modes = ("all", "real-mellin-wrap", "pos-3adic-transfer", "cross-adelic-eq", "aper-macro-jets")

        def _check_mode(mode: str) -> None:
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main((
                    "lab", "adelic-tree-real-mellin",
                    "--mode", mode,
                    "--horizons", "8,10",
                    "--dag-horizons", "20,40",
                    "--corridor-horizon", "40",
                    "--beam-width", "16",
                    "--json",
                ))
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["metrics"]["exact_viols"], 0)
            self.assertFalse(payload["metrics"]["collatz_conjecture_closed"])

        tuple(map(_check_mode, modes))

        buf_ascii = io.StringIO()
        with contextlib.redirect_stdout(buf_ascii):
            rc_ascii = cli_main((
                "lab", "adelic-tree-real-mellin",
                "--mode", "cross-adelic-eq",
                "--horizons", "8,10",
                "--dag-horizons", "20,40",
            ))
        self.assertEqual(rc_ascii, 0)
        self.assertIn("Adelic Pruned-Tree Real-Mellin", buf_ascii.getvalue())

    def test_profinite_engines_and_cli_modes(self) -> None:
        cfg = AdelicTreeProfiniteConfig(
            horizons=(8, 10, 12),
            dag_horizons=(20, 40),
            corridor_horizon=40,
            beam_width=24,
            mode="all",
        )
        tuple(
            map(
                lambda cls: self.assertTrue(issubclass(cls, AdelicTreeTechniqueEngine)),
                (
                    OddProfiniteRationalRayEngine,
                    DualThreeAdicFourierAndFutureParityEngine,
                    MultiStepRealMellinAndLpAuditEngine,
                    SyracuseBezoutChainEngine,
                ),
            )
        )
        self.assertTrue(issubclass(AdelicTreeProfiniteProbe, Post598WorkbenchProbe))
        self.assertIsInstance(AdelicTreeProfiniteAnalyzer(cfg), WorkbenchAnalyzer)

        rep = AdelicTreeProfiniteAnalyzer(cfg).analyze()
        self.assertIsInstance(rep, AdelicTreeProfiniteReport)
        self.assertEqual(rep.exact_viols, 0)
        self.assertFalse(rep.collatz_conjecture_closed)
        by_name = dict(map(lambda r: (str(r["finder_name"]), r), rep.engine_reports))
        dual_m = by_name["dual_three_adic_fourier_and_future_parity"]["metrics"]  # type: ignore[index]
        self.assertLess(float(dual_m["dp3_max_err"]), 1e-11)  # type: ignore[index]
        self.assertLess(float(dual_m["lift_dp_max_err"]), 1e-11)  # type: ignore[index]
        self.assertEqual(int(dual_m["refl_viols"]), 0)  # type: ignore[index]
        self.assertEqual(int(dual_m["lift_viols"]), 0)  # type: ignore[index]
        by_cid = dict(map(lambda c: (str(c["candidate_id"]), c), rep.funnel_summary["screened_candidates"]))  # type: ignore[index]
        self.assertNotEqual(by_cid["multistep_real_mellin_d4_cancel"]["status"], "SURVIVED")  # type: ignore[index]
        self.assertNotEqual(by_cid["syracuse_bezout_radical_renewal"]["status"], "SURVIVED")  # type: ignore[index]

        modes = ("all", "odd-profinite", "dual-3adic-future", "multistep-mellin-lp", "syracuse-bezout")

        def _check_mode(mode: str) -> None:
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main((
                    "lab", "adelic-tree-profinite",
                    "--mode", mode,
                    "--horizons", "8,10,12",
                    "--dag-horizons", "20,40",
                    "--corridor-horizon", "40",
                    "--beam-width", "16",
                    "--json",
                ))
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["metrics"]["exact_viols"], 0)
            self.assertFalse(payload["metrics"]["collatz_conjecture_closed"])

        tuple(map(_check_mode, modes))

        buf_ascii = io.StringIO()
        with contextlib.redirect_stdout(buf_ascii):
            rc_ascii = cli_main((
                "lab", "adelic-tree-profinite",
                "--mode", "odd-profinite",
                "--horizons", "8,10",
                "--dag-horizons", "20,40",
            ))
        self.assertEqual(rc_ascii, 0)
        self.assertIn("Adelic Pruned-Tree Odd-Profinite", buf_ascii.getvalue())

    def test_z3_profinite_engines_and_cli_modes(self) -> None:
        suite = default_adelic_tree_oracle_suite()
        self.assertIn("#614", suite.declaration_ids)
        rep_oracle = suite.run("#614")
        self.assertEqual(rep_oracle.exact_viols, 0)

        cfg = AdelicTreeZ3ProfiniteConfig(
            horizons=(8, 10),
            dag_horizons=(20, 40),
            corridor_horizon=40,
            beam_width=16,
            mode="all",
        )
        tuple(
            map(
                lambda cls: self.assertTrue(issubclass(cls, AdelicTreeTechniqueEngine)),
                (
                    Z3OutputOddProfiniteEngine,
                    GrowingCodimensionAndModulusEngine,
                    ReflectionFourierBarrierAndSubcriticalTiltEngine,
                    PhaseTransitionBoundaryEjectionEngine,
                ),
            )
        )
        self.assertTrue(issubclass(AdelicTreeZ3ProfiniteProbe, Post598WorkbenchProbe))
        self.assertIsInstance(AdelicTreeZ3ProfiniteAnalyzer(cfg), WorkbenchAnalyzer)

        rep = AdelicTreeZ3ProfiniteAnalyzer(cfg).analyze()
        self.assertIsInstance(rep, AdelicTreeZ3ProfiniteReport)
        self.assertEqual(rep.exact_viols, 0)
        self.assertFalse(rep.collatz_conjecture_closed)

        modes = ("all", "z3-profinite", "growing-codim", "reflection-barrier", "boundary-ejection")

        def _check_mode(mode: str) -> None:
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main((
                    "lab", "adelic-tree-z3-profinite",
                    "--mode", mode,
                    "--horizons", "8,10",
                    "--dag-horizons", "20,40",
                    "--corridor-horizon", "40",
                    "--beam-width", "16",
                    "--json",
                ))
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["metrics"]["exact_viols"], 0)
            self.assertFalse(payload["metrics"]["collatz_conjecture_closed"])

        tuple(map(_check_mode, modes))

        buf_ascii = io.StringIO()
        with contextlib.redirect_stdout(buf_ascii):
            rc_ascii = cli_main((
                "lab", "adelic-tree-z3-profinite",
                "--mode", "z3-profinite",
                "--horizons", "8,10",
                "--dag-horizons", "20,40",
            ))
        self.assertEqual(rc_ascii, 0)
        self.assertIn("Adelic Pruned-Tree z3Output Profinite", buf_ascii.getvalue())

    def test_excision_laplace_engines_and_cli_modes(self) -> None:
        suite = default_adelic_tree_oracle_suite()
        self.assertIn("#615", suite.declaration_ids)
        rep_oracle = suite.run("#615")
        self.assertEqual(rep_oracle.exact_viols, 0)

        cfg = AdelicTreeExcisionLaplaceConfig(
            horizons=(8, 10),
            dag_horizons=(20, 40),
            spike_horizons=(20, 40),
            mode="all",
        )
        tuple(
            map(
                lambda cls: self.assertTrue(issubclass(cls, AdelicTreeTechniqueEngine)),
                (
                    PrefixExcisionAndSignedBarrierEngine,
                    TreeLaplaceAndBilinearSplitEngine,
                    AllShellMalliavinParsevalEngine,
                    RegimeBSubshiftPhaseTransitionEngine,
                ),
            )
        )
        self.assertTrue(issubclass(AdelicTreeExcisionLaplaceProbe, Post598WorkbenchProbe))
        self.assertIsInstance(AdelicTreeExcisionLaplaceAnalyzer(cfg), WorkbenchAnalyzer)

        rep = AdelicTreeExcisionLaplaceAnalyzer(cfg).analyze()
        self.assertIsInstance(rep, AdelicTreeExcisionLaplaceReport)
        self.assertEqual(rep.exact_viols, 0)
        self.assertFalse(rep.collatz_conjecture_closed)

        modes = ("all", "prefix-excision", "laplace-split", "malliavin-parseval", "subshift-phase")

        def _check_mode(mode: str) -> None:
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main((
                    "lab", "adelic-tree-excision-laplace",
                    "--mode", mode,
                    "--horizons", "8,10",
                    "--dag-horizons", "20,40",
                    "--json",
                ))
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["metrics"]["exact_viols"], 0)
            self.assertFalse(payload["metrics"]["collatz_conjecture_closed"])

        tuple(map(_check_mode, modes))

        buf_ascii = io.StringIO()
        with contextlib.redirect_stdout(buf_ascii):
            rc_ascii = cli_main((
                "lab", "adelic-tree-excision-laplace",
                "--mode", "prefix-excision",
                "--horizons", "8,10",
                "--dag-horizons", "20,40",
            ))
        self.assertEqual(rc_ascii, 0)
        self.assertIn("Adelic Pruned-Tree Excision, Laplace, Malliavin & Subshift", buf_ascii.getvalue())


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_adelic_tree_techniques.py | Approved | 2026-12-20
