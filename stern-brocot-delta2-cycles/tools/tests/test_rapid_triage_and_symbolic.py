"""Unit tests for memoised tree caches, sub-wall adapters, `symbolic_triage`, and `rapid_triage`."""

from __future__ import annotations

import contextlib
import io
import json
import math
import unittest
from unittest.mock import patch

import collatz_cbr as cbr
from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab import symbolic_triage as sym_triage_mod
from collatz_cbr.wall1_lab.adelic_tree_geometry import ExactAdelicPrunedTree
from collatz_cbr.wall1_lab.adelic_tree_representations import (
    SymbolicBallotCompletionDAG,
    SyracuseRunPairTree,
)
from collatz_cbr.wall1_lab.adelic_tree_subwall_adapters import (
    GlobalCarryGeometryAdapter,
    SignedRayExtractor,
    StratifiedBallotDAG,
)
from collatz_cbr.wall1_lab.rapid_triage import (
    RapidTriageAnalyzer,
    RapidTriageConfig,
    RapidTriageProbe,
    RapidTriageRunner,
    TriageHypothesisSpec,
    TriageMetric,
    TriageVerdict,
    default_subwall_triage_specs,
)
from collatz_cbr.wall1_lab.symbolic_triage import (
    CyclotomicRaySyzygyFinder,
    LeanRationalIdentityEmitter,
    SymbolicTriageAnalyzer,
    SymbolicTriageConfig,
    SymbolicTriageProbe,
    TransferMatrixResolvent,
)


class TestRapidTriageAndSymbolic(unittest.TestCase):
    """Verify memoised tree caching, Sub-wall A/B/C adapters, SymPy triage, & batch funnel."""

    def test_memoised_tree_and_dag_caches(self) -> None:
        ExactAdelicPrunedTree.clear_cache()
        t1 = ExactAdelicPrunedTree.build(8, 3, 1)
        t2 = ExactAdelicPrunedTree.build(8, 3, 1)
        self.assertIs(t1, t2)
        self.assertGreaterEqual(ExactAdelicPrunedTree.cache_info().hits, 1)  # type: ignore[attr-defined]

        SymbolicBallotCompletionDAG.clear_cache()
        d1 = SymbolicBallotCompletionDAG.build(24, 3, 1)
        d2 = SymbolicBallotCompletionDAG.build(24, 3, 1)
        self.assertIs(d1, d2)
        self.assertGreaterEqual(SymbolicBallotCompletionDAG.cache_info().hits, 1)  # type: ignore[attr-defined]

        StratifiedBallotDAG.clear_cache()
        s1 = StratifiedBallotDAG.build(24, 3, 1, max_zero_run_len=2)
        s2 = SymbolicBallotCompletionDAG.build_stratified(24, 3, 1, max_zero_run_len=2)
        self.assertIs(s1, s2)
        self.assertGreaterEqual(StratifiedBallotDAG.cache_info().hits, 1)  # type: ignore[attr-defined]

    def test_subwall_a_stratified_ballot_dag(self) -> None:
        base_dag = SymbolicBallotCompletionDAG.build(14, 3, 1)
        full_strat = StratifiedBallotDAG.build(14, 3, 1)
        self.assertEqual(full_strat.leaf_count, base_dag.leaf_count)
        self.assertEqual(full_strat.hamming_slice_counts(14), base_dag.hamming_slice_counts(14))
        self.assertAlmostEqual(
            full_strat.boundary_slice_fraction(),
            base_dag.boundary_slice_fraction(),
            places=12,
        )
        self.assertEqual(sum(full_strat.count_by_k00().values()), full_strat.leaf_count)

        nu_base = base_dag.exact_ballot_fourier(5)
        nu_strat = full_strat.exact_stratified_fourier(5)
        self.assertAlmostEqual(nu_strat.real, nu_base.real, places=11)
        self.assertAlmostEqual(nu_strat.imag, nu_base.imag, places=11)

        no00_by_k = StratifiedBallotDAG.build(40, 3, 1, max_00_count=0)
        no00_by_r = StratifiedBallotDAG.build(40, 3, 1, max_zero_run_len=1)
        no000 = StratifiedBallotDAG.build(40, 3, 1, max_zero_run_len=2)
        self.assertEqual(no00_by_k.leaf_count, no00_by_r.leaf_count)
        self.assertGreater(no000.leaf_count, no00_by_r.leaf_count)
        self.assertGreater(no000.boundary_slice_fraction(), no00_by_r.boundary_slice_fraction())
        self.assertLess(no00_by_r.boundary_slice_fraction(), 0.05)

        no000_large = StratifiedBallotDAG.build(120, 3, 1, max_zero_run_len=2)
        self.assertGreater(no000_large.leaf_count, 0)
        self.assertGreater(no000_large.boundary_slice_fraction(), 0.0)

    def test_subwall_b_signed_ray_extractor(self) -> None:
        pos_tree = ExactAdelicPrunedTree.build(10, 3, 1)
        pts = SignedRayExtractor.extract(pos_tree, odd_a=5, v_range=(0, 1, 2))
        self.assertEqual(len(pts), 3)
        via_hook = pos_tree.signed_ray_profile(odd_a=5, v_range=(0, 1, 2))
        self.assertEqual(len(via_hook), 3)

        def _check_pt(pt: object) -> None:
            self.assertLess(pt.reflection_err, 1e-12)  # type: ignore[attr-defined]
            self.assertAlmostEqual(pt.pos_re, pt.neg_re, places=12)  # type: ignore[attr-defined]
            self.assertAlmostEqual(pt.pos_im, -pt.neg_im, places=12)  # type: ignore[attr-defined]
            self.assertAlmostEqual(
                pt.imag_asymmetry_gap,  # type: ignore[attr-defined]
                2.0 * pt.pos_im,  # type: ignore[attr-defined]
                places=12,
            )

        tuple(map(_check_pt, pts))

    def test_subwall_c_global_carry_geometry(self) -> None:
        tree = SyracuseRunPairTree.build_corridor(24, a_val=3, c_val=1, beam_width=16)
        rep = GlobalCarryGeometryAdapter.analyse_tree(tree, max_leaves=8)
        rep_hook = tree.global_carry_geometry(max_leaves=8)
        self.assertEqual(rep.exact_viols, 0)
        self.assertEqual(rep_hook.exact_viols, 0)  # type: ignore[attr-defined]
        self.assertGreaterEqual(rep.leaves_audited, 1)
        self.assertTrue(math.isfinite(rep.mean_carry_corr_2_3))
        self.assertGreater(rep.mean_pos_lll_norm, 0.0)
        self.assertGreater(rep.mean_neg_lll_norm, 0.0)
        self.assertGreater(rep.mean_lll_ratio, 0.0)

    def test_symbolic_triage_live_and_no_sympy_fallback(self) -> None:
        res_tm = TransferMatrixResolvent.analyse("no00", k_max=0, n_terms=7)
        self.assertEqual(res_tm.exact_viols, 0)
        self.assertEqual(res_tm.series_counts[:7], (1, 2, 3, 5, 8, 13, 21))
        res_k00 = TransferMatrixResolvent.analyse("k00_stratified", k_max=1, n_terms=6)
        self.assertEqual(res_k00.exact_viols, 0)
        res_m3 = TransferMatrixResolvent.analyse("carry_mod3", k_max=0, n_terms=5)
        self.assertEqual(res_m3.exact_viols, 0)

        cyc = CyclotomicRaySyzygyFinder.analyse(horizon_l=6, odd_a=5, v_range=(0, 1, 2))
        self.assertEqual(cyc.reflection_viols, 0)
        self.assertEqual(cyc.degree_m, 32)
        self.assertEqual(cyc.rank_q + cyc.nullity_q, 3)

        snip_t = LeanRationalIdentityEmitter.emit_transfer_identity(res_tm)
        snip_c = LeanRationalIdentityEmitter.emit_cyclotomic_identity(cyc)
        self.assertIn("def no00_series_prefix", snip_t)
        self.assertIn("cyclotomic_ray_l6_a5", snip_c)

        if sym_triage_mod.HAS_SYMPY:
            self.assertIsNotNone(res_tm.dominant_eigenvalue)
            self.assertAlmostEqual(res_tm.dominant_eigenvalue or 0.0, 1.61803399, places=5)
            self.assertIn("lam", res_tm.charpoly_factored)
            self.assertIn("z", res_tm.resolvent_factored)
            self.assertIn("lam - 2", res_m3.charpoly_factored)

        # Verify graceful fallback when HAS_SYMPY is forced False.
        with patch.object(sym_triage_mod, "HAS_SYMPY", False):
            fb_res = SymbolicTriageProbe().run(SymbolicTriageConfig(mode="all", horizon_l=6, v_range=(0, 1, 2)))
            self.assertFalse(fb_res.metrics["has_sympy"])
            self.assertEqual(fb_res.metrics["exact_viols"], 0)
            self.assertFalse(fb_res.metrics["collatz_conjecture_closed"])

        ana_res = SymbolicTriageAnalyzer(SymbolicTriageConfig(mode="all", horizon_l=6)).run()
        self.assertEqual(ana_res.metrics["exact_viols"], 0)
        self.assertIn("SymbolicTriageAnalyzer", cbr.__all__)

    def test_rapid_triage_runner_and_cli_round_trips(self) -> None:
        specs = default_subwall_triage_specs()
        self.assertEqual(len(specs), 6)
        rep = RapidTriageRunner.run(specs, horizons=(6, 8, 10), subwall_filter="all", seed=42)
        self.assertEqual(rep.exact_viols, 0)
        self.assertFalse(rep.collatz_conjecture_closed)
        self.assertEqual(rep.total_tested, 6)
        self.assertEqual(rep.survived_count + sum(rep.killed_counts.values()), rep.total_tested)

        by_id = dict(map(lambda r: (r.hypothesis_id, r), rep.scoreboard))
        self.assertEqual(by_id["SW-B2"].verdict, TriageVerdict.KILLED_UNSIGNED_PHASE)
        self.assertEqual(by_id["SW-B2"].stage_killed, 0)
        self.assertIn("DE-XXXX", rep.dead_end_markdown_batch)

        # Verify Foil 1a kill branch explicitly.
        sym_spec = TriageHypothesisSpec(
            hypothesis_id="TEST-F1A",
            subwall="B",
            description="Synthetic symmetric foil-1a check",
            preserves_phase=True,
            target_direction="larger",
            eval_fn=lambda lv, _p, _n, _z: TriageMetric(lv, 0.5, 0.5, 0.1, 0.5, {"exact_viols": 0}),
        )
        sym_rep = RapidTriageRunner.run((sym_spec,), horizons=(6, 8))
        self.assertEqual(sym_rep.scoreboard[0].verdict, TriageVerdict.KILLED_FOIL1A)
        self.assertEqual(sym_rep.scoreboard[0].stage_killed, 0)

        p_res = RapidTriageAnalyzer(RapidTriageConfig(subwall="B", horizons=(6, 8))).run()
        self.assertEqual(p_res.metrics["exact_viols"], 0)
        self.assertEqual(p_res.metrics["total_tested"], 2)
        self.assertIsInstance(RapidTriageAnalyzer().as_probe(), RapidTriageProbe)

        buf_sym = io.StringIO()
        with contextlib.redirect_stdout(buf_sym):
            rc_sym = cli_main(["lab", "symbolic-triage", "--mode", "all", "--horizon-l", "6", "--json"])
        self.assertEqual(rc_sym, 0)
        j_sym = json.loads(buf_sym.getvalue())
        self.assertEqual(j_sym["metrics"]["exact_viols"], 0)
        self.assertFalse(j_sym["metrics"]["collatz_conjecture_closed"])

        buf_rap = io.StringIO()
        with contextlib.redirect_stdout(buf_rap):
            rc_rap = cli_main(
                ["lab", "rapid-triage", "--subwall", "all", "--horizons", "6,8,10", "--emit-de-skeletons", "--json"]
            )
        self.assertEqual(rc_rap, 0)
        j_rap = json.loads(buf_rap.getvalue())
        self.assertEqual(j_rap["metrics"]["exact_viols"], 0)
        self.assertFalse(j_rap["metrics"]["collatz_conjecture_closed"])
        self.assertIn("DE-XXXX", j_rap["metrics"]["dead_end_markdown_batch"])

    def test_trivariate_k00_and_post615_four_tracks(self) -> None:
        from collatz_cbr.wall1_lab.post615_rapid_triage_tracks import (
            Post615TracksAnalyzer,
            Post615TracksConfig,
        )

        triv = TransferMatrixResolvent.analyse_trivariate_k00()
        self.assertEqual(triv.exact_viols, 0)
        self.assertGreater(triv.no00_typ_ones_density, triv.critical_slope_log3_2)
        self.assertLess(triv.no000_typ_ones_density, triv.critical_slope_log3_2)
        self.assertGreater(triv.critical_k00_density_rho_star, 0.0)
        self.assertLess(triv.critical_k00_density_rho_star, 0.25)

        cfg = Post615TracksConfig(
            laplace_bs=(4, 6),
            k00_horizons=(24, 40),
            ray_horizons=(7, 8),
            split_bs=(4, 6),
        )
        all_out = Post615TracksAnalyzer(cfg).run_all()
        self.assertEqual(all_out["exact_viols"], 0)
        self.assertFalse(all_out["collatz_conjecture_closed"])
        self.assertIn("Post615TracksAnalyzer", cbr.__all__)

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(
                ["lab", "rapid-triage", "--batch", "post615", "--horizons", "7,8,9", "--json"]
            )
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["metrics"]["batch"], "post615")
        self.assertEqual(parsed["metrics"]["total_tested"], 4)
        self.assertEqual(parsed["metrics"]["exact_viols"], 0)
        self.assertFalse(parsed["metrics"]["collatz_conjecture_closed"])


# APAF Bioinformatics | test_rapid_triage_and_symbolic.py | Approved | 2026-12-21
