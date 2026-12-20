"""Unit tests for rapid-triage Rounds 7--12 (`round07`--`round12` & OOP consolidation)."""

from __future__ import annotations

import contextlib
import io
import json
import unittest
from unittest.mock import patch

import collatz_cbr as cbr
from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab import symbolic_triage as sym_triage_mod
from collatz_cbr.wall1_lab.adelic_tree_subwall_adapters import StratifiedBallotDAG
from collatz_cbr.wall1_lab.symbolic_triage import TransferMatrixResolvent


class TestRapidTriageRoundsB(unittest.TestCase):
    """Verify Rounds 7--11, Round 12 OOP consolidation, and CLI `--json` round-trips."""

    def test_round07_runlength_transfer_supermartingale(self) -> None:
        from collatz_cbr.wall1_lab.round07_runlength_transfer_supermartingale import (
            RunLengthTransferSupermartingaleAnalyzer,
            RunLengthTransferSupermartingaleConfig,
            runlength_weight_for_word,
            word_runlength_counts,
        )

        self.assertEqual(word_runlength_counts((1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1)), (1, 1, 0, 1, 4, 4))
        rl4 = TransferMatrixResolvent.analyse_four_state_runlength()
        self.assertEqual(rl4.exact_viols, 0)
        self.assertTrue(rl4.pure_z3_cannot_stabilise)
        self.assertTrue(rl4.k00_projection_exact)
        self.assertAlmostEqual(rl4.no000_crit_z2, 0.8173320891, places=7)
        self.assertAlmostEqual(rl4.no0000_z3_1_crit_z2, 0.3906508453, places=7)

        res_no4 = TransferMatrixResolvent.analyse("no0000", k_max=0, n_terms=7)
        self.assertEqual(res_no4.exact_viols, 0)
        self.assertEqual(res_no4.series_counts[:6], (1, 2, 4, 8, 15, 29))

        with patch.object(sym_triage_mod, "HAS_SYMPY", False):
            rl4_fb = TransferMatrixResolvent.analyse_four_state_runlength()
            self.assertFalse(rl4_fb.has_sympy)
            self.assertEqual(rl4_fb.exact_viols, 0)

        dag = StratifiedBallotDAG.build(12, 3, 1, max_zero_run_len=2)
        self.assertEqual(sum(dag.run_length_state_counts().values()), dag.leaf_count)
        nu_w, bd_w, _lz = dag.exact_runlength_weighted_fourier(9, z2=0.70, z3=0.0, z4=0.0)
        u3 = dag.eval_adaptive_u3_runlength(9, z2=0.70, z3=0.0, z4=0.0)
        self.assertLessEqual(abs(nu_w), u3 + 1e-10)
        self.assertLessEqual(u3, 1.0 + 1e-10)
        self.assertGreaterEqual(bd_w, 0.0)
        self.assertAlmostEqual(runlength_weight_for_word((1, 0, 0, 1, 0, 0, 0), z2=0.7, z3=0.4), 0.196, places=12)

        rep = RunLengthTransferSupermartingaleAnalyzer(
            RunLengthTransferSupermartingaleConfig(
                dag_horizons=(20, 40),
                tree_horizons=(7, 8),
                parity_l=10,
                max_orbit_l=120,
                include_deep_foils=True,
            )
        ).run_all()
        self.assertEqual(rep["exact_viols"], 0)
        self.assertEqual(rep["parity_viols"], 0)
        self.assertFalse(rep["collatz_conjecture_closed"])
        self.assertIn("RunLengthTransferSupermartingaleAnalyzer", cbr.__all__)

        buf_s = io.StringIO()
        with contextlib.redirect_stdout(buf_s):
            rc_s = cli_main(["lab", "symbolic-triage", "--mode", "runlength4", "--json"])
        self.assertEqual(rc_s, 0)
        js = json.loads(buf_s.getvalue())
        self.assertEqual(js["metrics"]["exact_viols"], 0)
        self.assertEqual(js["metrics"]["runlength4_result"]["exact_viols"], 0)

        buf_t = io.StringIO()
        with contextlib.redirect_stdout(buf_t):
            rc_t = cli_main(["lab", "rapid-triage", "--batch", "round07", "--horizons", "8,10", "--json"])
        self.assertEqual(rc_t, 0)
        jt = json.loads(buf_t.getvalue())
        self.assertEqual(jt["metrics"]["batch"], "round07")
        self.assertEqual(jt["metrics"]["total_tested"], 3)
        self.assertEqual(jt["metrics"]["exact_viols"], 0)
        self.assertFalse(jt["metrics"]["collatz_conjecture_closed"])

    def test_round08_padic_lte_runpairs(self) -> None:
        from collatz_cbr.wall1_lab import round08_padic_lte_runpairs as r08_mod
        from collatz_cbr.wall1_lab.round08_padic_lte_runpairs import (
            PadicLteRunPairAnalyzer,
            PadicLteRunPairConfig,
            PadicLteSymbolicEngine,
            orbit_padic_runpair_trace,
            vp,
        )

        self.assertEqual(vp(0, 5), 0)
        self.assertEqual(vp(1, 5), 0)
        self.assertEqual(vp(25, 5), 2)
        self.assertEqual(vp(49, 7), 2)
        self.assertEqual(vp(121, 11), 2)
        self.assertEqual(vp(5 * (7 ** 2) * (19 ** 3), 19), 3)

        sym = PadicLteSymbolicEngine.analyse(8)
        self.assertEqual(sym.exact_viols, 0)
        self.assertEqual(sym.lag2_p7_p17_viols, 0)
        self.assertEqual(sym.shift_2l_viols, 0)
        self.assertGreater(sym.foil1a_shift_frac, 0.0)

        with patch.object(r08_mod, "HAS_SYMPY", False):
            sym_fb = PadicLteSymbolicEngine.analyse(8)
            self.assertFalse(sym_fb.has_sympy)
            self.assertEqual(sym_fb.exact_viols, 0)

        tuple(
            map(
                lambda spec: self.assertEqual(
                    orbit_padic_runpair_trace(spec[0], spec[1], spec[2], max_steps=200)["exact_viols"],
                    0,
                ),
                ((3, 1, 27), (3, -1, 11025), (3, 5, 123), (3, 9, 9 * 703)),
            )
        )
        tr_f2 = orbit_padic_runpair_trace(5, 1, 7, max_steps=120)
        self.assertEqual(tr_f2["exact_viols"], 0)
        self.assertTrue(tr_f2["foil2_within_run_broken"])

        rep = PadicLteRunPairAnalyzer(
            PadicLteRunPairConfig(tree_horizons=(8, 10), max_sample=64, include_deep_foils=False, max_orbit_steps=250)
        ).run_all()
        self.assertEqual(rep["exact_viols"], 0)
        self.assertTrue(rep["foil2_separated"])
        self.assertFalse(rep["collatz_conjecture_closed"])
        self.assertIn("PadicLteRunPairAnalyzer", cbr.__all__)

        buf_s = io.StringIO()
        with contextlib.redirect_stdout(buf_s):
            rc_s = cli_main(["lab", "symbolic-triage", "--mode", "padic-lte", "--horizon-l", "8", "--json"])
        self.assertEqual(rc_s, 0)
        js = json.loads(buf_s.getvalue())
        self.assertEqual(js["metrics"]["exact_viols"], 0)
        self.assertEqual(js["metrics"]["padic_lte_result"]["exact_viols"], 0)

        buf_t = io.StringIO()
        with contextlib.redirect_stdout(buf_t):
            rc_t = cli_main(["lab", "rapid-triage", "--batch", "round08", "--horizons", "8,10", "--json"])
        self.assertEqual(rc_t, 0)
        jt = json.loads(buf_t.getvalue())
        self.assertEqual(jt["metrics"]["batch"], "round08")
        self.assertEqual(jt["metrics"]["total_tested"], 3)
        self.assertEqual(jt["metrics"]["exact_viols"], 0)
        self.assertFalse(jt["metrics"]["collatz_conjecture_closed"])

    def test_round09_localtime_signed_flow_lp(self) -> None:
        from unittest.mock import patch

        import collatz_cbr as cbr
        from collatz_cbr.cli import main as cli_main
        import collatz_cbr.wall1_lab.round09_localtime_signed_flow_lp as r09_mod
        from collatz_cbr.wall1_lab.round09_localtime_signed_flow_lp import (
            LocalTimeFlowAnalyzer,
            LocalTimeFlowConfig,
            LocalTimeFlowSymbolicEngine,
            orbit_localtime_flow_trace,
            solve_exact_box_flow_lp,
            solve_hybrid_tube_flow_lp,
        )

        sym = LocalTimeFlowSymbolicEngine.analyse(8)
        self.assertEqual(sym.exact_viols, 0)
        self.assertTrue(sym.foil2_broken)
        self.assertEqual(sym.tube_x0_floor_pos_viols, 0)

        with patch.object(r09_mod, "HAS_SYMPY", False):
            sym_fb = LocalTimeFlowSymbolicEngine.analyse(8)
            self.assertFalse(sym_fb.has_sympy)
            self.assertEqual(sym_fb.exact_viols, 0)

        box_pos = solve_exact_box_flow_lp(1, 4, 24, 160, False)
        hyb_pos = solve_hybrid_tube_flow_lp(1, 4, 32, x_exact=16, q_bins=2, j_mod2=1, k_mod3=1, enforce_tube_cap=True, include_log_balance=True)
        self.assertTrue(box_pos["exact_cert_valid"])
        self.assertTrue(hyb_pos["exact_cert_valid"])
        self.assertEqual(box_pos["exact_viols"], 0)
        self.assertEqual(hyb_pos["exact_viols"], 0)

        with patch.object(r09_mod, "HAS_SCIPY", False):
            box_fb = solve_exact_box_flow_lp(1, 4, 24, 120, False)
            self.assertFalse(box_fb["has_scipy"])
            self.assertTrue(box_fb["exact_cert_valid"])
            self.assertEqual(box_fb["exact_viols"], 0)

        tuple(
            map(
                lambda spec: self.assertEqual(
                    orbit_localtime_flow_trace(spec[0], spec[1], spec[2], max_steps=200)["exact_viols"],
                    0,
                ),
                ((3, 1, 27), (3, -1, 11025), (3, 5, 123), (3, 9, 9 * 703)),
            )
        )
        tr_f2 = orbit_localtime_flow_trace(5, 1, 7, max_steps=120)
        self.assertEqual(tr_f2["exact_viols"], 0)
        self.assertTrue(tr_f2["foil2_broken"])

        rep = LocalTimeFlowAnalyzer(
            LocalTimeFlowConfig(tree_horizons=(8, 10), max_sample=64, include_deep_foils=False, include_lp_scaling=False, max_orbit_steps=250)
        ).run_all()
        self.assertEqual(rep["exact_viols"], 0)
        self.assertTrue(rep["foil2_separated"])
        self.assertFalse(rep["collatz_conjecture_closed"])
        self.assertIn("LocalTimeFlowAnalyzer", cbr.__all__)

        buf_s = io.StringIO()
        with contextlib.redirect_stdout(buf_s):
            rc_s = cli_main(["lab", "symbolic-triage", "--mode", "local-time-flow", "--horizon-l", "8", "--json"])
        self.assertEqual(rc_s, 0)
        js = json.loads(buf_s.getvalue())
        self.assertEqual(js["metrics"]["exact_viols"], 0)
        self.assertEqual(js["metrics"]["local_time_flow_result"]["exact_viols"], 0)

        buf_t = io.StringIO()
        with contextlib.redirect_stdout(buf_t):
            rc_t = cli_main(["lab", "rapid-triage", "--batch", "round09", "--horizons", "8,10", "--json"])
        self.assertEqual(rc_t, 0)
        jt = json.loads(buf_t.getvalue())
        self.assertEqual(jt["metrics"]["batch"], "round09")
        self.assertEqual(jt["metrics"]["total_tested"], 3)
        self.assertEqual(jt["metrics"]["exact_viols"], 0)
        self.assertFalse(jt["metrics"]["collatz_conjecture_closed"])

    def test_round10_biradix_cobham_hankel(self) -> None:
        from collatz_cbr.cli import main as cli_main
        from collatz_cbr.wall1_lab.domain_base import rref_rank_mod_or_frac
        import collatz_cbr.wall1_lab.round10_biradix_cobham_hankel as r10_mod
        from collatz_cbr.wall1_lab.round10_biradix_cobham_hankel import (
            CobhamBiRadixAnalyzer,
            CobhamBiRadixConfig,
            CobhamBiRadixSymbolicEngine,
            block_hankel_rank_gf2,
            block_hankel_rank_gf3,
            build_biradix_trajectory_matrix,
            build_matched_null_trajectories,
            gf2_rank_bitmasks,
            gf3_rank_bitsliced,
            orbit_cobham_biradix_trace,
        )

        # Verify bit-sliced GF(2) and GF(3) Gaussian elimination against stdlib RREF.
        sample_rows = (
            (1, 2, 0, 1, 2),
            (2, 1, 1, 0, 1),
            (0, 0, 1, 1, 1),
            (1, 1, 2, 2, 0),
        )
        r2_ref = rref_rank_mod_or_frac(tuple(map(lambda r: tuple(map(lambda v: v & 1, r)), sample_rows)), 5, mod_p=2)[0]
        r2_bs = gf2_rank_bitmasks(
            tuple(map(lambda r: sum(map(lambda jv: ((jv[1] & 1) << jv[0]), enumerate(r))), sample_rows)),
            5,
        )
        self.assertEqual(r2_bs, r2_ref)
        r3_ref = rref_rank_mod_or_frac(sample_rows, 5, mod_p=3)[0]
        r3_bs = gf3_rank_bitsliced(
            tuple(
                map(
                    lambda r: (
                        sum(map(lambda jv: (1 << jv[0]) if (jv[1] % 3) == 1 else 0, enumerate(r))),
                        sum(map(lambda jv: (1 << jv[0]) if (jv[1] % 3) == 2 else 0, enumerate(r))),
                    ),
                    sample_rows,
                )
            ),
            5,
        )
        self.assertEqual(r3_bs, r3_ref)
        self.assertLessEqual(block_hankel_rank_gf2(((1, 0), (0, 1), (1, 1), (0, 0), (1, 0), (0, 1)))[0], 4)
        self.assertLessEqual(block_hankel_rank_gf3(((1, 2), (2, 1), (0, 1), (1, 0), (2, 2), (1, 1)))[0], 4)

        sym = CobhamBiRadixSymbolicEngine.analyse(8)
        self.assertEqual(sym.exact_viols, 0)
        self.assertTrue(sym.foil2_broken)
        self.assertTrue(sym.cobham_pow2_witness_ok)

        with patch.object(r10_mod, "HAS_SYMPY", False):
            sym_fb = CobhamBiRadixSymbolicEngine.analyse(8)
            self.assertFalse(sym_fb.has_sympy)
            self.assertEqual(sym_fb.exact_viols, 0)

        # Foil 3 k0 = v_3(c) shift invariance & Foil 2 break.
        m_base = build_biradix_trajectory_matrix(3, 1, 703, 120)
        m_f3 = build_biradix_trajectory_matrix(3, 9, 9 * 703, 120)
        self.assertEqual(m_base.exact_viols, 0)
        self.assertEqual(m_f3.exact_viols, 0)
        self.assertEqual(m_f3.k0_v3c, 2)
        self.assertEqual(m_base.ter_rows[0], m_f3.ter_rows[0][2 : 2 + m_base.w3])
        n1, n2 = build_matched_null_trajectories(m_base, seed=42)
        self.assertEqual(tuple(map(lambda x: x.bit_length(), n1.states)), tuple(map(lambda x: x.bit_length(), m_base.states)))
        self.assertEqual(tuple(map(lambda x: x & 1, n2.states)), tuple(map(lambda x: x & 1, m_base.states)))

        tr_f2 = orbit_cobham_biradix_trace(5, 1, 7, max_steps=120)
        self.assertEqual(tr_f2["exact_viols"], 0)
        self.assertTrue(tr_f2["foil2_broken"])

        rep = CobhamBiRadixAnalyzer(
            CobhamBiRadixConfig(tree_horizons=(8, 10), max_sample=32, include_deep_foils=False, max_orbit_steps=200)
        ).run_all()
        self.assertEqual(rep["exact_viols"], 0)
        self.assertTrue(rep["foil2_separated"])
        self.assertFalse(rep["collatz_conjecture_closed"])
        self.assertIn("CobhamBiRadixAnalyzer", cbr.__all__)

        buf_s = io.StringIO()
        with contextlib.redirect_stdout(buf_s):
            rc_s = cli_main(["lab", "symbolic-triage", "--mode", "cobham-2d", "--horizon-l", "8", "--json"])
        self.assertEqual(rc_s, 0)
        js = json.loads(buf_s.getvalue())
        self.assertEqual(js["metrics"]["exact_viols"], 0)
        self.assertEqual(js["metrics"]["cobham_2d_result"]["exact_viols"], 0)

        buf_t = io.StringIO()
        with contextlib.redirect_stdout(buf_t):
            rc_t = cli_main(["lab", "rapid-triage", "--batch", "round10", "--horizons", "8,10", "--json"])
        self.assertEqual(rc_t, 0)
        jt = json.loads(buf_t.getvalue())
        self.assertEqual(jt["metrics"]["batch"], "round10")
        self.assertEqual(jt["metrics"]["total_tested"], 3)
        self.assertEqual(jt["metrics"]["exact_viols"], 0)
        self.assertFalse(jt["metrics"]["collatz_conjecture_closed"])

    def test_round11_complex_laplace_saddle(self) -> None:
        from collatz_cbr.cli import main as cli_main
        import collatz_cbr.wall1_lab.round11_complex_laplace_saddle as r11_mod
        from collatz_cbr.wall1_lab.round11_complex_laplace_saddle import (
            ComplexLaplaceSaddleAnalyzer,
            ComplexLaplaceSaddleConfig,
            ComplexLaplaceSymbolicEngine,
            build_matched_laplace_nulls,
            cauchy_contour_riesz_audit,
            eval_complex_laplace,
            fejer_sym_kernel,
        )

        # Removable-singularity limit of K_sym at lam = 0.
        self.assertAlmostEqual(fejer_sym_kernel(0.0j, 16, 3).real, 4.0, places=10)
        self.assertAlmostEqual(fejer_sym_kernel(0.0j, 16, None).real, 8.0, places=10)

        sym = ComplexLaplaceSymbolicEngine.analyse(8)
        self.assertEqual(sym.exact_viols, 0)
        self.assertEqual(sym.rec_poly_viols, 0)
        self.assertEqual(sym.duality_viols, 0)
        self.assertEqual(sym.mod4_refl_viols, 0)
        self.assertEqual(sym.cauchy_res_viols, 0)
        self.assertTrue(sym.foil2_broken)

        with patch.object(r11_mod, "HAS_SYMPY", False):
            sym_fb = ComplexLaplaceSymbolicEngine.analyse(8)
            self.assertFalse(sym_fb.has_sympy)
            self.assertEqual(sym_fb.exact_viols, 0)

        # Verify Cauchy contour inversion accuracy (vertical, deformed, and imaginary).
        sample_z = (3, 7, 11, 19, 27, 35, 51, 75, 115)
        cr = cauchy_contour_riesz_audit(sample_z, 16, 1.0 / 16.0, alpha_deform=0.5 / 16.0, residue_mod4=3, max_z_for_imag=255)
        self.assertLess(cr["cauchy_err"], 1e-9)
        self.assertLess(cr["imag_err"], 1e-9)

        # Verify dyadic-shell-matched Null N2 preserves shell counts and Foil 3 scaling.
        _n1, n2, n3 = build_matched_laplace_nulls(sample_z, 255, seed=42, residue_mod4=3, k_exc=4)
        self.assertEqual(sorted(map(lambda z: z.bit_length(), n2)), sorted(map(lambda z: z.bit_length(), sample_z)))
        self.assertTrue(all(map(lambda z: (z % 16) != 15, n3)))
        l_base = eval_complex_laplace(sample_z, 0.0625, 0.17)
        l_f3 = eval_complex_laplace(tuple(map(lambda z: 9 * z, sample_z)), 0.0625 / 9.0, 0.17 / 9.0)
        self.assertLess(abs(l_base - l_f3), 1e-11)

        rep = ComplexLaplaceSaddleAnalyzer(
            ComplexLaplaceSaddleConfig(sym_horizon_l=8, tree_horizons=(8, 10), phase_bs=(4, 6), phase_mults=(2, 4, 6))
        ).run_all()
        self.assertEqual(rep["exact_viols"], 0)
        self.assertTrue(rep["foil2_separated"])
        self.assertFalse(rep["collatz_conjecture_closed"])
        self.assertIn("ComplexLaplaceSaddleAnalyzer", cbr.__all__)

        buf_s = io.StringIO()
        with contextlib.redirect_stdout(buf_s):
            rc_s = cli_main(["lab", "symbolic-triage", "--mode", "complex-laplace", "--horizon-l", "8", "--json"])
        self.assertEqual(rc_s, 0)
        js = json.loads(buf_s.getvalue())
        self.assertEqual(js["metrics"]["exact_viols"], 0)
        self.assertEqual(js["metrics"]["complex_laplace_result"]["exact_viols"], 0)

        buf_t = io.StringIO()
        with contextlib.redirect_stdout(buf_t):
            rc_t = cli_main(["lab", "rapid-triage", "--batch", "round11", "--horizons", "8,10", "--json"])
        self.assertEqual(rc_t, 0)
        jt = json.loads(buf_t.getvalue())
        self.assertEqual(jt["metrics"]["batch"], "round11")
        self.assertEqual(jt["metrics"]["total_tested"], 3)
        self.assertEqual(jt["metrics"]["exact_viols"], 0)
        self.assertFalse(jt["metrics"]["collatz_conjecture_closed"])

    def test_round12_meta_synthesis_and_oop_consolidation(self) -> None:
        import importlib
        import pathlib

        from collatz_cbr.wall1_lab import external_mines_engines as em_eng
        from collatz_cbr.wall1_lab import external_mines_triage as em_tri
        from collatz_cbr.wall1_lab.domain_base import BaseDomainAnalyzer
        from collatz_cbr.wall1_lab.rapid_triage import (
            RAPID_TRIAGE_BATCH_CHOICES,
            RapidTriageRunner,
            TriageHypothesisSpec,
            TriageMetric,
        )
        from collatz_cbr.wall1_lab.round_triage_common import (
            BaseRoundTriageAnalyzer,
            BaseSymbolicTriageEngine,
            CANONICAL_CHAMPIONS_9,
            NEG1_CYCLE_POLES,
            POST615_ROUND_REGISTRY,
            excised_aperiodic_leaves,
            mean_float,
            sample_sequence_seeded,
        )
        from collatz_cbr.wall1_lab.symbolic_triage import SYMBOLIC_TRIAGE_MODE_CHOICES

        self.assertEqual(len(POST615_ROUND_REGISTRY), 13)
        self.assertTrue(all(map(lambda r: not r.survived_full_scale, POST615_ROUND_REGISTRY)))
        reg_batches = ("default",) + tuple(map(lambda r: r.batch_name, POST615_ROUND_REGISTRY)) + ("all",)
        self.assertEqual(RAPID_TRIAGE_BATCH_CHOICES, reg_batches)
        reg_modes = tuple(filter(lambda m: m is not None, map(lambda r: r.symbolic_mode, POST615_ROUND_REGISTRY)))
        self.assertTrue(all(map(lambda m: m in SYMBOLIC_TRIAGE_MODE_CHOICES, reg_modes)))

        round_recs = tuple(filter(lambda r: r.batch_name.startswith("round"), POST615_ROUND_REGISTRY))
        self.assertEqual(len(round_recs), 11)

        def _check_round_oop(rec: object) -> None:
            mod = importlib.import_module(f"collatz_cbr.wall1_lab.{rec.module_name}")  # type: ignore[attr-defined]
            an_cls = getattr(mod, rec.analyzer_cls_name)  # type: ignore[attr-defined]
            self.assertTrue(issubclass(an_cls, BaseRoundTriageAnalyzer))
            self.assertTrue(issubclass(an_cls, BaseDomainAnalyzer))
            summ = an_cls().summarize()
            self.assertEqual(summ["batch_name"], rec.batch_name)  # type: ignore[attr-defined]
            self.assertFalse(summ["survived_full_scale"])
            if rec.symbolic_engine_cls is not None:  # type: ignore[attr-defined]
                sym_cls = getattr(mod, rec.symbolic_engine_cls)  # type: ignore[attr-defined]
                self.assertTrue(issubclass(sym_cls, BaseSymbolicTriageEngine))

        tuple(map(_check_round_oop, round_recs))

        # Verify shared helpers, legacy aliases, and external_mines split re-exports.
        self.assertAlmostEqual(mean_float((1.0, 2.0, 3.0)), 2.0, places=12)
        self.assertEqual(mean_float(()), 0.0)
        self.assertEqual(len(sample_sequence_seeded((1, 2, 3, 4, 5), 3, seed=7, preserve_order=True)), 3)
        self.assertGreater(len(excised_aperiodic_leaves(8, 1)), 0)
        self.assertEqual(em_tri.CyclotomicTwoAdicRatioEngine, em_eng.CyclotomicTwoAdicRatioEngine)
        self.assertEqual(em_tri.DualLatticeAndTreeCapacityEngine, em_eng.DualLatticeAndTreeCapacityEngine)
        self.assertEqual(em_tri.SpectralHeightIntervalEngine, em_eng.SpectralHeightIntervalEngine)
        self.assertEqual(em_tri.v_one_plus_i, em_eng.v_one_plus_i)
        self.assertEqual(getattr(importlib.import_module("collatz_cbr.wall1_lab.round06_mitm_groebner_snf"), "ROUND06_CHAMPIONS"), CANONICAL_CHAMPIONS_9)
        self.assertEqual(getattr(importlib.import_module("collatz_cbr.wall1_lab.round10_biradix_cobham_hankel"), "EXC_NEG1_CYCLE"), NEG1_CYCLE_POLES)

        # Verify foil1a_margin_last surfaces neg > pos reversals.
        rev_spec = TriageHypothesisSpec(
            hypothesis_id="TEST-REV",
            subwall="C",
            description="Synthetic neg > pos reversal",
            preserves_phase=True,
            target_direction="larger",
            eval_fn=lambda lv, _p, _n, _z: TriageMetric(lv, 0.2, 0.6, 0.0, 0.2, {"exact_viols": 0}),
        )
        rev_rep = RapidTriageRunner.run((rev_spec,), horizons=(6, 8))
        self.assertLess(rev_rep.scoreboard[0].foil1a_margin_last, 0.0)
        self.assertAlmostEqual(rev_rep.scoreboard[0].foil1a_margin_last, -0.4, places=12)

        # Verify < 800-line ceiling on all Round 1-11, post-615, external-mines, common, & orchestrator modules.
        cbr_dir = pathlib.Path(em_tri.__file__).resolve().parents[1]
        wlab_dir = cbr_dir / "wall1_lab"
        checked = (
            tuple(map(lambda r: wlab_dir / f"{r.module_name}.py", POST615_ROUND_REGISTRY))
            + (
                wlab_dir / "round_triage_common.py",
                wlab_dir / "external_mines_engines.py",
                wlab_dir / "symbolic_triage.py",
                wlab_dir / "rapid_triage.py",
                cbr_dir / "cli_lab_rapid_triage.py",
            )
        )
        tuple(map(lambda p: self.assertLess(len(p.read_text(encoding="utf-8").splitlines()), 800, f"{p.name} >= 800L"), checked))


# APAF Bioinformatics | test_rapid_triage_rounds_b.py | Approved | 2026-12-21
