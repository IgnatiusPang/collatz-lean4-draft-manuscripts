"""Unit tests for the post-#598/#599 OOP & pure-functional Baby Problem and Big-Picture workbench."""

from __future__ import annotations

import contextlib
import io
import json
import math
import unittest

import collatz_cbr as cbr
from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab.probes import Probe
from collatz_cbr.wall1_lab.post598_algebra_primitives import (
    PolynomialJetEngine,
    RankPositionSliceDP,
    RunPairChainExtractor,
    SingleSliceMellinClearanceSolver,
    s_free_cofactor,
)
from collatz_cbr.wall1_lab.post598_baby_frontier import (
    BabyAShortRunAnalyzer,
    BabyAShortRunConfig,
    BabyAShortRunProbe,
    BabyBOffBackboneAnalyzer,
    BabyBOffBackboneConfig,
    BabyBOffBackboneProbe,
    BabyCMultiSplitAnalyzer,
    BabyCMultiSplitConfig,
    BabyCMultiSplitProbe,
)
from collatz_cbr.wall1_lab.post598_big_picture_synthesizer import (
    AperiodicBallotCorpus,
    BigPictureAperiodicCoreAnalyzer,
    BigPictureAperiodicCoreProbe,
    BigPictureConfig,
)
from collatz_cbr.wall1_lab.post598_workbench_base import (
    BabyProblemProbe,
    NullControlComparator,
    Post598WorkbenchProbe,
    WorkbenchAnalyzer,
)


class TestPost598Workbench(unittest.TestCase):
    """Verify OOP polymorphism, shared zero-loop primitives, Baby A-C probes, & Big-Picture CLI."""

    def test_post598_oop_hierarchy_and_gate_spec_export(self) -> None:
        self.assertTrue(issubclass(Post598WorkbenchProbe, Probe))
        self.assertTrue(issubclass(BabyProblemProbe, Post598WorkbenchProbe))
        analyzers = (
            BabyAShortRunAnalyzer(BabyAShortRunConfig(max_orbit_steps=120)),
            BabyBOffBackboneAnalyzer(
                BabyBOffBackboneConfig(
                    fft_check_bits=(10,),
                    large_b_scales=(24, 40, 64),
                    slice_dp_bits=(16, 24),
                )
            ),
            BabyCMultiSplitAnalyzer(BabyCMultiSplitConfig(jet_horizons=(10, 12))),
            BigPictureAperiodicCoreAnalyzer(
                BigPictureConfig(corpus_horizons=(10, 12), shell_bits=(8,), horizon_multipliers=(2, 4))
            ),
        )

        def _verify_analyzer(az: WorkbenchAnalyzer) -> None:
            self.assertIsInstance(az, WorkbenchAnalyzer)
            probe = az.as_probe()
            self.assertIsInstance(probe, Post598WorkbenchProbe)
            self.assertIsInstance(probe, Probe)
            rep = az.analyze()
            self.assertEqual(rep.exact_viols, 0)

        tuple(map(_verify_analyzer, analyzers))

        baby_probes = (
            (BabyAShortRunProbe(), "A"),
            (BabyBOffBackboneProbe(), "B"),
            (BabyCMultiSplitProbe(), "C"),
        )

        def _verify_baby_spec(pair: tuple) -> None:
            prb, expected_code = pair
            self.assertEqual(prb.baby_code, expected_code)
            res = prb.run()
            self.assertEqual(res.metrics["exact_viols"], 0)
            spec = prb.to_gate_idea_spec(res)
            self.assertEqual(spec["baby_problem"], expected_code)
            self.assertTrue(spec["retains_phase_or_exact_algebra"])
            self.assertTrue(spec["couples_x0_plus_c"])
            self.assertTrue(spec["handles_regime_b_linear_runs"])
            self.assertTrue(spec["clears_post598_residual_traps"])
            skeleton = res.to_dead_end_skeleton(de_id="DE-9999")
            self.assertIn("DE-9999", skeleton)

        tuple(map(_verify_baby_spec, baby_probes))

    def test_post598_shared_algebra_primitives_exactness(self) -> None:
        # 1. s_free_cofactor and RunPairChainExtractor ordered/compressed parity.
        self.assertEqual(s_free_cofactor(24 * 27 * 35), 35)
        orb27 = cbr.ShortcutMap(3, 1).orbit(27, 58)
        chain = RunPairChainExtractor.extract(orb27)
        self.assertEqual(chain.h_min, 2)
        self.assertGreater(chain.atomic_r_le2_fraction, 0.8)
        _ud, td, x0_term, terms = chain.build_ordered_unit_terms()
        _ud_c, td_c, c_terms = chain.build_atomic_compressed_terms()
        lhs = (1 << td) * chain.q_vals[chain.num_pairs] - x0_term
        self.assertEqual(td, td_c)
        self.assertEqual(lhs, sum(map(lambda t: t.eval_int(), terms)))
        self.assertEqual(lhs, sum(map(lambda t: t.eval_int(), c_terms)))
        self.assertLess(len(c_terms), len(terms))

        # 2. RankPositionSliceDP O(B * m) exact reconstruction of mu_B(r).
        dp = RankPositionSliceDP(a_val=3, c_val=1)
        errs = tuple(map(lambda r_v: dp.reconstruct_mu_at_r(12, r_v)[1], (1, 3, 5, 15, 27)))
        self.assertLess(max(errs), 1e-13)
        phys64 = RankPositionSliceDP.physical_twin_diff_window(64, 3)
        self.assertLess(float(phys64["win_over_main"]), 1.0)
        self.assertLess(float(phys64["l1_phys_off_over_main"]), 1.0)

        # 3. Arbitrary-order integer Hasse-Schmidt directional jets (orders s = 0..4).
        pt = (3, 5, 7)
        dv = (2, -1, 3)
        ex = (2, 1, 2)
        # Exact polynomial (3 + 2T)^2 * (5 - T) * (7 + 3T)^2:
        # Check sum_{s=0}^5 Hasse[s] == (3+2)^2 * (5-1) * (7+3)^2 = 25 * 4 * 100 = 10000 at T = 1!
        vals = tuple(
            map(lambda ord_s: PolynomialJetEngine.eval_directional_hasse(pt, dv, ex, ord_s), range(6))
        )
        self.assertEqual(vals[0], (3 ** 2) * 5 * (7 ** 2))
        self.assertEqual(sum(vals), ((3 + 2) ** 2) * (5 - 1) * ((7 + 3) ** 2))
        self.assertEqual(PolynomialJetEngine.eval_directional_hasse(pt, dv, ex, 6), 0)

        # 4. SingleSliceMellinClearanceSolver #595 & g4 = 0 CS ceiling parity.
        bench = SingleSliceMellinClearanceSolver().summary_at_delta(0.06)
        self.assertAlmostEqual(bench["alpha_595_slice_l4"], 0.96374, places=4)
        self.assertAlmostEqual(bench["unsigned_cs_ceiling_slice_g4_0"], 0.96693, places=4)
        self.assertGreater(bench["unsigned_headroom_exhausted"], 0.90)

        # 5. NullControlComparator & AperiodicBallotCorpus 0+ vs 0- separation.
        cmp_stat = NullControlComparator(seed=11).compare_scalar_statistic(
            10, lambda zs, _l: float(sum(map(lambda z: z & 3, zs))) / float(max(1, len(zs)))
        )
        self.assertEqual(cmp_stat["z_plus_1_stat"], 3.0)
        self.assertEqual(cmp_stat["z_minus_1_stat"], 1.0)
        pos_c = AperiodicBallotCorpus(3, 1).build_corpus(12)
        neg_c = AperiodicBallotCorpus(3, -1).build_corpus(12)
        self.assertEqual(pos_c["periodic_count"], 0)
        self.assertGreaterEqual(int(neg_c["periodic_count"]), 2)

    def test_post598_cli_subcommands_json_roundtrip(self) -> None:
        cmds = (
            ("lab", "baby-a-shortrun", "--windows", "3,4", "--max-steps", "120", "--json"),
            ("lab", "baby-b-offbackbone", "--delta", "0.06", "--scales", "24,48,64", "--json"),
            ("lab", "baby-c-multisplit", "--cuts", "3", "--jet-order", "4", "--max-degree", "3", "--json"),
            ("lab", "big-picture-core", "--shells", "8", "--delta", "0.06", "--json"),
        )

        def _run_cli(argv: tuple) -> Dict[str, object]:
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(argv)
            self.assertEqual(rc, 0)
            data = json.loads(buf.getvalue())
            self.assertEqual(data["metrics"]["exact_viols"], 0)
            return data

        outputs = tuple(map(_run_cli, cmds))
        self.assertFalse(bool(outputs[3]["metrics"]["collatz_conjecture_closed"]))
        self.assertEqual(len(outputs[3]["metrics"]["remaining_cliff_face_bottlenecks"]), 3)
        baby_b_metrics = outputs[1]["metrics"]
        self.assertIn("pascal_supermartingale_audit", baby_b_metrics)
        self.assertEqual(baby_b_metrics["pascal_supermartingale_audit"]["branch_decision"], "BRANCH_B")
        self.assertFalse(bool(baby_b_metrics["pascal_supermartingale_audit"]["any_analytical_beats_96693"]))
        self.assertEqual(len(outputs[1]["witnesses"]), 4)

    def test_pascal_physical_supermartingale_and_multistreak_branch_b(self) -> None:
        ps = cbr.PascalPhysicalSupermartingale()
        auditor = cbr.MultiStreakAnalyticalAuditor()

        # 1. Exact D = 2 coherent cosine collapse and factorisation vs mu_n(r).
        d2_res = tuple(
            map(
                lambda pair: ps.verify_d2_closed_form_cosine(pair[0], pair[1]),
                ((6, 1), (8, 27), (10, 15), (10, 1023)),
            )
        )
        self.assertEqual(sum(map(lambda r: int(r["viol"]), d2_res)), 0)
        self.assertLess(max(map(lambda r: float(r["max_k_err"]), d2_res)), 1e-13)
        self.assertLess(max(map(lambda r: float(r["mu_factor_err"]), d2_res)), 1e-13)

        # 2. Exact |mu_B(r)| <= U_B^{(D)}(r) across D = 2, 4.
        ub_checks = tuple(
            map(
                lambda spec: ps.eval_exact_and_ub(spec[0], spec[1], spec[2]),
                ((16, 2, 1), (16, 2, 9), (16, 4, 3), (24, 4, 1)),
            )
        )
        self.assertEqual(sum(map(lambda r: int(r["viol"]), ub_checks)), 0)

        # 3. Full audit at B = 120: forcing, 86.4% ejection, self-contamination, & M1/M2/M3 kills.
        rep = auditor.run_full_audit(
            delta=0.06,
            empirical_scales=(24, 40, 60, 80, 100, 120),
            m1_scales=(40, 80, 120),
            m2_scales=(40, 80, 120, 160, 240, 400),
        )
        self.assertEqual(rep.exact_viols, 0)
        self.assertEqual(rep.branch_decision, "BRANCH_B")
        self.assertFalse(rep.any_analytical_beats_96693)
        self.assertEqual(rep.h4_h6_forcing_audit["h4"]["forcing_viols"], 0)
        self.assertEqual(rep.h4_h6_forcing_audit["h4"]["eject_viols"], 0)
        self.assertEqual(rep.h4_h6_forcing_audit["h6"]["forcing_viols"], 0)
        self.assertEqual(rep.h4_h6_forcing_audit["h6"]["eject_viols"], 0)
        self.assertAlmostEqual(float(rep.h4_h6_forcing_audit["h6"]["ejection_mass"]), 0.86379, places=4)
        self.assertLess(float(rep.empirical_scaling["eff_sq_bases"]["D2_eff_sq_base"]), 0.95926)
        self.assertLess(float(rep.empirical_scaling["eff_sq_bases"]["D4_eff_sq_base"]), 0.95926)
        contam = rep.empirical_scaling["self_contamination_rows"]
        self.assertLess(float(contam[-1]["u2_sum_3mh_plus_2_3half"]), float(contam[0]["u2_sum_3mh_plus_2_3half"]))

        # 4. Candidate M1, M2 (Law-of-Small-Numbers dip -> B=400 blow-up), and M3 kills.
        self.assertEqual(int(rep.m1_audit["occ_viols"]), 0)
        self.assertFalse(bool(rep.m1_audit["m1_passes"]))
        self.assertTrue(bool(rep.m1_audit["binary_loud_rates"][2]["integer_forcing_holds"]))
        self.assertFalse(bool(rep.m2_audit["m2_passes"]))
        self.assertEqual(int(rep.m2_audit["degenerate_r3_b120_h6_streak"]), 57)
        t1_rows = rep.m2_audit["periodic_t_ej_1_rows"]
        t2_rows = rep.m2_audit["periodic_t_ej_2_rows"]
        fk_rows = rep.m2_audit["fixed_k_len9_rows"]
        self.assertLess(float(t1_rows[3]["sum_ub"]), 1.0)
        self.assertGreater(float(t1_rows[-1]["sum_ub"]), 1.0)
        self.assertLess(float(t2_rows[3]["sum_ub"]), 1.0)
        self.assertGreater(float(t2_rows[-1]["sum_ub"]), 1.0)
        self.assertGreater(float(fk_rows[-1]["sum_ub"]), float(fk_rows[0]["sum_ub"]))
        self.assertFalse(bool(rep.m3_audit["m3_passes"]))
        self.assertEqual(len(rep.adversarial_witnesses), 4)

    def test_lean601_ridout_weyl_delta_zero_oracle(self) -> None:
        ps = cbr.PascalPhysicalSupermartingale()
        rep = ps.verify_weyl_delta_zero_oracle()
        self.assertEqual(int(rep["theta_inv_viols"]), 0)
        self.assertEqual(int(rep["two_mul_viols"]), 0)
        self.assertEqual(int(rep["conj_viols"]), 0)
        self.assertEqual(int(rep["drift_viols"]), 0)
        self.assertEqual(int(rep["step_b_viols"]), 0)
        self.assertLess(float(rep["max_theta_ratio"]), 1.0)
        self.assertTrue(all(map(lambda row: bool(row["ok"]), rep["drift_rows"])))


__all__ = ["TestPost598Workbench"]

# APAF Bioinformatics | test_post598_workbench.py | Approved | 2026-12-20
