"""Unit tests for the `#594` reusable functional Python workbench modules."""

from __future__ import annotations

import contextlib
from fractions import Fraction
import functools
import io
import json
import unittest

import collatz_cbr as cbr
from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab.krasikov_dual_workbench import (
    CoupledPrependOperator,
    ExactDualVerifier,
    KrasikovDualWorkbenchAnalyzer,
    PhantomCycleClassifier,
    TransferStateSpace,
    certified_rational_mellin_weights,
    run_coupled_dual_benchmark,
)
from collatz_cbr.wall1_lab.ordered_sunit_carry import (
    OrderedSUnitCarryAnalyzer,
    compare_ordered_sunit_across_foils,
    compute_biradix_tube_rigidity,
    decompose_ordered_sunit,
)
from collatz_cbr.wall1_lab.wu_hypothesis_harness import (
    AllOfHypothesis,
    AnyOfHypothesis,
    FunctionalHypothesis,
    MultiScaleSlopeAuditor,
    NegatedHypothesis,
    WuHypothesisHarnessAnalyzer,
    WuScreeningHarness,
)
from collatz_cbr.wall1_lab.wu_target_sieve import (
    BackwardPreimageExplorer,
    ResidueClassSieve,
    WindowedZLSpectrum,
    WuRecordScanner,
    WuTargetSieveAnalyzer,
    detect_orbit_cycle,
    polynomial_tube_profile,
    scan_record_champions,
    strict_ballot_depth,
)


class TestWuWorkbench(unittest.TestCase):
    """Verify `#594` target sieve, ordered {2,a}-unit, Krasikov dual, and hypothesis harness."""

    def test_wu_target_sieve_parity_and_tail_mellin(self) -> None:
        # 1. Exact parity between sieved champion scan and brute-force odd scan up to 2^13.
        max_x = 1 << 13
        l_cap = 200
        brute = scan_record_champions(3, 1, max_x, l_cap)
        sieve = ResidueClassSieve.build(window_bits=10, a_val=3, c_val=1)
        self.assertLess(sieve.survival_fraction, 0.5)
        sieved_res = WuRecordScanner(sieve=sieve, l_cap=l_cap).scan_champions_sieved(max_x=max_x)
        self.assertEqual(sieved_res["champions"], brute)
        self.assertGreater(sieved_res["speedup_factor"], 2.0)

        # 2. Exact cycle detection & #594 Pillar 2 polynomial tube verification.
        cyc_neg = detect_orbit_cycle(5, 3, -1, 100)
        self.assertIsNotNone(cyc_neg)
        assert cyc_neg is not None
        self.assertEqual(cyc_neg[1], 3)
        self.assertEqual(strict_ballot_depth(27, 3, 1, 200), 58)
        tube = polynomial_tube_profile(27, a_val=3, c_val=1, horizon=58)
        self.assertEqual(tube["tube_viols"], 0)
        self.assertEqual(tube["steps_checked"], 58)
        self.assertLess(tube["max_norm_ratio"], 1.0)

        # 3. Tail-truncated real-Mellin removes z = 27 dominance cleanly.
        scanner = WuRecordScanner(sieve=sieve, l_cap=40)
        raw_surv = scanner.windowed_survivors(horizon=20, min_z=1, max_z=1024)
        tail_surv = scanner.windowed_survivors(horizon=20, min_z=29, max_z=1024)
        raw_spec = WindowedZLSpectrum(20, 1, 1, 1024, raw_surv)
        tail_spec = WindowedZLSpectrum(20, 1, 29, 1024, tail_surv)
        raw_top_z, raw_share = raw_spec.top_atom_share()
        tail_top_z, tail_share = tail_spec.top_atom_share()
        self.assertEqual(raw_top_z, 27)
        self.assertIsNotNone(tail_top_z)
        assert tail_top_z is not None
        self.assertGreaterEqual(tail_top_z, 29)
        self.assertEqual(len(tail_surv), len(raw_surv) - 1)
        self.assertGreater(raw_share, 0.0)
        self.assertGreater(tail_share, 0.0)
        self.assertLess(tail_spec.mellin_mass(), raw_spec.mellin_mass())

        # 4. Backward branch-and-bound preimage explorer finds genuine ancestor of T^6(27).
        orb6 = cbr.ShortcutMap(3, 1).orbit(27, 6)
        bwd = BackwardPreimageExplorer(a_val=3, c_val=1, max_nodes=2000).explore(
            y_end=orb6.states[-1],
            m_end=orb6.word.ones,
            steps=6,
        )
        anc_xs = tuple(map(lambda t: t[0], bwd["ancestors"]))
        self.assertIn(27, anc_xs)

        # 5. Facade smoke check.
        az = WuTargetSieveAnalyzer(window_bits=8, l_cap=120)
        prof = az.windowed_mellin_dispersion_profile(horizon=16, min_z=29, max_z=512, max_k_mod3=3)
        self.assertEqual(len(prof["tail"]["mod3_rows"]), 3)

    def test_ordered_sunit_carry_and_biradix_rigidity(self) -> None:
        cases = (
            (27, 58, 3, 1),
            (703, 80, 3, 1),
            (5, 30, 3, -1),
            (17, 30, 3, -1),
            (123, 40, 3, 5),
            (35, 40, 3, 13),
            (7, 30, 5, 1),
            (1, 20, 3, (1 << 20) - 1),
        )

        def _check_case(spec: tuple) -> None:
            x0, h_len, a_val, c_val = spec
            eq = decompose_ordered_sunit(x0, h_len, a_val=a_val, c_val=c_val)
            self.assertTrue(eq.exact_holds, f"Exact ordered S-unit failed on {spec}")
            self.assertEqual(eq.lhs_diff, eq.rhs_sum)
            self.assertEqual(len(eq.prefix_partial_v2), eq.num_zero_runs)
            self.assertEqual(len(eq.prefix_partial_v3), eq.num_zero_runs)
            if a_val == 3 and c_val > 0:
                self.assertLess(eq.tube_max_norm, 1.0)
            rig = compute_biradix_tube_rigidity(x0, h_len, a_val=a_val, c_val=c_val)
            self.assertGreater(rig.mean_s2_over_bits, 0.0)
            if a_val == 3 and c_val == 1:
                self.assertEqual(rig.zero_carry_base3_frac, 1.0)

        tuple(map(_check_case, cases))
        cmp_res = compare_ordered_sunit_across_foils(((27, 58), (703, 80)), max_horizon=80)
        self.assertEqual(cmp_res["exact_viols"], 0)
        self.assertGreaterEqual(cmp_res["n_orbits"], 8)
        self.assertEqual(OrderedSUnitCarryAnalyzer().decompose(27, 20).exact_holds, True)

    def test_krasikov_dual_exact_fraction_and_phantom_classifier(self) -> None:
        # 1. Exact rational Mellin upper-bound weights certified purely in integers.
        w0, w1, ok = certified_rational_mellin_weights(1488, 1000)
        self.assertTrue(ok)
        self.assertGreater(w0, 0)
        self.assertGreater(w1, 1)

        # 2. Exact rational phantom-cycle classifier.
        fp_neg1, cls_neg1 = PhantomCycleClassifier.classify_word((1,), c_val=1)
        self.assertEqual(fp_neg1, Fraction(-1, 1))
        self.assertEqual(cls_neg1, "NEG_INT_CYCLE")
        fp_neg5, cls_neg5 = PhantomCycleClassifier.classify_word((1, 1, 0), c_val=1)
        self.assertEqual(fp_neg5, Fraction(-5, 1))
        self.assertEqual(cls_neg5, "NEG_INT_CYCLE")
        fp_rat, cls_rat = PhantomCycleClassifier.classify_word((1, 1, 1, 0), c_val=1)
        self.assertIsNotNone(fp_rat)
        self.assertEqual(cls_rat, "NEG_RATIONAL_PHANTOM")
        fp_pos, cls_pos = PhantomCycleClassifier.classify_word((1, 0), c_val=1)
        self.assertIsNotNone(fp_pos)
        self.assertEqual(cls_pos, "SUBCRITICAL_POS_PHANTOM")

        # 3. All 4 coupled state spaces + exact Fraction certification + perturbation rejection.
        bench = KrasikovDualWorkbenchAnalyzer().benchmark(
            state_modes=("mod3", "mod3_mod2", "mod3_surplus", "mod3_arch"),
            k_mod3=2,
            j_mod2=2,
            surplus_bins=7,
            arch_bands=3,
            excise_mode="int_cycles",
        )
        self.assertTrue(bench["weights_certified"])
        self.assertEqual(len(bench["rows"]), 4)
        tuple(map(lambda r: self.assertTrue(r["exact_certified"]), bench["rows"]))
        tuple(map(lambda r: self.assertTrue(r["perturbation_rejected"]), bench["rows"]))

        # Verify direct exact verifier rejects non-positive potential and tightened rho.
        sp = TransferStateSpace(state_mode="mod3", k_mod3=2, excise_mode="int_cycles")
        op = CoupledPrependOperator.build(sp)
        bad_res = ExactDualVerifier.verify_exact_superinvariant(
            op,
            tuple(Fraction(0, 1) for _ in range(op.num_states)),
            Fraction(2, 1),
        )
        self.assertFalse(bad_res["certified"])
        self.assertEqual(bad_res["reason"], "non_positive_potential")

        # Verify mod3_surplus uses sound integer drift and bans subcritical self-loops.
        b_full = run_coupled_dual_benchmark(state_modes=("mod3",), k_mod3=2, excise_mode="none")
        self.assertEqual(b_full["rows"][0]["witness"]["classification"], "NEG_INT_CYCLE")

    def test_wu_hypothesis_harness_and_rust_export(self) -> None:
        # 1. Functional combinators.
        h_a3 = FunctionalHypothesis("A3", lambda orb: orb.map.a == 3)
        h_pos = FunctionalHypothesis("PosC", lambda orb: orb.map.c > 0)
        h_and = AllOfHypothesis("AndTest", (h_a3, h_pos))
        h_or = AnyOfHypothesis("OrTest", (h_pos, NegatedHypothesis("NotA3", h_a3)))
        orb_p1 = cbr.ShortcutMap(3, 1).orbit(27, 20)
        orb_m1 = cbr.ShortcutMap(3, -1).orbit(5, 20)
        self.assertTrue(h_and.applies(orb_p1))
        self.assertFalse(h_and.applies(orb_m1))
        self.assertTrue(h_or.applies(orb_p1))
        self.assertFalse(h_or.applies(orb_m1))

        # 2. Multi-scale slope auditor catches Law of Small Numbers risk.
        rising = MultiScaleSlopeAuditor.audit(((6.0, 0.35), (8.0, 0.48), (10.0, 0.78), (12.0, 1.28)), 1.0)
        self.assertTrue(rising.law_of_small_numbers_risk)
        self.assertFalse(rising.below_threshold_at_end)
        decaying = MultiScaleSlopeAuditor.audit(((6.0, 1.20), (8.0, 0.90), (10.0, 0.65), (12.0, 0.40)), 1.0)
        self.assertFalse(decaying.law_of_small_numbers_risk)
        self.assertTrue(decaying.monotone_decreasing)
        self.assertTrue(decaying.below_threshold_at_end)

        # 3. End-to-end harness & exporters.
        harness = WuScreeningHarness(horizon=600, max_record_bits=12, shell_bits=6, mults=(2, 4))
        rep = harness.screen(
            FunctionalHypothesis("AlwaysFalse", lambda _orb: False),
            slope_points=((6.0, 0.8), (8.0, 0.6)),
        )
        self.assertTrue(rep.overall_passed)
        skel = rep.to_dead_end_skeleton("DE-9999", "Dummy test idea.")
        self.assertNotIn("\u2014", skel)
        self.assertIn("DE-9999", skel)
        t_json = rep.to_rust_sieve_treadmill_json("DummyProp", "Summary", "Mod")
        self.assertTrue(t_json["passes_foil_gate_wu16"])
        c_json = rep.to_candidate_spec_json("VOCAB_PROJECTION", "cls", "claim", {"VocabProjection": {}})
        self.assertEqual(c_json["family"], "VOCAB_PROJECTION")
        suite = WuHypothesisHarnessAnalyzer(horizon=600, max_record_bits=12).benchmark_reference_suite(export_rust_json=True)
        self.assertEqual(suite["n_hypotheses"], 3)
        self.assertEqual(len(suite["rust_treadmill_exports"]), 3)

    def test_wu_workbench_cli_json_roundtrips(self) -> None:
        cmds = (
            ["lab", "wu-sieve", "--window-bits", "8", "--max-record-bits", "12", "--horizon-l", "16", "--window-max-bits", "9", "--max-k-mod3", "3", "--json"],
            ["lab", "wu-sunit", "--max-record-bits", "12", "--max-horizon", "60", "--json"],
            ["lab", "wu-krasikov-dual", "--state-mode", "all", "--max-k-mod3", "2", "--j-mod2", "2", "--surplus-bins", "7", "--arch-bands", "3", "--json"],
            ["lab", "wu-screen", "--max-record-bits", "12", "--horizon", "600", "--export-rust-json", "--json"],
        )

        def _run_cli(argv: list) -> dict:
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(argv)
            self.assertEqual(rc, 0)
            return json.loads(buf.getvalue())

        outs = tuple(map(_run_cli, cmds))
        self.assertIn("scan", outs[0])
        self.assertEqual(outs[1]["exact_viols"], 0)
        self.assertTrue(outs[2]["weights_certified"])
        self.assertEqual(outs[3]["n_hypotheses"], 3)

    def test_baby_a_d_step_elimination_and_multistep_shift(self) -> None:
        def _check_orbit(spec: tuple) -> None:
            av, cv, x0, h_lim = spec
            eq = cbr.decompose_ordered_sunit(x0, h_lim, a_val=av, c_val=cv)
            self.assertTrue(eq.exact_holds)
            tuple(
                map(
                    lambda d_s: tuple(
                        map(
                            lambda r: self.assertTrue(r.exact_holds),
                            cbr.eliminate_d_step_run_pairs(eq, d_steps=d_s),
                        )
                    ),
                    (1, 2, 3),
                )
            )
            sh = cbr.audit_multistep_two_log_shift(x0, a_val=av, c_val=cv, horizon=h_lim, max_post_runs=3)
            self.assertEqual(sh["exact_viols"], 0)
            self.assertEqual(sh["d_odd_nonzero_viols"], 0)

        tuple(
            map(
                _check_orbit,
                (
                    (3, 1, 27, 58),
                    (3, 1, 703, 80),
                    (3, -1, 5, 60),
                    (3, 5, 123, 80),
                    (5, 1, 7, 50),
                ),
            )
        )

    def test_baby_a_k_stratified_tree_and_fugacity_dual(self) -> None:
        by_k = cbr.exact_ballot_tree_by_zero_runs(12, a_val=3, c_val=1)
        self.assertEqual(sum(map(len, by_k.values())), 226)
        cmp_res = cbr.k_stratified_null_comparison(horizon=12, k_max=4, seed=7)
        self.assertEqual(cmp_res["total_words"], 226)
        self.assertEqual(cmp_res["cum_mu_pos"], 27)

        # Verify prepend zero-run transition count matches OrderedSUnitEquation.num_zero_runs.
        def _count_prepend_onsets(bits: tuple) -> int:
            def _step(acc: tuple, b_new: int) -> tuple:
                last_b, cnt = acc
                inc = 1 if (b_new == 1 and last_b == 0) else 0
                return (b_new, cnt + inc)

            return functools.reduce(_step, bits[::-1], (1, 0))[1]

        eq27 = cbr.decompose_ordered_sunit(27, 58, a_val=3, c_val=1)
        orb_bits = cbr.ShortcutMap(3, 1).orbit(27, 58).word.as_tuple
        self.assertEqual(_count_prepend_onsets(orb_bits), eq27.num_zero_runs)

        # Verify mod3_fugacity and mod3_surplus_fugacity exact Fraction super-invariant + perturbation rejection.
        sp_f = TransferStateSpace(
            state_mode="mod3_fugacity",
            k_mod3=3,
            excise_mode="neg1",
            zero_run_lambda=Fraction(1, 5),
        )
        op_f = CoupledPrependOperator.build(sp_f)
        kd = KrasikovDualWorkbenchAnalyzer(alpha_num=1488, alpha_den=1000)
        karp_f, _ = kd.karp_cycle(op_f)
        self.assertLess(karp_f, 1.0)
        pot_f = ExactDualVerifier.compute_candidate_potential(op_f, rho_target=0.8)
        cert_f = ExactDualVerifier.verify_exact_superinvariant(op_f, pot_f, Fraction(95, 100))
        self.assertTrue(cert_f["certified"])
        exact_r = cert_f["exact_rho_bound"]
        self.assertIsInstance(exact_r, Fraction)
        pert_f = ExactDualVerifier.verify_exact_superinvariant(op_f, pot_f, exact_r - Fraction(1, 10 ** 12))
        self.assertFalse(pert_f["certified"])

        sweep = kd.fugacity_sweep(
            k_values=(3,),
            lambdas=(Fraction(1, 1), Fraction(1, 5)),
            state_modes=("mod3_surplus_fugacity",),
            excise_modes=("int_cycles",),
            surplus_bins=8,
        )
        self.assertEqual(sweep["n_configs"], 2)
        self.assertTrue(all(map(lambda r: r["lt_1"], sweep["rows"])))

    def test_baby_a_analyzer_snf_and_cli(self) -> None:
        sample_rows = ((1, 2, 3), (4, 5, 6), (7, 8, 10))
        rk_q, _, _ = cbr.rref_rank_mod_or_frac(sample_rows, 3, None)
        rk_2, _, _ = cbr.rref_rank_mod_or_frac(sample_rows, 3, 2)
        rk_3, _, _ = cbr.rref_rank_mod_or_frac(sample_rows, 3, 3)
        self.assertEqual((rk_q, rk_2, rk_3), (3, 3, 2))
        self.assertEqual(cbr.exact_det_int_fallback(sample_rows), -3)

        az = cbr.BabyAOrderedSUnitAnalyzer(max_record_bits=12, l_cap=600)
        res = az.run_all(max_horizon_l=12, max_k_mod3=3)
        self.assertEqual(res["exact_viols"], 0)
        self.assertIn(res["verdict"], ("BREAKTHROUGH_CANDIDATE", "BARRIER_CERTIFIED_LOG_DE0249"))

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main([
                "lab", "baby-a-sunit",
                "--max-horizon-l", "12",
                "--max-record-bits", "12",
                "--max-k-mod3", "3",
                "--json",
            ])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["exact_viols"], 0)
        self.assertIn("one_run_asymptotics", parsed)

    def test_baby_c_hasse_multiplicity_and_hermite_pade_identities(self) -> None:
        p1 = cbr.audit_hasse_multiplicity_coupled_det(horizons=(10,), seed=42)
        self.assertEqual(p1["exact_viols"], 0)
        self.assertFalse(p1["any_beats_controls"])
        self.assertEqual(len(p1["rows"]), 3)
        self.assertTrue(all(map(lambda r: r["pos"][0] == 10 and r["rk_def"] == 0, p1["rows"])))

        p2 = cbr.audit_hermite_pade_and_casoratian(pade_degrees=(2,))
        self.assertEqual(p2["exact_viols"], 0)
        self.assertTrue(p2["all_mono_ok"])
        f1d_rows = tuple(filter(lambda r: r["label"] == "F1d@L60", p2["rows"]))
        self.assertEqual(len(f1d_rows), 1)
        self.assertEqual(f1d_rows[0]["cas0_frac"], 1.0)
        self.assertGreater(f1d_rows[0]["ker_dim"], 1)

    def test_baby_c_complex_mahler_mellin_and_root_chain_identities(self) -> None:
        p3 = cbr.audit_complex_mahler_fourier_mellin(
            tree_horizons=(8, 10),
            max_k_mod3=2,
            max_record_bits=10,
            l_cap=80,
            seed=42,
        )
        self.assertEqual(p3["exact_viols"], 0)
        self.assertTrue(all(map(lambda r: abs(r["rho_uniform_hat"] - r["f_alpha_star"]) <= 1e-4, p3["operator_rows"])))
        self.assertTrue(all(map(lambda r: r["rho_dirac"] > 1.0, p3["rational_eigen_rows"])))

        p4 = cbr.audit_backward_root_chain_and_wu_screen(max_record_bits=10, wu_horizon=600)
        self.assertEqual(p4["exact_viols"], 0)
        self.assertTrue(p4["min_chain_exceeds_crit"])
        self.assertGreater(p4["min_chain_pi2_v1"], p4["pi2_crit_share"])
        self.assertFalse(p4["any_wu_passed"])
        self.assertTrue(all(map(lambda r: r["div3_surv_frac"] == 0.33333, p4["mod3d_rows"])))

    def test_baby_c_analyzer_and_cli(self) -> None:
        az = cbr.BabyCAuxiliaryMahlerAnalyzer(max_record_bits=10, l_cap=600)
        res = az.run_all(max_tree_l=10, max_k_mod3=2, max_pade_deg=2)
        self.assertEqual(res["exact_viols"], 0)
        self.assertEqual(res["verdict"], "BARRIER_CERTIFIED_LOG_DE0250")

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main([
                "lab", "baby-c-mahler",
                "--max-tree-l", "10",
                "--max-record-bits", "10",
                "--max-k-mod3", "2",
                "--max-pade-deg", "2",
                "--json",
            ])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["exact_viols"], 0)
        self.assertIn("pillar3_complex_mahler", parsed)

    def test_baby_b_l4_twin_parallelogram_and_discrete_dft_identities(self) -> None:
        p1 = cbr.audit_twisted_l2q_twin_parallelogram(max_bits=10)
        self.assertEqual(p1.exact_viols, 0)
        self.assertEqual(p1.l2q_viols, 0)
        self.assertEqual(p1.twisted_l4_viols, 0)
        self.assertEqual(p1.s4_diff_l4_viols, 0)
        self.assertGreater(p1.gain_at_max_bits, 20.0)

        p2 = cbr.audit_discrete_dft_single_slice_mellin(max_slice_bits=8)
        self.assertEqual(p2.exact_viols, 0)
        self.assertLess(p2.dft_extract_max_err, 1e-12)
        self.assertEqual(p2.dft_slice_l4_viols, 0)
        self.assertEqual(p2.corner_s4_viols, 0)

    def test_baby_b_single_slice_binomial_mellin_and_clearance(self) -> None:
        p2 = cbr.audit_discrete_dft_single_slice_mellin(max_slice_bits=10)
        self.assertEqual(p2.exact_viols, 0)
        self.assertLess(p2.binom_conv_max_err, 1e-10)
        self.assertEqual(p2.coset_window_viols, 0)

        p3 = cbr.audit_mellin_clearance_ladder()
        row006 = p3.rows[0]
        self.assertGreater(row006["alpha_595_mu_l4"], 0.963)
        self.assertGreater(row006["alpha_595_slice_l4"], 0.9635)
        self.assertGreater(row006["alpha_595_slice_l4"], row006["alpha_593_V"] + 0.03)
        self.assertGreater(p3.headroom_exhausted_delta006, 0.90)
        self.assertGreater(p3.rows[-1]["alpha_595_slice_l4"], 0.996)

    def test_baby_b_analyzer_cli_and_lean595_oracle(self) -> None:
        res = cbr.BabyBL4MellinAnalyzer.run_full_audit(max_bits=10, max_slice_bits=8)
        self.assertEqual(res["exact_viols"], 0)
        self.assertIn("l4_parallelogram", res)
        self.assertIn("single_slice_mellin", res)
        self.assertIn("signed_top_band", res)
        self.assertLess(res["signed_top_band"]["foil1a_antisym_max_err"], 1e-12)

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main([
                "lab", "baby-b-mellin",
                "--max-bits", "10",
                "--max-slice-bits", "8",
                "--json",
            ])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["exact_viols"], 0)
        self.assertEqual(parsed["clearance_ladder"]["rows"][0]["alpha_595_slice_l4"], 0.96374)

    def test_aperiodic_telescoping_and_reciprocal_sum_lean596_oracle(self) -> None:
        p1 = cbr.audit_arbitrary_k_telescoping_and_reciprocal_sum()
        self.assertEqual(p1.exact_viols, 0)
        self.assertEqual(p1.recip_viols, 0)
        self.assertEqual(p1.sign_viols, 0)
        self.assertEqual(p1.plateau_viols, 0)
        self.assertFalse(p1.wu_screen_summary["overall_passed"])

    def test_furstenberg_scenery_slice_rank_and_pointwise_mod3_probe(self) -> None:
        p2 = cbr.audit_single_orbit_furstenberg_scenery(seed=42)
        self.assertEqual(p2.exact_viols, 0)
        self.assertFalse(p2.wu_screen_summary["overall_passed"])

        p3 = cbr.audit_slice_rank_stepanov_and_corvaja_zannier(max_tensor_l=12, seed=42)
        self.assertEqual(p3.exact_viols, 0)
        row12 = p3.tensor_rows[-1]
        self.assertEqual(row12["pos_rk_qq"], row12["neg_rk_qq"])

        p4 = cbr.audit_pointwise_equidistribution_and_top_mod3_split(max_bits=12)
        self.assertEqual(p4.exact_viols, 0)
        self.assertGreater(p4.eta_max_mu, 0.35)
        self.assertGreater(p4.eta_max_slice, 0.37)

    def test_aperiodic_rigidity_analyzer_and_cli(self) -> None:
        res = cbr.AperiodicRigidityTelescopingAnalyzer.run_full_audit(max_tensor_l=10, max_bits=12)
        self.assertEqual(res["exact_viols"], 0)
        self.assertEqual(res["verdict"], "REGIME_B_UNRESOLVED_LOG_DE0252_PROMOTE_TRACK_4A_596")

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main([
                "lab", "aperiodic-telescoping",
                "--max-tensor-l", "10",
                "--max-bits", "12",
                "--json",
            ])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["exact_viols"], 0)
        self.assertIn("pillar4_pointwise_mod3", parsed)

    def test_adelic_product_mersenne_and_aperiodic_local_time_lean597_oracle(self) -> None:
        p1 = cbr.audit_multirun_adelic_product_and_mersenne_reflection(max_d=8)
        self.assertEqual(p1.exact_viols, 0)
        self.assertEqual(p1.mersenne_viols, 0)
        self.assertLess(p1.growth_base_n3_eps01, 1.34)
        self.assertLess(p1.growth_base_n3_eps01, p1.growth_base_584)
        self.assertFalse(p1.wu_screen_summary["overall_passed"])

        p2 = cbr.audit_aperiodic_partition_local_time_and_sum_product()
        self.assertEqual(p2.exact_viols, 0)
        self.assertFalse(p2.wu_screen_summary["overall_passed"])

    def test_mitm_lock_and_signed_v3_peeling_lean597_probe(self) -> None:
        p3 = cbr.audit_past_future_mitm_lock_and_collision_spectrum(mid_ls=(10, 12))
        self.assertEqual(p3.exact_viols, 0)
        lock_by_lbl = dict(map(lambda r: (str(r["label"]), float(r["phi_mitm"])), p3.lock_rows))
        self.assertGreater(lock_by_lbl["3x+1@27"], 0.7)
        self.assertEqual(lock_by_lbl["Foil1d@L60"], 0.0)
        self.assertEqual(lock_by_lbl["Foil3@L60"], 0.0)

        p4 = cbr.audit_signed_v3_peeling_top_mellin_band(max_bits=12)
        self.assertEqual(p4.exact_viols, 0)

    def test_adelic_subspace_mitm_analyzer_and_cli(self) -> None:
        res = cbr.AdelicSubspaceMitmAnalyzer.run_full_audit(max_d=6, max_bits=12)
        self.assertEqual(res["exact_viols"], 0)
        self.assertEqual(res["verdict"], "ROUND3_REGIME_B_OPEN_LOG_DE0253_PROMOTE_597")

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main([
                "lab", "adelic-subspace-mitm",
                "--max-d", "6",
                "--max-bits", "12",
                "--json",
            ])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["exact_viols"], 0)
        self.assertIn("pillar4_signed_v3_peeling", parsed)

    def test_two_adic_peeling_and_subspace_nondegeneracy_lean598_oracle(self) -> None:
        r1 = cbr.audit_two_adic_peeling_and_subspace_nondegeneracy()
        self.assertEqual(r1.exact_viols, 0)
        self.assertEqual(r1.height_viols, 0)
        self.assertEqual(r1.primitive_viols, 0)
        self.assertEqual(r1.theorem_a_viols, 0)
        self.assertEqual(r1.theorem_b_viols, 0)
        self.assertEqual(r1.small_constructive_m_viols, 0)
        self.assertLess(r1.multiplier_eps001, 2.0)

    def test_regime_b_case2_collapse_and_full_v3_backbone_probe(self) -> None:
        r2 = cbr.audit_regime_b_case2_collapse_and_residual(max_d=8)
        self.assertEqual(r2.exact_viols, 0)
        rows_3x1 = tuple(filter(lambda r: str(r["label"]).startswith("3x+1@"), r2.rows))
        self.assertGreaterEqual(len(rows_3x1), 1)
        tuple(map(lambda r: self.assertLessEqual(int(r["h_min"]), 4), rows_3x1))
        tuple(map(lambda r: self.assertGreater(float(r["log2_coll"]), 0.0), rows_3x1))

        r3 = cbr.audit_full_depth_v3_backbone_and_signed_cancellation(max_bits=12)
        self.assertEqual(r3.exact_viols, 0)
        self.assertFalse(r3.any_off_backbone_cs_below_1)

        r4 = cbr.audit_small_q_extended_mersenne_and_wu_screen(max_u=30)
        self.assertEqual(r4.exact_viols, 0)
        self.assertEqual(r4.mod8_eq3_rule_viols, 0)

    def test_peeling_subspace_backbone_analyzer_and_cli(self) -> None:
        res = cbr.PeelingSubspaceBackboneAnalyzer.run_full_audit(max_d=6, max_bits=12, max_u=24)
        self.assertEqual(res["exact_viols"], 0)
        self.assertEqual(
            res["verdict"],
            "ROUND4_PEELING_OK_REGIME_B_OPEN_LOG_DE0254_PROMOTE_598",
        )

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main([
                "lab", "peeling-subspace-backbone",
                "--max-d", "6",
                "--max-bits", "12",
                "--max-u", "24",
                "--json",
            ])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["exact_viols"], 0)
        self.assertIn("pillar3_full_v3_backbone", parsed)

    def test_actual_orbit_extraction_and_unit_compression_lean599_oracle(self) -> None:
        st, tm, u_vals, r_vals, q_vals = cbr.extract_iter_shortcut_run_pairs(27, 4)
        self.assertEqual(len(st), 5)
        self.assertEqual(len(tm), 5)
        self.assertEqual(len(u_vals), 5)
        self.assertEqual(len(r_vals), 4)
        self.assertEqual(len(q_vals), 5)
        u_d, t_d, terms = cbr.compress_run_pair_terms(1, u_vals, r_vals, 4)
        self.assertGreater(u_d, 0)
        self.assertGreater(t_d, 0)
        self.assertGreaterEqual(len(terms), 4)

        a1 = cbr.audit_actual_orbit_run_pair_extraction_and_unit_compression()
        self.assertEqual(a1.exact_viols, 0)
        self.assertEqual(a1.extract_viols, 0)
        self.assertEqual(a1.drift_viols, 0)
        self.assertEqual(a1.ballot_floor_viols, 0)
        self.assertEqual(a1.compress_sum_viols, 0)
        self.assertEqual(a1.compress_slack_viols, 0)
        rows_3x1 = tuple(filter(lambda r: str(r["label"]).startswith("3x+1@"), a1.rows))
        self.assertGreaterEqual(len(rows_3x1), 1)
        tuple(map(lambda r: self.assertGreaterEqual(int(r["h_min_comp"]), 3), rows_3x1))
        tuple(map(lambda r: self.assertLess(int(r["n_comp"]), int(r["n_uncomp"])), rows_3x1))

    def test_krasikov_bi_radix_barrier_and_cohomology_probe(self) -> None:
        a2 = cbr.audit_krasikov_supercritical_bi_radix_barrier(max_j2=8, max_k3=6)
        self.assertEqual(a2.exact_viols, 0)
        by_word = dict(map(lambda r: (str(r["word"]), r), a2.word_rows))
        self.assertTrue(bool(by_word["110"]["cyc2_ok"]))
        self.assertTrue(bool(by_word["110"]["cyc3_ok"]))
        self.assertGreater(float(by_word["110"]["geo_mean"]), 1.0)
        self.assertTrue(bool(by_word["11011011010"]["cyc2_ok"]))
        self.assertTrue(bool(by_word["11011011010"]["cyc3_ok"]))
        self.assertGreater(float(by_word["11011011010"]["geo_mean"]), 1.0)
        self.assertTrue(all(map(lambda r: bool(r["ok"]), a2.fugacity_rows)))

        a3 = cbr.audit_orbit_partition_cohomology_and_multiscale_biradix_rigidity()
        self.assertEqual(a3.exact_viols, 0)
        self.assertEqual(a3.mellin_viols, 0)
        self.assertEqual(a3.laplace_viols, 0)
        self.assertEqual(a3.powsum_viols, 0)

        a4 = cbr.audit_multi_valley_checkpoint_biradix_determinants()
        self.assertEqual(a4.exact_viols, 0)

    def test_orbit_subspace_rigidity_analyzer_and_cli(self) -> None:
        res = cbr.ActualOrbitSubspaceRigidityAnalyzer().run_all(max_j2=8, max_k3=6)
        self.assertEqual(res["exact_viols"], 0)
        self.assertFalse(bool(res["any_regime_b_pass"]))

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main([
                "lab", "orbit-subspace-rigidity",
                "--max-j2", "8",
                "--max-k3", "6",
                "--json",
            ])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["exact_viols"], 0)
        self.assertFalse(bool(parsed["any_regime_b_pass"]))
        self.assertIn("audit2_krasikov_biradix_barrier", parsed)

    def test_pascal_ray_greens_and_mod3_sibling_diff_lean600_oracle(self) -> None:
        rep = cbr.audit_pascal_ray_greens_and_cancellation_anatomy(max_bits=10, max_slice_bits=8)
        self.assertEqual(rep.exact_viols, 0)
        self.assertEqual(rep.mu_ray_viols, 0)
        self.assertEqual(rep.slice_ray_viols, 0)
        self.assertLess(rep.green_recon_max_err, 1e-12)
        self.assertEqual(rep.phase_defect_viols, 0)
        self.assertLess(rep.conserv_max_err, 1e-12)
        self.assertEqual(rep.jensen_viols, 0)
        self.assertEqual(rep.sibling_mod3_viols, 0)
        self.assertGreaterEqual(len(rep.ray_rows), 1)
        self.assertGreaterEqual(len(rep.anatomy_rows), 1)

    def test_zero_wrap_weighted_mellin_parseval_and_multisplit_probe(self) -> None:
        mrep = cbr.audit_zero_wrap_weighted_mellin_and_bilinear_subshell(max_bits=14)
        self.assertEqual(mrep.exact_viols, 0)
        self.assertLess(mrep.parseval_max_err, 1e-10)
        self.assertEqual(mrep.inv_succ_viols, 0)
        self.assertFalse(mrep.any_breaks_96693_ceiling)
        b14 = tuple(filter(lambda r: int(r["B"]) == 14, mrep.subshell_rows))
        self.assertEqual(len(b14), 1)
        self.assertFalse(bool(b14[0]["below_1"]))
        self.assertGreater(float(b14[0]["half_val"]), 1.0)

        crep = cbr.audit_run_pair_three_adic_cumulant_and_carry_correlation()
        self.assertEqual(crep.exact_viols, 0)
        self.assertEqual(crep.parity_mod3_viols, 0)
        self.assertEqual(crep.v3_ultrametric_viols, 0)
        self.assertTrue(all(map(lambda s: not bool(s["overall_passed"]), crep.screening)))

        srep = cbr.audit_multisplit_mitm_resultant_and_syzygy(max_l=14)
        self.assertEqual(srep.exact_viols, 0)
        self.assertEqual(srep.mitm_lock_viols, 0)
        self.assertTrue(all(map(lambda s: not bool(s["overall_passed"]), srep.screening)))

    def test_pascal_ray_greens_analyzer_and_cli(self) -> None:
        res = cbr.PascalRayGreensSignedMellinAnalyzer().run_all(max_bits=10, max_slice_bits=8)
        self.assertEqual(res["exact_viols"], 0)
        self.assertFalse(bool(res["any_breaks_96693_ceiling"]))
        self.assertFalse(bool(res["any_regime_b_pass"]))

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main([
                "lab", "ray-greens-signed-mellin",
                "--max-bits", "10",
                "--max-slice-bits", "8",
                "--json",
            ])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["exact_viols"], 0)
        self.assertFalse(bool(parsed["any_breaks_96693_ceiling"]))
        self.assertFalse(bool(parsed["any_regime_b_pass"]))
        self.assertIn("audit1_pascal_ray_greens", parsed)


# APAF Bioinformatics | test_wu_workbench.py | Approved | 2026-12-20
