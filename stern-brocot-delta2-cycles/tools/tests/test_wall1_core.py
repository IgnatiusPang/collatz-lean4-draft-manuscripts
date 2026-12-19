"""Core Wall 1 Lab AST hygiene, Lean #580-#590 oracles, & architectural guards."""

from __future__ import annotations

import ast
from collections import Counter
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    BallotSkeleton,
    BallotSwapTrapezoidConfig,
    BallotSwapTrapezoidProbe,
    Base32Config,
    Base32NumerationProbe,
    BohrL2SieveConfig,
    BohrL2SieveProbe,
    BohrSlabAnalyzer,
    CRAMER_TILT,
    CarryQuotientUnwrapConfig,
    CarryQuotientUnwrapProbe,
    DeterminantRankConfig,
    DeterminantRankProbe,
    DeterminantValuationConfig,
    FareyVertexLoudConfig,
    FareyVertexLoudProbe,
    FoilGate,
    Ghost,
    GhostScanConfig,
    GhostScanProbe,
    HAS_SYMPY,
    HomogeneityProbe,
    MultiCutTowerConfig,
    MultiCutTowerProbe,
    Orbit,
    ParityWord,
    PrimitiveOnlyHypothesis,
    QuietSlabCofactorProbe,
    QuietSlabConfig,
    QuotientChainConfig,
    QuotientChainHypothesis,
    QuotientChainProbe,
    ScaleInvariantBallotHypothesis,
    ShortcutMap,
    SwapGrid2D,
    TargetShellFixedOffsetHypothesis,
    ThreeBlockHybridBohrConfig,
    ThreeBlockHybridBohrProbe,
    ThreeRegimeKInvariantConfig,
    ThreeRegimeKInvariantProbe,
    TransducerTwinGapKConfig,
    TransducerTwinGapKProbe,
    TranslatedShellBlindHypothesis,
    TwoAdicDeterminantValuationProbe,
    UpwardChainConfig,
    UpwardChainProbe,
    Verdict,
    VerticalBase3CorridorConfig,
    VerticalBase3CorridorProbe,
    analyze_homogeneity,
    ballot_log_concavity_and_corridor_audit,
    base3_zero_block_expansion_audit,
    bezout_farey_subset_audit,
    block1_fiber_factor_audit,
    carry_quotient_unwrap_and_reciprocal_audit,
    collinearity_bad_freq_multiplicity_probe,
    conditioned_ballot_bridge_audit,
    cycle_sum_C,
    discrete_trapezoid_transfer_audit,
    effective_two_log_iteration_audit,
    even_step_ballot_swap_audit,
    exact_four_pow_zv_and_near_half_audit,
    exponential_horizon_linear_k_floor,
    extract_odd_quotient_chain,
    foil2_continuation_separation,
    from_base32_digits,
    gap_g_k_persistence_and_small_j_divisibility_audit,
    jensen_parseval_diagonal_barrier_audit,
    legacy_carry_snapshot,
    legacy_cycle_sum,
    linear_k_unwrapped_sniper_probe,
    log_concave_left_mode_and_corridor_escape_audit,
    one_run_cut_endpoints,
    prefix_injection_and_ballot_monotonicity_audit,
    pythagorean_twin_and_cross_regime_collinearity_audit,
    regime3_lattice_collinearity_audit,
    shifted_defect_symbolic,
    small_gamma_k_invariant_and_trap_escape_audit,
    theoretical_cut_ceilings,
    three_block_hybrid_bohr_check,
    three_regime_l2_energy_and_supermartingale_audit,
    to_base32_digits,
    transducer_2d_and_endpoint_zv_audit,
    two_block_three_adic_convolution_check,
    two_step_vertical_supermartingale_audit,
    universal_farey_quiet_slab_audit,
    universal_k_horizon_ceiling,
    verify_multi_cut_divisibility,
    verify_odd_quotient_recurrence,
    verify_universal_k_altitude_ceiling,
    vertex_loud_supermartingale_and_linear_k_probe,
    vertical_recurrence_and_two_adic_window_audit,
)


class TestWall1LabCore(unittest.TestCase):
    """Core Wall 1 Lab AST hygiene, Lean #580-#590 oracles, & architectural guards."""

    def test_wall1_lab_ast_zero_loops_and_apaf_hygiene(self) -> None:
        tools_path = Path(TOOLS_DIR)
        tool_files = tuple(
            sorted(
                filter(
                    lambda p: ".venv" not in p.parts and "__pycache__" not in p.parts,
                    tools_path.rglob("*.py"),
                )
            )
        )
        zenodo_path = tools_path.parent.parent / "scripts" / "zenodo_deposit.py"
        py_files = tool_files + ((zenodo_path,) if zenodo_path.is_file() else ())
        self.assertGreaterEqual(len(py_files), 60)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
        loop_types = (ast.For, ast.AsyncFor, ast.While)

        def _is_nested_comp(node: ast.AST) -> bool:
            return any(
                child is not node and isinstance(child, comp_types)
                for child in ast.walk(node)
            )

        def _check_node(path: Path, node: ast.AST) -> None:
            self.assertNotIsInstance(node, loop_types, f"Loop found in {path}")
            if isinstance(node, comp_types):
                self.assertLessEqual(len(node.generators), 1, f"Multi-clause comprehension in {path}")
                self.assertFalse(_is_nested_comp(node), f"Nested comprehension in {path}")
            if isinstance(node, ast.ImportFrom) and node.module != "__future__":
                mod = node.module or ""
                is_local = (
                    node.level >= 1
                    or mod.startswith("collatz_cbr")
                    or mod.startswith("scripts")
                )
                if is_local:
                    bad = tuple(filter(lambda a: a.name.startswith("_"), node.names))
                    self.assertEqual(
                        bad,
                        (),
                        f"Private cross-module import {[a.name for a in bad]} from {mod} in {path}",
                    )

        def _check_file(path: Path) -> None:
            src = path.read_text(encoding="utf-8")
            self.assertNotIn("\u2014", src, f"Em dash found in {path}")
            self.assertIn(
                f"# APAF Bioinformatics | {path.name} | Approved |",
                src,
                f"Missing APAF footer in {path}",
            )
            self.assertLess(len(src.splitlines()), 1000, f"{path.name} >= 1000 lines")
            tree = ast.parse(src, filename=str(path))
            tuple(map(lambda n: _check_node(path, n), ast.walk(tree)))

        tuple(map(_check_file, py_files))

    def test_lean580_oracle_parity(self) -> None:
        # 1. Exact wordC, zeroWordC, conservation, and legacy_cycle_sum parity.
        w_sample = ParityWord.from_bits((1, 0, 1, 1, 0, 1, 1, 0, 1))
        self.assertEqual(w_sample.word_c, cycle_sum_C(w_sample.as_tuple))
        self.assertEqual(legacy_cycle_sum(w_sample), w_sample.word_c)
        self.assertEqual(
            w_sample.word_c + (1 << w_sample.length),
            (3 ** w_sample.ones) + w_sample.zero_word_c,
        )

        # 2. Exact singleZeroRunWord trailing-ones identity from Lean #580.
        def _check_single_run(urb: tuple[int, int, int]) -> None:
            u, r, b = urb
            w_run = ParityWord.single_zero_run(u, r, b)
            self.assertEqual(w_run.ones, u + b)
            self.assertEqual(w_run.zero_word_c, (3 ** b) * (1 << u) * ((1 << r) - 1))

        tuple(map(_check_single_run, ((1, 2, 3), (3, 1, 7), (4, 5, 12))))

        # 3. Universal 3x + c shifted-defect telescoping identity across odd c.
        def _check_defect(cx: tuple[int, int]) -> None:
            c_val, x0 = cx
            sm = ShortcutMap(3, c_val)
            orb = sm.orbit(x0, 14)
            cp = orb.checkpoints
            lhs = (1 << cp["L2"]) * (cp["y_L2"] + c_val)
            rhs = cp["pow3_m2"] * (x0 + c_val) + c_val * cp["zero_c_L2"]
            self.assertEqual(lhs, rhs)
            if sm.legacy_map_name is not None:
                self.assertTrue(legacy_carry_snapshot(orb)["supported"])

        tuple(map(_check_defect, itertools.product((1, -1, 5, -7, -53, 35), (5, 19, 27, 65))))

        # 4. #580 singleZeroRunWord supercritical evacuation at B = 2 (S <= 40).
        bits = 2

        def _check_evac_pair(ur: tuple[int, int]) -> None:
            u, r = ur
            b_hi = 20 * bits - u - r + 1

            def _check_b(b: int) -> None:
                w = ParityWord.single_zero_run(u, r, b)
                if (3 ** w.ones) > (1 << w.length):
                    g = Ghost(word=w, B=bits, horizon_bits=21 * bits, c=1)
                    self.assertGreaterEqual(g.z_mod_2K, 1 << (bits + 1))

            tuple(map(_check_b, range(1, b_hi)))

        tuple(map(_check_evac_pair, itertools.product(range(1, 8), range(1, 6))))

        # 5. Foil 1b growing-offset exact cycles (5k under 3x-k, 19k under 3x+5k).
        def _check_foil1b_k(k: int) -> None:
            orb_m = ShortcutMap(3, -k).orbit(5 * k, 120)
            self.assertTrue(orb_m.in_strict_ballot)
            self.assertEqual(ShortcutMap(3, -k).step(ShortcutMap(3, -k).step(ShortcutMap(3, -k).step(5 * k))), 5 * k)
            orb_p = ShortcutMap(3, 5 * k).orbit(19 * k, 5)
            self.assertTrue(orb_p.is_periodic_cycle)
            self.assertTrue(orb_p.is_forward_minimum)

        tuple(map(_check_foil1b_k, (13, 25)))

    def test_foil_gate_primitive_vs_scaled_separation(self) -> None:
        gate = FoilGate.default(bits_list=(6, 8))

        rep_scale = gate.screen(ScaleInvariantBallotHypothesis())
        self.assertEqual(rep_scale.verdict, Verdict.KILLED)
        self.assertGreater(rep_scale.scaled_summary["killed"], 0)
        self.assertGreater(rep_scale.primitive_summary["killed"], 0)

        rep_prim = gate.screen(PrimitiveOnlyHypothesis())
        self.assertEqual(rep_prim.verdict, Verdict.KILLED)
        self.assertEqual(rep_prim.scaled_summary["killed"], 0)
        self.assertGreater(rep_prim.primitive_summary["killed"], 0)
        self.assertTrue(any(k.startswith("foil1b_primitive_") for k in rep_prim.killed_by))

        rep_shell = gate.screen(TranslatedShellBlindHypothesis())
        self.assertEqual(rep_shell.verdict, Verdict.KILLED)
        self.assertTrue(all(k.startswith("foil3_") for k in rep_shell.killed_by))

        rep_sharp = gate.screen(TargetShellFixedOffsetHypothesis())
        self.assertEqual(rep_sharp.verdict, Verdict.PASSED)
        self.assertEqual(rep_sharp.killed_by, ())

    def test_dual_mode_homogeneity_numeric_and_algebra(self) -> None:
        res = HomogeneityProbe().run()
        self.assertEqual(res.verdict, Verdict.PASSED)
        by_name = {r["name"]: r for r in res.metrics["reports"]}
        self.assertEqual(by_name["shifted_linear_defect_identity"]["classification"], "homogeneous")
        self.assertEqual(by_name["offset_dominance_box_bound"]["classification"], "archimedean_non_homogeneous")
        self.assertEqual(by_name["primitive_coprime_filter"]["classification"], "multiplicative_non_homogeneous")
        self.assertFalse(by_name["archimedean_plus_primitive_guard"]["is_homogeneous"])

        concrete = shifted_defect_symbolic((2, 2, 3))
        self.assertTrue(concrete["conservation_identity_ok"])
        self.assertEqual(concrete["trailing_ones"], 3)
        self.assertGreaterEqual(concrete["v3_zeroWordC"], 3)
        self.assertEqual(concrete["v2_zeroWordC"], 2)
        self.assertEqual(shifted_defect_symbolic((2, 1, 3))["v3_zeroWordC"], 3)

        rep_deg1 = analyze_homogeneity(
            "standalone_deg1_scale_fn",
            numeric_fn=lambda x0, c_v: (3 * x0 + c_v) // 2,
            sample_count=10,
        )
        self.assertTrue(rep_deg1.is_homogeneous)

        rep_nonhom = analyze_homogeneity(
            "standalone_mixed_degree_fn",
            numeric_fn=lambda x0, c_v: x0 + c_v * c_v,
            sample_count=10,
        )
        self.assertFalse(rep_nonhom.is_homogeneous)

    @unittest.skipUnless(HAS_SYMPY, "SymPy is required for symbolic homogeneity mode")
    def test_sympy_symbolic_mode(self) -> None:
        res = HomogeneityProbe().run()
        self.assertEqual(res.evidence_mode, "dual_sympy_and_numeric")
        by_name = {r["name"]: r for r in res.metrics["reports"]}
        self.assertTrue(by_name["shifted_linear_defect_identity"]["symbolic_checked"])
        self.assertTrue(by_name["shifted_linear_defect_identity"]["symbolic_homogeneous"])
        self.assertFalse(by_name["offset_dominance_box_bound"]["symbolic_homogeneous"])
        param = shifted_defect_symbolic(None)
        self.assertIn("zeroWordC_sympy", param["sympy"])

    def test_determinant_rank_ghost_scan_and_lab_cli(self) -> None:
        det_res = DeterminantRankProbe().run(DeterminantRankConfig(bits_list=(6,), max_degree=3, seed=7))
        self.assertIn(det_res.verdict, (Verdict.PASSED, Verdict.KILLED))
        skel = det_res.to_dead_end_skeleton("DE-9999")
        self.assertIn("DE-9999", skel)
        self.assertNotIn("\u2014", skel)

        # Exhaustive k=1 scan at B=2 must return PASSED (consistent with #580).
        gh_exh = GhostScanProbe().run(
            GhostScanConfig(bits_list=(2,), k_runs_list=(1,), exhaustive_cap=50000, sample_size=0)
        )
        self.assertEqual(gh_exh.verdict, Verdict.PASSED)
        self.assertEqual(gh_exh.evidence_mode, "exhaustive")
        self.assertEqual(gh_exh.metrics["total_target_box_hits"], 0)

        # Sampled scan with zero hits must report INCONCLUSIVE (strict verdict rule).
        gh_samp = GhostScanProbe().run(
            GhostScanConfig(
                bits_list=(4,),
                k_runs_list=(2,),
                exhaustive_cap=50,
                sample_size=25,
                strict_ballot_only=True,
                seed=11,
            )
        )
        if gh_samp.metrics["total_target_box_hits"] == 0:
            self.assertEqual(gh_samp.verdict, Verdict.INCONCLUSIVE)

        cli_path = os.path.join(TOOLS_DIR, "cbr.py")

        def _run_cli_json(subcmd: list[str]) -> None:
            proc = subprocess.run(
                [sys.executable, cli_path] + subcmd,
                check=True,
                capture_output=True,
                text=True,
            )
            self.assertIsInstance(json.loads(proc.stdout), dict)

        tuple(
            map(
                _run_cli_json,
                (
                    ["lab", "symbolic", "--json"],
                    ["lab", "foil-screen", "--bits", "6", "--json"],
                    ["lab", "det-rank", "--bits", "6", "--max-degree", "3", "--json"],
                    ["lab", "ghost-scan", "--bits", "2", "--k-runs", "1", "--exhaustive-cap", "50000", "--json"],
                    ["lab", "multi-cut", "--bits", "2,3", "--k-max", "3", "--samples", "200", "--json"],
                    ["lab", "det-val", "--bits", "6,8", "--json"],
                    ["lab", "quiet-slabs", "--bits", "20,40", "--json"],
                ),
            )
        )

    def test_lean582_multi_cut_oracle_and_track_bc_probes(self) -> None:
        # Lean #582 oracle 1: universal zeroWordC tail-split at every prefix cut S_j <= S.
        word_k2 = ParityWord.from_runs((2, 1, 2, 2, 3), start_bit=1)
        s_full = word_k2.length
        m_full = word_k2.ones
        def _check_tail_split(s_j: int) -> None:
            pref = word_k2.prefix(s_j)
            diff = word_k2.zero_word_c - (3 ** (m_full - pref.ones)) * pref.zero_word_c
            self.assertGreaterEqual(diff, 0)
            self.assertEqual(diff % (1 << s_j), 0)

        tuple(map(_check_tail_split, (2, 3, 5, 7, s_full)))

        # Lean #582 oracle 2: verify_multi_cut_divisibility on doubleZeroRunWord ghosts & odd-c orbits.
        cuts = one_run_cut_endpoints(word_k2)
        self.assertEqual(len(cuts), 3)
        ghost_k2 = Ghost(word=word_k2, B=4, horizon_bits=84, c=1)
        ok_ghost, cut_recs = verify_multi_cut_divisibility(word_k2, ghost_k2.z_mod_2K, c_val=1)
        self.assertTrue(ok_ghost)
        self.assertEqual(len(cut_recs), 3)
        self.assertFalse(ghost_k2.in_target_box)

        def _check_orb_cut(c_val: int) -> None:
            orb = ShortcutMap(3, c_val).orbit(27, 14)
            ok_orb, _ = verify_multi_cut_divisibility(orb.word, 27, c_val=c_val)
            self.assertTrue(ok_orb)

        tuple(map(_check_orb_cut, (1, -1, 5, -7)))

        # Lean #582 oracle 3 & 4: exhaustive k=2 doubleZeroRunWord evacuation at B=4 & 4-cut ceiling.
        mc_res = MultiCutTowerProbe().run(
            MultiCutTowerConfig(bits_list=(2, 3, 4), k_max=4, saturation_samples=200, seed=42)
        )
        self.assertEqual(mc_res.verdict, Verdict.PASSED)
        self.assertEqual(mc_res.metrics["real_orbit_cut_violations"], 0)
        self.assertEqual(mc_res.metrics["shifted_orbit_cut_violations"], 0)
        self.assertEqual(mc_res.metrics["k2_tower_violations"], 0)
        self.assertEqual(mc_res.metrics["k2_box_hits"], 0)
        self.assertEqual(mc_res.metrics["sat_tower_violations"], 0)
        self.assertEqual(mc_res.metrics["foil_gate_verdict"], "PASSED")

        ceilings_b6 = theoretical_cut_ceilings(6, k_stages=4)
        self.assertEqual(len(ceilings_b6), 4)
        self.assertLess(ceilings_b6[0], 20.0 * 6.0)

        # Track B (DE-0204): matched congruence-ball determinant valuation ratio fails asymptotic separation.
        dv_res = TwoAdicDeterminantValuationProbe().run(
            DeterminantValuationConfig(bits_list=(6, 8), max_points=10, degree=2, mod_ball_bits=4, seed=42)
        )
        self.assertEqual(dv_res.verdict, Verdict.KILLED)
        self.assertIn("val_3x+1=", dv_res.metrics["kill_reason"])

        # Track C (DE-0205): quiet-slab cohomology/cofactor heights scale cleanly with eq_violations == 0.
        qs_res = QuietSlabCofactorProbe().run(
            QuietSlabConfig(bits_list=(20, 40), global_xi_cap=64, seed=42)
        )
        self.assertEqual(qs_res.verdict, Verdict.KILLED)
        self.assertEqual(qs_res.metrics["eq_violations"], 0)
        self.assertTrue(qs_res.metrics["tracks_linear_k"])

    def test_lean583_new_avenues_oracle_and_cli(self) -> None:
        # Avenue 1: 2-block 3-adic carry-free convolution & Bohr L^2 probe.
        bohr_res = BohrL2SieveProbe().run(
            BohrL2SieveConfig(bits_list=(20, 40), conv_bits_list=(10,), xi_scan_cap=64, seed=42)
        )
        self.assertEqual(bohr_res.verdict, Verdict.PASSED)
        self.assertEqual(bohr_res.metrics["alg_violations"], 0)
        self.assertTrue(bohr_res.metrics["part_b_all_cs_beat"])
        conv = two_block_three_adic_convolution_check(10, 2, a_mult=3, seed=42)
        self.assertEqual(conv["alg_violations"], 0)
        self.assertTrue(conv["cs_beats_2_1plus_tau_k"])

        # Avenue 2 (DE-0206): upward-exit inter-shell chaining obeys mod-4 lock & zero Wu exits, killed by 3x-1 overlap.
        up_res = UpwardChainProbe().run(
            UpwardChainConfig(bits_list=(6, 8, 10), horizon_mults=(2,), seed=42)
        )
        self.assertEqual(up_res.verdict, Verdict.KILLED)
        self.assertEqual(up_res.metrics["mod4_lock_violations"], 0)
        self.assertEqual(up_res.metrics["wu_21B_upward_exits_B_le_12"], 0)

        # Avenue 3 (#583): odd-quotient run-pair recurrence, 3-adic lock, step ceiling, & census exclusion.
        orb = Orbit(ShortcutMap(3, 1), 27, 20)
        chain = extract_odd_quotient_chain(orb)
        self.assertEqual(len(chain), 6)
        rec = verify_odd_quotient_recurrence(orb)
        self.assertEqual(rec["recurrence_violations"], 0)
        self.assertEqual(rec["lte_v3_violations"], 0)
        qc_res = QuotientChainProbe().run(
            QuotientChainConfig(census_bits_list=(2, 3, 4, 5, 6), drift_bits=8, seed=42)
        )
        self.assertEqual(qc_res.verdict, Verdict.PASSED)
        self.assertEqual(qc_res.metrics["recurrence_violations"], 0)
        self.assertEqual(qc_res.metrics["lte_v3_violations"], 0)
        self.assertEqual(qc_res.metrics["segment_bound_violations"], 0)
        self.assertEqual(qc_res.metrics["exhaustive_census_hits"], 0)
        self.assertEqual(qc_res.metrics["foil_gate_verdict"], "PASSED")
        self.assertEqual(FoilGate.default().screen(QuotientChainHypothesis()).verdict, "PASSED")

        # Avenue 4 (DE-0207): base-3/2 digit round-trip holds while digit statistics overlap controls.
        digs = to_base32_digits(27)
        self.assertEqual(from_base32_digits(digs), 27)
        b32_res = Base32NumerationProbe().run(Base32Config(bits_list=(8, 10), seed=42))
        self.assertEqual(b32_res.verdict, Verdict.KILLED)
        self.assertEqual(b32_res.metrics["algebraic_law_violations"], 0)

        # CLI --json integration checks for all four lab subcommands.
        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        cli_cases = (
            (["lab", "bohr-l2", "--bits", "20,40", "--conv-bits", "10", "--json"], "PASSED"),
            (["lab", "upward-chain", "--bits", "6,8,10", "--json"], "KILLED"),
            (["lab", "quotient-chain", "--bits", "2,3,4,5,6", "--drift-bits", "8", "--json"], "PASSED"),
            (["lab", "base32", "--bits", "8,10", "--json"], "KILLED"),
        )

        def _check_cli_verdict_583(item: tuple[list[str], str]) -> None:
            args, expected_verdict = item
            proc = subprocess.run(
                [sys.executable, cbr_path, *args],
                check=True,
                capture_output=True,
                text=True,
            )
            payload = json.loads(proc.stdout)
            self.assertEqual(payload["verdict"], expected_verdict)

        tuple(map(_check_cli_verdict_583, cli_cases))

    def test_lean584_three_block_bohr_and_linear_zero_run_oracle(self) -> None:
        # 1. DE-0208 algebraic 100 <-> 001 equal-weight merge & unconstrained vs strict-ballot fibre audit.
        fib = block1_fiber_factor_audit((6, 8, 10, 12, 14))
        self.assertTrue(fib["merge_100_001_witness_ok"])
        self.assertEqual(fib["merge_gap_exact"], 81)
        self.assertTrue(fib["unconstrained_blowup_detected"])
        self.assertTrue(fib["strict_ballot_unit_fiber_up_to_B1_10"])

        # 2. 3-block carry-free 3-adic convolution, zero-wrap k < B2 buffer, & h != 0 shift checks.
        blk3 = three_block_hybrid_bohr_check(24, 7, 9, 6, a_mult=3)
        self.assertEqual(blk3["alg_violations"], 0)
        self.assertEqual(blk3["zero_wrap_violations"], 0)
        self.assertTrue(blk3["zero_wrap_cond_holds"])
        self.assertTrue(blk3["h0_beats_tau_crit"])
        self.assertTrue(blk3["weighted_lift_beats_tau_crit"])

        probe3 = ThreeBlockHybridBohrProbe().run(
            ThreeBlockHybridBohrConfig(
                configs=((18, 5, 7, 4), (21, 6, 8, 5), (24, 7, 9, 6)),
                fiber_bits=(6, 8, 10, 12, 14),
                seed=42,
            )
        )
        self.assertEqual(probe3.verdict, Verdict.PASSED)
        self.assertEqual(probe3.metrics["alg_violations"], 0)
        self.assertEqual(probe3.metrics["zero_wrap_violations"], 0)
        self.assertEqual(probe3.metrics["qr_injectivity_violations"], 0)
        self.assertEqual(probe3.metrics["collinearity_violations"], 0)

        # 3. Universal forall-k geometric horizon ceiling & exponential-horizon Omega(B) zero-run floor.
        self.assertLess(universal_k_horizon_ceiling(6, 4), 21.0 * 6.0)
        self.assertGreater(exponential_horizon_linear_k_floor(400), 20)
        self.assertGreater(exponential_horizon_linear_k_floor(800), exponential_horizon_linear_k_floor(400))
        k_audit = verify_universal_k_altitude_ceiling((6, 8, 10))
        self.assertEqual(k_audit["altitude_violations"], 0)
        self.assertEqual(k_audit["horizon_violations"], 0)
        self.assertTrue(k_audit["k4_below_21B_all_B_ge_6"])

        # 4. CLI --json round-trips for bohr-3block and bohr-l2 --unbounded-xi.
        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        cli_cases = (
            (["lab", "bohr-3block", "--max-bits", "24", "--json"], "PASSED"),
            (["lab", "bohr-l2", "--bits", "20,28", "--conv-bits", "10", "--unbounded-xi", "--json"], "PASSED"),
        )

        def _check_cli_verdict_584(item: tuple[list[str], str]) -> None:
            args, expected_verdict = item
            proc = subprocess.run(
                [sys.executable, cbr_path, *args],
                check=True,
                capture_output=True,
                text=True,
            )
            payload = json.loads(proc.stdout)
            self.assertEqual(payload["verdict"], expected_verdict)

        tuple(map(_check_cli_verdict_584, cli_cases))

    def test_lean585_ballot_swap_trapezoid_and_supermartingale_oracle(self) -> None:
        # 1. Even-step ballot swap-hypercube inclusion, zero boundary pinning, & 5x+1 foil separation.
        swap_res = even_step_ballot_swap_audit((3, 4, 5, 6), (4, 6, 8))
        self.assertEqual(swap_res["incl_viols"], 0)
        self.assertEqual(swap_res["pin_viols"], 0)
        self.assertEqual(swap_res["fac_viols"], 0)
        self.assertTrue(swap_res["foil2_separated"])

        # 2. Discrete two-window trapezoid covering, periodic cap <= 2, & O(|h|^-2) DFT formula.
        trap_res = discrete_trapezoid_transfer_audit((5, 6))
        self.assertTrue(trap_res["cov_ok"])
        self.assertTrue(trap_res["dft_ok"])
        self.assertTrue(trap_res["decay_ok"])
        def _check_trap_row(row: dict[str, object]) -> None:
            self.assertGreaterEqual(row["min_cov"], 1.0 - 1e-12)
            self.assertLessEqual(row["max_per_cov"], 2.0 + 1e-12)
            self.assertLess(row["dft_max_err"], 1e-10)
            self.assertLess(row["max_h2_const"], 1.5)

        tuple(map(_check_trap_row, trap_res["rows"]))

        # 3. Conditioned ballot bridge interior swap-probability floor & monotone DP decay.
        br_res = conditioned_ballot_bridge_audit((10, 20, 30), k_ext=4, xi_cap=19)
        self.assertTrue(br_res["p1_floor_ok"])
        self.assertTrue(br_res["monotone_decay_ok"])
        ubs = [float(r["max_ub_ballot"]) for r in br_res["rows"]]
        louds = [int(r["min_loud_ballot"]) for r in br_res["rows"]]
        self.assertGreater(ubs[0], ubs[-1])
        self.assertGreater(louds[-1], louds[0])

        # 4. #584-upgraded collinearity multiplicity bounds & DE-0210 linear-k window scatter.
        col_res = collinearity_bad_freq_multiplicity_probe((20, 24, 30))
        self.assertEqual(col_res["collinearity_mult_violations"], 0)

        # 5. BallotSwapTrapezoidProbe + CLI --json round-trip.
        probe5 = BallotSwapTrapezoidProbe().run(
            BallotSwapTrapezoidConfig(
                p_swap_list=(3, 4, 5),
                k_sep_list=(4, 6),
                m_trap_list=(5, 6),
                p_bridge_list=(10, 20, 30),
                collinearity_bits=(20, 24),
                seed=42,
            )
        )
        self.assertEqual(probe5.verdict, Verdict.PASSED)
        self.assertEqual(probe5.metrics["incl_viols"], 0)
        self.assertEqual(probe5.metrics["pin_viols"], 0)
        self.assertEqual(probe5.metrics["fac_viols"], 0)
        self.assertEqual(probe5.metrics["collinearity_mult_violations"], 0)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "ballot-trapezoid", "--max-p", "30", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean586_carry_quotient_unwrap_and_effective_two_log_oracle(self) -> None:
        """Verify carry-quotient unwrapping, ballot monotonicity, and two-log iteration against Lean #586."""
        mono = prefix_injection_and_ballot_monotonicity_audit(p_inj=(3, 4, 5), p_mono=(15,))
        self.assertEqual(mono["inj_viols"], 0)
        self.assertEqual(mono["mono_viols"], 0)
        self.assertTrue(mono["tube_p1_floor_ok"])

        tlog = effective_two_log_iteration_audit()
        self.assertEqual(tlog["iter_viols"], 0)
        self.assertTrue(tlog["monotone_growth"])

        unwrap = carry_quotient_unwrap_and_reciprocal_audit(
            bk_pairs=((24, 4), (36, 6)),
            sample_paths=4,
        )
        self.assertEqual(unwrap["wrap_id_viols"], 0)
        self.assertEqual(unwrap["inj_viols"], 0)
        self.assertEqual(unwrap["coll_bound_viols"], 0)
        self.assertEqual(unwrap["tail_viols"], 0)
        self.assertEqual(unwrap["step_cong_viols"], 0)
        self.assertLess(unwrap["parseval_max_err"], 1e-12)

        sniper = linear_k_unwrapped_sniper_probe(
            bk_pairs=((24, 4), (36, 6)),
            xi_cap=8,
            k_sep=(6, 8),
        )
        self.assertTrue(sniper["worst_e_decay_ok"])
        self.assertTrue(sniper["foil2_separated"])
        self.assertTrue(sniper["single_r_quiet_slab_barrier_hit"])

        probe = CarryQuotientUnwrapProbe().run(CarryQuotientUnwrapConfig(max_bits=36))
        self.assertEqual(probe.verdict, Verdict.PASSED)
        self.assertEqual(
            probe.evidence_mode,
            "unwrapped_reduction_cleared_single_r_quiet_slab_barrier",
        )

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "carry-unwrap", "--max-bits", "36", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean587_farey_vertex_loud_and_log_concavity_oracle(self) -> None:
        """Verify Farey-lifting quiet slabs, ballot log-concavity, and vertex-loud supermartingale against Lean #587."""
        bez = bezout_farey_subset_audit()
        self.assertEqual(bez["subsets_checked"], 255)
        self.assertLessEqual(bez["max_l1_bezout_norm"], 5)
        self.assertLessEqual(bez["worst_prod"], 40)
        self.assertEqual(bez["c_universal"], 1067)

        qslab = universal_farey_quiet_slab_audit(
            bk_h_list=((36, 6, 4),),
            c_thresh=1067,
        )
        self.assertEqual(qslab["fact_viols"], 0)
        self.assertEqual(qslab["step_viols"], 0)
        self.assertEqual(qslab["u_bound_viols"], 0)
        self.assertEqual(qslab["u_bound_tight_viols"], 0)
        self.assertEqual(qslab["div_viols"], 0)
        self.assertEqual(qslab["nonzero_viols"], 0)
        self.assertEqual(qslab["uf_viols"], 0)
        self.assertGreater(qslab["total_edges_checked"], 0)

        lc = ballot_log_concavity_and_corridor_audit(b_list=(40, 80))
        self.assertEqual(lc["lc_viols"], 0)
        self.assertEqual(lc["support_viols"], 0)
        self.assertEqual(lc["mode_p1_viols"], 0)
        self.assertGreater(lc["min_p1_G_global"], 0.35)

        vl = vertex_loud_supermartingale_and_linear_k_probe(
            bk_wrap=((48, 6, 2),),
            bk_lin=((36, 6), (48, 8)),
            c_wrap=26,
            k_sep=(6, 8),
        )
        self.assertEqual(vl["supermart_viols"], 0)
        self.assertEqual(vl["uncond_viols"], 0)
        self.assertTrue(vl["foil2_separated"])
        self.assertTrue(vl["linear_k_single_slab_barrier_hit"])

        probe = FareyVertexLoudProbe().run(FareyVertexLoudConfig(max_bits=36))
        self.assertEqual(probe.verdict, Verdict.PASSED)
        self.assertEqual(
            probe.evidence_mode,
            "farey_vertex_loud_cleared_linear_k_single_slab_barrier",
        )

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "farey-loud", "--max-bits", "36", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean588_vertical_base3_two_step_and_corridor_oracle(self) -> None:
        vert = vertical_recurrence_and_two_adic_window_audit(b_list=(24,))
        self.assertEqual(vert["v_viols"], 0)
        self.assertEqual(vert["win_viols"], 0)

        zblk = base3_zero_block_expansion_audit(b_list=(40,))
        self.assertEqual(zblk["mod_viols"], 0)
        self.assertEqual(zblk["step_viols"], 0)
        self.assertEqual(zblk["cong_viols"], 0)
        self.assertTrue(zblk["stewart_linear_zv_barrier_hit"])

        step2 = two_step_vertical_supermartingale_audit(bk_list=((36, 6),))
        self.assertEqual(step2["dich_viols"], 0)
        self.assertEqual(step2["sup2_viols"], 0)
        self.assertGreaterEqual(step2["min_R2_global"], 5)
        self.assertTrue(step2["small_gamma_shell_barrier_hit"])
        self.assertTrue(step2["foil2_separated"])

        lc = log_concave_left_mode_and_corridor_escape_audit(b_list=(40,))
        self.assertEqual(lc["kroot_viols"], 0)
        self.assertEqual(lc["cycle_viols"], 0)
        self.assertGreaterEqual(lc["min_p1_G_log_global"], 0.35)
        self.assertLessEqual(lc["max_d2_d1_G_log_global"], 1.5)

        res = VerticalBase3CorridorProbe().run(VerticalBase3CorridorConfig(max_bits=36))
        self.assertEqual(res.verdict, Verdict.PASSED)
        self.assertEqual(res.evidence_mode, "vertical_base3_cleared_stewart_and_small_gamma_barrier")
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "vertical-base3", "--max-bits", "36", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean589_three_regime_k_invariant_and_lattice_oracle(self) -> None:
        nh = exact_four_pow_zv_and_near_half_audit(b_list=(36, 48), c_shell=24)
        self.assertEqual(nh["zv4_viols"], 0)
        self.assertEqual(nh["r2_par_viols"], 0)
        self.assertEqual(nh["cov_viols"], 0)
        self.assertEqual(nh["r2_dich_viols"], 0)
        self.assertEqual(nh["half_exact_viols"], 0)
        self.assertEqual(nh["r2_tilde_k_viols"], 0)
        self.assertTrue(nh["cantor_two_thirds_barrier_hit"])

        ki = small_gamma_k_invariant_and_trap_escape_audit(bk_list=((36, 6), (48, 8)), c_shell=24)
        self.assertEqual(ki["int_viols"], 0)
        self.assertEqual(ki["size_viols"], 0)
        self.assertEqual(ki["step4_viols"], 0)
        self.assertEqual(ki["trap_escape_viols"], 0)
        self.assertEqual(ki["xi1_tv1_viols"], 0)

        lat = regime3_lattice_collinearity_audit(bk_list=((36, 6), (48, 8)), c_shell=24)
        self.assertEqual(lat["collin_viols"], 0)
        self.assertGreater(lat["total_long_pairs"], 100)
        self.assertTrue(lat["ridout_short_generator_barrier_hit"])

        l2 = three_regime_l2_energy_and_supermartingale_audit(bk_list=((36, 6), (48, 8)), c_shell=24)
        self.assertEqual(l2["sup_r1_viols"], 0)
        self.assertEqual(l2["sup_r2_viols"], 0)
        self.assertTrue(l2["l2_monotone_decay"])
        self.assertTrue(l2["foil2_separated"])

        res = ThreeRegimeKInvariantProbe().run(ThreeRegimeKInvariantConfig(max_bits=48))
        self.assertEqual(res.verdict, Verdict.PASSED)
        self.assertEqual(res.evidence_mode, "three_regime_100pct_cleared_cantor_and_ridout_barrier")
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "three-regime", "--max-bits", "48", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_lean590_transducer_twin_gap_k_oracle(self) -> None:
        tr = transducer_2d_and_endpoint_zv_audit(b_list=(36, 48, 60))
        self.assertEqual(tr["exact_2d_viols"], 0)
        self.assertEqual(tr["zh_prop_viols"], 0)
        self.assertEqual(tr["bad2_zv_equiv_viols"], 0)
        self.assertEqual(tr["endpoint_zv_viols"], 0)
        self.assertGreater(tr["zh_checked_total"], 300)

        tw = pythagorean_twin_and_cross_regime_collinearity_audit(bk_list=((36, 6), (48, 8), (60, 10)), c_shell=24)
        self.assertEqual(tw["pyth_even_viols"], 0)
        self.assertEqual(tw["pyth_odd_viols"], 0)
        self.assertEqual(tw["twin_bound_viols"], 0)
        self.assertEqual(tw["cross_collin_viols"], 0)
        self.assertTrue(tw["g_half_monotone_decay"])
        self.assertTrue(tw["g_odd_monotone_decay"])
        self.assertGreater(tw["total_mixed_r2_r3"], 20)

        gp = gap_g_k_persistence_and_small_j_divisibility_audit(bk_list=((48, 8), (60, 10)), c_gap2=194)
        self.assertEqual(gp["gap2_viols"], 0)
        self.assertEqual(gp["k0_div_viols"], 0)
        self.assertGreater(gp["gap2_checked_total"], 30)
        self.assertGreater(gp["k0_div_checked_total"], 30)

        jn = jensen_parseval_diagonal_barrier_audit(b_list=(36, 48, 60))
        self.assertEqual(jn["diag_lb_viols"], 0)
        self.assertTrue(jn["l2_monotone_decay"])
        self.assertTrue(jn["jensen_plateau_barrier_hit"])
        self.assertTrue(jn["foil2_separated"])
        self.assertAlmostEqual(jn["k_jensen_ratio"], 0.191217, places=5)

        res = TransducerTwinGapKProbe().run(TransducerTwinGapKConfig(max_bits=60))
        self.assertEqual(res.verdict, Verdict.PASSED)
        self.assertEqual(res.evidence_mode, "transducer_twin_gap_k_cleared_jensen_diagonal_barrier")
        self.assertTrue(res.metrics["foil2_separated"])

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [sys.executable, cbr_path, "lab", "twin-transducer", "--max-bits", "60", "--json"],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASSED")

    def test_grid2d_shared_model_and_no_private_peer_imports(self) -> None:
        # 1. Verify SwapGrid2D and CarryDigitTransducer structural invariants.
        grid = SwapGrid2D.build(36, 6, need_win=True)
        self.assertEqual(grid.b_len, 36)
        self.assertEqual(grid.p_pairs, 18)
        self.assertEqual(len(grid.w_win), grid.p_pairs * grid.m_ones)
        trans = grid.transducer
        def _check_trans_cell(sj: tuple[int, int]) -> None:
            s_idx, j_val = sj
            self.assertTrue(trans.step_holds(s_idx, j_val))
            self.assertTrue(trans.v2_trichotomy_holds(s_idx + 1, j_val))
            if trans.in_z_4(s_idx + 1, j_val):
                self.assertTrue(trans.in_z_v(s_idx, j_val))
                self.assertEqual(grid.qh[(s_idx, j_val)], 0)

        tuple(map(_check_trans_cell, itertools.product(range(grid.p_pairs - 1), range(grid.m_ones - 2))))

        # 2. Verify BallotSkeleton (ballot-constrained vs unballoted), FrequencyRegime, BohrSlabAnalyzer, and tilted DP.
        sk_ballot = BallotSkeleton.build(6, 8, ballot_constrained=True)
        sk_unballot = BallotSkeleton.build(6, 8, ballot_constrained=False)
        self.assertGreater(sk_unballot.total_weight, sk_ballot.total_weight)
        self.assertTrue(sk_ballot.has_state(0, 0))
        self.assertIn(0, sk_ballot.active_j(0))
        self.assertEqual(sk_ballot.active_j(1), (2, 3, 4, 5, 6, 7, 8))
        self.assertIn(0, sk_unballot.active_j(1))

        def _classify_reg(r_val: int) -> int:
            fr = grid.classify_frequency(r_val, 24)
            self.assertEqual(fr.as_tuple()[0], fr.regime)
            return fr.regime

        reg_counts = Counter(map(_classify_reg, range(1, grid.mod_2k)))
        self.assertEqual(sum(reg_counts.values()), grid.mod_2k - 1)

        bohr = BohrSlabAnalyzer(bits=20, m1=13, k_ext=4).dp_bohr_xi(1)
        self.assertGreater(bohr["min_loud_steps"], 0.0)
        dj_slab, *_ = BohrSlabAnalyzer(bits=20, m1=13, k_ext=3).largest_quiet_slab(1)
        self.assertGreaterEqual(dj_slab, 0)

        g1 = grid.tilted_g(1)
        h1 = grid.tilted_h(1)
        self.assertLessEqual(h1, g1 + 1e-12)
        c_cross, c_geom = grid.coupled_twin_cross(1)
        self.assertLessEqual(c_cross, grid.universal_odd_bound(0.5) + 1e-12)
        self.assertLessEqual(c_geom, grid.universal_odd_bound(1.0 / (2.0 ** 0.5)) + 1e-12)
        self.assertLess(grid.coset_geometric_bound(2), grid.coset_geometric_bound(1))
        self.assertLess(abs(grid.exact_complex_fourier(1)), 1.0)
        self.assertAlmostEqual(CRAMER_TILT.q0 + CRAMER_TILT.q1 + CRAMER_TILT.q2, 1.0, places=12)
        _, sep_ok = foil2_continuation_separation((6, 8))
        self.assertTrue(sep_ok)

        # 3. Architectural guard: no wall1_lab probe module may privately cross-import a sibling module.
        lab_path = Path(TOOLS_DIR) / "collatz_cbr" / "wall1_lab"
        lab_files = tuple(sorted(lab_path.glob("*.py")))

        def _check_peer_import(path: Path) -> None:
            if path.name == "__init__.py":
                return
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            imp_nodes = filter(
                lambda n: isinstance(n, ast.ImportFrom) and n.level == 1 and bool(n.module),
                tree.body,
            )

            def _assert_public(node: ast.ImportFrom) -> None:
                bad = tuple(filter(lambda a: a.name.startswith("_"), node.names))
                self.assertEqual(
                    bad,
                    (),
                    f"Private peer import {[a.name for a in bad]} from .{node.module} found in {path.name}; move shared symbols to grid2d.py",
                )

            tuple(map(_assert_public, imp_nodes))

        tuple(map(_check_peer_import, lab_files))

        # 4. Enforce < 1,000-line ceiling on every wall1_lab/*.py file, 100% export parity, and compat facades.
        import collatz_cbr as _cbr
        import collatz_cbr.wall1_lab as _w1
        import collatz_cbr.wall1_lab.grid2d as _g2d
        from collatz_cbr.wall1_lab.foil_gate import FoilGate

        self.assertLessEqual(set(_w1.__all__), set(_cbr.__all__))
        self.assertTrue(hasattr(_g2d, "exact_mu_table"))
        self.assertTrue(hasattr(_g2d, "vanderput_kl_transport_profile"))
        self.assertEqual(len(FoilGate.extended_24().cases), 24)
        self.assertEqual(len(FoilGate.mod3_26().cases), 26)
        tuple(
            map(
                lambda p: self.assertLess(len(p.read_text(encoding="utf-8").splitlines()), 1000, f"{p.name} >= 1000 lines"),
                lab_files,
            )
        )

        # 5. Enforce zero duplicate test method names across tools/tests/test_*.py.
        tests_path = Path(__file__).resolve().parent

        def _class_test_names(cls_node: ast.ClassDef) -> tuple[str, ...]:
            return tuple(
                m.name
                for m in cls_node.body
                if isinstance(m, ast.FunctionDef) and m.name.startswith("test_")
            )

        def _file_test_names(tpath: Path) -> tuple[str, ...]:
            ttree = ast.parse(tpath.read_text(encoding="utf-8"), filename=str(tpath))
            classes = filter(lambda n: isinstance(n, ast.ClassDef), ttree.body)
            return tuple(itertools.chain.from_iterable(map(_class_test_names, classes)))

        all_test_names = tuple(
            itertools.chain.from_iterable(map(_file_test_names, sorted(tests_path.glob("test_*.py"))))
        )
        dups = tuple(name for name, cnt in Counter(all_test_names).items() if cnt > 1)
        self.assertEqual(dups, (), f"Duplicate test methods found: {dups}")

# APAF Bioinformatics | test_wall1_core.py | Approved | 2026-12-19
