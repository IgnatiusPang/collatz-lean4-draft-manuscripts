"""Wall 1 Lab sprint unit tests (Batch D: DE-0245+)."""

from __future__ import annotations

import argparse
import contextlib
from dataclasses import FrozenInstanceError
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

import collatz_cbr as cbr
from collatz_cbr.cli import main as cli_main
from collatz_cbr.cli_framework import (
    ArgSpec,
    AsciiTable,
    CliCommandRegistry,
    CliOutputEmitter,
    ProbeSubcommandSpec,
    SubcommandSpec,
)
from collatz_cbr.wall1_lab.math_primitives import (
    Base3BitOps,
    DEFAULT_FIVE_FOIL_SPECS,
    FoilSystemSpec,
    InformationMetrics,
    Lattice2DReducer,
    TwoAdicSpectrumEngine,
)
from collatz_cbr.wall1_lab.sprint_framework import (
    BarrierSprintProbe,
    Foil26BenchmarkRunner,
    check_subcrit_survivors_with_runner,
    mode_k_selector,
)
from collatz_cbr import (
    CascadeBhargavaSupercritConfig,
    CascadeBhargavaSupercritProbe,
    HaarLatticeEntropyConfig,
    HaarLatticeEntropyProbe,
    Orbit,
    ShortcutMap,
    SupercriticalRecordCascadeHypothesis,
    Verdict,
    WordLatticeChannelAnchorHypothesis,
    bhargava_coppersmith_lll_audit,
    bhargava_coppersmith_lll_profile,
    bhargava_p_ordering_2adic,
    exact_ballot_address_tree,
    haar_zak_phasespace_audit,
    haar_zak_phasespace_profile,
    iterated_block_cascade_audit,
    iterated_block_cascade_profile,
    lz76_phrase_parse,
    supercritical_cascade_foil26_audit,
    supercritical_shell_record_audit,
    supercritical_shell_record_profile,
    weighted_gauss_lagrange_2d,
    word_lattice_channel_foil26_audit,
    word_mutual_info_lz_audit,
    word_mutual_info_lz_profile,
    word_solution_lattice_audit,
    word_solution_lattice_profile,
)

TESTS_DIR = os.path.dirname(os.path.abspath(__file__))
TOOLS_DIR = os.path.dirname(TESTS_DIR)


class TestWall1LabSprintsD(unittest.TestCase):
    """Verify DE-0245+ domain primitives, sprint audits, FoilGate checks, & CLI."""

    def test_haar_lattice_entropy_sprint(self) -> None:
        # 1. Exact weighted Gauss-Lagrange reduction & LZ76 phrase parse.
        w_sq = 1 << 16
        b1, b2 = weighted_gauss_lagrange_2d((65536, 0), (43691, 1), w_sq)
        self.assertEqual(abs(b1[0] * b2[1] - b1[1] * b2[0]), 65536)
        n1 = b1[0] * b1[0] + w_sq * b1[1] * b1[1]
        n2 = b2[0] * b2[0] + w_sq * b2[1] * b2[1]
        self.assertLessEqual(n1, n2)
        dot_12 = b1[0] * b2[0] + w_sq * b1[1] * b2[1]
        self.assertLessEqual(2 * abs(dot_12), n1)

        phrases = lz76_phrase_parse("10010110")
        self.assertEqual("".join(phrases), "10010110")
        self.assertGreaterEqual(len(phrases), 3)

        # 2. Three domain profiles at fast test sizes.
        p1 = haar_zak_phasespace_profile(max_bits=8, max_ballot_bits=8, foil_bit=8)
        self.assertEqual(p1["haar_parseval_viols"], 0)
        self.assertEqual(p1["haar_telescope_viols"], 0)
        self.assertEqual(p1["haar_besov_maj_viols"], 0)
        self.assertEqual(p1["zak_plancherel_viols"], 0)
        self.assertEqual(p1["zak_f1a_refl_viols"], 0)
        self.assertEqual(p1["zak_poisson_viols"], 0)
        self.assertTrue(p1["foil2_separated"])

        p2 = word_solution_lattice_profile(max_bits=8, foil_bit=8, scan_uniform_b=(4, 6))
        self.assertEqual(p2["det_viols"], 0)
        self.assertEqual(p2["cong_viols"], 0)
        self.assertEqual(p2["mink_viols"], 0)
        self.assertEqual(p2["early_lock_viols"], 0)
        self.assertEqual(p2["index2_step_viols"], 0)
        self.assertEqual(p2["foil3_ghost_sep_frac"], 1.0)

        p3 = word_mutual_info_lz_profile(max_bits=8, foil_bit=8, compare_uniform_b=6)
        self.assertEqual(p3["prefix_bijection_viols"], 0)
        self.assertEqual(p3["info_id_viols"], 0)
        self.assertEqual(p3["lz76_recon_viols"], 0)
        self.assertEqual(p3["msb_bin_sum_viols"], 0)

        # 3. Hypothesis, 4 sprint audits, unified probe, & CLI `--json` round-trip.
        hyp_bare = WordLatticeChannelAnchorHypothesis(require_unit_acyclic=False)
        hyp_unit = WordLatticeChannelAnchorHypothesis(require_unit_acyclic=True)
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(3, -1), 17, 126)))
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(5, 1), 7, 126)))
        self.assertFalse(hyp_bare.applies(Orbit(ShortcutMap(3, 5), 123, 126)))
        self.assertFalse(hyp_unit.applies(Orbit(ShortcutMap(3, 13), 35, 105)))

        a1 = haar_zak_phasespace_audit(max_bits=8, max_ballot_bits=8, foil_bit=8)
        self.assertEqual(a1["zak_poisson_viols"], 0)
        a2 = word_solution_lattice_audit(max_bits=8, foil_bit=8)
        self.assertEqual(a2["early_lock_viols"], 0)
        a3 = word_mutual_info_lz_audit(max_bits=8, foil_bit=8)
        self.assertEqual(a3["prefix_bijection_viols"], 0)
        a4 = word_lattice_channel_foil26_audit(max_foil_bits=8)
        self.assertEqual(a4["foil_exact_viols"], 0)
        self.assertTrue(a4["foil2_separated"])
        self.assertTrue(a4["bare_per_only"])
        self.assertTrue(a4["unit_per_only"])

        res = HaarLatticeEntropyProbe().run(
            HaarLatticeEntropyConfig(max_bits=8, max_ballot_bits=8, max_foil_bits=8)
        )
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertEqual(res.verdict, Verdict.KILLED)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "haar-lattice-entropy",
                "--max-bits",
                "8",
                "--max-ballot-bits",
                "8",
                "--max-foil-bits",
                "8",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], res.verdict.value)
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_cascade_bhargava_supercrit_sprint(self) -> None:
        # 1. Exact O(1)-per-node ballot tree & 2-adic Bhargava P-ordering primitives.
        tree6 = exact_ballot_address_tree(6, 3, 1)
        self.assertEqual(len(tree6), 8)
        self.assertTrue(all(ShortcutMap(3, 1).orbit(z, 6).ballot_depth >= 6 for z, _, _ in tree6))

        ord_odd, v2_odd = bhargava_p_ordering_2adic(tuple(range(1, 32, 2)), 6)
        self.assertEqual(len(ord_odd), 7)
        self.assertEqual(v2_odd, (0, 1, 3, 4, 7, 8, 10))

        # 2. Three domain profiles at fast unit-test sizes.
        p1 = iterated_block_cascade_profile(max_bits=8, theta_list=(0.50, 0.75), foil_bit=8)
        self.assertEqual(p1["parseval_viols"], 0)
        self.assertEqual(p1["c_density_inv_viols"], 0)
        self.assertEqual(p1["strat_cs_viols"], 0)
        self.assertEqual(p1["atom_lb_viols"], 0)
        self.assertTrue(p1["foil2_separated"])

        p2 = bhargava_coppersmith_lll_profile(max_bhargava_l=10, max_deg=8, foil_bit=8)
        self.assertEqual(p2["bhargava_div_viols"], 0)
        self.assertEqual(p2["bhargava_f1a_iso_viols"], 0)
        self.assertEqual(p2["odd_legendre_viols"], 0)
        self.assertEqual(p2["coppersmith_diag_viols"], 0)
        self.assertEqual(p2["hg_lll_valid_viols"], 0)
        self.assertEqual(p2["rel_lll_eval_viols"], 0)
        self.assertGreater(p2["min_hg_ratio"], 1.0)

        p3 = supercritical_shell_record_profile(max_exact_l=14, max_record_bits=10, record_l_cap=200)
        self.assertEqual(p3["tree_gen_viols"], 0)
        self.assertEqual(p3["shell_sum_viols"], 0)
        self.assertEqual(p3["neg_pole_viols"], 0)
        self.assertEqual(p3["c_dict_viols"], 0)
        self.assertEqual(p3["record_mono_viols"], 0)

        # 3. Hypotheses, 4 sprint audits, unified probe, & CLI `--json` round-trip.
        hyp_rf = SupercriticalRecordCascadeHypothesis(mode="record_floor")
        hyp_ap = SupercriticalRecordCascadeHypothesis(mode="acyclic_pos_record")
        self.assertTrue(hyp_rf.applies_at_shell(Orbit(ShortcutMap(3, 5), 123, 126), 6))
        self.assertFalse(hyp_ap.applies_at_shell(Orbit(ShortcutMap(3, 5), 123, 126), 6))
        self.assertFalse(hyp_ap.applies_at_shell(Orbit(ShortcutMap(3, 1), 27, 40), 4))

        a1 = iterated_block_cascade_audit(max_bits=8, foil_bit=8)
        self.assertEqual(a1["strat_cs_viols"], 0)
        a2 = bhargava_coppersmith_lll_audit(max_bhargava_l=10, foil_bit=8)
        self.assertEqual(a2["hg_lll_valid_viols"], 0)
        a3 = supercritical_shell_record_audit(max_exact_l=14, max_record_bits=10)
        self.assertEqual(a3["neg_pole_viols"], 0)
        a4 = supercritical_cascade_foil26_audit(max_foil_bits=8)
        self.assertEqual(a4["foil_exact_viols"], 0)
        self.assertEqual(a4["subcrit_false_pos"], 0)
        self.assertEqual(a4["synth_foil3_viols"], 0)
        self.assertTrue(a4["horizon_tautology"])

        res = CascadeBhargavaSupercritProbe().run(
            CascadeBhargavaSupercritConfig(
                max_bits=8,
                max_bhargava_l=10,
                max_exact_l=14,
                max_record_bits=10,
                max_foil_bits=8,
            )
        )
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertEqual(res.verdict, Verdict.KILLED)

        cbr_path = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_path,
                "lab",
                "cascade-bhargava-supercrit",
                "--max-bits",
                "8",
                "--max-bhargava-l",
                "10",
                "--max-exact-l",
                "14",
                "--max-record-bits",
                "10",
                "--max-foil-bits",
                "8",
                "--json",
            ],
            check=True,
            capture_output=True,
            text=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], res.verdict.value)
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_oop_refactored_layers(self) -> None:
        # 1. Legacy Layer 1-4 immutable OOP analysers & merged probe suites.
        crm = cbr.CarryRippleMap("3x+1")
        with self.assertRaises(FrozenInstanceError):
            crm.map_name = "3x-1"  # type: ignore[misc]
        self.assertEqual(crm.step(27), cbr.shortcut_step(27))
        ot = crm.analyse_orbit(27, 10)
        self.assertIsInstance(ot, cbr.OrbitTrace)
        self.assertEqual(ot.n, 27)
        self.assertEqual(ot.to_dict()["n"], 27)
        bt = crm.trace_ballot_orbit(27, 10)
        self.assertEqual(len(bt), 5)
        self.assertEqual(
            cbr.CarryFiltrationAnalyzer("3x+1").scan_filtration(6)["bits"],
            6,
        )
        ws = cbr.WalshSpectrumAnalyzer(bits=6, steps=4).spectrum()
        self.assertIn("l1_norm", ws)
        cr = cbr.ChristoffelReciprocityAnalyzer(S=8, m=5).analyse_sturmian_defect()
        self.assertIn("S", cr)
        suite_classes = (
            cbr.BallotShellLegacySuite,
            cbr.FourierBohrLegacySuite,
            cbr.DualReciprocityLegacySuite,
            cbr.LiteratureLegacySuite,
            cbr.SignAsymmetricLegacySuite,
            cbr.SteppingStonesLegacySuite,
            cbr.SuperlogLatticeLegacySuite,
        )
        tuple(map(lambda cls: self.assertIsNotNone(cls()), suite_classes))

        # 2. Wall 1 shared math primitives & 23 frozen *Analyzer facades.
        self.assertGreaterEqual(len(DEFAULT_FIVE_FOIL_SPECS), 5)
        self.assertTrue(all(len(spec) == 3 for spec in DEFAULT_FIVE_FOIL_SPECS))
        self.assertIsInstance(FoilSystemSpec(3, 1, "3x+1", 64, 128, 64), FoilSystemSpec)
        self.assertEqual(len(FoilSystemSpec(3, 1, "3x+1", 64, 128, 64).as_tuple()), 6)
        eng = TwoAdicSpectrumEngine()
        self.assertEqual(len(eng.strict_ballot_mu_table(4)), 16)
        b1, b2 = Lattice2DReducer(weight_sq=1).reduce((17, 0), (11, 1))
        self.assertEqual(abs(b1[0] * b2[1] - b1[1] * b2[0]), 17)
        self.assertAlmostEqual(InformationMetrics().binary_entropy(0.5), 1.0, places=12)
        self.assertEqual(Base3BitOps().pop2(0b10110), 3)
        self.assertEqual(Base3BitOps().sum_digits_base3(26), 6)
        analyzer_names = tuple(filter(lambda k: k.endswith("Analyzer"), cbr.__all__))
        self.assertEqual(len(analyzer_names), 100)
        self.assertIn("DisjointSetViewAnalyzer", analyzer_names)
        self.assertIn("HypercubePartitionAnalyzer", analyzer_names)
        self.assertIn("CordobaKakeyaTubeAnalyzer", analyzer_names)
        self.assertIn("SlidingWindowIntHullAnalyzer", analyzer_names)
        self.assertIn("AbstractInterpHybridAnalyzer", analyzer_names)
        self.assertIn("BruhatTitsIharaAnalyzer", analyzer_names)
        self.assertIn("WittDworkFormalGroupAnalyzer", analyzer_names)
        self.assertIn("ChevalleyStickelbergerAnalyzer", analyzer_names)
        self.assertIn("KloostermanHyperbolicAnalyzer", analyzer_names)
        self.assertIn("CoveringSystemAnalyzer", analyzer_names)
        self.assertIn("OrientedMatroidAnalyzer", analyzer_names)
        self.assertIn("TensorNetworkBPAnalyzer", analyzer_names)
        self.assertIn("TerminationTheoryAnalyzer", analyzer_names)
        self.assertIn("CodingDelsarteAnalyzer", analyzer_names)
        self.assertIn("PadicCFAnalyzer", analyzer_names)
        self.assertIn("SignedDigitBtAnalyzer", analyzer_names)
        self.assertIn("SatProofAnatomyAnalyzer", analyzer_names)
        self.assertIn("BitPolytopeCuttingPlanesAnalyzer", analyzer_names)
        self.assertIn("AlgebraicSosPbProofAnalyzer", analyzer_names)
        self.assertIn("Base6CaSrsAnalyzer", analyzer_names)
        self.assertIn("BitCircuitProofAnalyzer", analyzer_names)
        self.assertIn("ProofComplexityCutsAnalyzer", analyzer_names)
        self.assertIn("UnwrappedPolyAndIntGapAnalyzer", analyzer_names)
        self.assertIn("TreeCodeEvolutionAnalyzer", analyzer_names)
        self.assertIn("BaseRoundTriageAnalyzer", analyzer_names)
        self.assertIn("PascalRayGreensSignedMellinAnalyzer", analyzer_names)
        self.assertIn("AdelicPrunedTreeSynthesisAnalyzer", analyzer_names)
        self.assertIn("AdelicTreeCancellationAnalyzer", analyzer_names)
        self.assertIn("AdelicTreeTechniqueAnalyzer", analyzer_names)
        self.assertIn("AdelicTreeFrontierAnalyzer", analyzer_names)
        self.assertIn("AdelicTreeRealMellinAnalyzer", analyzer_names)
        self.assertIn("AdelicTreeProfiniteAnalyzer", analyzer_names)
        self.assertIn("AdelicTreeZ3ProfiniteAnalyzer", analyzer_names)
        self.assertIn("AdelicTreeExcisionLaplaceAnalyzer", analyzer_names)
        self.assertIn("SymbolicTriageAnalyzer", analyzer_names)
        self.assertIn("RapidTriageAnalyzer", analyzer_names)
        self.assertIn("Post615TracksAnalyzer", analyzer_names)
        self.assertIn("InhomogCvpConeAnalyzer", analyzer_names)
        self.assertIn("CarryAutomatonHMin2Analyzer", analyzer_names)
        self.assertIn("MahlerVanDerPut2AdicAnalyzer", analyzer_names)
        self.assertIn("NonlinearGaussBilinearAnalyzer", analyzer_names)
        self.assertIn("OstrowskiCarryLockAnalyzer", analyzer_names)
        self.assertIn("MitmGroebnerSnfAnalyzer", analyzer_names)
        self.assertIn("RunLengthTransferSupermartingaleAnalyzer", analyzer_names)
        self.assertIn("PadicLteRunPairAnalyzer", analyzer_names)
        self.assertIn("LocalTimeFlowAnalyzer", analyzer_names)
        self.assertIn("CobhamBiRadixAnalyzer", analyzer_names)
        self.assertIn("ComplexLaplaceSaddleAnalyzer", analyzer_names)
        self.assertIn("BaseDomainAnalyzer", cbr.__all__)
        tuple(map(lambda name: self.assertTrue(hasattr(cbr, name)), analyzer_names))
        self.assertIsNotNone(cbr.TwoAdicFourierAnalyzer())
        self.assertIsNotNone(cbr.HarmonicBarrierAnalyzer())
        self.assertIsNotNone(cbr.ThreeAdicAnalyzer())
        self.assertIsNotNone(cbr.SpectralOperatorAnalyzer())
        self.assertIsNotNone(cbr.OrbitCensusAnalyzer())
        self.assertIsNotNone(cbr.CascadeBhargavaSupercritAnalyzer())
        self.assertIsNotNone(cbr.WuHorizonRecordAnalyzer())
        self.assertIsNotNone(cbr.RealMellinKrasikovAnalyzer())
        self.assertIsNotNone(cbr.WuTargetSieveAnalyzer())
        self.assertIsNotNone(cbr.OrderedSUnitCarryAnalyzer())
        self.assertIsNotNone(cbr.KrasikovDualWorkbenchAnalyzer())
        self.assertIsNotNone(cbr.WuHypothesisHarnessAnalyzer())
        self.assertIsNotNone(cbr.BabyAOrderedSUnitAnalyzer())
        self.assertIsNotNone(cbr.BabyBL4MellinAnalyzer())
        self.assertIsNotNone(cbr.BabyCAuxiliaryMahlerAnalyzer())
        self.assertIsNotNone(cbr.AperiodicRigidityTelescopingAnalyzer())
        self.assertIsNotNone(cbr.AdelicSubspaceMitmAnalyzer())
        self.assertIsNotNone(cbr.PeelingSubspaceBackboneAnalyzer())

        # 3. Sprint Template Method framework & all 28 BarrierSprintProbe subclasses.
        sprint_probe_classes = tuple(
            filter(
                lambda obj: isinstance(obj, type)
                and issubclass(obj, BarrierSprintProbe)
                and obj is not BarrierSprintProbe,
                map(lambda k: getattr(cbr, k), cbr.__all__),
            )
        )
        self.assertEqual(len(sprint_probe_classes), 28)
        self.assertTrue(issubclass(CascadeBhargavaSupercritProbe, BarrierSprintProbe))
        self.assertEqual(mode_k_selector(12, "half"), 6)
        self.assertEqual(mode_k_selector(12, "q3"), 9)
        self.assertEqual(mode_k_selector(12, "bsub2"), 10)
        runner = Foil26BenchmarkRunner()
        self.assertEqual(len(runner.build_gate().cases), 26)
        counts, n_ok = check_subcrit_survivors_with_runner(
            SupercriticalRecordCascadeHypothesis(mode="record_floor"),
            6,
            3,
            1,
            (2,),
        )
        self.assertEqual(len(counts), 1)
        self.assertGreaterEqual(n_ok, 0)

        # 4. Declarative CLI framework.
        tbl = AsciiTable()
        rendered = tbl.format_table(("a", "bb"), (("1", "2"),))
        self.assertIn("a", rendered)
        self.assertEqual(tbl.parse_int_csv("2, 4, 6"), [2, 4, 6])
        buf = io.StringIO()
        with patch("sys.stdout", buf):
            CliOutputEmitter().emit({"ok": True}, as_json=True, printer=lambda _: None)
        self.assertEqual(json.loads(buf.getvalue()), {"ok": True})
        captured: list[int] = []
        sub_spec = SubcommandSpec(
            name="dummy",
            help_text="Dummy command",
            args=(ArgSpec(("--bits",), {"type": int, "default": 6}),),
            handler=lambda ns: captured.append(int(ns.bits)),
        )
        probe_spec = ProbeSubcommandSpec(
            name="dummy-probe",
            help_text="Dummy probe",
            args=(),
            config_factory=lambda _: None,
            probe_cls=CascadeBhargavaSupercritProbe,
            printer=lambda _: None,
        )
        self.assertIsInstance(probe_spec.to_subcommand(), SubcommandSpec)
        parser = argparse.ArgumentParser()
        subparsers = parser.add_subparsers(dest="lab_command", required=True)
        reg = CliCommandRegistry(specs=(sub_spec,), dest_attr="lab_command")
        reg.register_all(subparsers)
        ns = parser.parse_args(["dummy", "--bits", "8"])
        self.assertTrue(reg.dispatch(ns))
        self.assertEqual(captured, [8])

        # 5. Non-mutating release script OOP checks (scripts/zenodo_deposit.py).
        zenodo_path = Path(TOOLS_DIR).parent.parent / "scripts" / "zenodo_deposit.py"
        spec = importlib.util.spec_from_file_location("zenodo_deposit_test_mod", str(zenodo_path))
        self.assertIsNotNone(spec)
        assert spec is not None and spec.loader is not None
        zd = importlib.util.module_from_spec(spec)
        sys.modules["zenodo_deposit_test_mod"] = zd
        spec.loader.exec_module(zd)
        cfg = zd.ZenodoConfig()
        self.assertEqual(cfg.concept_recid, "24750297")
        bumper = zd.VersionBumper(cfg)
        self.assertEqual(bumper.bump_semver("1.2.3", "patch"), "1.2.4")
        self.assertEqual(bumper.bump_semver("1.2.3", "minor"), "1.3.0")
        self.assertEqual(zd.normalize_v_tag("1.2.3"), "v1.2.3")
        self.assertEqual(zd.strip_v("v1.2.3"), "1.2.3")
        packager = zd.GitArchivePackager(cfg)
        self.assertTrue(packager.is_allowed_rel_path("stern-brocot-delta2-cycles/tools/cbr.py"))
        self.assertTrue(packager.is_allowed_rel_path("README.md"))
        self.assertFalse(packager.is_allowed_rel_path("stern-brocot-delta2-cycles/lean4/.lake/build/x.olean"))
        self.assertFalse(packager.is_allowed_rel_path("dist/archive.zip"))
        self.assertFalse(packager.is_allowed_rel_path("private_notes/secret.txt"))
        self.assertFalse(packager.is_allowed_rel_path(".env"))

    def test_wu_horizon_record_sprint_and_gate(self) -> None:
        gate_wu = cbr.build_wu_horizon_foil_gate(horizon=600)
        self.assertEqual(len(gate_wu.cases), 16)
        f1d = tuple(filter(lambda cs: cs.foil_family == "Foil1d_LargePosC", gate_wu.cases))
        self.assertEqual(len(f1d), 2)
        tuple(map(lambda cs: self.assertGreaterEqual(cs.build_orbit().ballot_depth, 600), f1d))
        self.assertTrue(issubclass(cbr.WuHorizonRecordProbe, BarrierSprintProbe))
        cfg = cbr.WuHorizonRecordConfig(
            max_foil_horizon=800,
            max_exact_l=14,
            max_record_bits=11,
            cmp_record_bits=10,
            record_l_cap=600,
        )
        res = cbr.WuHorizonRecordProbe().run(cfg)
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertTrue(res.metrics["foil2_separated"])
        self.assertTrue(res.metrics["audit1"]["all_pos_c_lt_600"])
        self.assertEqual(res.metrics["audit1"]["pos_c_unextinguished"], 0)
        self.assertEqual(res.verdict, Verdict.KILLED)
        self.assertEqual(res.evidence_mode, "de0247_wu_horizon_record_barrier")
        buf = io.StringIO()
        with patch("sys.stdout", buf):
            cli_main([
                "lab", "wu-horizon-record",
                "--max-foil-horizon", "800",
                "--max-exact-l", "12",
                "--max-record-bits", "10",
                "--cmp-record-bits", "10",
                "--record-l-cap", "600",
                "--json",
            ])
        parsed = json.loads(buf.getvalue())
        self.assertEqual(parsed["metrics"]["exact_viols"], 0)
        self.assertTrue(parsed["metrics"]["foil2_separated"])

    def test_lean594_positive_offset_cycle_exit_and_residue_dictionary_oracle(self) -> None:
        # 1. Exact unshifted and shifted 3x + c block equations across odd c.
        def _check_block(spec: tuple) -> None:
            c_val, x0, l_val = spec
            orb = cbr.ShortcutMap(3, c_val).orbit(x0, l_val)
            y_end = orb.states[-1]
            m_tot = orb.word.ones
            c_word = orb.word.word_c
            z_word = orb.word.zero_word_c
            self.assertEqual((1 << l_val) * y_end, (3 ** m_tot) * x0 + c_val * c_word)
            self.assertEqual((1 << l_val) * (y_end + c_val), (3 ** m_tot) * (x0 + c_val) + c_val * z_word)

        tuple(map(_check_block, ((1, 27, 40), (5, 123, 30), (13, 35, 30), (-1, 5, 21), (-1, 17, 22))))

        # 2. Constructive N exit bound vs actual strict-ballot exit on Foil 1c and supercritical 3x - 1.
        def _check_pos_exit(spec: tuple) -> None:
            c_val, x0, t0, period_s = spec
            orb_pre = cbr.ShortcutMap(3, c_val).orbit(x0, t0)
            y0 = orb_pre.states[-1]
            orb_cyc = cbr.ShortcutMap(3, c_val).orbit(y0, period_s)
            self.assertEqual(orb_cyc.states[-1], y0)
            m0 = orb_pre.word.ones
            m_cyc = orb_cyc.word.ones
            self.assertGreaterEqual(orb_cyc.word.word_c, 1)
            self.assertLess(3 ** m_cyc, 1 << period_s)
            q_val = 3 ** (m0 + m_cyc)
            l_exit = t0 + q_val * period_s
            self.assertGreaterEqual(l_exit, 1)
            # Check exact integer inequality for small q_val and exact Bernoulli step for large q_val.
            if l_exit <= 10000:
                self.assertLess(3 ** (m0 + q_val * m_cyc), 1 << l_exit)
            else:
                self.assertLess(3 ** m0, 1 + q_val // (3 ** m_cyc))
                self.assertLessEqual(3 ** m_cyc + 1, 1 << period_s)
            orb_full = cbr.ShortcutMap(3, c_val).orbit(x0, min(600, l_exit))
            self.assertLess(orb_full.ballot_depth, min(600, l_exit))

        tuple(map(_check_pos_exit, ((5, 19, 0, 5), (5, 123, 1, 27), (5, 171, 6, 27), (13, 35, 6, 24), (13, 19, 7, 24))))

        def _check_neg_supercrit(spec: tuple) -> None:
            x0, period_s = spec
            orb = cbr.ShortcutMap(3, -1).orbit(x0, period_s)
            self.assertEqual(orb.states[-1], x0)
            self.assertGreater(3 ** orb.word.ones, 1 << period_s)

        tuple(map(_check_neg_supercrit, ((1, 1), (5, 3), (17, 11))))

        # 3. Coupled (x0 + c) polynomial tube vs Foil 1d (x0 = 1, c_L = 2^L - 1).
        orb_p1 = cbr.ShortcutMap(3, 1).orbit(27, 40)
        b_cap = 27 + 1

        def _check_tube(t_val: int) -> None:
            pref = cbr.ShortcutMap(3, 1).orbit(27, t_val)
            m_t = pref.word.ones
            y_t = pref.states[-1]
            self.assertLessEqual((3 ** m_t) * b_cap, (1 << t_val) * (y_t + 1))
            self.assertLess(3 * (1 << t_val) * (y_t + 1), (3 ** m_t) * b_cap * (t_val + 3))

        tuple(map(_check_tube, range(1, min(40, orb_p1.ballot_depth) + 1)))

        def _check_foil1d(l_val: int) -> None:
            c_l = (1 << l_val) - 1
            orb_1d = cbr.ShortcutMap(3, c_l).orbit(1, l_val)
            self.assertGreaterEqual(orb_1d.ballot_depth, l_val)
            self.assertEqual(orb_1d.word.ones, l_val)
            tuple(map(lambda k: self.assertEqual(orb_1d.states[k] + c_l, (3 ** k) * (1 << (l_val - k))), range(l_val + 1)))

        tuple(map(_check_foil1d, (1, 5, 12, 20)))

        # 4. Exact multiplicative 3x + c dictionary & 0+ <-> 0- reflection at L = 12.
        l_dict = 12
        mod_2l = 1 << l_dict
        mask_2l = mod_2l - 1
        tree = cbr.exact_ballot_address_tree(l_dict, 3, 1)
        z_vals = tuple(map(lambda node: node[0], tree))
        self.assertIn(mod_2l - 5, z_vals)
        self.assertIn(mod_2l - 17, z_vals)

        def _check_dict_c(c_val: int) -> None:
            mu_pred = min(map(lambda z_v: (c_val * z_v) & mask_2l, z_vals))
            self.assertEqual(mu_pred % 2, 1)
            orb_mu = cbr.ShortcutMap(3, c_val).orbit(mu_pred, l_dict)
            self.assertGreaterEqual(orb_mu.ballot_depth, l_dict)
            if mu_pred > 1:
                tuple(map(
                    lambda x_v: self.assertLess(cbr.ShortcutMap(3, c_val).orbit(x_v, l_dict).ballot_depth, l_dict),
                    range(1, mu_pred, 2),
                ))

        tuple(map(_check_dict_c, (1, 5, 7, 13, -1, -5)))

        def _check_reflect(z_v: int) -> None:
            w_pos = cbr.ShortcutMap(3, 1).orbit(z_v, l_dict).word.as_tuple
            w_neg = cbr.ShortcutMap(3, -1).orbit(mod_2l - z_v, l_dict).word.as_tuple
            self.assertEqual(w_pos, w_neg)

        tuple(map(_check_reflect, z_vals[:16]))

    def test_real_mellin_krasikov_sprint_cli_and_invariants(self) -> None:
        self.assertAlmostEqual(cbr.F_ALPHA_STAR, 0.96590655, places=6)
        self.assertLess(cbr.F_ALPHA_STAR, 1.0)
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main([
                "lab", "real-mellin-krasikov",
                "--max-exact-l", "14",
                "--max-k-mod3", "4",
                "--max-emp-k", "3",
                "--max-record-bits", "12",
                "--cmp-record-bits", "10",
                "--record-l-cap", "600",
                "--json",
            ])
        self.assertEqual(rc, 0)
        parsed = json.loads(buf.getvalue())
        metrics = parsed["metrics"]
        self.assertEqual(metrics["exact_viols"], 0)
        self.assertTrue(metrics["foil2_separated"])
        a1 = metrics["audit1"]
        self.assertAlmostEqual(a1["top_k_rho_unif"], cbr.F_ALPHA_STAR, places=5)
        self.assertAlmostEqual(a1["karp_rows"][-1]["full"]["rho_adv"], 1.5 ** cbr.ALPHA_STAR, places=4)
        self.assertGreater(a1["karp_rows"][-1]["no_neg1"]["rho_adv"], 1.0)
        a2 = metrics["audit2"]
        self.assertEqual(a2["zero_wrap_viols"], 0)
        self.assertEqual(a2["arch_ballot_viols"], 0)
        self.assertEqual(a2["poly_exit_viols"], 0)
        a3 = metrics["audit3"]
        self.assertEqual(a3["ifs_id_viols"], 0)
        self.assertEqual(a3["pole_sign_viols"], 0)
        self.assertEqual(a3["ent_viols"], 0)
        self.assertAlmostEqual(a3["ifs_rows"][-1]["min_gap_m1"], 0.0, places=6)
        self.assertEqual(metrics["audit4"]["gate_wu_count"], 16)
        self.assertEqual(metrics["audit4"]["gate26_count"], 26)


# APAF Bioinformatics | test_wall1_sprints_d.py | Approved | 2026-12-21
