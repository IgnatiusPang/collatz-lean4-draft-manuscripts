"""Unit tests for the Adelic Pruned-Tree OOP Python subsystem (Gate 6 & zero-loop)."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab.adelic_tree_cross_projections import (
    CrossProjectionCoupler,
    DynamicalTreeSubspaceCoupler,
    TreeBranchingHarmonicCoupler,
)
from collatz_cbr.wall1_lab.adelic_tree_geometry import (
    AdelicProjection,
    AdelicPrunedTree,
    ArchimedeanFunnelProjection,
    PascalLightConeProjection,
    ProjectiveUnitHyperplaneProjection,
    UltrametricCantorCutProjection,
)
from collatz_cbr.wall1_lab.adelic_tree_probes import (
    AdelicPrunedTreeSynthesisAnalyzer,
    AdelicPrunedTreeSynthesisProbe,
    AdelicTreeGeometryConfig,
    DynamicalTreeSubspaceAnalyzer,
    DynamicalTreeSubspaceProbe,
    TreeBranchingHarmonicAnalyzer,
    TreeBranchingHarmonicProbe,
)
from collatz_cbr.wall1_lab.cascade_bhargava_supercrit_ops import exact_ballot_address_tree
from collatz_cbr.wall1_lab.post598_workbench_base import (
    Post598WorkbenchProbe,
    WorkbenchAnalyzer,
)
from collatz_cbr.wall1_lab.probes import Probe


class TestAdelicTreeGeometry(unittest.TestCase):
    """Verify OOP hierarchy, Gate 6 TypeError guard, exact identities, & CLI round-trips."""

    def test_oop_hierarchy_and_gate6_single_projection_rejection(self) -> None:
        proj_classes = (
            ArchimedeanFunnelProjection,
            UltrametricCantorCutProjection,
            PascalLightConeProjection,
            ProjectiveUnitHyperplaneProjection,
        )
        tuple(map(lambda cls: self.assertTrue(issubclass(cls, AdelicProjection)), proj_classes))

        self.assertTrue(issubclass(TreeBranchingHarmonicCoupler, CrossProjectionCoupler))
        self.assertTrue(issubclass(DynamicalTreeSubspaceCoupler, CrossProjectionCoupler))
        self.assertGreaterEqual(len(set(TreeBranchingHarmonicCoupler.coupled_projections)), 2)
        self.assertGreaterEqual(len(set(DynamicalTreeSubspaceCoupler.coupled_projections)), 2)

        probe_classes = (
            TreeBranchingHarmonicProbe,
            DynamicalTreeSubspaceProbe,
            AdelicPrunedTreeSynthesisProbe,
        )
        tuple(map(lambda cls: self.assertTrue(issubclass(cls, Post598WorkbenchProbe)), probe_classes))
        tuple(map(lambda cls: self.assertTrue(issubclass(cls, Probe)), probe_classes))

        analyzers = (
            TreeBranchingHarmonicAnalyzer(),
            DynamicalTreeSubspaceAnalyzer(),
            AdelicPrunedTreeSynthesisAnalyzer(),
        )
        tuple(map(lambda az: self.assertIsInstance(az, WorkbenchAnalyzer), analyzers))
        tuple(map(lambda az: self.assertIsInstance(az.as_probe(), Post598WorkbenchProbe), analyzers))

        # Gate 6 enforcement: defining a concrete 1-projection coupler must raise TypeError.
        with self.assertRaises(TypeError):

            class _IllegalSingleCoupler(CrossProjectionCoupler):
                coupled_projections = ("pascal_light_cone",)
                _abstract_coupler = False

                def couple(self, tree: AdelicPrunedTree) -> dict:
                    return {}

            _ = _IllegalSingleCoupler

    def test_tree_matches_exact_ballot_address_tree_and_all_projections_zero_viols(self) -> None:
        tree10 = AdelicPrunedTree.build(10, a_val=3, c_val=1)
        ref10 = exact_ballot_address_tree(10, 3, 1)
        tree_triples = tuple(
            map(lambda n: (n.coord.z_address, n.coord.x_state, n.coord.odd_steps_m), tree10.leaves)
        )
        self.assertEqual(tree_triples, ref10)
        self.assertEqual(tree10.verify_all_coordinates(), 0)

        projections = (
            ArchimedeanFunnelProjection(),
            UltrametricCantorCutProjection(),
            PascalLightConeProjection(),
            ProjectiveUnitHyperplaneProjection(max_orbits=12, orbit_steps=60),
        )
        shadows = tree10.project_all(projections)
        self.assertEqual(len(shadows), 4)
        self.assertEqual(sum(map(lambda s: s.exact_viols, shadows)), 0)

        # Verify negative/foil trees satisfy exact integer & adelic congruences cleanly.
        foil_trees = (
            AdelicPrunedTree.build(8, a_val=3, c_val=-1),
            AdelicPrunedTree.build(8, a_val=3, c_val=5),
            AdelicPrunedTree.build(8, a_val=5, c_val=1),
        )
        self.assertEqual(sum(map(lambda t: t.verify_all_coordinates(), foil_trees)), 0)

    def test_cross_projection_couplers_zero_viols_and_gate_spec(self) -> None:
        tree10 = AdelicPrunedTree.build(10, a_val=3, c_val=1)
        harm = TreeBranchingHarmonicCoupler(pascal_bits=(24, 40), h_quiet=4).couple(tree10)
        self.assertEqual(int(harm["exact_viols"]), 0)
        fork = harm["pruned_fork_transfer"]
        self.assertEqual(float(fork["pure_free_max_odd_energy"]), 0.0)
        self.assertLess(float(fork["max_dft_cross_check_err"]), 1e-10)

        sub = DynamicalTreeSubspaceCoupler(max_pairs_per_cut=16, orbit_steps=80).couple(tree10)
        self.assertEqual(int(sub["exact_viols"]), 0)
        rank_rows = sub["coupled_rank_rows"]
        self.assertEqual(len(rank_rows), 4)
        tuple(map(lambda r: self.assertEqual(r["rank_q"], r["rank_f101"]), rank_rows))

        cfg = AdelicTreeGeometryConfig(horizons=(8, 10), pascal_bits=(24, 32))
        synth_probe = AdelicPrunedTreeSynthesisProbe()
        res = synth_probe.run(cfg)
        self.assertEqual(res.metrics["exact_viols"], 0)
        self.assertFalse(res.metrics["collatz_conjecture_closed"])
        spec = synth_probe.to_gate_idea_spec(res)
        self.assertEqual(spec["baby_problem"], "B")
        self.assertEqual(spec["exact_viols"], 0)

    def test_adelic_tree_cli_json_and_ascii_roundtrips(self) -> None:
        cmds = (
            ("lab", "adelic-tree-harmonic", "--horizons", "8,10", "--pascal-bits", "24,32", "--json"),
            ("lab", "adelic-tree-subspace", "--horizons", "8,10", "--max-steps", "80", "--json"),
            ("lab", "adelic-tree-synthesis", "--horizons", "8,10", "--pascal-bits", "24,32", "--json"),
        )

        def _check_json(argv: tuple) -> None:
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(argv)
            self.assertEqual(rc, 0)
            payload = json.loads(buf.getvalue())
            self.assertEqual(payload["metrics"]["exact_viols"], 0)

        tuple(map(_check_json, cmds))

        ascii_cmds = (
            ("lab", "adelic-tree-harmonic", "--horizons", "8", "--pascal-bits", "24"),
            ("lab", "adelic-tree-subspace", "--horizons", "8", "--max-steps", "60"),
            ("lab", "adelic-tree-synthesis", "--horizons", "8", "--pascal-bits", "24"),
        )

        def _check_ascii(argv: tuple) -> None:
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                rc = cli_main(argv)
            self.assertEqual(rc, 0)
            self.assertIn("Adelic Pruned-Tree", buf.getvalue())

        tuple(map(_check_ascii, ascii_cmds))

    def test_lean602_actual_ballot_tree_weyl_and_fork_oracle(self) -> None:
        coupler = TreeBranchingHarmonicCoupler(pascal_bits=(24, 40), h_quiet=4)
        h7 = coupler.verify_adaptive_h7_forcing_oracle()
        self.assertEqual(int(h7["exact_viols"]), 0)
        self.assertEqual(int(h7["h7_viols"]), 0)
        self.assertGreaterEqual(int(h7["h7_checked"]), 200)
        self.assertLess(float(h7["max_tree_dp_err"]), 1e-12)
        self.assertGreaterEqual(float(h7["min_p01_scaled"]), (1.0 / 11.0) - 1e-12)

        def _check_deriv(h_len: int) -> None:
            tr = AdelicPrunedTree.build(h_len, a_val=3, c_val=1)
            res = coupler.verify_pruned_tree_derivative_and_free_annihilation(tr)
            self.assertEqual(int(res["exact_viols"]), 0)
            self.assertLess(float(res["max_deriv_err"]), 1e-12)
            if h_len in (9, 11, 14):
                self.assertTrue(bool(res["is_pure_free_depth"]))
                self.assertLess(float(res["free_odd_max_abs"]), 1e-12)

        tuple(map(_check_deriv, (8, 9, 10, 11, 12, 14)))

        def _check_scaled(lr: tuple) -> None:
            res = coupler.exact_ballot_pruned_fourier_and_adaptive_v2(lr[0], lr[1])
            self.assertEqual(int(res["exact_viols"]), 0)
            self.assertGreaterEqual(float(res["min_p01"]), (1.0 / 11.0) - 1e-12)
            self.assertLessEqual(float(res["nu_abs"]), float(res["v_adapt"]) + 1e-12)

        tuple(map(_check_scaled, ((8, 1), (12, 3), (20, 5), (60, 1))))

    def test_lean603_subexponential_and_linear_delta_tree_gap_oracle(self) -> None:
        coupler = TreeBranchingHarmonicCoupler(pascal_bits=(24, 40), h_quiet=4)
        res = coupler.verify_truncated_adapt_u2_stop_and_variable_r_subspace_oracle(
            u2_horizons=(40, 60, 80, 100),
            band_horizons=(60, 100, 140),
            delta=0.06,
        )
        self.assertEqual(int(res["exact_viols"]), 0)
        self.assertEqual(int(res["u2_viols"]), 0)
        self.assertEqual(int(res["band_viols"]), 0)
        u2_vals = tuple(map(lambda r: float(r["max_u2_stop"]), res["u2_rows"]))
        self.assertEqual(len(u2_vals), 4)
        self.assertLess(u2_vals[-1], u2_vals[0])
        self.assertLess(u2_vals[-1], 1e-2)
        self.assertGreater(sum(map(lambda r: int(r["checked_chains"]), res["band_rows"])), 0)
        self.assertTrue(all(map(lambda r: float(r["min_log2_pi_over_L"]) < 0.0, res["band_rows"])))

    def test_lean604_half_bandwidth_uniform_vanishing_and_interval_peeling_oracle(self) -> None:
        coupler = TreeBranchingHarmonicCoupler(pascal_bits=(24, 40), h_quiet=4)
        res = coupler.verify_min_loud_path_decomp_and_interval_peeling_oracle(
            horizons=(60, 100, 140),
            deltas=(0.06, 0.25, 0.45),
            peel_trials=200,
        )
        self.assertEqual(int(res["exact_viols"]), 0)
        self.assertEqual(int(res["u2_ml_viols"]), 0)
        self.assertEqual(int(res["band_viols"]), 0)
        self.assertEqual(int(res["peel_viols"]), 0)
        self.assertEqual(int(res["peel_trials"]), 200)
        rows_045 = tuple(filter(lambda r: abs(float(r["delta"]) - 0.45) < 1e-9, res["band_rows"]))
        self.assertEqual(len(rows_045), 3)
        self.assertGreater(int(rows_045[-1]["min_loud"]), int(rows_045[0]["min_loud"]))

    def test_lean605_unconditional_two_adic_two_log_and_ballot_equidistribution_oracle(self) -> None:
        coupler = TreeBranchingHarmonicCoupler(pascal_bits=(24, 40), h_quiet=4)
        res = coupler.verify_two_adic_laurent_and_unconditional_equidistribution_oracle(
            horizons_min_loud=(60, 100, 140),
            param_hs=(1, 10, 100),
            param_es=(10**8, 10**15),
            disc_horizons=(8, 10, 12),
        )
        self.assertEqual(int(res["exact_viols"]), 0)
        self.assertEqual(int(res["cv_viols"]), 0)
        self.assertEqual(int(res["det_viols"]), 0)
        self.assertEqual(int(res["param_viols"]), 0)
        self.assertEqual(int(res["ml_log_viols"]), 0)
        self.assertEqual(int(res["disc_viols"]), 0)
        self.assertEqual(int(res["c_2log"]), 94080000)

    def test_lean606_unconditional_bugeaud_laurent_linear_delta_and_run_pair_oracle(self) -> None:
        coupler = TreeBranchingHarmonicCoupler(pascal_bits=(24, 40), h_quiet=4)
        res = coupler.verify_bugeaud_laurent_linear_delta_and_run_pair_oracle(
            horizons_min_loud=(60, 100, 140),
            param_hs=(1, 10, 100),
            param_es=(10**4, 10**8, 10**15),
            champions=(27, 703, 10087, 35655, 270271),
            orbit_horizon=80,
        )
        self.assertEqual(int(res["exact_viols"]), 0)
        self.assertEqual(int(res["binom_viols"]), 0)
        self.assertEqual(int(res["const_viols"]), 0)
        self.assertEqual(int(res["param_viols"]), 0)
        self.assertEqual(int(res["th1_viols"]), 0)
        self.assertEqual(int(res["mono_viols"]), 0)
        self.assertEqual(int(res["ml_ratio_viols"]), 0)
        self.assertEqual(int(res["cor1b_viols"]), 0)
        self.assertEqual(int(res["t4a_viols"]), 0)
        self.assertEqual(int(res["c_bl"]), 345600)
        self.assertGreater(int(res["run_pairs_checked"]), 50)
        self.assertLess(float(res["gamma_run_bl"]), 1.5849625007211563)

    def test_lean607_unconditional_adelic_duality_and_high_ray_oracle(self) -> None:
        coupler = TreeBranchingHarmonicCoupler(pascal_bits=(24, 40), h_quiet=4)
        res = coupler.verify_adelic_duality_and_high_ray_oracle(
            duality_horizons=(8, 10, 12),
            param_hs=(1, 10, 100),
            param_es=(10**4, 10**8, 10**15),
            high_ray_horizon=120,
        )
        self.assertEqual(int(res["exact_viols"]), 0)
        self.assertEqual(int(res["c_bl3"]), 345600)
        self.assertLess(float(res["max_dp_err"]), 1e-12)
        self.assertEqual(int(res["dp_viols"]), 0)
        self.assertEqual(int(res["h5_viols"]), 0)
        self.assertEqual(int(res["high_ray_viols"]), 0)
        self.assertGreater(int(res["h5_checked"]), 0)
        self.assertEqual(len(res["high_ray_rows"]), 3)

    def test_lean608_unconditional_full_dimension_perturbed_ray_and_shell_l2_oracle(self) -> None:
        coupler = TreeBranchingHarmonicCoupler(pascal_bits=(24, 40), h_quiet=4)
        res = coupler.verify_full_dimension_perturbed_ray_and_shell_l2_oracle(
            shell_horizons=(10, 12, 14, 15),
            raney_max_l=18,
            slack_horizons=(40, 80, 120),
            split_horizons=((10, 3), (12, 4), (14, 5)),
            scaled_horizons=(120, 160),
        )
        self.assertEqual(int(res["exact_viols"]), 0)
        self.assertLess(float(res["shell"]["max_shell_l2_err"]), 1e-11)
        self.assertEqual(int(res["shell"]["shell_viols"]), 0)
        self.assertGreaterEqual(int(res["shell"]["pure_free_depths_checked"]), 1)
        self.assertEqual(int(res["raney_slack"]["raney_viols"]), 0)
        self.assertEqual(int(res["raney_slack"]["slack_viols"]), 0)
        self.assertEqual(int(res["split_witness"]["split_viols"]), 0)
        self.assertEqual(int(res["split_witness"]["scaled_viols"]), 0)
        self.assertGreaterEqual(len(res["split_witness"]["scaled_rows"]), 2)

    def test_lean609_unconditional_universal_gap_and_exponential_density_one_oracle(self) -> None:
        coupler = TreeBranchingHarmonicCoupler(pascal_bits=(24, 40), h_quiet=4)
        res = coupler.verify_universal_gap_and_exponential_density_one_oracle(
            max_bias_l=25,
            max_nu_l=10,
            max_sturmian_l=400,
            decode_horizons=(10, 12, 13),
        )
        self.assertEqual(int(res["exact_viols"]), 0)
        self.assertEqual(int(res["spectral_gap_and_bias"]["bias_viols"]), 0)
        self.assertEqual(int(res["spectral_gap_and_bias"]["nu_bias_viols"]), 0)
        self.assertEqual(int(res["spectral_gap_and_bias"]["gap_7_8_viols"]), 0)
        self.assertLessEqual(float(res["spectral_gap_and_bias"]["max_n1_over_n0"]), 15.0)
        self.assertLessEqual(float(res["spectral_gap_and_bias"]["max_nontrivial_nu"]), 0.875)
        self.assertEqual(int(res["top_two_mellin_vanishing"]["z_mod4_viols"]), 0)
        self.assertEqual(int(res["top_two_mellin_vanishing"]["quarter_shift_viols"]), 0)
        self.assertEqual(int(res["top_two_mellin_vanishing"]["mellin_vanish_viols"]), 0)
        self.assertEqual(int(res["sturmian_free_depths"]["gap_viols"]), 0)
        self.assertEqual(int(res["sturmian_free_depths"]["density_3_8_viols"]), 0)
        self.assertGreaterEqual(int(res["sturmian_free_depths"]["min_gap"]), 2)
        self.assertLessEqual(int(res["sturmian_free_depths"]["max_gap"]), 3)
        self.assertEqual(int(res["bridge_and_unique_lift"]["bridge_viols"]), 0)
        self.assertEqual(int(res["bridge_and_unique_lift"]["diamond_viols"]), 0)
        self.assertEqual(int(res["bridge_and_unique_lift"]["card_bound_viols"]), 0)
        self.assertEqual(int(res["bridge_and_unique_lift"]["decode_viols"]), 0)
        self.assertGreater(int(res["bridge_and_unique_lift"]["decode_checks"]), 0)
        self.assertEqual(int(res["bridge_and_unique_lift"]["rational_200th_viol"]), 0)
        self.assertLess(float(res["bridge_and_unique_lift"]["rational_200th_ratio"]), 1.0)

    def test_lean610_unconditional_zero_dim_spectrum_and_ballot_excursion_oracle(self) -> None:
        coupler = TreeBranchingHarmonicCoupler(pascal_bits=(24, 40), h_quiet=4)
        res = coupler.verify_zero_dim_spectrum_and_ballot_excursion_oracle()
        self.assertEqual(res["declaration"], "#610")
        self.assertEqual(int(res["exact_viols"]), 0)
        self.assertEqual(int(res["all_shell_spectrum"]["shell_viols"]), 0)
        self.assertEqual(int(res["binomial_and_martingale"]["alpha_viol"]), 0)
        self.assertEqual(int(res["binomial_and_martingale"]["mode_viols"]), 0)
        self.assertEqual(int(res["binomial_and_martingale"]["walk_viols"]), 0)
        self.assertEqual(int(res["exact_two_sided_order"]["order_viols"]), 0)
        self.assertEqual(int(res["exact_two_sided_order"]["prefix_viols"]), 0)
        self.assertEqual(int(res["excursion_and_boundary"]["excursion_viols"]), 0)
        self.assertEqual(int(res["excursion_and_boundary"]["mod3_viols"]), 0)
        self.assertEqual(int(res["excursion_and_boundary"]["mod9_viols"]), 0)
        self.assertEqual(int(res["excursion_and_boundary"]["s2_half_plane_viols"]), 0)
        self.assertEqual(int(res["excursion_and_boundary"]["spike_identity_viols"]), 0)
        self.assertGreaterEqual(float(res["excursion_and_boundary"]["min_s2_norm"]), 0.5)
        self.assertFalse(bool(res["honest_scope"]["collatz_conjecture_closed"]))
        self.assertFalse(bool(res["honest_scope"]["clears_permanent_boundary_spikes"]))
        self.assertFalse(bool(res["honest_scope"]["breaks_l2_96_693_percent_ceiling"]))


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_adelic_tree_geometry.py | Approved | 2026-12-20
