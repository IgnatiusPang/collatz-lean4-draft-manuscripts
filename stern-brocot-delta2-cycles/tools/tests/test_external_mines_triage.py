"""Unit tests for `external_mines_triage` (`openai/math` `179`, `385d`, `229b` & `lattices/` P3)."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab.adelic_tree_subwall_adapters import StratifiedBallotDAG
from collatz_cbr.wall1_lab.external_mines_triage import (
    CyclotomicTwoAdicRatioEngine,
    DualLatticeAndTreeCapacityEngine,
    ExternalMinesAnalyzer,
    ExternalMinesConfig,
    SpectralHeightIntervalEngine,
    integrate_i2_piecewise,
    rescaled_l3_capacity,
    v_one_plus_i,
)


class TestExternalMinesTriage(unittest.TestCase):
    """Verify exact identities, Foil 1a checks, CLI dispatch, and rescaled L^3 capacity."""

    def test_v_one_plus_i_exact_gaussian_valuation(self) -> None:
        self.assertEqual(v_one_plus_i(1, 0), 0)
        self.assertEqual(v_one_plus_i(1, 1), 1)
        self.assertEqual(v_one_plus_i(2, 0), 2)
        self.assertEqual(v_one_plus_i(2, 2), 3)
        self.assertEqual(v_one_plus_i(0, 0), 999)

    def test_e1_cyclotomic_mod4_identity_and_foil1a_sign_flip(self) -> None:
        rep = CyclotomicTwoAdicRatioEngine.run(horizons=(6, 8), q0_specs=((3, (3,)), (15, (3, 5))))
        self.assertEqual(rep.exact_viols, 0)
        self.assertEqual(len(rep.rows), 4)
        # On 3x+1 (z == 3 mod 4), j(z) in {1, 3} => g_0 purely imaginary; on 3x-1 (z == 1 mod 4), g_0 purely real
        row6 = next(filter(lambda r: r["L"] == 6 and r["q0"] == 15, rep.rows))
        self.assertEqual(row6["neg_g_over_c_im"], 0.0)

    def test_e2_spectral_height_exact_relation_and_integrator(self) -> None:
        val = integrate_i2_piecewise(1.0, 2.0, 1.0, 2.0, 1.5)
        self.assertGreater(val, 0.0)
        rep = SpectralHeightIntervalEngine.run(cap_l=80)
        self.assertEqual(rep.exact_viols, 0)
        self.assertEqual(len(rep.champion_rows), 5)
        self.assertEqual(len(rep.foil_rows), 3)

    def test_e3_dual_lattice_exact_inverse_and_l3_capacity(self) -> None:
        rep = DualLatticeAndTreeCapacityEngine.run(
            e3a_horizons=(20,),
            m_cuts_list=(3,),
            e3b_horizons=(20, 40),
            lam=0.78,
        )
        self.assertEqual(rep.exact_viols, 0)
        self.assertTrue(all(map(lambda r: float(r["cos_sym_err"]) < 1e-9, rep.e3a_rows)))
        dag20 = StratifiedBallotDAG.build(20, 3, 1, max_00_count=0)
        s_root, cap_v, _bd = rescaled_l3_capacity(dag20, 0.78)
        self.assertGreater(s_root, 1.0)
        self.assertGreater(cap_v, 0.0)

    def test_cli_rapid_triage_external_mines_json(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(["lab", "rapid-triage", "--batch", "external-mines", "--horizons", "6,8", "--json"])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        self.assertEqual(payload["metrics"]["batch"], "external-mines")
        self.assertEqual(payload["metrics"]["total_tested"], 4)
        self.assertEqual(payload["metrics"]["exact_viols"], 0)

    def test_analyzer_facade_runs_cleanly(self) -> None:
        cfg = ExternalMinesConfig(
            e1_horizons=(6,),
            e2_cap_l=60,
            e3a_horizons=(20,),
            e3b_horizons=(20,),
        )
        out = ExternalMinesAnalyzer(cfg).run_all()
        self.assertEqual(out["metrics"]["exact_viols"], 0)
        self.assertFalse(out["metrics"]["collatz_conjecture_closed"])


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_external_mines_triage.py | Approved | 2026-12-21
