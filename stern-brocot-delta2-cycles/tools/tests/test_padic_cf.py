"""Dual-interpreter pure-stdlib zero-loop unit tests for Round 4 `p`-adic continued fractions."""

from __future__ import annotations

import contextlib
from fractions import Fraction
import io
import json
import unittest

from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab.padic_cf_analysis import PadicCFAnalyzer, PadicCFConfig
from collatz_cbr.wall1_lab.padic_cf_ops import (
    PadicCFSymbolicEngine,
    browkin_3adic_cf,
    cf3_convergents,
    ruban_3adic_cf,
    schneider_2adic_cf,
    schneider_2adic_convergents,
)


class TestPadicContinuedFractions(unittest.TestCase):
    """Verify exact Schneider 2-adic and Ruban/Browkin 3-adic CF laws, analyser, and CLI."""

    def test_padic_cf_exact_identities_and_symbolic(self) -> None:
        sym = PadicCFSymbolicEngine.analyse(8)
        self.assertEqual(sym.exact_viols, 0)
        self.assertEqual(sym.ultrametric_viols, 0)
        self.assertEqual(sym.k1_browkin_sym_viols, 0)
        self.assertEqual(sym.k2_foil3_shift_viols, 0)
        self.assertEqual(sym.k3_period_law_viols, 0)
        self.assertEqual(sym.k3_mod4_leaf_viols, 0)
        self.assertEqual(sym.k4_prefix_agree_viols, 0)
        self.assertEqual(sym.sympy_viols, 0)
        self.assertTrue(sym.foil2_broken)

        # Spot-check Schneider 2-adic CF: 17 = 2^4 + 1 terminates, 27 enters -1 fixed point.
        s17 = schneider_2adic_cf(Fraction(17, 1))
        self.assertTrue(s17.terminated)
        self.assertEqual(s17.period_len, 0)
        self.assertEqual(s17.valuations, (4,))
        s27 = schneider_2adic_cf(Fraction(27, 1))
        self.assertFalse(s27.terminated)
        self.assertEqual(s27.period_len, 1)
        self.assertEqual(s27.cycle_state, (-1, 1))
        self.assertEqual(schneider_2adic_convergents(Fraction(27, 1), s27).ultrametric_viols, 0)
        # Negative v0 rational (1/8 * 27).
        s_negv = schneider_2adic_cf(Fraction(27, 8))
        self.assertEqual(s_negv.v0, -3)
        self.assertEqual(schneider_2adic_convergents(Fraction(27, 8), s_negv).ultrametric_viols, 0)

        # Spot-check Ruban 3-adic CF: 27 and 29 terminate; 703 enters (-1, 3) fixed point.
        r27 = ruban_3adic_cf(Fraction(27, 1))
        r29 = ruban_3adic_cf(Fraction(29, 1))
        r703 = ruban_3adic_cf(Fraction(703, 1))
        self.assertTrue(r27.terminated)
        self.assertTrue(r29.terminated)
        self.assertFalse(r703.terminated)
        self.assertEqual(r703.period_len, 1)
        self.assertEqual(r703.cycle_state, (-1, 3))
        self.assertEqual(cf3_convergents(Fraction(703, 1), r703).ultrametric_viols, 0)

        # Spot-check Browkin I 3-adic CF: terminates and obeys 3x+1 vs 3x-1 K1 identity.
        b703 = browkin_3adic_cf(Fraction(703, 1))
        self.assertTrue(b703.terminated)
        self.assertEqual(b703.period_len, 0)
        self.assertEqual(cf3_convergents(Fraction(703, 1), b703).ultrametric_viols, 0)
        bp = browkin_3adic_cf(Fraction(3 * 703 + 1, 1))
        bm = browkin_3adic_cf(Fraction(3 * 703 - 1, 1))
        self.assertEqual(bp.partial_quotients[1:], bm.partial_quotients[1:])

    def test_padic_cf_analyzer_fast_and_farkas(self) -> None:
        cfg = PadicCFConfig(
            mode="all",
            tree_horizons=(8, 10),
            max_sample=16,
            max_orbit_steps=80,
            include_deep_foils=False,
            seed=42,
        )
        res = PadicCFAnalyzer(cfg).run_all()
        self.assertEqual(res["exact_viols"], 0)
        self.assertEqual(res["period_gt1_count"], 0)
        self.assertEqual(res["farkas_verify_errors"], 0)
        self.assertTrue(res["foil2_separated"])
        self.assertFalse(res["collatz_conjecture_closed"])
        self.assertIn(res["verdict"], ("KILLED_FULL_FOIL_MATRIX", "SURVIVED_CANDIDATE"))

    def test_padic_cf_cli_json_roundtrip(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main(["lab", "padic-cf", "--mode", "symbolic", "--json"])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        m = payload["metrics"]
        self.assertEqual(m["exact_viols"], 0)
        self.assertTrue(m["foil2_separated"])
        self.assertTrue(m["symbolic"]["foil2_broken"])
        self.assertFalse(m["collatz_conjecture_closed"])


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_padic_cf.py | Approved | 2026-12-22
