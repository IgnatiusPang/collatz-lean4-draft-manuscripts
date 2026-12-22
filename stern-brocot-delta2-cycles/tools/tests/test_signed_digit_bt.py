"""Dual-interpreter pure-stdlib zero-loop unit tests for NAF_2 and balanced-ternary (BT_3) Round 3."""

from __future__ import annotations

import contextlib
import io
import json
import unittest

from collatz_cbr.cli import main as cli_main
from collatz_cbr.wall1_lab.signed_digit_bt_ops import (
    HAS_NUMPY_SCIPY,
    SignedDigitSymbolicEngine,
    bt3_div2_carry_trace,
    from_bt3,
    from_naf2,
    signed_digit_karp_mean_cycle,
    solve_signed_digit_descent_lp,
    solve_signed_digit_transfer_lp,
    to_bt3,
    to_naf2,
)


class TestSignedDigitBtNumeration(unittest.TestCase):
    """Verify exact NAF_2/BT_3 laws, transducer, Fraction LP/Farkas, Karp, and CLI."""

    def test_signed_digit_bt_exact_identities_and_transducer(self) -> None:
        sym = SignedDigitSymbolicEngine.analyse(8)
        self.assertEqual(sym.exact_viols, 0)
        self.assertEqual(sym.naf_law_viols, 0)
        self.assertEqual(sym.bt3_law_viols, 0)
        self.assertEqual(sym.bt3_div2_viols, 0)
        self.assertEqual(sym.foil3_bt3_shift_viols, 0)
        self.assertEqual(sym.aper_tree_viols, 0)
        self.assertEqual(sym.sympy_stationary_viols, 0)
        self.assertTrue(sym.foil2_broken)

        # Spot-check NAF_2 negation symmetry & BT_3 zero-carry shift + div-2 transducer.
        self.assertEqual(to_naf2(-27), tuple(map(lambda d: -d, to_naf2(27))))
        self.assertEqual(from_naf2(to_naf2(703)), 703)
        bt_27 = to_bt3(27)
        self.assertEqual(bt_27, (0, 0, 0, 1))
        self.assertEqual(from_bt3(bt_27), 27)
        self.assertEqual(to_bt3(3 * 27 + 1), (1,) + bt_27)
        self.assertEqual(to_bt3(3 * 27 - 1), (-1,) + bt_27)
        tr = bt3_div2_carry_trace(to_bt3(3 * 27 + 1))
        self.assertEqual(tr["final_carry"], 0)
        self.assertEqual(from_bt3(tr["quot_digits"]), 41)  # type: ignore[arg-type]
        # Foil 3 c=9 shift leaves nonzero trits untouched.
        self.assertEqual(to_bt3(9 * 703), (0, 0) + to_bt3(703))

    def test_signed_digit_bt_lp_and_farkas_certification(self) -> None:
        # Pure-stdlib Karp mean-cycle check on a known 3-cycle with mean weight 2.0.
        karp_val = signed_digit_karp_mean_cycle(((0, 1, 1.0), (1, 2, 2.0), (2, 0, 3.0)), 3)
        self.assertAlmostEqual(karp_val, 2.0, places=6)

        if not HAS_NUMPY_SCIPY:
            skip_res = solve_signed_digit_transfer_lp(((1.0, 0.0),), ((-1.0, 0.0),))
            self.assertEqual(skip_res["status"], "SKIPPED_NO_SCIPY")
            return

        sep = solve_signed_digit_transfer_lp(
            ((2.0, 1.0), (3.0, 0.5), (2.5, 2.0)),
            ((-1.0, 0.0), (-2.0, 1.0), (-0.5, -1.0)),
        )
        self.assertEqual(sep["status"], "SEPARABLE_EXACT_FRAC")
        self.assertTrue(sep["separable"])
        self.assertTrue(sep["exact_verified"])
        self.assertFalse(sep["verify_error"])

        insep = solve_signed_digit_transfer_lp(
            ((0.0, 0.0), (2.0, 0.0), (0.0, 2.0)),
            ((0.5, 0.5), (1.0, 0.2)),
        )
        self.assertEqual(insep["status"], "INSEPARABLE_FARKAS_CERTIFIED")
        self.assertFalse(insep["separable"])
        self.assertTrue(insep["exact_verified"])
        self.assertFalse(insep["verify_error"])

        desc_ok = solve_signed_digit_descent_lp(((-1.0, 0.2), (-2.0, -0.1), (-0.5, 0.0)))
        self.assertEqual(desc_ok["status"], "DESCENT_EXACT_FRAC")
        self.assertTrue(desc_ok["strict_descent"])
        self.assertFalse(desc_ok["verify_error"])

        desc_no = solve_signed_digit_descent_lp(((1.0, 0.0), (-1.0, 0.0)))
        self.assertEqual(desc_no["status"], "NO_DESCENT_FARKAS_CERTIFIED")
        self.assertFalse(desc_no["strict_descent"])
        self.assertTrue(desc_no["exact_verified"])
        self.assertFalse(desc_no["verify_error"])

    def test_signed_digit_bt_cli_json_roundtrip(self) -> None:
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = cli_main([
                "lab", "signed-digit-bt",
                "--mode", "all",
                "--max-sample", "12",
                "--max-orbit-steps", "80",
                "--json",
            ])
        self.assertEqual(rc, 0)
        payload = json.loads(buf.getvalue())
        m = payload["metrics"]
        self.assertEqual(m["exact_viols"], 0)
        self.assertEqual(m["farkas_verify_errors"], 0)
        self.assertTrue(m["foil2_separated"])
        self.assertFalse(m["collatz_conjecture_closed"])
        self.assertIn(m["verdict"], ("KILLED_FULL_FOIL_MATRIX", "SURVIVED_CANDIDATE"))


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_signed_digit_bt.py | Approved | 2026-12-22
