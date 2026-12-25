"""Unit tests for Milestone #632 Pillai finiteness and super-block oracles."""

from __future__ import annotations

import json
import pathlib
import subprocess
import sys
import unittest

TOOLS_DIR = pathlib.Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab import (
    PillaiFinitenessAndSuperBlockEngine,
    alt_run_count,
    is_strict_ballot_word,
    regime_b_superblock_seed,
    shortcut_parity_word,
    super_block_count,
)


class TestLean632PillaiSuperBlockOracle(unittest.TestCase):
    """Exact integer and CLI oracle tests for Milestone #632."""

    def test_one_pair_pillai_finiteness_c1_empty_c5_23_and_cm1_5(self) -> None:
        eng = PillaiFinitenessAndSuperBlockEngine()
        res = eng.audit_one_pair_pillai_finiteness(max_lm=30)
        self.assertTrue(res["c1_zero_hits"])
        self.assertTrue(res["c5_witness_23_found"])
        self.assertTrue(res["cm1_witness_5_found"])
        self.assertTrue(res["all_pos_invariants_ok"])
        self.assertTrue(res["all_ok"])

    def test_regime_b_superblock_family_strict_ballot_linear_vs_const(self) -> None:
        def _check(m: int) -> None:
            x0 = regime_b_superblock_seed(m)
            w = shortcut_parity_word(x0, 4 * m)
            self.assertTrue(is_strict_ballot_word(w))
            self.assertEqual(alt_run_count(w), 2 * m)
            self.assertEqual(super_block_count(w), 2)

        _ = tuple(map(_check, range(1, 9)))

    def test_u1_glide_telescoping_and_superblock_domination_zero_violations(self) -> None:
        eng = PillaiFinitenessAndSuperBlockEngine()
        res = eng.audit_superblock_regime_b_and_glide(max_m=8, glide_bits=10)
        self.assertTrue(res["family_all_ok"])
        self.assertEqual(res["domination_violations"], 0)
        self.assertEqual(res["glide_violations"], 0)
        self.assertGreater(res["glide_gaps_checked"], 0)
        self.assertGreater(res["typical_mean_superblock_over_L"], 0.30)
        self.assertTrue(res["all_ok"])

    def test_cli_disjoint_pillai_superblock_audit_json(self) -> None:
        proc = subprocess.run(
            [
                sys.executable,
                str(TOOLS_DIR / "cbr.py"),
                "lab",
                "disjoint-pillai-superblock-audit",
                "--max-lm",
                "20",
                "--max-m",
                "6",
                "--glide-bits",
                "9",
                "--json",
            ],
            cwd=str(TOOLS_DIR),
            capture_output=True,
            text=True,
            check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["milestone"], 632)
        self.assertTrue(payload["all_ok"])
        self.assertFalse(payload["collatz_conjecture_closed"])

    def test_multiplicity_exclusion_and_l2_diagonal_q1_audit(self) -> None:
        res = PillaiFinitenessAndSuperBlockEngine().run_multiplicity_exclusion_and_l2_diagonal_q1_audit(
            fast_mode=True
        )
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        alg = res["algebraic_autocorr_and_lte"]
        self.assertTrue(bool(alg["autocorr_exact_ok"]))
        self.assertTrue(bool(alg["chi_p_exact_int_ok"]))
        self.assertTrue(bool(alg["lte_shift_val_ok"]))
        self.assertLess(float(alg["max_autocorr_err"]), 1e-10)
        if bool(res["numpy_available"]):
            self.assertGreaterEqual(len(res["regimes"]), 2)
            self.assertGreaterEqual(len(res["u_witnesses"]), 1)
            p3_a6 = res["regimes"][0]["rows"][1]["by_eta"][0]
            self.assertLess(float(p3_a6["ratio_blk"]), 1.0)
            self.assertGreater(float(p3_a6["ratio_blk"]), 0.5)
            p5_a3 = res["regimes"][1]["rows"][0]["by_eta"][0]
            self.assertLess(float(p5_a3["ratio_blk"]), 1.2)
            self.assertGreater(float(p5_a3["ratio_blk"]), 0.5)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean632_pillai_superblock_oracle.py | Approved | 2026-12-25
