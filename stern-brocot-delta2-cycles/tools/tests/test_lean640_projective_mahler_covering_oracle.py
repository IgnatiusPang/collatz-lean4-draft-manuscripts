"""Unit tests and AST hygiene checks for `#642` standalone pure-Mathlib oracle."""

from __future__ import annotations

import ast
import json
from pathlib import Path
import subprocess
import sys
import unittest

TOOLS_DIR = Path(__file__).resolve().parents[1]
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr import ProjectiveDigitErasureAndCoveringEngine  # noqa: E402


class TestLean640ProjectiveMahlerCoveringOracle(unittest.TestCase):
    """Verify exact Fraction parity across all three `#642` pillars and AST hygiene."""

    def test_pillar1_abstract_projective_tower(self) -> None:
        res = ProjectiveDigitErasureAndCoveringEngine().audit_abstract_projective_tower_laws()
        self.assertTrue(res["collapse_ok"])
        self.assertTrue(res["right_abs_ok"])
        self.assertTrue(res["char_mult_ok"])
        self.assertTrue(res["nilp_ok"])
        self.assertTrue(res["resolvent_ok"])
        self.assertTrue(res["sherman_morrison_ok"])
        self.assertTrue(res["bellman_ok"])
        self.assertTrue(res["all_ok"])

    def test_pillar2_general_base_kirchhoff_and_spines(self) -> None:
        res = ProjectiveDigitErasureAndCoveringEngine().audit_general_base_kirchhoff_and_spines()
        self.assertTrue(res["all_support_match"])
        self.assertTrue(res["all_corner_ok"])
        self.assertTrue(res["general_spine_lock_ok"])
        self.assertTrue(res["general_pillai_rhs_div_ok"])
        self.assertTrue(res["all_ok"])
        by_pb = dict(map(lambda r: ((r["p"], r["b"]), r), res["pb_rows"]))
        self.assertEqual(by_pb[(7, 2)]["live_support"], 3)
        self.assertEqual(by_pb[(7, 3)]["live_support"], 6)
        self.assertEqual(by_pb[(11, 2)]["live_support"], 10)
        self.assertEqual(by_pb[(11, 3)]["live_support"], 5)

    def test_pillar3_mahler_cartier_and_coverings(self) -> None:
        res = (
            ProjectiveDigitErasureAndCoveringEngine().audit_mahler_cartier_and_congruence_coverings()
        )
        self.assertTrue(res["mahler_nilp_ok"])
        self.assertTrue(res["mahler_resolvent_ok"])
        self.assertTrue(res["covering_exact_ok"])
        self.assertTrue(res["noncovering_floor_ok"])
        self.assertTrue(res["cross_comm_transitive_ok"])
        self.assertTrue(res["cross_split_c0_ok"])
        self.assertTrue(res["cross_split_b1_ok"])
        self.assertTrue(res["all_ok"])

    def test_cli_json_and_zero_loop_ast(self) -> None:
        proc = subprocess.run(
            [
                sys.executable,
                str(TOOLS_DIR / "cbr.py"),
                "lab",
                "disjoint-projective-mahler-covering-audit",
                "--json",
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "PASS_640_PROJECTIVE_MAHLER_AND_COVERING_ORACLE")
        self.assertFalse(payload["collatz_conjecture_closed"])

        op_path = (
            TOOLS_DIR
            / "collatz_cbr"
            / "wall1_lab"
            / "disjoint_projective_mahler_covering_ops.py"
        )
        src = op_path.read_text(encoding="utf-8")
        tree = ast.parse(src)
        loops = tuple(
            filter(
                lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While)),
                ast.walk(tree),
            )
        )
        self.assertEqual(loops, ())
        self.assertNotIn("\u2014", src)

    def test_bulk_truncated_spectral_and_swap_graph_q1_audit(self) -> None:
        res = ProjectiveDigitErasureAndCoveringEngine().run_bulk_truncated_spectral_and_swap_graph_q1_audit(
            fast_mode=True
        )
        self.assertFalse(res["collatz_conjecture_closed"])
        ck3 = dict(map(lambda r: (r["eta"], r), res["cramer_kakutani"]["p3_a1"]))
        ck5 = dict(map(lambda r: (r["eta"], r), res["cramer_kakutani"]["p5_twin"]))
        self.assertGreater(ck3[0.415]["corner_exp"], 0.11)
        self.assertAlmostEqual(ck3[0.415]["corner_base"], 1.125, delta=0.002)
        self.assertGreater(ck5[0.432]["corner_exp"], 0.19)
        if res["numpy_available"]:
            self.assertEqual(len(res["b1_spectral"]), 2)
            self.assertEqual(len(res["b2a_shells"]), 1)
            self.assertEqual(len(res["b2b_swap_graph"]), 1)
            self.assertTrue(
                all(
                    map(
                        lambda blk: all(map(lambda r: r["tail_share"] < 0.05, blk["rows"])),
                        res["b1_spectral"],
                    )
                )
            )
            sh20 = dict(map(lambda s: (s["s"], s), res["b2a_shells"][0]["rows"][0]["shells"]))
            sg = dict(map(lambda s: (s["s"], s), res["b2b_swap_graph"][0]["shells"]))
            self.assertTrue(all(map(lambda s: sg[s]["det_mod_p2_lift_zero_collisions"], (16, 20))))
            self.assertEqual(sg[16]["N"], sh20[16]["N_AS"])
            self.assertEqual(sg[20]["N"], sh20[20]["N_AS"])


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean640_projective_mahler_covering_oracle.py | Approved | 2026-12-24
