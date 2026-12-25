"""Dual-interpreter tests for `disjoint_cyclic_kl_hochman_ops.py` (#648)."""

from __future__ import annotations

import ast
from pathlib import Path
import sys
import unittest

TOOLS_DIR = Path(__file__).resolve().parent.parent
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from collatz_cbr.wall1_lab.disjoint_cyclic_kl_hochman_ops import (  # noqa: E402
    HAS_NUMPY,
    CyclicKLHochmanConfig,
    CyclicKLHochmanEngine,
)

SRC_PATH = TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_cyclic_kl_hochman_ops.py"
CLI_PATH = TOOLS_DIR / "collatz_cbr" / "cli_lab_disjoint_sets_b.py"


class TestCyclicKLHochmanOps(unittest.TestCase):
    def test_ast_zero_loops_and_line_caps(self) -> None:
        tuple(
            map(
                lambda p_cap: self._check_hygiene(p_cap[0], p_cap[1]),
                ((SRC_PATH, 650), (CLI_PATH, 180)),
            )
        )

    def _check_hygiene(self, path: Path, line_cap: int) -> None:
        text = path.read_text(encoding="utf-8")
        self.assertLess(len(text.splitlines()), line_cap)
        self.assertIn(f"APAF Bioinformatics | {path.name} | Approved", text)
        self.assertNotIn("\u2014", text)
        tree = ast.parse(text)
        forbidden = tuple(
            filter(lambda n: isinstance(n, (ast.For, ast.While)), ast.walk(tree))
        )
        self.assertEqual(forbidden, ())
        bad_comps = tuple(
            filter(
                lambda n: isinstance(
                    n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)
                )
                and len(n.generators) > 1,
                ast.walk(tree),
            )
        )
        self.assertEqual(bad_comps, ())

    def test_exact_648_oracle_including_p7_dead_cosets(self) -> None:
        ora = CyclicKLHochmanEngine().verify_exact_648_oracle()
        self.assertTrue(ora["all_cyl_ok"])
        self.assertTrue(ora["all_mass_id_ok"])
        self.assertTrue(ora["all_div2_closed_ok"])
        self.assertTrue(ora["all_cap_ok"])
        self.assertTrue(ora["all_cyc_ok"])
        p7_rows = tuple(filter(lambda r: r["p"] == 7, ora["rows"]))
        self.assertGreaterEqual(len(p7_rows), 2)
        self.assertTrue(
            all(map(lambda r: r["support_size"] < r["total_states"], p7_rows))
        )

    def test_full_audit_and_625_critical_slopes(self) -> None:
        cfg = CyclicKLHochmanConfig(
            p3_max_b=2,
            p5_max_b=2,
            iters=60,
            p3_alphas=(0.84, 1.00),
            p5_alphas=(0.650919, 1.00),
        )
        res = CyclicKLHochmanEngine().run_full_audit(cfg)
        self.assertEqual(res["verdict"], "CYCLIC_LOGPROD_648_AUDIT_OK")
        self.assertFalse(res["collatz_conjecture_closed"])
        cs = res["critical_slopes_625"]
        self.assertAlmostEqual(float(cs["p3"]), 1.0, places=6)
        self.assertAlmostEqual(float(cs["p5"]), 0.650919, places=5)
        if HAS_NUMPY:
            self.assertEqual(len(res["p3_diagnostics"]), 2)
            self.assertEqual(len(res["p5_diagnostics"]), 2)
            row0 = res["p3_diagnostics"][0]
            self.assertEqual(len(row0["level_rows"]), 2)
            self.assertLessEqual(float(row0["top_k_h_cond_over_log_p"]), 1.0 + 1e-9)

    def test_stationary_doob_quotient_track_b_audit(self) -> None:
        out = CyclicKLHochmanEngine().run_stationary_doob_quotient_track_b_audit(
            p3_bs=(2, 3), p5_bs=(2,)
        )
        self.assertFalse(out["collatz_conjecture_closed"])
        if HAS_NUMPY:
            regs = dict(map(lambda r: (r["regime"], r), out["regimes"]))
            self.assertIn("p3_a1", regs)
            self.assertIn("p5_twin", regs)
            self.assertIn("p5_a1", regs)
            self.assertIn("p3_a2", regs)
            r2 = regs["p3_a1"]["rows"][0]
            self.assertAlmostEqual(float(r2["rho_B"]), 0.575890, places=5)
            self.assertAlmostEqual(float(r2["f_4B"]), float(r2["rho_B"]), places=3)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_cyclic_kl_hochman_ops.py | Approved | 2026-12-24
