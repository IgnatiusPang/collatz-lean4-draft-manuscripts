"""Dual-interpreter unit tests for Lean `#631` periodic, cross-prime, and Pillai oracles."""

from __future__ import annotations

import ast
import contextlib
import io
import json
from pathlib import Path
import unittest

import collatz_cbr as cbr
from collatz_cbr import cli as cbr_cli
from collatz_cbr.wall1_lab import CrossPrimePeriodicKirchhoffEngine


def _capture_cli(argv: tuple) -> dict:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = cbr_cli.main(argv)
    if rc != 0:
        raise AssertionError(f"CLI exited with {rc}: {argv}")
    return json.loads(buf.getvalue())


class TestLean631CrossPrimePeriodicOracle(unittest.TestCase):
    """Verify exact `#631` periodic-multiplier, cross-prime, Pillai, CLI, and AST invariants."""

    def test_periodic_multipliers_and_root_of_unity_contraction(self) -> None:
        eng = CrossPrimePeriodicKirchhoffEngine()
        res = eng.audit_periodic_multipliers()
        self.assertTrue(bool(res["all_ok"]))
        rou = res["root_of_unity_contraction"]
        self.assertEqual(rou["alternating_d2_exact"], "-1/3")
        self.assertTrue(bool(rou["alternating_d2_ok"]))

    def test_cross_prime_composite_collapse_and_foil3_split(self) -> None:
        eng = CrossPrimePeriodicKirchhoffEngine()
        res = eng.audit_cross_prime_composite(bits_list=(10,))
        self.assertTrue(bool(res["all_ok"]))
        foil3 = tuple(filter(lambda r: r["c_offset"] == 5 and r["mod_q"] == 5, res["rows"]))
        self.assertEqual(len(foil3), 1)
        self.assertEqual(foil3[0]["i_minus_k_nullity"], 2)
        coprime = tuple(filter(lambda r: r["c_offset"] == 1 and r["mod_q"] == 5, res["rows"]))
        self.assertTrue(all(map(lambda r: r["i_minus_q_nullity"] == 1, coprime)))

    def test_pillai_exclusions_multi_pair_horner_and_cli_smoke(self) -> None:
        payload = _capture_cli(("lab", "disjoint-cross-prime-audit", "--bits", "10", "--json"))
        self.assertEqual(payload["verdict"], "CROSS_PRIME_PERIODIC_AND_PILLAI_VERIFIED")
        self.assertFalse(bool(payload["collatz_conjecture_closed"]))
        p3 = payload["pillai_and_multi_pair"]
        self.assertTrue(bool(p3["all_l_m1_excluded_3x1"]))
        self.assertTrue(bool(p3["all_m_l2_excluded_3x1"]))
        self.assertTrue(bool(p3["witness_3xm1_five_ok"]))
        self.assertTrue(bool(p3["multi_pair_horner_ok"]))
        self.assertIn("CrossPrimePeriodicKirchhoffEngine", cbr.__all__)

    def test_cross_prime_ast_zero_loop_and_no_comprehensions(self) -> None:
        root = Path(__file__).resolve().parents[1]
        targets = (
            root / "collatz_cbr" / "wall1_lab" / "disjoint_cross_prime_periodic_ops.py",
            root / "collatz_cbr" / "cli_lab_disjoint_sets.py",
            Path(__file__).resolve(),
        )
        forbidden = (
            ast.For,
            ast.While,
            ast.AsyncFor,
            ast.ListComp,
            ast.SetComp,
            ast.DictComp,
            ast.GeneratorExp,
        )

        def _check_file(path: Path) -> None:
            tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
            hits = tuple(filter(lambda n: isinstance(n, forbidden), ast.walk(tree)))
            self.assertEqual(hits, (), msg=f"Forbidden AST node in {path}: {hits}")

        _ = tuple(map(_check_file, targets))


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_lean631_cross_prime_periodic_oracle.py | Approved | 2026-12-24
