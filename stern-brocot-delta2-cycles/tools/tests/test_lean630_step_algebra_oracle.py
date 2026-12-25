"""Dual-interpreter unit tests for Lean `#630` Syracuse step algebra and `DE-0340`."""

from __future__ import annotations

import ast
import contextlib
import io
import json
from pathlib import Path
import unittest

import collatz_cbr as cbr
from collatz_cbr import cli as cbr_cli
from collatz_cbr.wall1_lab import SyracuseStepAlgebraEngine


def _capture_cli(argv: tuple) -> dict:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = cbr_cli.main(argv)
    if rc != 0:
        raise AssertionError(f"CLI exited with {rc}: {argv}")
    return json.loads(buf.getvalue())


class TestLean630StepAlgebraOracle(unittest.TestCase):
    """Verify exact `#630` step-algebra oracle, `0^A`-free resolvent, switching, CLI, and AST."""

    def test_step_algebra_and_subshift_resolvent_oracle(self) -> None:
        eng = SyracuseStepAlgebraEngine()
        alg = eng.audit_noncommutative_step_algebra_oracle()
        self.assertTrue(bool(alg["all_algebra_ok"]))
        self.assertTrue(bool(alg["all_subshift_resolvent_ok"]))

    def test_threshold_bellman_monotone_amplification(self) -> None:
        eng = SyracuseStepAlgebraEngine()
        bell = eng.audit_threshold_bellman_amplification(max_m=3, max_a=3)
        self.assertTrue(bool(bell["all_strictly_below_std"]))
        self.assertTrue(bool(bell["monotone_in_A_from_m3"]))
        row2 = bell["rows"][0]
        self.assertLess(float(row2["rho_macro_by_A"]["1"]), float(row2["rho_std"]))
        self.assertLess(float(row2["rho_macro_by_A"]["2"]), float(row2["rho_std"]))
        self.assertLess(float(row2["rho_macro_by_A"]["3"]), float(row2["rho_std"]))
        row3 = bell["rows"][1]
        self.assertLess(float(row3["rho_macro_by_A"]["3"]), float(row3["rho_macro_by_A"]["2"]))
        self.assertLess(float(row3["rho_macro_by_A"]["2"]), float(row3["rho_macro_by_A"]["1"]))
        self.assertLess(float(row3["rho_macro_by_A"]["1"]), float(row3["rho_std"]))

    def test_alt_centre_identities_and_cli_smoke(self) -> None:
        payload = _capture_cli(
            ("lab", "disjoint-step-algebra-audit", "--bits", "10", "--max-m", "3", "--max-a", "3", "--json")
        )
        alt = payload["alt_centre_switching"]
        self.assertTrue(bool(alt["identities"]["const_v_ok"]))
        self.assertTrue(bool(alt["identities"]["pair_ok"]))
        self.assertFalse(bool(payload["collatz_conjecture_closed"]))
        self.assertIn("SyracuseStepAlgebraEngine", cbr.__all__)

    def test_step_algebra_ast_zero_loop_and_no_comprehensions(self) -> None:
        root = Path(__file__).resolve().parents[1]
        targets = (
            root / "collatz_cbr" / "wall1_lab" / "disjoint_step_algebra_ops.py",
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

# APAF Bioinformatics | test_lean630_step_algebra_oracle.py | Approved | 2026-12-24
