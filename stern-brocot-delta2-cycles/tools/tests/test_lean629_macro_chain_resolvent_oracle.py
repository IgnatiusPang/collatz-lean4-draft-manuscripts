"""Dual-interpreter unit tests for Lean `#629` macro-chain resolvent oracle and `DE-0339`."""

from __future__ import annotations

import ast
import contextlib
import io
import json
from pathlib import Path
import unittest

import collatz_cbr as cbr
from collatz_cbr import cli as cbr_cli
from collatz_cbr.wall1_lab import MacroChainResolventEngine


def _capture_cli(argv: tuple) -> dict:
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = cbr_cli.main(argv)
    if rc != 0:
        raise AssertionError(f"CLI exited with {rc}: {argv}")
    return json.loads(buf.getvalue())


class TestLean629MacroChainResolventOracle(unittest.TestCase):
    """Verify exact `#629` resolvent oracle, `DE-0339` envelope, chains, CLI, and AST hygiene."""

    def test_exact_resolvent_and_sherman_morrison_oracle(self) -> None:
        eng = MacroChainResolventEngine()
        res = eng.audit_exact_resolvent_polynomial_oracle()
        self.assertTrue(bool(res["all_exact_ok"]))
        self.assertTrue(bool(res["all_float_ok"]))
        self.assertLess(float(res["max_mu_abs_err"]), 1e-10)
        self.assertLess(float(res["max_stat_vec_k_err"]), 1e-10)
        exact_by_key = dict(
            map(
                lambda r: ((r["p"], r["r"], r["c"], r["u_p_s_minus_1"], r["q_2_minus_s"]), r),
                res["exact_rows"],
            )
        )
        self.assertEqual(exact_by_key[(3, 2, 1, "3/4", "3/5")]["mu_closed"], "27/22")
        self.assertEqual(exact_by_key[(5, 2, 1, "4/5", "2/3")]["mu_closed"], "16/7")
        self.assertEqual(exact_by_key[(3, 3, 5, "1", "1/2")]["mu_closed"], "1")

    def test_nonlinear_macro_min_envelope_de0339(self) -> None:
        eng = MacroChainResolventEngine()
        env = eng.audit_nonlinear_macro_min_envelope(max_m=4)
        self.assertTrue(bool(env["all_macro_strictly_worse"]))
        self.assertTrue(bool(env["de_0339_confirmed"]))
        rows = env["rows"]
        self.assertEqual(len(rows), 3)
        self.assertLess(float(rows[0]["rho_macro_r_min"]), float(rows[0]["rho_std"]))
        self.assertAlmostEqual(float(rows[0]["rho_macro_r_min"]), float(rows[0]["rho_macro_min_r"]), places=5)

    def test_first_to_last_chains_and_cli_smoke(self) -> None:
        eng = MacroChainResolventEngine()
        chn = eng.audit_first_to_last_chain_partition(bits_list=(10, 12))
        self.assertTrue(bool(chn["all_endpoints_ok"]))
        circuits = chn["one_circuits"]
        self.assertEqual(len(circuits["3x+1"]), 1)
        self.assertEqual(circuits["3x+1"][0]["x_first"], 1)
        self.assertTrue(any(map(lambda d: d["x_first"] == 5, circuits["3x-1"])))
        self.assertTrue(any(map(lambda d: d["x_first"] == 5, circuits["3x+5"])))
        self.assertTrue(any(map(lambda d: d["x_first"] == 1, circuits["3x+5"])))

        payload = _capture_cli(
            ("lab", "disjoint-macro-chain-audit", "--bits", "10", "--max-m", "3", "--json")
        )
        self.assertEqual(
            payload["verdict"],
            "LEAN629_CONFIRMED_AND_DE0339_FALSIFIED_STARVATION_IMPROVEMENT",
        )
        self.assertFalse(bool(payload["collatz_conjecture_closed"]))
        self.assertIn("MacroChainResolventEngine", cbr.__all__)

    def test_ast_zero_loop_and_no_comprehensions(self) -> None:
        root = Path(__file__).resolve().parents[1]
        targets = (
            root / "collatz_cbr" / "wall1_lab" / "disjoint_macro_chain_ops.py",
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

# APAF Bioinformatics | test_lean629_macro_chain_resolvent_oracle.py | Approved | 2026-12-24
