"""Dual-interpreter tests for shared Wall 3 Q1 primitives, Stage-0 screener, and gate CLI."""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from collatz_cbr.wall1_lab.disjoint_q1_primitives import (
    WALL3_Q1_FOUR_REGIMES,
    Wall3Q1FastScreener,
    coprime_mod_p,
    cramer_kakutani_profile,
    enum_kesten_paths,
    estimate_q1_array_ram_mb,
    exact_cycle_sum_step_frac,
    kirchhoff_lam,
    p3_visit_parity_ok,
    path_l1_dist,
)

REPO_ROOT = Path(__file__).resolve().parents[3]
GATE_SCRIPT = (
    REPO_ROOT / ".agents" / "skills" / "collatz-disjoint-set-lab" / "scripts" / "audit_disjoint_set_gate.py"
)
LEDGER_PATH = (
    REPO_ROOT / ".agents" / "skills" / "collatz-disjoint-set-lab" / "references" / "wall3_q1_family_ledger.json"
)


class TestDisjointQ1Primitives(unittest.TestCase):
    """Verify exact Wall 3 Q1 primitives, Stage-0 fast screener, and Q1 gate CLI."""

    def test_disjoint_q1_primitives_exact_and_ram_guard(self) -> None:
        self.assertEqual(len(WALL3_Q1_FOUR_REGIMES), 4)
        self.assertAlmostEqual(kirchhoff_lam(3, 1.0), 1.0, places=12)
        self.assertEqual(coprime_mod_p(3, 2), (1, 2, 4, 5, 7, 8))

        g0 = dict(map(lambda r: (r, Fraction(1)), coprime_mod_p(3, 1)))
        g1 = exact_cycle_sum_step_frac(3, 1, 2, g0, Fraction(1, 2), Fraction(3, 2))
        self.assertEqual(min(g1.values()), Fraction(5, 21))

        paths = enum_kesten_paths(3, 5, 565, 23, 9, 2)
        self.assertGreater(len(paths), 0)
        self.assertTrue(all(map(lambda pu: p3_visit_parity_ok(565, pu[0]), paths)))
        if len(paths) >= 2:
            self.assertGreaterEqual(path_l1_dist(paths[0][0], paths[1][0]), 4)

        eta_crit = 2.0 - math.log2(3.0)
        prof = cramer_kakutani_profile(3, 1.0, (eta_crit,))[0]
        self.assertAlmostEqual(float(prof["corner_base"]), 1.125, places=3)

        ram_mb = estimate_q1_array_ram_mb(3, 12, n_arrays=4, bytes_per_elem=8)
        self.assertGreater(ram_mb, 10.0)
        self.assertLess(ram_mb, 25.0)

    def test_wall3_q1_stage0_fast_screener(self) -> None:
        res = Wall3Q1FastScreener().run_stage0_preflight(
            eta=0.35,
            tau_star=0.25,
            max_ram_mb=2048.0,
            planned_prime=3,
            planned_power=12,
        )
        self.assertLess(float(res["elapsed_s"]), 5.0)
        self.assertTrue(bool(res["cramer_kakutani_kills_global_linf"]))
        self.assertTrue(bool(res["alpha_blind_path_support"]))
        self.assertEqual(len(res["small_horizon_four_regimes"]), 4)  # type: ignore[arg-type]
        self.assertTrue(bool(res["ram_budget"]["within_limit"]))  # type: ignore[index]
        self.assertFalse(bool(res["collatz_conjecture_closed"]))

    def test_audit_disjoint_set_gate_q1_modes(self) -> None:
        proc_self = subprocess.run(
            [sys.executable, str(GATE_SCRIPT), "--self-test"],
            check=True,
            capture_output=True,
            text=True,
        )
        self.assertTrue(bool(json.loads(proc_self.stdout)["self_test_passed"]))

        base_spec = {
            "ansatz_family": "W3-Q1-TrackM2-TruncatedLinf",
            "four_regime_rationale": {
                "p3_a1": "Unfrozen target regime.",
                "p5_twin": "Unfrozen positive control.",
                "p3_a2": "Frozen negative control.",
                "p5_a1": "Frozen Foil-2 control.",
            },
            "separates_alpha_at_fixed_prime": True,
            "restricts_domain": False,
            "survives_cramer_kakutani_corner": True,
            "survives_isolated_n1_scut_path": True,
            "not_pattern8_tautology": True,
            "claims_global_linf_decay": False,
            "collatz_conjecture_closed": False,
        }
        fresh_spec = dict(base_spec, ansatz_family="W3-Q1-FreshOutside-UnitTest")

        with tempfile.TemporaryDirectory() as tmp_dir:
            p_ret = Path(tmp_dir) / "retired.json"
            p_ok = Path(tmp_dir) / "fresh.json"
            p_ret.write_text(json.dumps(base_spec), encoding="utf-8")
            p_ok.write_text(json.dumps(fresh_spec), encoding="utf-8")

            r_ret = subprocess.run(
                [sys.executable, str(GATE_SCRIPT), "--mode", "q1-paper-gate", "--spec", str(p_ret)],
                check=False,
                capture_output=True,
                text=True,
            )
            self.assertEqual(r_ret.returncode, 1)
            self.assertEqual(json.loads(r_ret.stdout)["verdict"], "Q1_PAPER_GATE_BLOCKED")

            r_ok = subprocess.run(
                [sys.executable, str(GATE_SCRIPT), "--mode", "q1-paper-gate", "--spec", str(p_ok)],
                check=True,
                capture_output=True,
                text=True,
            )
            ok_obj = json.loads(r_ok.stdout)
            self.assertEqual(ok_obj["verdict"], "Q1_PAPER_GATE_PASSED")
            live_ledger = json.loads(LEDGER_PATH.read_text(encoding="utf-8"))
            live_pol = live_ledger["sunset_policy"]
            expected_fork = (
                int(live_pol["current_consecutive_zero_lean_rounds"])
                >= int(live_pol["max_consecutive_zero_lean_rounds"])
            )
            self.assertEqual(bool(ok_obj["strategy_fork_required"]), expected_fork)

            synth_ledger = dict(live_ledger)
            synth_ledger["sunset_policy"] = dict(live_pol, current_consecutive_zero_lean_rounds=3)
            p_synth = Path(tmp_dir) / "synth_ledger.json"
            p_synth.write_text(json.dumps(synth_ledger), encoding="utf-8")
            r_synth = subprocess.run(
                [
                    sys.executable,
                    str(GATE_SCRIPT),
                    "--mode",
                    "q1-paper-gate",
                    "--spec",
                    str(p_ok),
                    "--ledger",
                    str(p_synth),
                ],
                check=True,
                capture_output=True,
                text=True,
            )
            synth_obj = json.loads(r_synth.stdout)
            self.assertEqual(synth_obj["verdict"], "Q1_PAPER_GATE_PASSED")
            self.assertTrue(bool(synth_obj["strategy_fork_required"]))


# APAF Bioinformatics | test_disjoint_q1_primitives.py | Approved | 2026-12-26
