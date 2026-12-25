"""Dual-interpreter unit tests for Track 3 Bellman radius ladder & `#653` power-scaling probes."""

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

from collatz_cbr.wall1_lab import (  # noqa: E402
    BellmanRadiusLadderConfig,
    BellmanRadiusLadderEngine,
)
from collatz_cbr.wall1_lab import disjoint_bellman_radius_ladder_ops as mod  # noqa: E402


class TestBellmanRadiusLadderOps(unittest.TestCase):
    def test_bellman_radius_ladder_ast_zero_loops_and_line_caps(self) -> None:
        mod_path = TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_bellman_radius_ladder_ops.py"
        cli_path = TOOLS_DIR / "collatz_cbr" / "cli_lab_disjoint_sets_b.py"
        mod_text = mod_path.read_text(encoding="utf-8")
        cli_text = cli_path.read_text(encoding="utf-8")
        self.assertLess(len(mod_text.splitlines()), 650)
        self.assertLessEqual(len(cli_text.splitlines()), 180)
        self.assertIn("APAF Bioinformatics", mod_text.splitlines()[-1])
        self.assertEqual(mod.__all__, ["BellmanRadiusLadderConfig", "BellmanRadiusLadderEngine"])
        tree = ast.parse(mod_text)
        loops = tuple(filter(lambda n: isinstance(n, (ast.For, ast.AsyncFor, ast.While)), ast.walk(tree)))
        self.assertEqual(len(loops), 0)
        multi_comp = tuple(filter(
            lambda n: isinstance(n, (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)) and len(n.generators) > 1,
            ast.walk(tree),
        ))
        self.assertEqual(len(multi_comp), 0)
        peer_priv = tuple(filter(
            lambda n: isinstance(n, ast.ImportFrom) and (n.level == 1) and any(map(lambda a: a.name.startswith("_"), n.names)),
            ast.walk(tree),
        ))
        self.assertEqual(len(peer_priv), 0)

    def test_b4_pointwise_pure_python_p3_k2(self) -> None:
        f_map = {1: 0.7, 2: 2.3}
        a1, a2 = 0.7, 1.0
        t = a1 / a2
        ft_map = {k: v ** t for k, v in f_map.items()}
        lhs_all = mod.kl_cycle_sum_exact_pure(3, 2, a2, f_map)
        rhs_all = mod.kl_cycle_sum_exact_pure(3, 2, a1, ft_map)
        _ = tuple(map(lambda r: self.assertLessEqual(lhs_all[r] ** t, rhs_all[r] * (1.0 + 1e-12)), lhs_all))

    @unittest.skipUnless(mod.HAS_NUMPY, "numpy not installed")
    def test_small_numpy_audit_and_cli_json(self) -> None:
        cfg = BellmanRadiusLadderConfig(
            p3_bs=(4, 5, 6), p5_bs=(2, 3), iters=300,
            alphas=(0.7, 0.9, 1.0), scaling_cases=((3, 4), (5, 3)),
            p3_b5_max_m=6, p5_b5_max_m=3,
        )
        res = BellmanRadiusLadderEngine().run_full_audit(cfg)
        self.assertEqual(res["verdict"], "BELLMAN_RADIUS_LADDER_AUDIT_OK")
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        self.assertTrue(bool(res["b3_power_scaling"]["power_scaling_ok"]))
        self.assertTrue(bool(res["b4_pointwise_lemma"]["pointwise_power_lemma_ok"]))

        proc = subprocess.run(
            [sys.executable, str(TOOLS_DIR / "cbr.py"), "lab", "disjoint-bellman-radius-ladder", "--p3-max-b", "5", "--p5-max-b", "3", "--iters", "300", "--json"],
            capture_output=True, text=True, check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["verdict"], "BELLMAN_RADIUS_LADDER_AUDIT_OK")
        self.assertFalse(bool(payload["collatz_conjecture_closed"]))

    @unittest.skipUnless(mod.HAS_NUMPY, "numpy not installed")
    def test_n1_inv_quad_and_n2_strictness(self) -> None:
        import numpy as np  # type: ignore

        # Exact brute-force check of `_top2_shift_terms_np` at p=3, B=2, alpha=1.0
        ctx = mod._build_cyclic_ctx_np(3, 1, 2, 1.0)
        v_vec = np.array([0.3, 1.1, 0.7, 2.5, 0.2, 1.9], dtype=np.float64)
        m1, m2 = mod._top2_shift_terms_np(ctx, v_vec, 1.0)
        pk, d_cyc = int(ctx["pk"]), int(ctx["d_cyc"])
        inv2 = (pk + 1) // 2
        f_map = {int(u): float(val) for u, val in zip(ctx["u_live"].tolist(), v_vec.tolist())}
        g_map = {((3 * u + 1) * inv2) % pk: val for u, val in f_map.items()}
        pref = (3.0 / 2.0) / (1.0 - (2.0 ** (-float(d_cyc))))
        def _check_idx(pair) -> None:
            idx, r = pair
            terms = sorted(
                map(lambda j: pref * (2.0 ** (-float(j))) * g_map.get((pow(2, j, pk) * int(r)) % pk, 0.0), range(d_cyc)),
                reverse=True,
            )
            self.assertAlmostEqual(float(m1[idx]), terms[0], places=13)
            self.assertAlmostEqual(float(m2[idx]), terms[1], places=13)

        _ = tuple(map(_check_idx, enumerate(ctx["cyc"].tolist())))

        cfg = BellmanRadiusLadderConfig(
            p3_bs=(4, 5), p5_bs=(2, 3), iters=300,
            run_b3=False, run_b4=False, run_b5=False,
            strictness_pairs=((0.9, 1.0),),
            strictness_p3_bs=(4, 5), strictness_p5_bs=(2, 3),
        )
        res = BellmanRadiusLadderEngine().run_full_audit(cfg)
        self.assertEqual(res["verdict"], "BELLMAN_RADIUS_LADDER_AUDIT_OK")
        p3_b1 = res["b1_q1_discriminator"]["p3"]
        _ = tuple(map(lambda key: self.assertIn(key, p3_b1), ("inv_quad_c", "inv_quad_d", "inv_quad_r2", "inv_quad_rmse", "plateau_rmse", "pow_rmse", "n1_gate_verdict")))
        rows = res["n2_strictness"]["p3"]["pairs"]["0.90_1.00"]["rows"]
        self.assertEqual(len(rows), 2)

        def _check_n2_row(row) -> None:
            self.assertGreaterEqual(float(row["delta_b"]), -1e-12)
            self.assertGreater(float(row["eta_min_all"]), 0.0)
            self.assertLessEqual(float(row["eta_min_all"]), 1.0 + 1e-12)
            self.assertLessEqual(float(row["pt_max_all"]), 1.0 + 1e-12)

        _ = tuple(map(_check_n2_row, rows))

    @unittest.skipUnless(mod.HAS_NUMPY, "numpy not installed")
    def test_n3_potential_certified_bounds(self) -> None:
        cfg = BellmanRadiusLadderConfig(
            p3_bs=(), p5_bs=(), iters=300,
            run_b3=False, run_b4=False, run_b5=False,
            n3_p3_bs=(4, 5), n3_p5_bs=(2, 3),
        )
        res = BellmanRadiusLadderEngine().run_full_audit(cfg)
        self.assertEqual(res["verdict"], "BELLMAN_RADIUS_LADDER_AUDIT_OK")

        def _check_model(mu_lb: float, m) -> None:
            self.assertLessEqual(float(m["cert_min"]), mu_lb + 1e-9)
            self.assertGreaterEqual(float(m["r2_logv"]), 0.0)
            self.assertLessEqual(float(m["r2_logv"]), 1.0 + 1e-12)

        def _check_row(row) -> None:
            mu_lb = float(row["mu_lb"])
            _ = tuple(map(lambda mk: _check_model(mu_lb, row[mk]), ("f1_in", "f2_in", "f1_frozen", "f2_frozen")))

        _ = tuple(map(lambda pk: tuple(map(_check_row, res["n3_potential"][pk]["rows"])), ("p3", "p5")))

    @unittest.skipUnless(mod.HAS_NUMPY, "numpy not installed")
    def test_bellman_twomap_fiber_sandwich_658_audit_exact(self) -> None:
        mod_path = TOOLS_DIR / "collatz_cbr" / "wall1_lab" / "disjoint_bellman_radius_ladder_ops.py"
        self.assertLess(len(mod_path.read_text(encoding="utf-8").splitlines()), 650)
        res = mod.run_bellman_twomap_fiber_sandwich_658_audit(cases=((3, 4, 1.0), (5, 3, 1.0)), iters=2500)
        self.assertTrue(bool(res["all_ok"]))
        self.assertFalse(bool(res["collatz_conjecture_closed"]))
        r3, r5 = res["rows"][0], res["rows"][1]
        def _chk(row) -> None:
            self.assertLess(float(row["off_shell_mul2_max_err"]), 1e-12)
            self.assertTrue(bool(row["off_shell_policy_equiv_exact"]))
            self.assertLess(float(row["shell_sandwich_lb_viol"]), 1e-12)
            self.assertLess(float(row["shell_sandwich_ub_viol"]), 1e-12)
            self.assertLess(float(row["haar_shell_log_ratio_err"]), 1e-12)
            self.assertLess(float(row["potential_shell_reduction_err"]), 1e-12)
            self.assertLessEqual(float(row["fiber_oscillation_lb"]), float(row["mu"]) + 1e-6)
            self.assertLessEqual(float(row["mu"]), float(row["fiber_oscillation_ub"]) + 1e-6)
            self.assertLessEqual(float(row["lam"]) / float(row["max_fiber_osc"]), float(row["mu"]) + 1e-6)
        _ = tuple(map(_chk, (r3, r5)))
        self.assertGreater(float(r3["fiber_oscillation_lb"]), float(r5["fiber_oscillation_lb"]) + 0.4)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_bellman_radius_ladder_ops.py | Approved | 2026-12-25
