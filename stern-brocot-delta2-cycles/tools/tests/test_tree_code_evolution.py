"""Dual-interpreter unit tests for the evolutionary Collatz tree-code mutation engine."""

from __future__ import annotations

import json
import os
import random
import subprocess
import sys
import unittest

TOOLS_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

from collatz_cbr.wall1_lab.tree_code_evolution import (  # noqa: E402
    ESEvolutionConfig,
    ExprNode,
    GPEvolutionConfig,
    HAS_SYMPY,
    ORBIT_BINARY_OPS,
    ORBIT_UNARY_OPS,
    PHASE_BINARY_OPS,
    PHASE_UNARY_OPS,
    crossover_subtrees,
    eval_expr_matrix,
    evolve_gp_islands,
    evolve_potential_es,
    expr_depth,
    expr_size,
    expr_to_str,
    expr_to_sympy,
    mutate_hoist,
    mutate_point,
    mutate_shrink,
    mutate_subtree,
    random_expr,
)
from collatz_cbr.wall1_lab.tree_code_evolution_engines import (  # noqa: E402
    ORBIT_FEATURE_NAMES,
    TREE_FEATURE_NAMES,
    TreeCodeEvolutionAnalyzer,
    TreeCodeEvolutionConfig,
    build_null_tree_features,
    extract_orbit_carry_features,
    extract_tree_code_features,
    jacobi_symbol,
)


class TestTreeCodeEvolution(unittest.TestCase):
    """Tests for zero-loop GP/ES primitives, `c`-blind features, and CLI integration."""

    def test_jacobi_and_expr_operators_deterministic(self) -> None:
        self.assertEqual(jacobi_symbol(2, 15), 1)
        self.assertEqual(jacobi_symbol(3, 5), -1)
        self.assertEqual(jacobi_symbol(5, 5), 0)
        rng = random.Random(7)
        a = random_expr(4, PHASE_UNARY_OPS, PHASE_BINARY_OPS, 4, rng)
        b = random_expr(4, PHASE_UNARY_OPS, PHASE_BINARY_OPS, 4, rng)
        m_a = mutate_point(a, 4, PHASE_UNARY_OPS, PHASE_BINARY_OPS, rng)
        m_b = mutate_subtree(b, 4, PHASE_UNARY_OPS, PHASE_BINARY_OPS, 5, rng)
        m_h = mutate_hoist(a, rng)
        m_s = mutate_shrink(b, 4, rng)
        x_c = crossover_subtrees(m_a, m_b, 5, 25, rng)
        tuple(map(lambda nd: self.assertGreaterEqual(expr_size(nd), 1), (m_a, m_b, m_h, m_s, x_c)))
        tuple(map(lambda nd: self.assertLessEqual(expr_depth(nd), 6), (m_a, m_b, m_h, m_s, x_c)))
        self.assertIsInstance(expr_to_str(x_c, ("x0", "x1", "x2", "x3")), str)
        self.assertIsInstance(expr_to_sympy(x_c, ("x0", "x1", "x2", "x3")), str)
        if HAS_SYMPY:
            sym_expr = ExprNode("binary", "sub", left=ExprNode("var", var_idx=0), right=ExprNode("var", var_idx=0))
            self.assertEqual(expr_to_sympy(sym_expr, ("x0",)), "0")
        rows = ((0.2, 0.5, -0.3, 1.0), (0.8, 0.1, 0.4, -0.5))
        out = eval_expr_matrix(x_c, rows)
        self.assertEqual(len(out), 2)

    def test_gp_and_es_optimise_synthetic_targets(self) -> None:
        rows = ((0.2, 0.3), (0.7, 0.1), (-0.4, 0.8), (0.9, -0.2))
        target = (0.2, 0.7, -0.4, 0.9)

        def _fit_gp(expr: ExprNode) -> float:
            vals = eval_expr_matrix(expr, rows)
            err = sum(map(lambda p: (float(p[0]) - p[1]) ** 2, zip(vals, target)))
            return -err

        gp_res = evolve_gp_islands(
            _fit_gp,
            2,
            ("x0", "x1"),
            ORBIT_UNARY_OPS,
            ORBIT_BINARY_OPS,
            GPEvolutionConfig(generations=6, pop_size=12, islands=2, seed=11),
        )
        self.assertGreater(gp_res.total_evaluations, 24)
        self.assertLessEqual(gp_res.best.raw_fitness, 0.0)

        es_res = evolve_potential_es(
            lambda v: -sum(map(lambda x: (x - 0.5) ** 2, v)),
            4,
            ESEvolutionConfig(generations=12, mu=6, lam=12, lower_bound=-1.0, upper_bound=1.0, seed=13),
        )
        self.assertGreater(es_res.best_fitness, -0.5)
        self.assertGreater(es_res.total_evaluations, 12)

    def test_c_blind_features_and_l17_extension(self) -> None:
        pos_b = extract_tree_code_features(10, 3, 1, None, "full", False)
        inv_m1 = extract_tree_code_features(10, 3, -1, None, "full", True)
        null_b = build_null_tree_features(10, pos_b.n_leaves, 42)
        l17_b = extract_tree_code_features(17, 3, 1, None, "full", False)
        self.assertEqual(len(TREE_FEATURE_NAMES), 22)
        self.assertGreater(pos_b.n_leaves, 40)
        self.assertGreater(inv_m1.n_leaves, 40)
        self.assertEqual(null_b.n_leaves, pos_b.n_leaves)
        self.assertGreater(l17_b.n_leaves, 2500)
        self.assertEqual(len(ORBIT_FEATURE_NAMES), 16)
        orb = extract_orbit_carry_features(3, 1, 27, 200)
        self.assertGreater(orb.n_steps, 5)
        self.assertNotIn("c_val", TREE_FEATURE_NAMES)
        self.assertNotIn("c_val", ORBIT_FEATURE_NAMES)

    def test_analyzer_small_budget_and_cli_json(self) -> None:
        cfg = TreeCodeEvolutionConfig(track="all", generations=2, pop_size=6, islands=2, es_generations=2, seed=5)
        rep = TreeCodeEvolutionAnalyzer(cfg).run_all()
        self.assertEqual(len(rep["tracks"]), 3)  # type: ignore[arg-type]
        self.assertEqual(rep["exact_viols"], 0)
        self.assertFalse(bool(rep["collatz_conjecture_closed"]))
        cbr_py = os.path.join(TOOLS_DIR, "cbr.py")
        proc = subprocess.run(
            [
                sys.executable,
                cbr_py,
                "lab",
                "evolve-tree-codes",
                "--track",
                "m2",
                "--generations",
                "2",
                "--pop-size",
                "6",
                "--islands",
                "2",
                "--seed",
                "7",
                "--json",
            ],
            cwd=TOOLS_DIR,
            capture_output=True,
            text=True,
            check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["probe"], "evolve-tree-codes")
        self.assertEqual(payload["metrics"]["exact_viols"], 0)
        self.assertFalse(bool(payload["metrics"]["collatz_conjecture_closed"]))


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_tree_code_evolution.py | Approved | 2026-12-21
