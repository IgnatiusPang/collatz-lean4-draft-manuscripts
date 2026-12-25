"""Round 15 meta-synthesis regression tests for `DE-0298`--`DE-0318` consolidation.

Verifies:
1. `< 750`-line ceiling, AST zero-loop / zero-private-peer-import hygiene, zero em dashes,
   and valid APAF footers across all `55` outside-paradigm and overnight `wall1_lab/` modules.
2. `100%` `__init__.py` export parity across `wall1_lab.__all__` and `collatz_cbr.__all__`,
   with zero non-`HAS_*` symbol collisions among the `55` modules.
3. Uniform OOP contract across all `20` `OVERNIGHT_ROUND_REGISTRY` analysers and every
   registered `BaseSymbolicTriageEngine` subclass (`0 / 20` `survived_full_scale`).
4. Exact unit tests for shared helpers in `wall1_lab/overnight_common.py`.
"""

from __future__ import annotations

import ast
from fractions import Fraction
import importlib
from pathlib import Path
import unittest

import collatz_cbr as cbr
import collatz_cbr.wall1_lab as wl
from collatz_cbr.wall1_lab.overnight_common import (
    HAS_SCIPY,
    MAP_SPECS_9,
    bisect_predicate,
    bit_positions,
    bit_widths_schedule,
    cap_foil_horizon,
    enum_strict_ballot_words_wc,
    exact_strict_surv_count,
    float_row_to_frac,
    gcd_seq,
    interval_separated,
    odd_step_components,
    pearson_corr,
    pop2,
    rows_to_csc,
    scatter_bits,
    sign_int,
    to_frac_exact,
    trace_shortcut_word,
    v2_mod,
    var_step_index,
    vp_frac,
    vp_int,
    z_addr_from_wc,
)
from collatz_cbr.wall1_lab.round_triage_common import (
    BaseRoundTriageAnalyzer,
    BaseSymbolicTriageEngine,
    OVERNIGHT_ROUND_REGISTRY,
    POST615_ROUND_REGISTRY,
)
from collatz_cbr.wall1_lab.unwrapped_poly_and_intgap_ops import vp_int_or_neg1

_WDIR = Path(wl.__file__).resolve().parent

_OVERNIGHT_MODULES: tuple = (
    "abstract_interp_domains_ops",
    "abstract_interp_hybrid_analysis",
    "algebraic_sos_pb_proof",
    "algebraic_sos_pb_proof_ops",
    "algebraic_sos_pb_solver_ops",
    "ax_katz_poly_ops",
    "base6_ca_srs",
    "base6_ca_srs_ops",
    "bit_circuit_proof",
    "bit_circuit_proof_ops",
    "bit_polytope_cuts_ops",
    "bit_polytope_cutting_planes",
    "bit_polytope_lift_ops",
    "bruhat_tits_ihara_analysis",
    "bruhat_tits_ops",
    "chevalley_stickelberger_analysis",
    "coding_delsarte_analysis",
    "coding_delsarte_ops",
    "covering_system_analysis",
    "covering_system_ops",
    "dwork_formal_group_ops",
    "factor_graph_bp_ops",
    "hybrid_cut_sat_ops",
    "hyperbolic_modp_ops",
    "ihara_hashimoto_ops",
    "k00_k000_phase_frontier",
    "k00_k000_phase_frontier_ops",
    "karr_mod2k_ops",
    "kloosterman_2adic_ops",
    "kloosterman_hyperbolic_analysis",
    "lll_shearer_ops",
    "oriented_matroid_analysis",
    "oriented_matroid_ops",
    "overnight_common",
    "padic_cf_analysis",
    "padic_cf_ops",
    "proof_complexity_cuts",
    "proof_complexity_cuts_ops",
    "sat_proof_anatomy",
    "sat_proof_anatomy_ops",
    "sat_treewidth_mus_ops",
    "sign_elim_ops",
    "signed_digit_bt_numeration",
    "signed_digit_bt_ops",
    "sliding_window_int_hull",
    "sliding_window_int_hull_ops",
    "stickelberger_padic_ops",
    "tensor_bp_analysis",
    "tensor_mps_ops",
    "termination_theory_analysis",
    "termination_theory_ops",
    "tree_code_evolution",
    "tree_code_evolution_engines",
    "tree_code_features_ops",
    "unconditional_blockcount_598",
    "unconditional_blockcount_598_ops",
    "unwrapped_poly_and_intgap",
    "unwrapped_poly_and_intgap_ops",
    "witt_dwork_formal_group_analysis",
    "witt_vector_ops",
    "word_bit_narrowing_ops",
)


class TestOvernightMetaSynthesis(unittest.TestCase):
    """Meta-synthesis guardrails for consolidated Rounds 1--14 & `DE-0298`--`DE-0318`."""

    def test_module_size_ast_and_hygiene(self) -> None:
        self.assertEqual(len(_OVERNIGHT_MODULES), 61)
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)

        def _check_mod(mod_name: str) -> None:
            path = _WDIR / f"{mod_name}.py"
            self.assertTrue(path.is_file(), f"Missing {path}")
            src = path.read_text(encoding="utf-8")
            self.assertLess(len(src.splitlines()), 750, f"{mod_name}.py >= 750 lines")
            self.assertNotIn("\u2014", src, f"Em dash found in {mod_name}.py")
            self.assertIn(f"# APAF Bioinformatics | {mod_name}.py | Approved |", src)
            tree = ast.parse(src, filename=str(path))
            nodes = tuple(ast.walk(tree))
            bad_loops = tuple(filter(lambda n: isinstance(n, loop_types), nodes))
            self.assertEqual(bad_loops, (), f"Imperative loop in {mod_name}.py")
            bad_comps = tuple(
                filter(
                    lambda n: isinstance(n, comp_types)
                    and (
                        len(n.generators) > 1
                        or any(map(lambda c: c is not n and isinstance(c, comp_types), ast.walk(n)))
                    ),
                    nodes,
                )
            )
            self.assertEqual(bad_comps, (), f"Nested/multi-clause comprehension in {mod_name}.py")
            bad_imps = tuple(
                filter(
                    lambda n: isinstance(n, ast.ImportFrom)
                    and n.level >= 1
                    and any(map(lambda a: a.name.startswith("_"), n.names)),
                    nodes,
                )
            )
            self.assertEqual(bad_imps, (), f"Private cross-import in {mod_name}.py")

        tuple(map(_check_mod, _OVERNIGHT_MODULES))

    def test_export_parity_and_zero_overnight_collisions(self) -> None:
        wl_all = set(wl.__all__)
        cbr_all = set(cbr.__all__)
        self.assertEqual(wl_all - cbr_all, set())
        self.assertEqual(len(tuple(filter(lambda s: s.endswith("Analyzer"), cbr_all))), 100)
        ov_set = set(_OVERNIGHT_MODULES)

        def _missing_for_mod(mod_name: str) -> tuple:
            tree = ast.parse((_WDIR / f"{mod_name}.py").read_text(encoding="utf-8"))
            fn_cls = tuple(
                map(
                    lambda n: n.name,
                    filter(
                        lambda n: isinstance(n, (ast.FunctionDef, ast.ClassDef)) and not n.name.startswith("_"),
                        tree.body,
                    ),
                )
            )
            assigns = tuple(
                map(
                    lambda n: n.targets[0].id,  # type: ignore[attr-defined]
                    filter(
                        lambda n: isinstance(n, ast.Assign)
                        and len(n.targets) == 1
                        and isinstance(n.targets[0], ast.Name)
                        and not n.targets[0].id.startswith("_")
                        and n.targets[0].id != "__all__"
                        and not n.targets[0].id.startswith("HAS_"),
                        tree.body,
                    ),
                )
            )
            return tuple(filter(lambda s: s not in wl_all, fn_cls + assigns))

        missing = tuple(filter(lambda p: len(p[1]) > 0, map(lambda m: (m, _missing_for_mod(m)), _OVERNIGHT_MODULES)))
        self.assertEqual(missing, (), f"Unexported public symbols: {missing}")

        seen: dict = {}

        def _record_spec(spec: tuple) -> None:
            m_name, explicit = spec
            if m_name not in ov_set:
                return
            mod = importlib.import_module(f"collatz_cbr.wall1_lab.{m_name}")
            names = tuple(explicit) if explicit is not None else tuple(getattr(mod, "__all__", ()))
            tuple(
                map(
                    lambda sym: seen.setdefault(sym, []).append(m_name) if not sym.startswith("HAS_") else None,
                    names,
                )
            )

        tuple(map(_record_spec, wl._EXPORT_SPECS))
        collisions = dict(filter(lambda kv: len(kv[1]) > 1, seen.items()))
        self.assertEqual(collisions, {}, f"Overnight export collisions: {collisions}")

    def test_oop_registry_contract_and_zero_survivors(self) -> None:
        self.assertEqual(len(POST615_ROUND_REGISTRY), 13)
        self.assertEqual(len(OVERNIGHT_ROUND_REGISTRY), 20)

        def _check_rec(rec: object) -> None:
            a_cls = getattr(wl, rec.analyzer_cls_name)  # type: ignore[attr-defined]
            inst = a_cls()
            self.assertIsInstance(inst, BaseRoundTriageAnalyzer)
            self.assertIsNotNone(inst.round_meta)
            self.assertEqual(inst.round_meta.batch_name, rec.batch_name)  # type: ignore[union-attr,attr-defined]
            self.assertFalse(inst.round_meta.survived_full_scale)  # type: ignore[union-attr]
            self.assertTrue(callable(inst.run))
            self.assertTrue(callable(inst.run_all))
            summary = inst.summarize()
            self.assertEqual(summary["batch_name"], rec.batch_name)  # type: ignore[attr-defined]
            self.assertFalse(summary["survived_full_scale"])
            s_name = rec.symbolic_engine_cls  # type: ignore[attr-defined]
            if s_name:
                s_cls = getattr(wl, s_name)
                s_inst = s_cls()
                self.assertIsInstance(s_inst, BaseSymbolicTriageEngine)
                self.assertTrue(callable(s_cls.analyse))

        tuple(map(_check_rec, OVERNIGHT_ROUND_REGISTRY))

    def test_overnight_common_primitives(self) -> None:
        self.assertEqual(len(MAP_SPECS_9), 9)
        self.assertEqual(pop2(-0b10110), 3)
        self.assertEqual((sign_int(-7), sign_int(0), sign_int(9)), (-1, 0, 1))
        self.assertEqual(gcd_seq((12, -18, 30)), 6)
        self.assertEqual((v2_mod(24, 5), v2_mod(0, 4), v2_mod(32, 4)), (3, 4, 4))
        self.assertEqual(vp_int(2 * 9 * 25, 3), 2)
        self.assertRaises(ValueError, vp_int, 0, 3)
        self.assertEqual(vp_int_or_neg1(0, 3), -1)
        self.assertEqual(vp_frac(Fraction(27, 25), 3), 3)
        self.assertEqual(vp_frac(Fraction(0, 1), 3, zero_sentinel=99), 99)
        self.assertAlmostEqual(pearson_corr((1.0, 2.0, 3.0), (2.0, 4.0, 6.0)), 1.0, places=12)
        self.assertEqual(pearson_corr((1.0, 2.0), (3.0, 4.0), min_len=3), 0.0)
        self.assertTrue(interval_separated((1.0, 2.0), (3.0, 4.0)))
        self.assertFalse(interval_separated((1.0, 3.0), (2.0, 4.0)))
        self.assertEqual(bit_widths_schedule(3, 1, 3, 2), (3, 4, 5))
        self.assertEqual(odd_step_components(3, 1, 5), (8, 8, 1))
        self.assertEqual(to_frac_exact(0.25), Fraction(1, 4))
        self.assertEqual(float_row_to_frac(([(0, 0.5), (0, 0.25), (2, 0.0)], 1.0)), ({0: Fraction(3, 4)}, Fraction(1)))
        self.assertEqual((var_step_index("x_4_2"), var_step_index("c12_0_1"), var_step_index("w_3")), (4, 12, 9999))
        self.assertEqual((cap_foil_horizon(3, 5, 59, True), cap_foil_horizon(5, 1, 59, True)), (24, 16))
        self.assertEqual(exact_strict_surv_count(3, 1, 3, 7, False, ()), 0)
        self.assertGreaterEqual(exact_strict_surv_count(3, -1, 3, 7, False, ()), 1)
        self.assertEqual(bit_positions(0b10110), (1, 2, 4))
        self.assertEqual(bit_positions(0), ())
        self.assertEqual(scatter_bits(0b101, (1, 3, 5)), (1 << 1) | (1 << 5))
        self.assertAlmostEqual(bisect_predicate(0.0, 2.0, lambda x: x * x >= 2.0, 60), 2.0 ** 0.5, places=12)
        self.assertEqual(trace_shortcut_word(27, 4, 3, 1), (1, 1, 0, 1))
        self.assertEqual(len(enum_strict_ballot_words_wc(6)), 8)
        self.assertEqual(z_addr_from_wc(1, 1, 1, 16), 5)
        self.assertEqual(z_addr_from_wc(1, 1, -1, 16), 11)
        if HAS_SCIPY:
            mat = rows_to_csc((([(0, 1.0), (2, -2.0)], 0.0),), 4)
            self.assertEqual(mat.shape, (1, 4))  # type: ignore[attr-defined]


# APAF Bioinformatics | test_overnight_meta_synthesis.py | Approved | 2026-12-23
