"""Dual-interpreter tests for `EntryBandCoveringSymbolicModel` (`SB #678`--`#684`)."""

from __future__ import annotations

import ast
from fractions import Fraction
from functools import reduce
from pathlib import Path
from typing import Dict, Tuple
import unittest

from . import TOOLS_DIR
from collatz_cbr import (
    CANONICAL_FOUR_REGIME_SPECS,
    CERTIFIED_GAMMA_BINOM_BRACKETS,
    EntryBandCoveringSymbolicModel,
    FourRegimeVerifier,
    HAS_SYMPY,
    PadicTransferModel,
    RamBudgetSpec,
    bin_kl_float,
    binom_entropy_float,
    coprime_mod_p,
    de0485_balanced_two_factor_witness,
    exact_cycle_sum_step_frac,
    exact_stars_and_bars_choose,
    non_wieferich_mod_p2_shell_sandwich_frac,
    ord_p_2,
    p3_alpha1_m0_entry_band_oracle,
    p3_alpha1_m0_pole_exact_oracle,
    p7_dead_coset_entry_band_witness,
    parseval_support_card_floor_frac,
    pole_cond_entropy_floor_audit,
    verify_gamma_binom_brackets,
    x_slice_s_min_shift_oracle,
)

if HAS_SYMPY:
    import sympy as sp

_TOOLS_PATH = Path(TOOLS_DIR)

_CHECKED_FILES = (
    _TOOLS_PATH / "collatz_cbr" / "wall1_lab" / "disjoint_entry_band_covering_model.py",
    _TOOLS_PATH / "tests" / "test_disjoint_entry_band_covering_model.py",
)


def _mul2_mod(p: int, k: int, j: int, r: int) -> int:
    mod = p ** k
    return (pow(2, j, mod) * r) % mod


def _entry_band(p: int, c: int, b: int) -> Tuple[int, ...]:
    return tuple(filter(lambda u: (u % p) == (c % p), coprime_mod_p(p, b)))


def _entry_lift(p: int, c: int, b: int, h_entry: Dict[int, Fraction]) -> Dict[int, Fraction]:
    del c
    base = dict(map(lambda w: (w, Fraction(0)), coprime_mod_p(p, b)))

    def _fill_j(acc: Dict[int, Fraction], j: int) -> Dict[int, Fraction]:
        scale = Fraction(1 << j, 1)
        return dict(list(acc.items()) + list(map(lambda kv: (_mul2_mod(p, b, j, kv[0]), scale * kv[1]), h_entry.items())))

    return reduce(_fill_j, range(ord_p_2(p)), base)


def _kl_bellman_op(p: int, c: int, b: int, v_full: Dict[int, Fraction]) -> Dict[int, Fraction]:
    f_vals = exact_cycle_sum_step_frac(p, c, b + 1, v_full, Fraction(1, 2), Fraction(p, 2))
    pb = p ** b
    return dict(map(lambda u: (u, min(map(lambda t: f_vals[u + t * pb], range(p)))), coprime_mod_p(p, b)))


class TestDisjointEntryBandCoveringModel(unittest.TestCase):
    """Verify `SB #678`--`#681` exact oracles, four-regime separation, and AST hygiene."""

    def test_entry_band_abc_contract_and_no_analyzer_suffix(self) -> None:
        model = EntryBandCoveringSymbolicModel()
        self.assertIsInstance(model, PadicTransferModel)
        self.assertEqual(model.model_name, "entry_band_covering")
        self.assertFalse(model.__class__.__name__.endswith("Analyzer"))

    def test_sb678_parseval_support_floor_and_de0485_witness(self) -> None:
        self.assertEqual(parseval_support_card_floor_frac(9, 3), Fraction(3, 1))
        self.assertEqual(parseval_support_card_floor_frac(25, 5), Fraction(5, 1))
        w = de0485_balanced_two_factor_witness(3, 1, 1)
        self.assertTrue(bool(w["passed"]))
        self.assertEqual(w["parseval_l2_sq_1"], "3")
        self.assertEqual(w["parseval_l2_sq_2"], "3")
        self.assertEqual(w["l2_product_sq"], "9")
        self.assertAlmostEqual(float(w["l2_product_target"]), 3.0, places=12)
        self.assertEqual(w["witness_sets"], ((0, 1, 2), (0, 3, 6)))

    def test_sb679_pole_cond_entropy_floor_and_m0_witness(self) -> None:
        p3 = pole_cond_entropy_floor_audit(3, 1.0)
        self.assertTrue(bool(p3["passed"]))
        self.assertTrue(bool(p3["above_pole_threshold"]))
        self.assertGreaterEqual(float(p3["pinsker_entropy_floor"]), 1.0 / 20.0)
        self.assertEqual(p3["pole_m2_minus_one"], 8)
        self.assertEqual(p3["pole_half_m2"], 4)

        p5_twin = pole_cond_entropy_floor_audit(5, 0.65091864)
        self.assertTrue(bool(p5_twin["passed"]))
        self.assertGreaterEqual(float(p5_twin["pinsker_entropy_floor"]), 1.0 / 100.0)

        p7 = pole_cond_entropy_floor_audit(7, 1.0)
        self.assertTrue(bool(p7["passed"]))
        self.assertGreaterEqual(float(p7["pinsker_entropy_floor"]), 1.0 / 10.0)

        self.assertAlmostEqual(bin_kl_float(1.0 / 3.0, 1.0 / 3.0), 0.0, places=12)
        m0 = p3_alpha1_m0_pole_exact_oracle()
        self.assertTrue(bool(m0["passed"]))
        self.assertEqual(m0["cond_8_given_2"], "11/21")
        self.assertEqual(m0["cond_4_given_1"], "11/21")

    def test_sb680_entry_band_sandwich_and_p7_dead_coset(self) -> None:
        e0 = p3_alpha1_m0_entry_band_oracle()
        self.assertTrue(bool(e0["passed"]))
        self.assertEqual(e0["r_min"], 7)
        self.assertEqual(e0["min_all"], "4/21")
        self.assertEqual(e0["min_entry"], "4/21")
        self.assertEqual(e0["min_exit"], "8/21")
        self.assertEqual(e0["min_shell"], "32/21")
        self.assertTrue(bool(e0["tight_lower_equality"]))

        sw = non_wieferich_mod_p2_shell_sandwich_frac(5, 1, Fraction(1, 1))
        self.assertTrue(bool(sw["passed"]))
        self.assertEqual(sw["lower_factor"], "1/128")
        self.assertEqual(sw["upper_factor"], "1/8")

        p7_m0 = p7_dead_coset_entry_band_witness(level_m=0)
        p7_m1 = p7_dead_coset_entry_band_witness(level_m=1)
        self.assertTrue(bool(p7_m0["passed"]))
        self.assertTrue(bool(p7_m1["passed"]))
        self.assertEqual(p7_m0["density_at_dead"], "0")
        self.assertEqual(p7_m1["density_at_dead"], "0")

    def test_sb681_covering_brackets_choose_and_s_min_shift(self) -> None:
        self.assertEqual(len(CERTIFIED_GAMMA_BINOM_BRACKETS), 2)
        self.assertEqual(exact_stars_and_bars_choose(7, 2), 6)
        self.assertGreater(binom_entropy_float(1.70), binom_entropy_float(1.64))
        br = verify_gamma_binom_brackets()
        self.assertTrue(bool(br["passed"]))
        self.assertTrue(bool(br["all_passed"]))

        sh = x_slice_s_min_shift_oracle(3, 8)
        self.assertTrue(bool(sh["passed"]))
        self.assertTrue(bool(sh["halving_shift_ok"]))
        self.assertTrue(bool(sh["x_max_in_entry_band"]))
        self.assertEqual(sh["s_min_7"], sh["s_min_5"] + 1)

    def test_entry_band_four_regime_verifier_and_ram_guard(self) -> None:
        model = EntryBandCoveringSymbolicModel()
        verdict = FourRegimeVerifier().verify_model(model, p3_level=4, p5_level=3)
        self.assertTrue(verdict.passed)
        self.assertTrue(verdict.separated)
        self.assertTrue(verdict.all_oracles_passed)
        self.assertFalse(verdict.collatz_conjecture_closed)
        self.assertEqual(verdict.results[0].discriminator_name, "q1_s_sim_margin")

        if HAS_SYMPY:
            sym = verdict.results[0].symbolic
            self.assertTrue(bool(sym["sb678_parseval_sympy_ok"]))
            self.assertTrue(bool(sym["sb680_sandwich_sympy_ok"]))
            self.assertTrue(bool(sym["sb681_shift_sympy_ok"]))
            self.assertTrue(bool(sym["sb681_comb_sympy_ok"]))

        with self.assertRaises(MemoryError):
            model.vectorised_diagnostics(
                CANONICAL_FOUR_REGIME_SPECS[0],
                level_m=14,
                ram_budget=RamBudgetSpec(max_ram_mb=1.0),
            )

    def test_entry_band_input_validation_errors(self) -> None:
        with self.assertRaises(ValueError):
            parseval_support_card_floor_frac(9, 0)
        with self.assertRaises(ValueError):
            de0485_balanced_two_factor_witness(2, 1, 1)
        with self.assertRaises(ValueError):
            bin_kl_float(1.1, 0.5)
        with self.assertRaises(ValueError):
            pole_cond_entropy_floor_audit(2, 1.0)
        with self.assertRaises(ValueError):
            non_wieferich_mod_p2_shell_sandwich_frac(3, 0, Fraction(1, 1))
        with self.assertRaises(ValueError):
            exact_stars_and_bars_choose(2, 3)
        with self.assertRaises(ValueError):
            binom_entropy_float(1.0)
        with self.assertRaises(ValueError):
            x_slice_s_min_shift_oracle(5, 8)

    def test_sb682_cone_invariance_intertwining_and_level1_oracles(self) -> None:
        def _check_lvl1(spec: Tuple[int, Fraction]) -> None:
            p, expected = spec
            cop, eb, d = coprime_mod_p(p, 1), _entry_band(p, 1, 1), ord_p_2(p)
            self.assertEqual(d, p - 1)
            self.assertEqual(eb, (1,))
            self.assertEqual(len(cop), (p - 1) * len(eb))
            v_arb = dict(map(lambda w: (w, Fraction(w + 1, 1)), cop))
            lv_arb = _kl_bellman_op(p, 1, 1, v_arb)
            tuple(map(lambda j: self.assertEqual(lv_arb[_mul2_mod(p, 1, j, 1)], Fraction(1 << j, 1) * lv_arb[1]), range(d)))
            v_eig = _entry_lift(p, 1, 1, {1: Fraction(1)})
            lv_eig = _kl_bellman_op(p, 1, 1, v_eig)
            self.assertEqual(lv_eig[1], expected)
            self.assertEqual(lv_eig, _entry_lift(p, 1, 1, {1: lv_eig[1]}))
            tuple(map(lambda w: self.assertEqual(lv_eig[w], expected * v_eig[w]), cop))

        tuple(map(_check_lvl1, ((3, Fraction(2, 7)), (5, Fraction(2206, 13981)))))
        if HAS_SYMPY:
            j_s, alpha_s, x_s = sp.symbols("j alpha x", positive=True)
            self.assertEqual(sp.simplify(2 ** (j_s * alpha_s) * x_s - x_s * 2 ** (j_s * alpha_s)), 0)
            self.assertEqual(sp.Rational(2, 7), sp.Rational(2) / sp.Rational(7))
            self.assertEqual(sp.Rational(2206, 13981), sp.Rational(2206) / sp.Rational(13981))

    def test_sb682_higher_levels_and_p7_dead_coset(self) -> None:
        def _check_higher(spec: Tuple[int, int, int, Fraction]) -> Tuple[Fraction, Fraction]:
            p, b, iters, prev_lo = spec
            cop, eb, d = coprime_mod_p(p, b), _entry_band(p, 1, b), ord_p_2(p)
            self.assertEqual(len(eb), p ** (b - 1))
            self.assertEqual(len(cop), (p - 1) * len(eb))
            lv_arb = _kl_bellman_op(p, 1, b, dict(map(lambda w: (w, Fraction(w + 1, 1)), cop)))
            tuple(map(lambda u: tuple(map(lambda j: self.assertEqual(lv_arb[_mul2_mod(p, b, j, u)], Fraction(1 << j, 1) * lv_arb[u]), range(d))), eb))
            h_cur = reduce(
                lambda h, _i: dict(map(lambda u: (u, _kl_bellman_op(p, 1, b, _entry_lift(p, 1, b, h))[u]), eb)),
                range(iters),
                dict(map(lambda u: (u, Fraction(1)), eb)),
            )
            v_cur = _entry_lift(p, 1, b, h_cur)
            lv_cur = _kl_bellman_op(p, 1, b, v_cur)
            l_entry = dict(map(lambda u: (u, lv_cur[u]), eb))
            self.assertEqual(lv_cur, _entry_lift(p, 1, b, l_entry))
            r_entry = tuple(map(lambda u: l_entry[u] / h_cur[u], eb))
            r_full = tuple(map(lambda w: lv_cur[w] / v_cur[w], cop))
            self.assertEqual(min(r_entry), min(r_full))
            self.assertEqual(max(r_entry), max(r_full))
            self.assertGreaterEqual(min(r_entry), prev_lo)
            self.assertLessEqual(max(r_entry), Fraction(1, 1))
            return (min(r_entry), max(r_entry))

        cw32 = _check_higher((3, 2, 5, Fraction(2, 7)))
        cw33 = _check_higher((3, 3, 4, Fraction(2, 7)))
        self.assertLessEqual(cw32[0], cw33[1])
        _check_higher((5, 2, 4, Fraction(2206, 13981)))

        self.assertEqual(ord_p_2(7), 3)
        active7 = frozenset(map(lambda j: pow(2, j, 7), range(3)))
        self.assertEqual(active7, frozenset((1, 2, 4)))
        v7_l1 = _entry_lift(7, 1, 1, {1: Fraction(1)})
        lv7_l1 = _kl_bellman_op(7, 1, 1, v7_l1)
        self.assertEqual(lv7_l1, _entry_lift(7, 1, 1, {1: Fraction(92, 42799)}))
        tuple(map(lambda u: self.assertEqual(lv7_l1[u], Fraction(0)), (3, 5, 6)))
        tuple(
            map(
                lambda b: self.assertEqual(
                    _kl_bellman_op(7, 1, b, dict(map(lambda w: (w, Fraction(w + 1, 1)), coprime_mod_p(7, b))))[3],
                    Fraction(0),
                ),
                (1, 2),
            )
        )
        eb7_2 = _entry_band(7, 1, 2)
        lv7_2 = _kl_bellman_op(7, 1, 2, _entry_lift(7, 1, 2, dict(map(lambda u: (u, Fraction(1)), eb7_2))))
        self.assertTrue(all(map(lambda u: lv7_2[u] >= Fraction(92, 42799), eb7_2)))
        act7_2 = tuple(filter(lambda w: (w % 7) in active7, coprime_mod_p(7, 2)))
        e7_2 = _entry_lift(7, 1, 2, dict(map(lambda u: (u, lv7_2[u]), eb7_2)))
        tuple(map(lambda w: self.assertEqual(lv7_2[w], e7_2[w]), act7_2))

    def test_sb683_dual_measure_iter_submult_and_doob_invariance(self) -> None:
        def _l_entry(p: int, b: int, h: Dict[int, Fraction]) -> Dict[int, Fraction]:
            lv = _kl_bellman_op(p, 1, b, _entry_lift(p, 1, b, h))
            return dict(map(lambda u: (u, lv[u]), _entry_band(p, 1, b)))

        def _iter_e(p: int, b: int, m: int, h: Dict[int, Fraction]) -> Dict[int, Fraction]:
            return reduce(lambda acc, _i: _l_entry(p, b, acc), range(m), h)

        lvl1 = ((3, Fraction(2, 7)), (5, Fraction(2206, 13981)), (7, Fraction(92, 42799)))
        tuple(map(lambda s: self.assertEqual(_l_entry(s[0], 1, {1: Fraction(1)})[1], s[1]), lvl1))
        p, b, eb, cop, d = 3, 2, _entry_band(3, 1, 2), coprime_mod_p(3, 2), ord_p_2(3)
        v_e = dict(map(lambda u: (u, Fraction(u + 1, 1)), eb))
        lv_e = _l_entry(p, b, v_e)
        ratios = dict(map(lambda u: (u, lv_e[u] / v_e[u]), eb))
        nu_raw = dict(map(lambda u: (u, Fraction(u + 2, 1)), eb))
        nu_sum = reduce(lambda a, x: a + x, nu_raw.values(), Fraction(0))
        cw_nu = reduce(lambda a, u: a + (nu_raw[u] / nu_sum) * ratios[u], eb, Fraction(0))
        self.assertTrue(min(ratios.values()) <= cw_nu <= max(ratios.values()))
        p_ratios = tuple(map(lambda u: lv_e[u] / Fraction((u % p) + 1, 1), eb))
        self.assertTrue(min(p_ratios) <= reduce(lambda a, r: a + r, p_ratios, Fraction(0)) / len(eb) <= max(p_ratios))
        v_full = _entry_lift(p, 1, b, v_e)
        lv2_full = _kl_bellman_op(p, 1, b, _kl_bellman_op(p, 1, b, v_full))
        lv2_e = _iter_e(p, b, 2, v_e)
        self.assertEqual(lv2_full, _entry_lift(p, 1, b, lv2_e))
        r2 = tuple(map(lambda u: lv2_e[u] / v_e[u], eb))
        self.assertLessEqual(min(ratios.values()) ** 2, min(r2))
        self.assertLessEqual(max(r2), max(ratios.values()) ** 2)
        h_e = dict(map(lambda u: (u, Fraction(u + 3, 1)), eb))
        q_full = dict(map(lambda w: (w, v_full[w] / _entry_lift(p, 1, b, h_e)[w]), cop))
        tuple(map(lambda u: tuple(map(lambda j: self.assertEqual(q_full[_mul2_mod(p, b, j, u)], q_full[u]), range(d))), eb))
        self.assertTrue(all(map(lambda u: (_mul2_mod(p, b, d, u) in eb) and q_full[u] == v_e[u] / h_e[u], eb)))
        if HAS_SYMPY:
            j_s, a_s, v_s, h_s = sp.symbols("j alpha v h", positive=True)
            self.assertEqual(sp.simplify((2 ** (j_s * a_s) * v_s) / (2 ** (j_s * a_s) * h_s) - v_s / h_s), 0)

    def test_sb684_schur_single_pole_and_wrap_step(self) -> None:
        p, c, b, u_star, lam = 3, 1, 2, 7, Fraction(1, 2)
        fib7 = (7, 16, 25)
        f_self = exact_cycle_sum_step_frac(p, c, b + 1, _entry_lift(p, c, b, {u_star: Fraction(1)}), Fraction(1, 2), Fraction(p, 2))
        f_bulk = exact_cycle_sum_step_frac(p, c, b + 1, _entry_lift(p, c, b, {1: Fraction(1), 4: Fraction(1)}), Fraction(1, 2), Fraction(p, 2))
        a_exp = (Fraction(2732, 29127), Fraction(86, 29127), Fraction(5504, 29127))
        b_exp = (Fraction(5590, 29127), Fraction(8236, 29127), Fraction(2818, 29127))
        self.assertEqual(tuple(map(lambda r: f_self[r], fib7)), a_exp)
        self.assertEqual(tuple(map(lambda r: f_bulk[r], fib7)), b_exp)
        self.assertTrue(all(map(lambda r: f_self[r] < lam, fib7)))
        t_star = min(map(lambda r: f_bulk[r] / (lam - f_self[r]), fib7))
        self.assertEqual(t_star, Fraction(5636, 18119))
        lv = _kl_bellman_op(p, c, b, _entry_lift(p, c, b, {1: Fraction(1), 4: Fraction(1), u_star: t_star}))
        self.assertEqual(lv[u_star], lam * t_star)
        bulk_min = min(lv[1], lv[4])
        self.assertEqual(bulk_min, Fraction(9739, 18119))
        self.assertGreaterEqual(bulk_min, lam)
        h1 = exact_cycle_sum_step_frac(p, c, b, dict(map(lambda w: (w, Fraction(1)), coprime_mod_p(p, b))), Fraction(1, 2), Fraction(p, 2))
        self.assertEqual((h1[1], h1[4], h1[7]), (Fraction(20, 21), Fraction(17, 21), Fraction(5, 21)))
        one_minus = tuple(map(lambda s: h1[(2 * s) % 9] / (2 * h1[s]), (2, 5, 8)))
        self.assertEqual(one_minus, (Fraction(17, 80), Fraction(1, 1), Fraction(5, 68)))
        self.assertEqual(Fraction(1, 1) - one_minus[1], Fraction(0, 1))
        if HAS_SYMPY:
            t_s, a_s, b_s, l_s = sp.symbols("t a b lam", real=True)
            self.assertEqual(sp.simplify((b_s / (l_s - a_s)) * a_s + b_s - l_s * (b_s / (l_s - a_s))), 0)

    def test_ast_line_cap_no_loops_comps_and_apaf(self) -> None:
        loop_types = (ast.For, ast.AsyncFor, ast.While)
        comp_types = (ast.ListComp, ast.SetComp, ast.DictComp, ast.GeneratorExp)

        def _check_one(path: Path) -> None:
            src = path.read_text(encoding="utf-8")
            self.assertLess(len(src.splitlines()), 550, f"{path.name} >= 550 lines")
            self.assertNotIn("\u2014", src, f"Em dash found in {path.name}")
            self.assertIn(f"# APAF Bioinformatics | {path.name} | Approved |", src)
            tree = ast.parse(src, filename=str(path))
            nodes = tuple(ast.walk(tree))
            self.assertEqual(tuple(filter(lambda n: isinstance(n, loop_types), nodes)), ())
            self.assertEqual(tuple(filter(lambda n: isinstance(n, comp_types), nodes)), ())
            self.assertEqual(
                tuple(filter(lambda n: isinstance(n, ast.Import) and any(map(lambda a: a.name == "mpmath", n.names)), nodes)),
                (),
            )
            self.assertEqual(
                tuple(filter(lambda n: isinstance(n, ast.ImportFrom) and n.module == "mpmath", nodes)),
                (),
            )

        tuple(map(_check_one, _CHECKED_FILES))


# APAF Bioinformatics | test_disjoint_entry_band_covering_model.py | Approved | 2026-12-26
