"""Dual-interpreter unit tests for the featherweight ``collatz_core`` package.

Strictly AST zero-loop and zero-comprehension; compatible with Python 3.9.6+.
Skips Matplotlib smoke rendering cleanly when Matplotlib is absent.
"""

from __future__ import annotations

from fractions import Fraction
import importlib.util
import math
from pathlib import Path
import sys
import tempfile
import unittest

_TOOLS_DIR = Path(__file__).resolve().parents[1]
if str(_TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(_TOOLS_DIR))

import collatz_core  # noqa: E402
from collatz_core import (  # noqa: E402
    CLOSURE_POSTURE,
    CORE_VERSION,
    LOG2_3_CONVERGENTS,
    P5_TWIN_S_STAR,
    WALL1_CHAMPION_SEEDS,
    WALL1_FOILS,
    WALL3_FOUR_REGIMES,
    add_headroom,
    alt_run_count,
    asc_run_count,
    assert_hygiene_and_save,
    block_carry,
    carry_active_density,
    christoffel_carry_rhs,
    create_observatory_figure,
    de0664_blowup_base,
    exact_cycle_fraction,
    floor_alpha_rhs,
    h2_glide_asc_count,
    kp_entropy_gap,
    place_clean_legend,
    sha256_canonical_json,
    shortcut_step,
    shortcut_trace,
    super_block_count,
    syracuse_valuation_and_step,
)


class TestCollatzCore(unittest.TestCase):
    """Exact parity, hygiene, and isolation tests for ``collatz_core``."""

    def test_import_isolation_and_version(self) -> None:
        self.assertEqual(CORE_VERSION, "1.0.0")
        self.assertEqual(collatz_core.CORE_VERSION, "1.0.0")
        self.assertNotIn("collatz_cbr", sys.modules)
        self.assertNotIn("collatz_cbr.wall1_lab", sys.modules)
        self.assertIn((84, 53), LOG2_3_CONVERGENTS)
        self.assertIn(270271, WALL1_CHAMPION_SEEDS)
        self.assertIn(11025, WALL1_FOILS["foil_1a_3x_minus_1"])

    def test_closure_posture_immutable_and_honest(self) -> None:
        self.assertIs(CLOSURE_POSTURE["collatz_conjecture_closed"], False)
        self.assertIs(CLOSURE_POSTURE["wall3_q1_closed_ours"], False)
        self.assertIs(CLOSURE_POSTURE["wall3_classical_p3_a1_closed_externally"], True)
        with self.assertRaises(TypeError):
            CLOSURE_POSTURE["collatz_conjecture_closed"] = True  # type: ignore[index]

    def test_sb752_christoffel_identities(self) -> None:
        lhs_7_4 = 3 * christoffel_carry_rhs(7, 4)
        rhs_7_4 = floor_alpha_rhs(7, 4)
        self.assertEqual(lhs_7_4, 303)
        self.assertEqual(rhs_7_4, 357)
        self.assertLess(lhs_7_4, rhs_7_4)

        lhs_8_5 = 3 * christoffel_carry_rhs(8, 5)
        rhs_8_5 = floor_alpha_rhs(8, 5)
        self.assertEqual(lhs_8_5, 957)
        self.assertEqual(rhs_8_5, 957)

    def test_foil_1a_and_1c_exact_cycles(self) -> None:
        xs_5, bs_5 = shortcut_trace(5, 3, a=3, c=-1)
        self.assertEqual(xs_5, (5, 7, 10))
        self.assertAlmostEqual(carry_active_density(xs_5, a=3, c=-1), 1.0 / 3.0, places=12)
        self.assertEqual(h2_glide_asc_count(bs_5), 1)
        self.assertEqual(asc_run_count(bs_5), 1)
        self.assertEqual(alt_run_count(bs_5), 2)
        self.assertEqual(super_block_count(bs_5), 2)
        self.assertEqual(exact_cycle_fraction(bs_5, c=-1), Fraction(5, 1))

        _, bs_17 = shortcut_trace(17, 11, a=3, c=-1)
        self.assertEqual(exact_cycle_fraction(bs_17, c=-1), Fraction(17, 1))

        _, bs_19 = shortcut_trace(19, 5, a=3, c=5)
        _, bs_23 = shortcut_trace(23, 5, a=3, c=5)
        self.assertEqual(exact_cycle_fraction(bs_19, c=5), Fraction(19, 1))
        self.assertEqual(exact_cycle_fraction(bs_23, c=5), Fraction(23, 1))

        self.assertEqual(shortcut_step(27, a=3, c=1), 41)
        self.assertEqual(block_carry((True, False), a=3), 1)
        self.assertEqual(syracuse_valuation_and_step(27, p=3, c=1), (1, 41))
        self.assertEqual(syracuse_valuation_and_step(5, p=3, c=1), (4, 1))
        with self.assertRaises(ValueError):
            syracuse_valuation_and_step(4, p=3, c=1)

    def test_wall3_kp_gap_and_de0664_base(self) -> None:
        self.assertAlmostEqual(kp_entropy_gap(3, 1.0), math.log(3.0 / 4.0), places=12)
        self.assertLess(kp_entropy_gap(3, 1.0), 0.0)
        self.assertGreater(kp_entropy_gap(5, 1.0), 0.0)
        self.assertGreater(kp_entropy_gap(3, 1.50), 0.0)
        s_star = float(WALL3_FOUR_REGIMES["p5_twin"]["alpha"])
        self.assertEqual(s_star, P5_TWIN_S_STAR)
        self.assertLess(kp_entropy_gap(5, s_star), 0.0)
        self.assertAlmostEqual(de0664_blowup_base(1.0), 1.0, places=12)
        self.assertAlmostEqual(de0664_blowup_base(s_star), 1.11017154, places=5)

    def test_sha256_canonical_json_determinism(self) -> None:
        h1 = sha256_canonical_json({"b": 2, "a": 1, "nested": {"y": 4, "x": 3}})
        h2 = sha256_canonical_json({"nested": {"x": 3, "y": 4}, "a": 1, "b": 2})
        self.assertEqual(h1, h2)
        self.assertEqual(len(h1), 64)

    def test_plotting_smoke_and_hygiene_guard(self) -> None:
        if importlib.util.find_spec("matplotlib") is None:
            self.skipTest("matplotlib unavailable on this interpreter")

        with tempfile.TemporaryDirectory() as tmp:
            clean_path = Path(tmp) / "nested" / "smoke.png"
            fig, ax = create_observatory_figure(1, 1, figsize=(6.0, 3.6), title="Clean smoke plot")
            ax.plot([0, 1, 2], [1.0, 2.0, 1.5], label="series")
            lo, hi = add_headroom(ax, top_frac=0.14, bottom_frac=0.06)
            self.assertGreater(hi, 2.0)
            self.assertLess(lo, 1.0)
            place_clean_legend(ax)
            saved = assert_hygiene_and_save(fig, clean_path)
            self.assertTrue(saved.is_file())
            self.assertGreater(saved.stat().st_size, 1000)

            bad_em_fig, _ = create_observatory_figure(1, 1, title="Bad \u2014 dash")
            with self.assertRaises(ValueError):
                assert_hygiene_and_save(bad_em_fig, Path(tmp) / "bad_em.png")
            import matplotlib.pyplot as plt  # noqa: PLC0415

            plt.close(bad_em_fig)

            bad_tri_fig, _ = create_observatory_figure(1, 1, title="Bad " + ("-" * 3) + " dash")
            with self.assertRaises(ValueError):
                assert_hygiene_and_save(bad_tri_fig, Path(tmp) / "bad_tri.png")
            plt.close(bad_tri_fig)


if __name__ == "__main__":
    unittest.main()
