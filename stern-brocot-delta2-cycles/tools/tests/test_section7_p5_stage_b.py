#!/usr/bin/env python3
"""Pure-stdlib unittest suite for SB #729 Stage B (8 modular Lean 4 files).

Verifies:
  - Exact 8 Stage B filenames from wiring_sb729_stageb.json on disk (< 750 lines)
  - Zero sorry, native_decide, Lean.ofReduceBool, set_option maxHeartbeats,
    MeasureTheory, and forbidden legacy hub imports across all 8 files
  - Exact exported theorem declarations and axiom-audit status
  - Exact rational certificates for m_s = (99 * k_s) // 200, C_max = 8 * L2,
    stageKDiv 99 200 lower bounds, gTail/p3Q0 bounds, and p5_twin non-vacuity
    bracket [163/256, 327/512]
  - AST zero-loop, zero-comprehension, zero-getcontext, zero-em-dash hygiene

British spelling throughout, strictly stdlib only, dual-interpreter safe.
"""

import ast
import decimal
from decimal import Decimal
from fractions import Fraction
import functools
import json
from pathlib import Path
import re
import unittest

WIRING_JSON = Path(
    "/home/ignatiuspang/collatz_remote_runs/flight_20261229/wave_39/drafts/wiring_sb729_stageb.json"
)
LEAN_BASE = Path(
    "/home/ignatiuspang/Workings/2026/collatz-lean4-draft-manuscripts/stern-brocot-delta2-cycles/lean4/CollatzAnalytic"
)
HARD_LINE_CAP = 750
EM_DASH = "\u2014"

EXPECTED_STAGE_B_FILES = (
    "Section7P5StopChernoff.lean",
    "Section7P5StopLemma77.lean",
    "Section7P5Vertical.lean",
    "Section7P5RenewalAndStrip.lean",
    "Section7P5LargeTriangles.lean",
    "Section7P5Epoch.lean",
    "Section7P5Prop73.lean",
    "Section7P5SubDoubleExpProp117.lean",
)

REQUIRED_EXPORTS = (
    "tao_lemma_7_7_p5_stop",
    "tao_lemma_7_9_p5_vertical",
    "tao_lemma_7_10_p5_large_triangles",
    "stage_whiteCount_prob_bound_p5_gen",
    "stageKDiv_mdiv_lower_bound",
    "tao_twisted_proposition_1_17_p5_subdouble_exp_subgap",
    "tao_twisted_proposition_1_17_p5_general_q0_core",
)
NONVACUITY_WITNESS = "tao_twisted_proposition_1_17_p5_twin_interval_nonvacuity_witness"
STAGE_A_WITNESS_FILE = "Section7P5PascalAndPairCore.lean"

FORBIDDEN_CODE_PATTERNS = (
    re.compile(r"\bsorry\b"),
    re.compile(r"\bnative_decide\b"),
    re.compile(r"\bLean\.ofReduceBool\b"),
    re.compile(r"set_option\s+maxHeartbeats"),
    re.compile(r"\bMeasureTheory\b"),
    re.compile(r"\bChristoffelCycles\b"),
    re.compile(r"\bNoChristoffelCycles\b"),
    re.compile(r"\bTwoSwapCycles\b"),
)

Q0_LO = Fraction(163, 256)
Q0_HI = Fraction(327, 512)
Q0_P5_TWIN = Fraction(6368746528942728, 10000000000000000)


def strip_lean_comments(src):
    """Strip Lean line (--) and block (/- ... -/) comments without loops."""
    no_block = re.sub(r"/-(?:(?!-/).)*-/", "", src, flags=re.DOTALL)
    return re.sub(r"--[^\n]*", "", no_block)


def stage_k_div(num, den, n_val, q_val):
    """Exact pure-Nat recurrence for stageKDiv num den N q."""
    def step(k_cur, _):
        m_cur = (num * k_cur) // den
        return k_cur - 2 * m_cur

    return functools.reduce(step, range(q_val), n_val)


def p3_q0_val(q0_frac):
    """Exact rational p3(q0) = 2 * (1 - q0)^2 * q0."""
    return Fraction(2) * ((Fraction(1) - q0_frac) ** 2) * q0_frac


def g_tail_geom(q0_frac, r_val):
    """Exact rational geometric hold tail sum_{k >= r} q0^k = q0^r / (1 - q0)."""
    return (q0_frac ** r_val) / (Fraction(1) - q0_frac)


def load_wiring():
    """Load wiring_sb729_stageb.json."""
    return json.loads(WIRING_JSON.read_text(encoding="utf-8"))


class TestSection7P5StageB(unittest.TestCase):
    """Verification suite for SB #729 Stage B Lean modules and certificates."""

    def test_wiring_manifest_and_exact_filenames(self):
        wiring = load_wiring()
        self.assertEqual(wiring["assigned_slot"], "SB-729")
        self.assertFalse(wiring["closure_posture"]["collatz_conjecture_closed"])
        self.assertFalse(wiring["closure_posture"]["wall3_q1_closed"])
        mods = wiring["stage_b_modules"]
        self.assertEqual(len(mods), 8)
        names = tuple(map(lambda m: Path(m["path"]).name, mods))
        self.assertEqual(names, EXPECTED_STAGE_B_FILES)
        self.assertTrue(all(map(lambda m: bool(m["compiled"]), mods)))

    def test_file_existence_and_line_cap(self):
        wiring = load_wiring()

        def check_mod(mod):
            p = Path(mod["path"])
            self.assertTrue(p.is_file(), f"Missing Stage B file: {p}")
            lines = len(p.read_text(encoding="utf-8").splitlines())
            self.assertEqual(lines, int(mod["lines"]), f"Line count mismatch: {p.name}")
            self.assertLess(lines, HARD_LINE_CAP, f"Exceeds {HARD_LINE_CAP} lines: {p.name}")
            return True

        self.assertTrue(all(map(check_mod, wiring["stage_b_modules"])))

    def test_zero_sorry_max_heartbeats_measure_theory_legacy_hubs(self):
        def check_file(fname):
            code = strip_lean_comments((LEAN_BASE / fname).read_text(encoding="utf-8"))

            def check_pat(pat):
                self.assertIsNone(
                    pat.search(code),
                    f"Forbidden pattern {pat.pattern} found in {fname}",
                )
                return True

            return all(map(check_pat, FORBIDDEN_CODE_PATTERNS))

        self.assertTrue(all(map(check_file, EXPECTED_STAGE_B_FILES)))

    def test_required_principal_exports_and_axiom_audit(self):
        combined = "\n".join(
            map(lambda f: strip_lean_comments((LEAN_BASE / f).read_text(encoding="utf-8")), EXPECTED_STAGE_B_FILES)
        )

        def check_exp(name):
            pat = re.compile(rf"\b(?:theorem|def|lemma)\s+{re.escape(name)}\b")
            self.assertIsNotNone(pat.search(combined), f"Missing export: {name}")
            return True

        self.assertTrue(all(map(check_exp, REQUIRED_EXPORTS)))
        stage_a_src = strip_lean_comments((LEAN_BASE / STAGE_A_WITNESS_FILE).read_text(encoding="utf-8"))
        self.assertIsNotNone(
            re.compile(rf"\btheorem\s+{re.escape(NONVACUITY_WITNESS)}\b").search(stage_a_src),
            f"Missing Stage A witness declaration: {NONVACUITY_WITNESS}",
        )
        principal_src = strip_lean_comments(
            (LEAN_BASE / "Section7P5SubDoubleExpProp117.lean").read_text(encoding="utf-8")
        )
        self.assertIn(NONVACUITY_WITNESS, principal_src)
        wiring = load_wiring()
        ax = wiring["axiom_audit"]
        self.assertEqual(ax["exit_code"], 0)
        self.assertTrue(ax["all_strictly_within_allowed"])
        self.assertEqual(ax["sorry_ax_count"], 0)
        self.assertEqual(ax["of_reduce_bool_count"], 0)
        self.assertEqual(ax["trust_compiler_count"], 0)
        self.assertEqual(
            set(ax["allowed_axioms"]),
            {"propext", "Classical.choice", "Quot.sound"},
        )

    def test_ms_and_stage_k_div_99_200_certificates(self):
        def check_pair(nq):
            n_val, q_val = nq
            k_q = stage_k_div(99, 200, n_val, q_val)
            self.assertLessEqual(n_val, (100 ** q_val) * k_q)
            m_s = (99 * k_q) // 200
            self.assertLessEqual(2 * m_s, k_q)
            self.assertGreaterEqual(k_q - 2 * m_s, (k_q + 99) // 100)
            return True

        cases = ((1000, 1), (10 ** 6, 2), (10 ** 12, 3), (2 ** 64, 4), (2 ** 128, 8))
        self.assertTrue(all(map(check_pair, cases)))

        def check_mdiv(spec):
            m_div, exp_n = spec
            n_val = 1 << exp_n
            q_val = exp_n // m_div
            lhs = 1 << ((m_div - 7) * q_val)
            rhs = stage_k_div(99, 200, n_val, q_val)
            self.assertLessEqual(lhs, rhs)
            return True

        mdiv_cases = ((16, 64), (16, 256), (24, 192), (32, 320))
        self.assertTrue(all(map(check_mdiv, mdiv_cases)))

    def test_cmax_8_l2_and_gtail_certificates(self):
        # Exact rational check: (4/5)^8 < (1/2)^2 => (4/5)^(8*L2) <= (1/2)^(2*L2).
        cmax_base = Fraction(4, 5) ** 8
        self.assertLess(cmax_base, Fraction(1, 4))
        self.assertEqual(cmax_base, Fraction(65536, 390625))

        # Exact rational check for gTail geometric hold tail decay on [163/256, 327/512].
        def check_tail(r_val):
            g_lo = g_tail_geom(Q0_LO, r_val)
            g_hi = g_tail_geom(Q0_HI, r_val)
            self.assertGreater(g_lo, Fraction(0))
            self.assertLess(g_lo, g_hi)
            self.assertLess(g_hi, Fraction(1, 2) ** (r_val // 2) * Fraction(3))
            return True

        self.assertTrue(all(map(check_tail, (4, 8, 16, 32))))

    def test_p5_twin_nonvacuity_bracket_and_p3_bounds(self):
        self.assertLess(Q0_LO, Q0_P5_TWIN)
        self.assertLess(Q0_P5_TWIN, Q0_HI)
        # Verify p3(q0) = 2 * (1 - q0)^2 * q0 lies strictly in [1/7, 1/5] across bracket.
        pts = (Q0_LO, Q0_P5_TWIN, Q0_HI, Fraction(637, 1000), Fraction(638, 1000))

        def check_pt(q0_frac):
            val = p3_q0_val(q0_frac)
            self.assertGreaterEqual(val, Fraction(1, 7))
            self.assertLessEqual(val, Fraction(1, 5))
            self.assertLessEqual(Fraction(1) - val, Fraction(9, 10))
            return True

        self.assertTrue(all(map(check_pt, pts)))

        # Verify 120-digit Decimal midpoint consistency.
        with decimal.localcontext() as ctx:
            ctx.prec = 120
            lo_d = Decimal(Q0_LO.numerator) / Decimal(Q0_LO.denominator)
            hi_d = Decimal(Q0_HI.numerator) / Decimal(Q0_HI.denominator)
            tw_d = Decimal(Q0_P5_TWIN.numerator) / Decimal(Q0_P5_TWIN.denominator)
            self.assertLess(lo_d, tw_d)
            self.assertLess(tw_d, hi_d)

    def test_self_ast_hygiene(self):
        src = Path(__file__).read_text(encoding="utf-8")
        tree = ast.parse(src)
        forbidden = (
            ast.For,
            ast.AsyncFor,
            ast.While,
            ast.ListComp,
            ast.DictComp,
            ast.SetComp,
            ast.GeneratorExp,
        )
        nodes = tuple(ast.walk(tree))
        loops = len(tuple(filter(lambda n: isinstance(n, forbidden), nodes)))
        getctx = len(
            tuple(
                filter(
                    lambda n: isinstance(n, ast.Attribute) and n.attr == "getcontext",
                    nodes,
                )
            )
        )
        self.assertEqual(loops, 0)
        self.assertEqual(getctx, 0)
        self.assertEqual(src.count(EM_DASH), 0)


if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_section7_p5_stage_b.py | Approved | 2026-12-28
