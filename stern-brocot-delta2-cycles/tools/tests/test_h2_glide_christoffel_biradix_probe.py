"""Dual-interpreter unit tests for SB #761 `H2GlideChristoffelBiRadixProbe` and CLI."""

from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
import unittest

from . import TOOLS_DIR
from collatz_cbr import H2GlideBiRadixConfig, H2GlideChristoffelBiRadixProbe


class TestH2GlideChristoffelBiRadixProbe(unittest.TestCase):
    def test_h2_glide_domination_and_111free_witnesses(self) -> None:
        probe = H2GlideChristoffelBiRadixProbe(H2GlideBiRadixConfig(exhaust_bits=10, max_witness_m=3))
        res = probe.audit_h2_domination_and_witnesses(exhaust_bits=10, max_m=3)
        self.assertEqual(res["exact_viols"], 0)
        self.assertEqual(res["words_checked"], 1024)
        self.assertEqual(res["dom_viols"], 0)
        self.assertEqual(res["decomp_viols"], 0)
        rows = res["witness_rows"]
        self.assertEqual(len(rows), 3)  # type: ignore[arg-type]
        self.assertTrue(all(map(lambda r: bool(r["ok"]), rows)))  # type: ignore[arg-type]
        self.assertEqual(rows[2]["ascRunCount"], 33)  # type: ignore[index]
        self.assertEqual(rows[2]["h2GlideAscCount"], 1)  # type: ignore[index]
        self.assertEqual(rows[2]["u_max"], 2)  # type: ignore[index]
        self.assertTrue(res["foil1a_neg1_at_5"]["ok"])  # type: ignore[index]

    def test_h2_glide_christoffel_supremum_beats_sb751(self) -> None:
        probe = H2GlideChristoffelBiRadixProbe()
        res = probe.audit_christoffel_supremum_vs_sb751(max_s=11)
        self.assertEqual(res["exact_viols"], 0)
        self.assertGreater(res["strict_beats_sb751"], 0)  # type: ignore[arg-type]
        self.assertEqual(probe.christoffel_carry_rhs(7, 4), 101)
        self.assertEqual(probe.christoffel_carry_rhs(8, 5), 319)

    def test_h2_glide_dual_pincer_485_and_midpoint_biradix_cli(self) -> None:
        probe = H2GlideChristoffelBiRadixProbe()
        res = probe.audit_dual_steiner_christoffel_pincer(include_485=True, max_midpoint_m=30)
        self.assertEqual(res["exact_viols"], 0)
        self.assertTrue(res["foil_ok"])
        self.assertEqual(res["midpoint_viols"], 0)
        c1_map = dict(map(lambda r: ((r["S"], r["m"]), r), res["c1_rows"]))  # type: ignore[arg-type]
        self.assertEqual(c1_map[(485, 306)]["cycles"], [])
        self.assertEqual(c1_map[(485, 306)]["max_k_pincer"], 80)

        proc = subprocess.run(
            [
                sys.executable,
                str(Path(TOOLS_DIR) / "cbr.py"),
                "lab",
                "h2-glide-christoffel-biradix",
                "--exhaust-bits",
                "8",
                "--max-s",
                "9",
                "--skip-485",
                "--json",
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["exact_viols"], 0)
        self.assertFalse(payload["collatz_conjecture_closed"])
        self.assertFalse(payload["wall3_q1_closed"])


# APAF Bioinformatics | test_h2_glide_christoffel_biradix_probe.py | Approved | 2026-12-30
