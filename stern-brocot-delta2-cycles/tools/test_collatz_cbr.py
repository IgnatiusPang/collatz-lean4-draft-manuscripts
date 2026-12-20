"""Unified unittest compatibility entrypoint re-exporting all modular test suites."""

from __future__ import annotations

import os
import sys
import unittest

TOOLS_DIR = os.path.dirname(os.path.abspath(__file__))
if TOOLS_DIR not in sys.path:
    sys.path.insert(0, TOOLS_DIR)

from tests.test_legacy_cbr import TestCollatzCBR  # noqa: E402
from tests.test_wall1_core import TestWall1LabCore  # noqa: E402
from tests.test_wall1_sprints_a import TestWall1LabSprintsA  # noqa: E402
from tests.test_wall1_sprints_b import TestWall1LabSprintsB  # noqa: E402
from tests.test_wall1_sprints_c import TestWall1LabSprintsC  # noqa: E402
from tests.test_wall1_sprints_d import TestWall1LabSprintsD  # noqa: E402
from tests.test_wu_workbench import TestWuWorkbench  # noqa: E402
from tests.test_post598_workbench import TestPost598Workbench  # noqa: E402
from tests.test_adelic_tree_geometry import TestAdelicTreeGeometry  # noqa: E402
from tests.test_adelic_tree_scanner import TestAdelicTreeScanner  # noqa: E402
from tests.test_adelic_tree_cancellation import TestAdelicTreeCancellation  # noqa: E402
from tests.test_adelic_tree_techniques import TestAdelicTreeTechniques  # noqa: E402
from tests.test_rapid_triage_and_symbolic import TestRapidTriageAndSymbolic  # noqa: E402

__all__ = [
    "TestCollatzCBR",
    "TestWall1LabCore",
    "TestWall1LabSprintsA",
    "TestWall1LabSprintsB",
    "TestWall1LabSprintsC",
    "TestWall1LabSprintsD",
    "TestWuWorkbench",
    "TestPost598Workbench",
    "TestAdelicTreeGeometry",
    "TestAdelicTreeScanner",
    "TestAdelicTreeCancellation",
    "TestAdelicTreeTechniques",
    "TestRapidTriageAndSymbolic",
]

if __name__ == "__main__":
    unittest.main()

# APAF Bioinformatics | test_collatz_cbr.py | Approved | 2026-12-21
