#!/usr/bin/env python3
"""Top-level CLI launcher for the Carry-Ballot-Reciprocity (CBR) toolset."""

from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

from collatz_cbr.cli import main

if __name__ == "__main__":
    raise SystemExit(main())

# APAF Bioinformatics | cbr.py | Approved | 2026-12-19
