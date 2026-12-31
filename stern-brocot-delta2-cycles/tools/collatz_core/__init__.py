"""Featherweight, zero-dependency, read-only Collatz shared core package.

Exposes canonical fixtures, exact integer/Fraction arithmetic, and lazy
Okabe-Ito Matplotlib plotting helpers without importing ``collatz_cbr``,
``wall1_lab``, or heavy third-party packages at import time.
"""

from __future__ import annotations

from .arithmetic import (
    alt_run_count,
    asc_run_count,
    block_carry,
    carry_active_density,
    christoffel_carry_rhs,
    de0664_blowup_base,
    exact_cycle_fraction,
    floor_alpha_rhs,
    h2_glide_asc_count,
    kp_entropy_gap,
    sha256_canonical_json,
    shortcut_step,
    shortcut_trace,
    super_block_count,
    syracuse_valuation_and_step,
)
from .fixtures import (
    CLOSURE_POSTURE,
    LOG2_3_CONVERGENTS,
    LOG2_3_EXTENDED_CONVERGENTS,
    P5_TWIN_S_STAR,
    WALL1_CHAMPIONS,
    WALL1_CHAMPION_SEEDS,
    WALL1_FOILS,
    WALL3_FOUR_REGIMES,
)
from .plotting import (
    DEFAULT_CLOSURE_CAPTION,
    OI,
    add_headroom,
    assert_hygiene_and_save,
    create_observatory_figure,
    place_clean_legend,
)

CORE_VERSION: str = "1.0.0"

__all__ = (
    "CLOSURE_POSTURE",
    "CORE_VERSION",
    "DEFAULT_CLOSURE_CAPTION",
    "LOG2_3_CONVERGENTS",
    "LOG2_3_EXTENDED_CONVERGENTS",
    "OI",
    "P5_TWIN_S_STAR",
    "WALL1_CHAMPIONS",
    "WALL1_CHAMPION_SEEDS",
    "WALL1_FOILS",
    "WALL3_FOUR_REGIMES",
    "add_headroom",
    "alt_run_count",
    "asc_run_count",
    "assert_hygiene_and_save",
    "block_carry",
    "carry_active_density",
    "christoffel_carry_rhs",
    "create_observatory_figure",
    "de0664_blowup_base",
    "exact_cycle_fraction",
    "floor_alpha_rhs",
    "h2_glide_asc_count",
    "kp_entropy_gap",
    "place_clean_legend",
    "sha256_canonical_json",
    "shortcut_step",
    "shortcut_trace",
    "super_block_count",
    "syracuse_valuation_and_step",
)
