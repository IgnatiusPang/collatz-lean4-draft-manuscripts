"""Canonical immutable fixtures for Collatz Wall 1, Wall 2, and Wall 3 checks.

Pure standard library, zero loops, zero comprehensions, Python 3.9+ compatible.
Closure posture: collatz_conjecture_closed = False, wall3_q1_closed_ours = False,
wall3_classical_p3_a1_closed_externally = True.
"""

from __future__ import annotations

from types import MappingProxyType
from typing import Mapping, Tuple

WALL1_CHAMPION_SEEDS: Tuple[int, ...] = (27, 703, 9663, 10087, 35655, 270271)
WALL1_CHAMPIONS: Tuple[Tuple[int, int, int], ...] = tuple(
    map(lambda n: (n, 3, 1), WALL1_CHAMPION_SEEDS)
)

WALL1_FOILS: Mapping[str, Tuple[int, ...]] = MappingProxyType(
    {
        "foil_1a_3x_minus_1": (5, 17, 11025),
        "foil_1c_3x_plus_5": (19, 23, 213),
        "foil_3x_plus_13": (131,),
        "foil_2_5x_plus_1": (13, 17),
        "foil_3_scaling_c": (9, 17, 25, 257),
        "post_235_b4_affine_xs": (1, 3, 5, 7, 11, 27, 97, 703),
    }
)

# Unique positive root s_*(5) of 5^(1 - s) * (2^s - 1) = 1.
P5_TWIN_S_STAR: float = 0.6509186416686557

WALL3_FOUR_REGIMES: Mapping[str, Mapping[str, object]] = MappingProxyType(
    {
        "p3_a1": MappingProxyType(
            {"p": 3, "alpha": 1.0, "phase": "unfrozen", "label": "p=3, alpha=1.00"}
        ),
        "p5_twin": MappingProxyType(
            {
                "p": 5,
                "alpha": P5_TWIN_S_STAR,
                "phase": "unfrozen",
                "label": "p=5, alpha=s_*(5)",
            }
        ),
        "p3_a2": MappingProxyType(
            {"p": 3, "alpha": 2.0, "phase": "frozen", "label": "p=3, alpha=2.00"}
        ),
        "p5_a1": MappingProxyType(
            {"p": 5, "alpha": 1.0, "phase": "frozen", "label": "p=5, alpha=1.00"}
        ),
        "p3_a150": MappingProxyType(
            {
                "p": 3,
                "alpha": 1.50,
                "phase": "subcritical_650",
                "label": "p=3, alpha=1.50 (#650 control)",
            }
        ),
        "p5_a085": MappingProxyType(
            {
                "p": 5,
                "alpha": 0.85,
                "phase": "subcritical_650",
                "label": "p=5, alpha=0.85 (#650 control)",
            }
        ),
    }
)

LOG2_3_CONVERGENTS: Tuple[Tuple[int, int], ...] = (
    (8, 5),
    (19, 12),
    (46, 29),
    (65, 41),
    (84, 53),
    (485, 306),
)

LOG2_3_EXTENDED_CONVERGENTS: Tuple[Tuple[int, int], ...] = (
    (8, 5),
    (19, 12),
    (46, 29),
    (65, 41),
    (84, 53),
    (149, 94),
    (214, 135),
    (485, 306),
)

CLOSURE_POSTURE: Mapping[str, bool] = MappingProxyType(
    {
        "collatz_conjecture_closed": False,
        "wall3_q1_closed_ours": False,
        "wall3_classical_p3_a1_closed_externally": True,
    }
)

__all__ = (
    "CLOSURE_POSTURE",
    "LOG2_3_CONVERGENTS",
    "LOG2_3_EXTENDED_CONVERGENTS",
    "P5_TWIN_S_STAR",
    "WALL1_CHAMPIONS",
    "WALL1_CHAMPION_SEEDS",
    "WALL1_FOILS",
    "WALL3_FOUR_REGIMES",
)
