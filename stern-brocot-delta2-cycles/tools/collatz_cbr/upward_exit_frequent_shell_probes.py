"""Functional (loop-free) companion probes and boundary falsifiers for #579 frequent-shell upward-exit split."""

from __future__ import annotations

from typing import Dict, Tuple

from .core import foil_shortcut_step, shortcut_step


def _is_upward_exit(B: int, L: int, x0: int, map_name: str = "3x+1") -> bool:
    """Return True iff x0 < 2^(B+1) and the first L shortcut steps stay >= 2^(B+1)."""
    cap = 1 << (B + 1)
    if x0 >= cap:
        return False
    if map_name != "3x+1" and x0 < 1:
        return False
    step = shortcut_step if map_name == "3x+1" else (lambda v: foil_shortcut_step(v, map_name))

    def rec(t: int, cur: int) -> bool:
        if t == L:
            return True
        nxt = step(cur)
        return False if nxt < cap else rec(t + 1, nxt)

    return rec(0, x0)


def _upward_exit_tuple(B: int, L: int, map_name: str = "3x+1") -> Tuple[int, ...]:
    """Return all L-step upward-exit points in [0, 2^(B+1)) (or [1, 2^(B+1)) for foils)."""
    start = 0 if map_name == "3x+1" else 1
    return tuple(filter(lambda x: _is_upward_exit(B, L, x, map_name), range(start, 1 << (B + 1))))


def _iterate_trajectory(x0: int, steps: int, map_name: str = "3x+1") -> Tuple[int, ...]:
    """Build length-(steps + 1) trajectory tuple recursively without imperative loops."""
    step = shortcut_step if map_name == "3x+1" else (lambda v: foil_shortcut_step(v, map_name))

    def rec(rem: int, cur: int, acc: Tuple[int, ...]) -> Tuple[int, ...]:
        return acc if rem == 0 else rec(rem - 1, step(cur), acc + (step(cur),))

    return rec(steps, x0, (x0,))


def probe_divergence_upward_exit_frequent_shell(max_B: int = 9) -> Dict[str, object]:
    """Verify #579 theorems and deliberately fire hypothesis-boundary falsifiers across shells 1..max_B."""
    shells = tuple(range(1, max_B + 1))

    def check_shell(B: int) -> Tuple[int, int, int, int, int]:
        cap4 = 1 << (B + 2)
        powB = 1 << B
        ex_p = _upward_exit_tuple(B, 2, "3x+1")
        ex_m = _upward_exit_tuple(B, 2, "3x-1")
        p_viol = len(
            tuple(
                filter(
                    lambda x: not (3 * x + 1 >= cap4 and x % 4 == 3 and shortcut_step(x) % 2 == 1),
                    ex_p,
                )
            )
        )
        m_viol = len(
            tuple(
                filter(
                    lambda x: not (
                        3 * x >= cap4 + 1
                        and x > powB
                        and x % 4 == 1
                        and foil_shortcut_step(x, "3x-1") % 2 == 1
                    ),
                    ex_m,
                )
            )
        )
        card_viol = 0 if 6 * len(ex_p) <= powB + 5 else 1
        mers_ok = all(map(lambda L: _is_upward_exit(B, L, (1 << (B + 1)) - 1, "3x+1"), range(0, B + 2)))
        mers_viol = 0 if mers_ok else 1
        lin_cnt = len(_upward_exit_tuple(B, 21 * B, "3x+1")) if B <= 8 else 0
        return (p_viol, m_viol, card_viol, mers_viol, lin_cnt)

    rows = tuple(map(check_shell, shells))
    plus_top_sixth_violations = sum(map(lambda r: r[0], rows))
    minus_top_sixth_violations = sum(map(lambda r: r[1], rows))
    card_cap_violations = sum(map(lambda r: r[2], rows))
    mersenne_barrier_violations = sum(map(lambda r: r[3], rows))
    linear_21B_upward_exits = sum(map(lambda r: r[4], rows))

    # Tightness witness at B = 5, L = 2: 6 * 6 = 36 <= 37 = 2^5 + 5
    b5_card_L2 = len(_upward_exit_tuple(5, 2, "3x+1"))

    # Deliberately fired hypothesis-boundary falsifiers:
    # (1) L = 1 fails mod-4 phase lock on both 3x+1 (B=2, x=5: 5%4=1) and 3x-1 (B=1, x=3: 3%4=3)
    falsifier_L1_plus_x5 = _is_upward_exit(2, 1, 5, "3x+1") and (5 % 4 != 3)
    falsifier_L1_minus_x3 = _is_upward_exit(1, 1, 3, "3x-1") and (3 % 4 != 1)

    # (2) 3x-1 cycle 17 orbit crosses B=6 at L=1 via 91 -> 136 >= 128, but has 0 exits for B>=7 or L>=11
    cyc5 = _iterate_trajectory(5, 3, "3x-1")[:3]
    cyc17 = _iterate_trajectory(17, 11, "3x-1")[:11]
    falsifier_cyc17_B6_L1 = _is_upward_exit(6, 1, 91, "3x-1")
    high_B_viol = sum(
        map(
            lambda B: len(tuple(filter(lambda x: _is_upward_exit(B, 1, x, "3x-1"), cyc5 + cyc17))),
            range(7, 11),
        )
    )
    high_L_viol = sum(
        map(
            lambda B: len(tuple(filter(lambda x: _is_upward_exit(B, 11, x, "3x-1"), cyc5 + cyc17))),
            range(1, 8),
        )
    )

    # (3) 5x+1 divergent candidate x0=7 produces last-visit upward exits across shells B=3..16
    traj5 = _iterate_trajectory(7, 320, "5x+1")

    def has_five_last_visit(B: int) -> bool:
        cap = 1 << (B + 1)
        below = tuple(filter(lambda idx: traj5[idx] < cap, range(len(traj5))))
        if not below or below[-1] >= 280:
            return False
        t_star = below[-1]
        xb = traj5[t_star]
        return bool((xb & 1) == 1 and 5 * xb + 1 >= (1 << (B + 2)) and all(map(lambda v: v >= cap, traj5[t_star + 1 :])))

    five_divergent_shell_exits = len(tuple(filter(has_five_last_visit, range(3, 17))))

    return {
        "max_B_checked": max_B,
        "plus_top_sixth_violations": plus_top_sixth_violations,
        "minus_top_sixth_violations": minus_top_sixth_violations,
        "card_cap_violations": card_cap_violations,
        "mersenne_barrier_violations": mersenne_barrier_violations,
        "linear_21B_upward_exits": linear_21B_upward_exits,
        "b5_card_L2": b5_card_L2,
        "falsifier_L1_mod4_fired": bool(falsifier_L1_plus_x5 and falsifier_L1_minus_x3),
        "falsifier_cyc17_B6_L1_fired": bool(falsifier_cyc17_B6_L1),
        "minus_cycle_high_violations": high_B_viol + high_L_viol,
        "five_divergent_shell_exits_B3_16": five_divergent_shell_exits,
    }
