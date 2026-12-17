"""Core step operators and single-orbit diagnostics for Carry-Ballot-Reciprocity."""

from __future__ import annotations

from typing import Dict, List, Tuple

VALID_MAPS: Tuple[str, ...] = ("3x+1", "3x-1", "5x+1")


def _validate_map_name(map_name: str) -> None:
    if map_name not in VALID_MAPS:
        raise ValueError(f"Unsupported map_name {map_name!r}; expected one of {VALID_MAPS}")


def _initial_carry_state(x: int, map_name: str) -> Tuple[int, int]:
    """Return initial bitwise (sum_word, carry_word) for an odd input x >= 1."""
    _validate_map_name(map_name)
    if map_name == "3x+1":
        return x ^ (x >> 1), ((x & (x >> 1)) << 1) | 1
    if map_name == "3x-1":
        return x ^ (x >> 1), (x & (x >> 1)) << 1
    # 5x + 1: (4x + x + 1)/2 = 2x + floor(x/2) + 1
    a = x << 1
    b = x >> 1
    return a ^ b, ((a & b) << 1) | 1


def popcount(n: int) -> int:
    """Return the Hamming weight (number of 1-bits) of a non-negative integer."""
    if n < 0:
        raise ValueError("popcount expects a non-negative integer")
    return bin(n).count("1")


def shortcut_step(x: int) -> int:
    """Compute one Collatz shortcut step: (3x + 1)/2 for odd x, x/2 for even x."""
    if x < 0:
        raise ValueError("shortcut_step expects a non-negative integer")
    if x % 2 == 1:
        return (3 * x + 1) // 2
    return x // 2


def carry_free_step(x: int) -> int:
    """Compute the carry-free F_2[t] polynomial step: x XOR (x >> 1) if odd, else x >> 1."""
    if x < 0:
        raise ValueError("carry_free_step expects a non-negative integer")
    if x % 2 == 1:
        return x ^ (x >> 1)
    return x >> 1


def exact_carry(x: int) -> int:
    """Compute exact non-negative carry term C_exact(x) = shortcut_step(x) - carry_free_step(x)."""
    if x < 0:
        raise ValueError("exact_carry expects a non-negative integer")
    if x % 2 == 1:
        return 2 * (x & (x >> 1)) + 1
    return 0


def truncated_carry_step(x: int, r: int) -> int:
    """Compute shortcut step with binary carries propagated for at most r ripple rounds.

    For r == 0, this equals carry_free_step(x).
    For r >= x.bit_length() + 2, this equals shortcut_step(x) identically.
    """
    if x < 0 or r < 0:
        raise ValueError("truncated_carry_step expects non-negative x and r")
    if x % 2 == 0:
        return x >> 1
    if r == 0:
        return x ^ (x >> 1)
    s = x ^ (x >> 1)
    c = ((x & (x >> 1)) << 1) | 1
    for _ in range(r):
        if c == 0:
            break
        next_s = s ^ c
        next_c = (s & c) << 1
        s, c = next_s, next_c
    return s


def foil_shortcut_step(x: int, map_name: str = "3x+1") -> int:
    """Compute one shortcut step for 3x+1, 3x-1, or 5x+1."""
    if x < 0:
        raise ValueError("foil_shortcut_step expects a non-negative integer")
    _validate_map_name(map_name)
    if x % 2 == 0:
        return x >> 1
    if map_name == "3x+1":
        return (3 * x + 1) // 2
    if map_name == "3x-1":
        return (3 * x - 1) // 2
    return (5 * x + 1) // 2


def foil_truncated_carry_step(x: int, r: int, map_name: str = "3x+1") -> int:
    """Compute shortcut step with r carry-ripple rounds for 3x+1, 3x-1, or 5x+1."""
    if x < 0 or r < 0:
        raise ValueError("foil_truncated_carry_step expects non-negative x and r")
    _validate_map_name(map_name)
    if x % 2 == 0:
        return x >> 1
    s, c = _initial_carry_state(x, map_name)
    if r == 0:
        return s
    for _ in range(r):
        if c == 0:
            break
        next_s = s ^ c
        next_c = (s & c) << 1
        s, c = next_s, next_c
    return s


def carry_chain_length(x: int, map_name: str = "3x+1") -> int:
    """Return the exact number of ripple-carry rounds until carry vanishes."""
    if x < 0:
        raise ValueError("carry_chain_length expects a non-negative integer")
    _validate_map_name(map_name)
    if x % 2 == 0:
        return 0
    s, c = _initial_carry_state(x, map_name)
    rounds = 0
    while c != 0:
        next_s = s ^ c
        next_c = (s & c) << 1
        s, c = next_s, next_c
        rounds += 1
    return rounds


def iter_step(x: int, steps: int, r: int | None = None, map_name: str = "3x+1") -> int:
    """Iterate either full shortcut step (r is None) or r-bit carry step."""
    cur = x
    for _ in range(steps):
        cur = foil_shortcut_step(cur, map_name) if r is None else foil_truncated_carry_step(cur, r, map_name)
    return cur


def room0_depth(x0: int, max_steps: int = 200, r: int | None = None, map_name: str = "3x+1") -> int:
    """Return the longest prefix L <= max_steps staying at or above x0: T_r^t(x0) >= x0."""
    if x0 <= 0:
        raise ValueError("room0_depth expects a positive integer")
    cur = x0
    depth = 0
    for step in range(1, max_steps + 1):
        cur = foil_shortcut_step(cur, map_name) if r is None else foil_truncated_carry_step(cur, r, map_name)
        if cur < x0:
            break
        depth = step
    return depth


def ballot_cone_depth(x0: int, max_steps: int = 200, r: int | None = None, map_name: str = "3x+1") -> int:
    """Return the longest prefix L <= max_steps inside 2^t < mult^(ones(t)) for 1 <= t <= L."""
    if x0 <= 0:
        raise ValueError("ballot_cone_depth expects a positive integer")
    _validate_map_name(map_name)
    mult = 5 if map_name == "5x+1" else 3
    cur = x0
    ones = 0
    pow2 = 1
    pow_mult = 1
    depth = 0
    for step in range(1, max_steps + 1):
        if cur % 2 == 1:
            ones += 1
            pow_mult *= mult
        pow2 *= 2
        if not (pow2 < pow_mult):
            break
        depth = step
        cur = foil_shortcut_step(cur, map_name) if r is None else foil_truncated_carry_step(cur, r, map_name)
    return depth


def analyse_orbit(n: int, max_steps: int = 200) -> Dict[str, object]:
    """Analyse the Collatz shortcut orbit of n, recording carries and ballot-cone survival."""
    if n < 1:
        raise ValueError("analyse_orbit expects n >= 1")
    rows: List[Dict[str, int | bool]] = []
    cur = n
    ones = 0
    pow2 = 1
    pow3 = 1
    in_cone = True
    cone_depth = 0
    stopping_time: int | None = None
    steps_to_one: int | None = 0 if n == 1 else None
    max_val = n
    total_carry = 0
    max_carry = 0

    for t in range(max_steps):
        parity = cur % 2
        cf = carry_free_step(cur)
        carry = exact_carry(cur)
        nxt = cf + carry
        if parity == 1:
            ones += 1
            pow3 *= 3
        pow2 *= 2
        in_cone = in_cone and (pow2 < pow3)
        if in_cone:
            cone_depth = t + 1
        total_carry += carry
        if carry > max_carry:
            max_carry = carry
        rows.append(
            {
                "step": t,
                "x": cur,
                "parity": parity,
                "carry_free": cf,
                "exact_carry": carry,
                "next_x": nxt,
                "in_ballot_cone": in_cone,
            }
        )
        if nxt > max_val:
            max_val = nxt
        if stopping_time is None and nxt < n:
            stopping_time = t + 1
        cur = nxt
        if cur == 1:
            steps_to_one = t + 1
            break

    return {
        "n": n,
        "max_steps": max_steps,
        "steps_recorded": len(rows),
        "stopping_time": stopping_time,
        "steps_to_one": steps_to_one,
        "max_value": max_val,
        "ballot_cone_depth": cone_depth,
        "total_carry": total_carry,
        "max_carry": max_carry,
        "trace": rows,
    }
