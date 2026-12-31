"""Exact int, Fraction, and analytical primitives for Collatz Walls 1, 2, and 3.

Pure standard library, strictly zero imperative loops and zero comprehensions,
compatible with Python 3.9.6+.
"""

from __future__ import annotations

from fractions import Fraction
from functools import reduce
import hashlib
import json
import math
from typing import Any, Sequence, Tuple


def shortcut_step(x: int, a: int = 3, c: int = 1) -> int:
    """Apply one parity-shortcut step T_{a,c}(x)."""
    return (a * x + c) // 2 if (x & 1) else x // 2


def shortcut_trace(
    x0: int, length: int, a: int = 3, c: int = 1
) -> Tuple[Tuple[int, ...], Tuple[bool, ...]]:
    """Return length-step shortcut states and odd-parity booleans starting at x0."""
    if length < 0:
        raise ValueError("length must be non-negative")

    def _step(
        acc: Tuple[int, Tuple[int, ...], Tuple[bool, ...]], _: int
    ) -> Tuple[int, Tuple[int, ...], Tuple[bool, ...]]:
        xc, xs, bs = acc
        return (shortcut_step(xc, a, c), xs + (xc,), bs + (bool(xc & 1),))

    _, xs, bs = reduce(_step, range(length), (x0, (), ()))
    return xs, bs


def alt_run_count(word: Sequence[bool]) -> int:
    """Count maximal constant runs in a boolean parity word."""
    if not word:
        return 0
    return 1 + sum(
        map(lambda t: 1 if bool(word[t + 1]) != bool(word[t]) else 0, range(len(word) - 1))
    )


def super_block_count(word: Sequence[bool]) -> int:
    """Count alternating-parity super-blocks (changes at lag 2)."""
    if not word:
        return 0
    return 1 + sum(
        map(
            lambda t: 1 if bool(word[t + 2]) != bool(word[t]) else 0,
            range(max(0, len(word) - 2)),
        )
    )


def asc_run_count(word: Sequence[bool]) -> int:
    """Count maximal ascending runs (11+ starts) in a parity word."""
    return sum(
        map(
            lambda t: 1 if _is_11_start(word, t) else 0,
            range(max(0, len(word) - 1)),
        )
    )


def _is_11_start(word: Sequence[bool], idx: int) -> bool:
    return bool(word[idx] and word[idx + 1] and (idx == 0 or not word[idx - 1]))


def _is_prev_isolated_110(word: Sequence[bool], idx: int) -> bool:
    return bool(
        idx >= 3
        and (idx == 3 or not word[idx - 4])
        and word[idx - 3]
        and word[idx - 2]
        and (not word[idx - 1])
    )


def h2_glide_asc_count(word: Sequence[bool]) -> int:
    """Count SB #752 h_min=2 glide-epoch ascending starts (excluding prior isolated 110)."""
    return sum(
        map(
            lambda t: 1 if (_is_11_start(word, t) and not _is_prev_isolated_110(word, t)) else 0,
            range(max(0, len(word) - 1)),
        )
    )


def carry_active_density(xs: Sequence[int], a: int = 3, c: int = 1) -> float:
    """Return #563 total-step carry-active fraction (carry bits >= 2 on odd steps)."""
    if not xs:
        return 0.0

    def _has_carry(x: int) -> int:
        if (x & 1) == 0:
            return 0
        prod = a * x + c
        if a == 3:
            c_abs = abs(c)
            carry_bits = (
                (prod ^ (x ^ (x << 1)) ^ c_abs) if c >= 0 else (prod ^ x ^ (x << 1))
            )
            return 1 if (carry_bits >> 2) != 0 else 0
        return 1 if (prod ^ x) != 0 else 0

    return sum(map(_has_carry, xs)) / len(xs)


def christoffel_carry_rhs(s_len: int, m_ones: int) -> int:
    """Compute exact Christoffel carry RHS sum_{n=0}^{m-1} 3^{m-1-n} 2^{floor(n*S/m)}."""
    if m_ones <= 0 or s_len <= 0:
        raise ValueError("s_len and m_ones must be positive")
    return sum(
        map(
            lambda n: pow(3, m_ones - 1 - n) * (1 << ((n * s_len) // m_ones)),
            range(m_ones),
        )
    )


def floor_alpha_rhs(s_len: int, m_ones: int) -> int:
    """Compute exact SB #752 floor-alpha RHS: 3^m + sum_{k=1}^{m-1} 3^k 2^{S-1-floor(log2 3^k)}."""
    if m_ones <= 0 or s_len <= 0:
        raise ValueError("s_len and m_ones must be positive")
    return pow(3, m_ones) + sum(
        map(
            lambda k: pow(3, k) * (1 << (s_len - 1 - (pow(3, k).bit_length() - 1))),
            range(1, m_ones),
        )
    )


def block_carry(word: Sequence[bool], a: int = 3) -> int:
    """Compute the exact parity-block carry C(word) = sum_{j=0}^{m-1} a^{m-1-j} 2^{p_j}."""
    odd_pos = tuple(filter(lambda i: bool(word[i]), range(len(word))))
    m_ones = len(odd_pos)
    return sum(
        map(lambda j: pow(a, m_ones - 1 - j) * (1 << odd_pos[j]), range(m_ones))
    )


def syracuse_valuation_and_step(x: int, p: int = 3, c: int = 1) -> Tuple[int, int]:
    """Return (v2(p*x + c), (p*x + c) >> v2) for an odd integer x."""
    if (x & 1) == 0:
        raise ValueError("x must be odd for Syracuse valuation step")
    y = p * x + c
    if y == 0:
        return (0, 0)
    v2 = (y & -y).bit_length() - 1
    return (v2, y >> v2)


def exact_cycle_fraction(word: Sequence[bool], c: int = 1, a: int = 3) -> Fraction:
    """Return the exact rational cycle entry c * C(word) / (2^S - a^m)."""
    m_ones = sum(map(lambda b: 1 if b else 0, word))
    denom = (1 << len(word)) - pow(a, m_ones)
    if denom == 0:
        raise ValueError("cycle denominator 2^S - a^m must be non-zero")
    return Fraction(c * block_carry(word, a=a), denom)


def kp_entropy_gap(p: int, alpha: float) -> float:
    """Return Kahane-Peyriere gap log(p) - H_inf(alpha); negative means unfrozen."""
    if p <= 0 or alpha <= 0.0:
        raise ValueError("p and alpha must be positive")
    two_a = math.pow(2.0, alpha)
    denom = two_a - 1.0
    h_inf = (alpha * two_a * math.log(2.0)) / denom - math.log(denom)
    return math.log(float(p)) - h_inf


def de0664_blowup_base(alpha: float) -> float:
    """Return the DE-0664 L^2 blow-up base (2^a - 1) * 2^{(1 - a) * 2^a / (2^a - 1)}."""
    if alpha <= 0.0:
        raise ValueError("alpha must be positive")
    two_a = math.pow(2.0, alpha)
    denom = two_a - 1.0
    return denom * math.pow(2.0, (1.0 - alpha) * (two_a / denom))


def sha256_canonical_json(obj: Any) -> str:
    """Return deterministic SHA-256 hex digest of canonical ASCII JSON encoding."""
    payload = json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    return hashlib.sha256(payload.encode("utf-8")).hexdigest()


__all__ = (
    "alt_run_count",
    "asc_run_count",
    "block_carry",
    "carry_active_density",
    "christoffel_carry_rhs",
    "de0664_blowup_base",
    "exact_cycle_fraction",
    "floor_alpha_rhs",
    "h2_glide_asc_count",
    "kp_entropy_gap",
    "sha256_canonical_json",
    "shortcut_step",
    "shortcut_trace",
    "super_block_count",
    "syracuse_valuation_and_step",
)
